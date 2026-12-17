-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065448
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:09:52.906184+00:00
-- url     : https://prove2.me/submissions/dc01e71e-ac6a-45aa-9e19-d22ffd8d4d61

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065448. Every even n in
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
  0x7169f000280870105000060804208032f3002b748078134364002c0826f87000fac80160817fdd00013880120804505002afc803c022b24008a080006108004690b5c9900447496b000dc080067fbeab98802a080036d1eb7fc80720ce2800006080420700d41c805a0823a2f0003c0803008000e321f7208042080f8ab000504808008019c7067c6c80c4080419301f1c4800c104d8400207486c400284b302400980834b370004ac805a3e32480046080018500b21481520801a7d086ba88616342eac00480802f5103ca2c803008022e500074480020801273003f6880ac08112cf0025e08012080014b01ee7c8066080015b012bd08008be1960003c461e180042081e58d0012f48006073388007608046df00036c803e9e69b0009008010fd04697080be0a695c003819e784004c0819ee900128480205c1ed400660206000006080394101afcc80be0800f5904ce7880680809f7d000f5895d8,
  0x80013d617140813213ef34001c08008ef1ac0dc8002039760001608041f3029304803c08019330e13b482000808fd500070481da0800d0f00252882ac812030019608614050000fc80060800593044a18805a021f2400448b13e4001c0883ee500003c8014080855d001054807c08351eb000054801a080279d05d7f0803a067224000608001af0a3bf0804e01db74009e0802b27003b3880160806727005cf480326c5d980030080080fc521c880d637ce0c001a08006bb006a188034028ce0012c0b0958015c08016b500555080c208090e900cd6c8012c1dcc8004e08017c900edbc8048082b3cd00020c803a08045550009d8802044552802b80800c73001ca880d80800a3100a2388054080017f00ae80800608012fd00e1ec8036080064d11ae08819e13817c007007bec4001a3649580004039a50002408015bb0ce838802a9cbd6c01b6057738005430ae000008,
  0xab20340008080c491000d3c801e080025f0082a880e208004eb01d76c80a4020d1c00ea0f5368003408000890800167389401000808000c11ffe70803c081a30f0006e8809c080031322d2c080040810957000a98803208002e741a404801e04a258006a1392cc002a0801a17003b1080b6560c7401020818d69000500845a08003fd2982fc81bc0892a7d00006c809008003053dac64802a080083f038460801205b7f4001a031cd8000c3833300054092ceb3000038800a080569b00395480960800653005f5880080804d81025e98803a0800223080023900a17d000c05d894001e0e5d10005c6e8ce80018080374f05e238808408002c501e640807008000e925c0e0807e08020c3021d44803c04271400360802fe7000a8080420800eed07a8bc80aa0836757000328802208037f300456c8030080817d000654803c080059f041ba4800c0800db7005afc809e0c08c8000c080830b00e2a0803406aea8006204109c011a,
  0x5ada880024080cd810005a08054080a3ff004fc880064a982c001e0606300048080170f0069608012019d3400149e87840040131afc00540802921000da4800e0811f8700013080305b0090002a080065b06cf448030032dd4002808188270013ec80181079c4003c081c5830011ac801219206002f40802e01002598838a088800d000084800e080dc9d000cc8801e7a8acc005a03dcd80034032190002008008dd03ac108058101940003c08004e10685388018788ad8000e86fa14007e0ec0800010081af690005a0802008b4d33000020800c080d5c70001a8804272275c00221d27400042080122b24d34480327a6cc80030188d3800541128500010080008304557080c0080647500069084be080c55f0003c48072080260f00a21080ae13f7840028080b43d0097bc816e0800ed5001548802a3d1f94001808008bd07437c80d8,
  0x80cac900024c8002080187d002278802e08032150088a4800e080013949e160802208073e500045c8068399e7400d88ae80c0010689b8c00240810e6500074480123b5710002a0800989014dfc80a4059b94038a0800d3d03a8e082c8080b0050003f0800c063fa80074043fd0002808001f3008340806208000f100f0bc802e02eaa0000eade514004c080277700294c806c08009ad011a0c80141a4fec002e951ab0001e080088308e3ec80427783b0000e0800b99202dcc809a91ba80006608068ff0076bc80080800125021604802e0802267004548807237182c007e080009d02c688803e08003c7040dbc80300ae55c009a053fb8005c02aca0051c03f808021008006a300e3a8801e080041b9c31dc805408158690007fc804c0800cf1139fd48012da7b580090080023b095fe8806208070750099ac80706099cc001a0801843001a5080520800d810c786c8072,
  0x8019451afb74844c08007bb00c4c4803c080109d03b48c800a081a8c3000c78801a047a1c00ca0800175a6c8908110080017f0152f0800a0800139012dd48042080e2030001388066080a3e10038f4805a1dd28800b4dbef70004e087658f0000e4802a0804faf000780800202f77c0016080fd7b0003f08006080187700128480a401af14003a08038d7002ec8801427206000123edbcc00840801c5504e5248016080035f0f07988014080150501cd60803647fc3c007e08141b9000458801c0809161000240807a0813ddb00021480f00800e210012a483b407c4bc03a204724000a008003592c83808096832ddc00389df24400180800649003a7c800a084d22d000060800c09839c5000018801e0800f1700e1fc804e080076d00b070801a045ebc000a0826cef000498800c605130003c23ef38002a055a340042329a00000c08031f7000ca880141868c0000c0350f80046,
  0x8004490049ec8038080139d0010048030080125345739480421228a80054081421f000620800a77e65c00320800c5b47fff88040125dd800440560e00246044f14000a0801ec500dc8086208992c00034734238004808003290456a88116083b94b0000a4803a08098b1000ac8803007e588002a0801327288b4c800c08082f90011f4801a171b3800420410a400040800871479d54800e0800bcf02d800804c38545800067afeec003008267e500009c803008002cf03ad0480141c186c000a17b56000203fd1e000460801c330e109c8026047978001c084d8b1000210800607c89c0038057bfc029408050c90003ac804e082b57d000070802a0800665022d4480281268940054098acc00060806bff008958805c02f2c0008a080023b00a604800416149c0006080e1f7003318803014f7d8003c080457d000840801a080795d0024dc8148,
  0x800a6f037058800a025914003c08b5e40012c14c88006808610b1000088804c080013d16bde080c80801ec101fbd085d010123003600804639002870800a0800e3b38a69c80069074d000480803d2d000780803201cad40034080079f04908c8002b5b0b0002e080014b0a001480020807f8d0002f08046080016710955480146cfe0c00100283a4001a054c98001807c2c8004c080555102cb80805a08a3843000024800602bd40003008005b3256260800c080042501240881940802c57000fe08178080dd570002d0813a9028cc014a488ff8048408001bb1fa9a08030b89bc0006608057a1001f2c800c0e8b9c006e03ee0000421c2a7c00223c3468000c6f07e00006081758500012c800c0422dc005636dd300028039c00000208004b1007544800c080a76f000284805208000e5046ec080241da0d80066106e0c0048,
  0x1361400090080077305ce20848c08046c90005b88014054fe0003c080448301ec88801e080079f00dcc4802a080a5e90001b8802808014bd001428808c080094d95ed90811208036af000b4c800e15791000ac0565680044072850005408004bd0096e8804c0810d23002cd0807801d76000020800fd30da714800ac9bd78002c08001c10800427028f110028025ce000500800709003dc080220202bc0032081eb29001088806608adcc005403e7d4001208002dd004d0080480803229002c90801e08009a99027f4816c0821b9b000a5c81e615a6b0050a0858aa500017480441df384003a08193a500258080020802635048b2c800c256c540060084b5470003d480120823a0d000080802807ffb0009820440000ca07617c00449ee24c00481ff184002a080436900430080120800ef9002aa4801e082a5f90004a0802e09b12400547fe3b4001e139ce00014,
  0x2b168002e08043c7001b3c801e050d00004e8b58dc001e0838669000468803c3baf9003627e3c4404ba08004a900e02880780984a80002080332f00123480180800abd00bbc4803c0c2b4c00c40800067c1d96480182255f40086081217300038880220314c4002a01d280003208014331bc284803005089c004ea05be00040082951b0002a0801a08017d502e8ec8016832a4000080800035048530800a080247f0029f480120212e800982791d80136080015b4a3184823c080b5690007dc83660803af3041b888028080050b308d78803028000031000011b22709000e040724007c0801b65136fa48036432e58003c08000c706bf708030080060d3b3c1080086b5600003670c5640012035570000aa9095c00aa08f09800162ef254005c080350900118c80240803605000a64806608001fd0a085080ee080215f01a004801e03f048021c,
  0x8005a713add8800208007e104b3d480fa1cb06000500805d05010cc080400808245013bc084a408008dd051d98805608316a900005c80042019cc0066082b06d00088880441974d000060800b51144d04803408077b3001f2c81d00807ef7000254803a0840d800e60806f83019fe48012067d6800120241c400a24b9650002808041090003c0801e08001a50e694c802c0800f7f19a0a4803c089a9850000448060202cf4004009645c001808e16ad000024806608010bb002508801408017b90faaf0801ec4dc5400b208012b90684308144c67c3804a6080098f018514806a07213800020800137428b3c80722b1fe000b84287f00032080033d0095fc809058ee1400ee080004930381080980805f7b000260802a080092fcb0474807208001bb06a53880420808f710007648018a58edc00160800359007968800e086c2f900016c802208779e700004880841552200030080012502dfc08014,
  0x807b550085c080ca080546b018f6c83660800eef00a7a081b6080299b0058d4809e65d65800520676ec000e0801697009fb8805408051e3007370800632876c0058257ff400c608007c346561880a403ae40000602042c000c08046c7001154801608014cb35a87080aa1d6fcc00fa080610f003be880bc01d2f0002414ee08008829bea8002408001cf1a60d0800e0800aab00866c8006080026926e9b8805e08000350800971046cd5010eb571f0020415de48002662e39c0160080850d00d584802abeabc801d60802cef001b64815401f3140012080004708949081940808c7b011f488018080eb63005188800c08011150346c080161aed64004208001516eb4d080b60800047075bfc803a525870002c0800d3d00371880a20872b83000044801e0672080058600ca800780814aad00019880140407f0000a4d373c007411068c000a08000a30372008294,
  0x8071210003988148584028004808033eb000528806203bdf4027cd0862c01cc0815ae700096c801808008dd1e651c802a4e0480001e10000294aaaec80a8080146b0029ac8066082c8c900007880260805a11000364808808005db003dbc803008000ef08001af0c783d001245fc18000e3acb4c004ed85b10001e0708ec00be08002c503dae88062080134302d3ac802a43b040009408000ad8e6ea880bc0f8ce0013808014a10043d083a603db840024070ecc001e020ee0001408068ef000c5880541b2750004c0a8e580030094a88005a082f6950008948018080085100471c800c0b391c002c4ad1b400280800f17079c2c802c08009ad02e754805a0800c2f00a478804c8cd81000ba0e3dcc00f808008ef5506fc813c08e52d900002480f608203570001088056029dec001208020770812388006088514100002c8030037b44008201dce80044,
  0x8016930023d4804e067690002813854000120801db30335f48018080e0170028bc8080602fcc0024a4c4c400d808002811bb7ac8132940cf0001c42a968000e18c19c001e080007f07fb808016023ed40042080023308003f5014cd100d2080e8690007bc81f8bb5c3c00080561140016c48000001808000e308001f702e8310146080062f01177c804039bae400060800f95003648821208228b900061c82e0d0bd440176080064d0114988022080510b00084c8068083ba25000184804608022f70009a880260820e150002bc801e51d4c000d2080050900a4248016081378d000210801412485800ba0cdca9b0000048042081cb4900029080820a8a22700000c808612fbc000220986e7b0000248042080022301528880980800119dbab288048049fb8006c040e2000e442d14800ac08038470198c0801408008591b34d8807016e9180006080059f320bec801e08039af0024f0823c,
  0x122ec800960804c010072fc802008002770091cc808a08bfa80030080075705cf0880d00803feb0015d8804202d06c0032080056533fe30808a08435c70000bc80280800685041a24802ad65828000e083051500007c80520801faf0416b8805408040310003f0832a0b9904034801adfc00f60800061080006b33900100c0b69580006ed266ec001e4d5bb8006a080373f0011c4805c0641a400300ba9f7f000004802214ef08007a080402b00045480220801e13003600801808000c508000f1014c114012080728f0008ac806e080004f1c129080541e0b98000a06fda4009208000c1080076d020cb1001c026bc80092023b4c014a636d00008a081e14300025480640800e5d00e43c80c60800095036ee8802008029ed002f38803c08017bf009220801208ba6dd00001481de08008510ca500801a0802b99002f54860006e924000a082f86f000168803c0802b3f001a40800c080395b002448801e082ab9b000c248020,
  0x8005d51032c0801e31dbec005008001bb08004cd0094cd003408003f10057e4800c0819ecd0001ec807a1aa8f00028ccafe0000e081a6b90000f48016527718006e080029308005fb00a99d0214703fec003205a530004608005f3022f8c8116080017b014c0882623b27ac000207601002c80bc5e000f00801183011880800e36cb5c00a6080269f00a5d88024188fd0001e01ded400320e9ed0002805d2a0001e08000170e1474801e080158300d368800808025e1004fb8807e0817f210002cc80040800ddb006564802a080038f08003ad006901002a084070f000054804407c63c00121d0c0000240800ed10063c880d22da5ec00d61827d800180801b5912d93880200ffd7802b802951804b408005930116a08024085f99b000078801e080013d5797d4802058a1dc001202ed3800220800841047e7480087713940012080163d14f140801c8ea8080018,
  0x8004d500a5588016080002f486b4c802a1e1bd8005601e434007235249800121ae244002a080041b004e80807e02cf2c000408003df0048248032070798004208307270004b480346554dc00260806695009b608016080092567229480180c0474003844dd4c001e0801849005b18801206ffd400ac080bbb1001dc48030021564001a02966800063611cc000a0a3458002c080c8e3006190801c08006bb510378811609fb3c016229bce8008a08005d501e274864808038c50009ec80a8027e240036082980300006880100802d3b005e68802008000ef1a44d8800a08001070192e4801e1f498800aace4a64000a080e0050004b0800c168d68002608016330f57bc8034080102500228c8024d1411400243463bc00361e6e88001e3d4f9400020802fed002d28802206527400360870dfb000048818808008db0269088094,
  0x81689d000fe4802005470400700b00dc005c080316d00057481480808995000b4c806c08004ff54f7a481680805c7d000e4c80e40804aed0016ec859063494c001609b51d1000018800e0832e39000074805e0587700012080157f343dac803e08001e703317080340801645000fa880440802063001be080309f8bc00090865ca00006530264000c0800e87002e3c803a029b08004a095a640040080139105ced480201e042400f04def5400640817e1500030c800c6ea354002446eaa4000e0801c330853d0803c0800115514828803a0e64240062144fa0000c02dde8003a02d02401382893bc005c08000350d144c83ac0839d9300066c804e080004703fb88842c9cc06000d2080020900d1ac801408003d1004a8c802a080025108004930139c1002235de4c003c08117a9000684804a080011b0168b08006080217306dfcc80300e5fcc00300b3b3c004e,
  0x2c628008010800800ea0320a4005808007eb025224800c0802593005e4480600592ec000cc84a74007a080f23b002e30804c048d6800c24a43740084080843b000314800608004690a2800802a080032900956c802e0800f6b182af0802a0800c411038e480120803263004428802a0808b21002bd480ae08000f106bef8803673a25c00240645240042080002b08000350aff5101100f7f100028ca8a8000782e06b0005a082af7700006c810a080378d00384881ba072c5401e80854dc300022c81fe08004c126cf4880281fc0f8006008035d50006a880ec1374a00004082bc9d0000a8801e08006fb0031bc804a07e538001631923c001465467c0082080121d040290801e080067f004a4c800208084950005b080fc4fb068005808169d3000a088008179b48003c0801949017200800c08030c7022468803481e2800038477070005e0fc7d40054,
  0x8000e301ec6c809608096c10052f8800e080fd67002d4c8036649c300034080011503b448804a1b10c400280c8e8c0024080a6d5000d5c80180805e13000b348036056280006e18016c00180de964002e0800bb906fdc8800c0800859089d00802a2a9d2c00300219e4016a024418003408019db061b308014080317f0011c88094080448f04a7c0801e080011b0185ac8026080052f002af8801250280400700800a97a62cb480441c1714007c081073f000144803e08008290786e880be080013704ebdc869e0f36800060080063dc08e4080ee0813f8700015c80c00802cad00249c801a08074fb002030809a080ae2b005814801808005930dc7ac805a0800425004878800e0803aa9040a84801202276800a06a5018009853e898008205f28c0062596d2000940950a1b000018805601a8b40030083d92100005c804e08255f10002308258080003b07c2e081ba1adc3c008a,
  0x1ce7401fe08000a70a180080be080314b06708c801e10d8c800080816d390002f880780803e81042838803c08008dd4dcc90807610989c0006080016f08002ef00b05900184bbd48001a01d6840010080a3b700029480300a3b54009802eaa400960800925005708801e0803f6700071c803a08006a1bebb888042386b44001e7cb1f8001202b1dc004208005030256808006080148d124fd480180806a37001884802408028c102cf1c80060800223047310800c2b2018003c1000035adfe20805a026d6c004209a71c70000188078089f4550000a8803608152030001ec8030098b5c006c080bee700246c8002080393d02765080409c01b0003241791400420805419000c08807c0f1a100012029994004e0803f7900ed3080020800b470513148052080094f0070c880300803d0300118880b429ac0000ba30000034d12f480a408a0de700001c841a080078b00a790824a021204000c,
  0x9a6f4c00344f6b9c001e08162110000d880800800a810021b881b40f0480012e16501c00300a1e6c005a080006708003d10768d10070080003b219030806e0813b250001cc801c0825c8100036c80180a80e400300267b400a2cfc8e8003e08326d70000f48082082b6af00046880f81b6a58001017008800143eeff0005208005090bc304800832ac5c00be08000d308000fb0222610068043bd000300803a2b03fe30802808013191e9f6080b6590dc40124962e1401be05df7001180800e2f00168080840802ba3002d1880c03c706800060805083005c94800c2743bc00303b2914000808063c10009648006080015b1695888040080009508001a50535f901500803ee700076880d8080003b159ca880300801ab9021be88002bfc2dc006c080136920bb8c8006284a40006c8ee53800fc08062170017b0843801f600009608003c701eafc8022082e501000090804a,
  0x422a0004808008f9009cf0807427f538013e2e883c0304063f9c00440820c210000ec800c11114c0016023ad800fc0800c7700e16080d8081da9d0000f080120800cc738e674801a12df480024080335f001450801c222c1800368bf674006009897fd00002480e00833be70002ec80880800a39026664800e08003fb00ae80804608039ef0005ac803e0651c802e80cd6a800284b81180042080017500c87c80060800355007f088078080003b50d6d88018080092b002388801208ab77900005480140800053150c1c801208006ad031588801c03810000240805c39008328800e10fa5c000c026444001c0802b6d00a83c822a36fb48049c0800c610039c0805a087ffc000608150b9001200802a080055d0083f4803c0801e6d00792c8002a409b0001e083c7390002a4804e0800ffd030e08801c08076df00afe0801408054f70058d8800c08006d300d8e080160806e29001c148014,
  0x80898100029480300805399007cbc80b408027770a58f48020db61f4004662fef800360e9f64001e080438d002160805615dfc40076081bd01000138800c080025700ad70800e140164004e080096b658778800a0849ab90000fc806010000b50cc0cc810e08000d3071358819447236000d8c2fd1000160ef04c00684968740004080005302c604802405d30c00360800fef1596d8802a2651c400260811527000f68802402acd0001c086535f0000488060081aa91000d6880480800c6d13ce78802a102b64000c2cc6ac02600802a8b00208483fabc4288000c1b4cb0006e08cbc4000a08151cd000360801a86ef1c004c080325d01374c8012080469d0006f0808a080014b080026b0371f5000e080348101550082b808000490f2ad080360bcd549000004804e0ba038001c0801bd1014730809608022b7026cdc800221f46000067c601c0070084b04d00003c802a,
  0x8002c50d6470802643adc400220800a61113e8080200800b570016408010ca332000081f219000c408000c106ef88800e080c95f00011c801608ebc0006c08006cd00e38880720800dd33ec8d480080800fef00196481c00801b7f09794482b824f5c402c408001b7080048101eded0276080730d000810800802da0000400800be9002b8080aa080018d19d1dc802808008bd025674805a0804705002628800e62869c00360801885000a608010080007f08e980802cb05d98000605006c00280804f870256ec801e08059ed021990807e13da84001a082dabd0000a0806c064c78007e078cf40006773080001202ce1c002e08000e52142008008634f90003c081c40f000238800c080232f037ca0802e0800bcb001b6c8014080075735f96c8066cb713000c008005ab05cc5080e40752f801ce080fa07005c74822e08ba733000070833c0584f80058cf223800240801fff0c11a08042,
  0x800b8900290480440cb9d4000c287404000a17d5400018080cd57000570804e080534500daf480240802c9f00960c811a081792d000ac8805c080009701bac084b60401240358081773500032480360800355005868800c08011ab033ae0802c513ab8002e080068303078c800c0808d0b000edc8032111b50003008071db007df08034b70e28000cb2aeb0001a099edb1000014816808001f702d58c80400801b0502d4d4806ed00c3000040809ea1001ea880481ecfa800180803551000c78804a1be984001808049e5000b0c808208000fb08ef2080060c03cc000208014bd02edb0827002159000b20805125020c1c807e084ff81000090802408b9f800ba08001cd0111fc802655f9e8055208009d9631d5c80580802c350027848024130404002c039d3400ea226180012c08070a5004d9880120802ba3047234802201f14000320816ed90004cc809408000e50768e48012,
  0x80029304e0e0801218b71c017408026f502b004805a08017d50dcd60804e0803259017e1c8018100001dc33cc480420800a7f00271080640802a8b000708806608319c0048196e2400500ae4f4002e08005d113c1d080185a0240000608002cf036eac808654a98800d00802ecd000fa880c6041eec005403e91c0102080083f003f3080240800191017e98868c0800a57006cb0801808150df001940802a092f8cf00001480120800be90035f88040583908000c0800685007650803c033408009e052fac002405af4400420802fa50004d080060cefcc002808019db013d94802608004b1241ad88064042e40004208973c00060800d3d0b6c10800c0801381023aa8800255f98400f007e344000447b764002a0802be7003408802c080258100350081f208188330001b48012087db190000288016d4c94c000c165e64003c088f509000084800e57a6600016,
  0x80219700137481020da568005608007450064e4800a02269800420800c5f0f8124810e08932800020812eb10006d4809c080285b04a11c800c0800dab0f6f04800c62fb04002e08004812afae080140814f390003c8800408073c1000bd080140a37f8300000881380487e8001e17b4ec001e080051b084f20823e085a6403bad42530002601e35c01243a590c01100811b5500020c800a143388001a0806b0f000d0c801e0802f51004f88802a080619d001934801e0a5f680084086fb8700002080280825e53000450809c01c098009602ca9c00720801a7b0be338801408001c906f16080cc080325d010c18802201f59c00200893d6f00001c802808032cf089934805617621800180889cb1000058801208001850500e4803008009a9037b2c805e0d9998008c090c18900004084d408012b50c2df88016080195101f8548030080012508fe44808402517c0012080229109f7e08020,
  0x4a1f4c0012110b48005808029ab001668800608001a502f7e480360800529002ca08020140d2002a60801d750008ec850408004432f74c480580800bb90d6bb480201a941c004608007db007a1080440825c430000c8802852f69800120807b1d0014ac80544888ec00de080006108004c104c651001a08011e707a8dc80543e707c0004b50e9c0014080f67f000124802809b094008c033c44001649eb7000480800b230357c080c0080026b0183c080120ac0a400120801c090e12588018048e28000e15a96c002e081d3930001b08060855570009008010a300513080ae0dd124001e08001cd51cee88068080bbed004958804c080637f0189908140201490002201ac64000207b208001c0803bff001a70805008008ad029a50802808057a1009a80805a6a326c0636078de00008057cb0001c08038c90023b8800e01efac0042080264b0054f88016,
  0x10931400080802e0100148c80fa08097d90001e0800208e12c00a20800ce54622c88006081ecf70009c4808a7b7c18009a106b6c005003c7dc003c08112ed0005d480240dac24013207678000b808001fd031e30800e080085f18a154800c080e29d00131c807e064d2000ac08005d10115988006080008b025494803e08000b30800287039d0100a203739400160881700014d02368006008002a508002f900dd19006408000c7060ae0806c0313c8000c01df100084037098002671cce404b424038402f4080015b080064101944d00da4d1388001008038dd0008b8804a0217f40066080385f024bf8806c0494c0001e28dd1c002a080041b1ed570801c2ae4a8002c0800185098ba0801608001eb0b91fc800e08050fb010178800611dddc0012080079f1f53b8803a0448a4002a04a16000aa0a46cc0006083dd9f000080802203201c00c8,
  0x8002a1019aa0805a38205c002608052bb000760807c0802a1d021c4880fc07fef000d205637c003639ae6000020800d210037b4803611291000a8080c253006da0801216ce34000a2ae0b80126080004f1133f480182d96fc002c248c0c00100800df301a94c80380f2f2402343e398c000a080b6ed002268800c0800397c12870801208000f19769d48014d63744036a445ad0005608137c500010c805208028f7000f0080080213100054080402b001da8802e0830b4d0002f4800e2ff4b0002808013871bca80802494489800b00800bf50013e8806c08018ad00470080a80805ed9007f30803c03770802da46e024000c67272c00ce08453b300011080167cb74400303c3ccc0018043adc0014086864d00002c8052080023b4258f880f80e90a8002422ccd0003408068ff0019c8805a077f4c03ea08026ad0089a0801e,
  0x8921c000c080028301757c802e080016f080026b0272b900fe027eec022c0800761004bb4805c0b788c00420377180024b19e80002e080046301433480e008012af061874818a2a5d90003c0801039004488808408005930195f080800804109000850800c5458a80004080b3cb0007b08086080055d02561c8004080020b0c6f24801a08002ab05690880280803fe900079881680854d2d000048821c08004077d0fd08014504b08007008121210018d880e46cbf4000b0080074b11ff60807e06b65c0130080232707365c800e1e7a9800600adf680012473194002a08002b3530b90801806290000061075cc001808073bd0067cc804c0802d8903a3d4802608006c5002f6080280235b000126968c400964b5dc000800907939000040813008061c9000ea081b808003c700d99083a2023234001c08002dd005fdc8054080e0950007ec80300800edb017f7c804208026650046f88084,
  0x8b3f17000040802e080235900693c80c8985e2c00040562a40006d6524000780806b93011490831a08006c5005fbc81a4a4fe9c005e08dce59000018814c08000f1080040702288100a208000b56c4fac800c08000bf07c00480420804955013f60804808010af035fb08016020fdc00740802a25018a4c80040441fc00380682cc0046080b6b3000168804e080089f25bf248126a6d550002a080015d00d55481d40584dc000608051350002e88032080262706fd04806408019930009cc842092694c017a07123800120d299c00204567c4006c845b34008e080065b037cb0801408009d905199880c00220a800063ab66400463f453000300e91900014244df80004080010f215880801a08053f5002bf4805a512d9800540800923008f30802801f6200002080045d080060d00574d007e0800be902882080cc085f2cf000088808a0802ff5000644814808006650066e4814c,
  0x85ed8005c080095502f6c080de08003350e206c803a0802969040bf0800808058ff02db80834c0288d8001e4d706c00080800e9b003a8480280801229003da4805c604ae40042647a1002941178780016080aed100065480140800f53011224803a12d1a00018d198b0007e0804255002cac805610b02800e2080184d00416481580801d3f0070c4803608079cf00041880cc0533b00184054d08008abdde2400ba166bc00050080016f080025707a1e100820810fb500023481f83121d401580801db300a09c803008202570006f4800cc792d400100df9a4002a224250008a04f40402d261f198000a03026400080805c77019ea480600837bd70004e480b443d14c000408001cf87618c8038080166f190b7480102372c4002603b4f8006a080222500cc8480ba08002690907e0810e100000b263d9c80620800409019d008028468e100038,
  0x2389bc00542e88ac010e0800a1f0298c885ba08efe6900006480220462c0024212e9bc006c037384000c080bfe1001f9c80060806c730013c0800429ab280024087c90007a080350908578c8028080efb3005fdc8054080a0750016ec800e089b795000088807c0805dc10081908008080d7ad003f20803408050ed003d08800c080038b0516608086080116f003d1c805a080048b04622080400801949006a20807a084a5370000348036cf5740003c060a8800163ec04c00480802b3304595480302b1de4000c08523a3000084804408001c90098e4805276ec18001a080011b1353148028094e1e300000c80781e7464003608002810b6718809c1f0fb0011a083218300047481920808d29006678809c827c40021e11955400c6080017501715880287173a800066250ec0018080057700348c8018080022d0dacac812808028210006ac808408061b501f70c804e080205f0023388028,
  0x8203db000ba0820053252003c40803437004b488126b19aec00623c4df8000c0801777013e108058206ac0003e052564009601cda80058c07e48000830af28000a0800d3d2d816c801e0212b8002ac49e2400180893d670000e4801a16319000400803533009d50801a36615400784041ec00fc0bd3ab1000004812c021a7c0186080004308000a3057cd1001c11e7e80014080001d081d308016080296f006f3c800c08004a900b1b48092080486d00386884900804bb30058388020080086905cc3880120b498c00a208002950d69c0800408009d91479d88008a572e8005808041590044e88026080103f0090ac800608048310012a0804e62e91c000a0821d550008d0803c08002e30800469006919008469baf00060080031d498bd080bcaa4b68010608000472e58c480021824f8001c08000d3080010769a7d1000c2b1b98000208012df0091c48040080015102ba64800c,
  0x235c4000608004ff01d93080900801ca50064908304080059903c348805008001fd1c202880044a68e000b008009d905488080160d95b4002411e59c002027eb2400306206fc00040802113003abc80262950180070030e88006208031ff003a3480120801d7d00f9d080826c98c400c0081e31d0004ec800222d43800960803b21005d7c81aa0801a2f01cb0880460a334400ea06115800123dab44001854d98c002c317d64009a081cce7000468806069d15800980804e05028bb8841e088bcc0054080024102c97c808c0237dc00360804e4f011db080760331440062080004308000df26f801002203e2a4000845a9fc004e06f8900004082508d00028880b62d77fc007e080039726e4e0802208007c30039848050085e7d7000094804cc23904012008024dd0ead8c80e00803145000c8c803403ea84002c0ac7540022,
  0x79004030a08034ff02fa908038492340000408008cb756df8800608003cb0189cc807e0802afb000a5080203986b00030080062b0c46d0801808150a300286080b832cf700060db05d00008220ca00012080001d0db0ec803c084081d000064801e0935a8000a2882dc006201ad700004879b58048e038b3400d22f535800b8080217d00a51880600800a13007608800608164a100011480420805a770034f88036080055d012834805008651cd0001b4804e626e40003a0804133000b048186084e40009808014b70052f0801052f59000840803c5b0057a88020081833d0000b880c00806c5f01fa7880188dc7d8002e7e8a8400140d178c00240342ec0036087af47000040803a0807ea7017c04801a3bf51800c408fb0d50000308008080009703d48084ae0423240036081172f001b78805401bff000420800f472c99c4805a0891d870000d8800e,
  0x6ec23800c21dd244000401c53c001e0800ed50013e0803e029e64002201f6e00030234a800026730e74000c3e62f4001008000ef080038f010705003e096280004608001a309ff9c8090080609d0056648072228690011008002dda7599080c63d0f84028208297a300014081ae161f340050080052f00341c801c080660101128c80ec080085d06ab74809608004271a216882c4080156b09748080de08037f300ea8c802408000a330ad54801608013370014d080065afb1c002405c3340018082a6a1000054804208147190009a8801e080042502703c80060800e3b023a00800811713000220808eaf0004bc800c080357100324c80327df210003a4891ec009208060e9002278800ca08e80006408065110007f8804e0800e59013d6480869a315003700801ead01e750801a080010702460480d290ba98008e08007eb008994806208044ab000448803408001c90b40f080e6,
  0x8371a10000bc80a208051b901094880d64dca0c00c8a74bec0016080022d00cb7080bca65c680024080110b01109080e208000c16714848018080265900537c8056080c6cb0032508028080050900474080200855e8f000100801627713400540800dc712405c81b20802795005bd880ee08000c701b3b4811008271f300019481b0413efc002e05feb00048171180005041e5e0001c0801afb002d78802c9c2a1000760218dc00780848e5700006c8026080008302fa5880660803c35002ce482be060ca0007e1017740004080020b00ebd480ba3689b800a4c5ba6000108c3700008c586858000408051a1005a60801e080071313d1e4801a08104f9000370801e08003d102a40480160c47b8003c268110002a080011900fc24809c0822147000564808a08014a1003810806008000ef080010f06ea91406c0803ca701cc38802444b890003e09d69cf000014815607b21801c0,
  0x38b8d40078080176300d21c80222fd19800a251fd2c000e08037df01c73880c40801c73001f80819408091f3000778812c898d0001c837eb300040080b8c700129080540800bdd0a3ff88008080080f001fb880281dfda80032080028104d4f480520801999036660809c293748005405bb00002601fbbc00520802ea504d31080bc1a4988012008017e10010d880480f1bf8000a080017b03233480480800c0b002eec80120915000072031fbc00da0875dab000038823a0395d400660809275004b088010076ae8008a41129400360801c330489d880b60802c9f002944803c10001f304127c809408005d500399c807837c0d40008080033763007481cc08078dd01845c804e84358800721c40c4000c08016e50027e4800608000a70891c0801854d8300054083268009002bc9800d408019790048e0801e08017330d4a8c80120800745009d4080d2,
  0x80e2bb0018e4800e0808fc9009200804e0867621000244801614506800240812dbb000570800c0800fd147920880d40828757000a90816698187c012e66125800c404f6800036020694003c0802e1f001d0481ce032400026c0815b29001c28804c5d5430001e080006d08000b3046a650002032cb0001e154414009c043d440066ad2eb0002203b2ec00380800829071ffc805e15d6200024080227f0063d880082c9468005a08008cb0217c4800c065edc001c0800da3051f24811a05073004fa260b1c011208000650800097d980d900140818b99000470804c080010103c678802c08010250606a080049b1ee8005608050ed01a86c803601f6c0005208005db00260480120f4668005c035ec00028be437000360800409077cdc805c0a11f49000014802a96f9e8002a08021f100f86c801008451d500003c803ea193f800123ee2d400e4,
  0x80858700cce883b808007b55a26e880180811d4f000108807e08021c700b5a4801e080222b01f2c0816208105e900077480f0080a55300870c80500803f7d004bd4807c0800af1041d9c803e0807fcf000cf88018904b58004608005e70399fc80266fb00000461e867c000808866c0018080098f43046c802e08000c73d8b288026036884002408008efc450948022064e0000502b05e000360802327004acc80100800f0d2df7ec8086080028d0688e880a60837d8f000624807806fad4018208003b31321d8820408003a127cb8082c4080023ba0991881fe08001b7080041900824d00523216a8009e08004a336938c800413404c000222a4b00046163854001e02422800381b2038003a08019150028bc803c08005f30f5544805008069df01664c806408057e50005c480360800c071efee8801208165e500021c800c08001c9240984801a080857b00021880280806dc3000c78800c02ae40000208003df32c8348010,
  0xad5a2c00463e05b00048080015b6183c080184ecdb00006080134303cbf4802aabf390007808188a50000c080fc080183b0152b88030080051500c708802a08095350020ac808a08008833b250080200800133019c40800a75b9f4002c080051b05650c803c0800b5d0a1ce48018080130d00abbc80ac080114700f8f48008021f44012c0800ae7001c6481c00800185a0de44808cb257b400523668d000920818b4d00068c8046080007f096900801e0807b17002d8480201a728c02bc08004fd0ad03481d620000058663e0804072b760004e0775440006080d721002da880d405fb90001ca83378004a0802d49004f3c804602be180042092f0b300000c80361d3ef8000208005cf026d34802408001f300f9ec80581b27e400380838c77000044801c0b42ac0024091761700002480740800de70013fc808a25bb20006695b16c004c0802d61006a2c822a4772080108,
  0x1c9cdc00a619ba80001e081330100219c80060801933001c98800808019a9000f58800a1514ac001a5aeb60002208012cd000ffc807e3529e0005664990c001608091db008298805008003fd00936880a20805921000b8c80b2080003d56808080d402165804f008086170003a8806e082bcb70000f4800a0b2758003c080003b05df90801818fd20003e89adf4006a04e570001e083aeb900003c806e08000170c48888226080056504caf4803e08001bb017bd080780909fdf000040801011c8e000180802a650047d0807408027b90147c8808808089cf00a4288008047b1800a209409401c80279340070343614001208001af046410800808016af0b2a008016d6b564001e08074a700b74880620205f4000a08240e90000c080420ab51c00360803aa500f8d08018046c20002008093e50006a0809408052bb00c078854823bfe800d8064528004e,
  0x2422fc0016d0e4e0000208002f900840480700469bc00060800137080017b06aef1000c0801c4f00c16880c60819cff002364808a0801b23093ac8802c3110e0024a081cfd3000b1c800c081992700056480120802987000810803ec618bc000c15f5b402c43c7c4c02c408085b70004e480061b45200010976080007a0800bdd0014d48012080177b1c25c88004084764b000060805a08132670002dc81080835c03000054800e080017b3fb98080280800425012a50801e05cf640002156f70000a03e8ec0024080015b07d514804e0800a49389808800e0800be122382c80300807e2b007f94809a08009c7005538804208005ad05a5dc80660800653abaa888030133b48005c02c720001c08045610018d880120b316c01440997b2d00000c81b8971f540076072ba0008cb60b4804c810f7f8001c080a39700024080f6080332b00b09480720b7f90004408006b90e05d8804e,
  0x19784004608047cb030ea08042080788b003e1c800e08020b1000b8082b82979d00442080008b0a38cc81220800e4b0ad098803a080016700d56c805c08000590e7554800a0812d1900025880264a4cbc0052a1a5b800840802ba905f9d08020bf42500076019e8400240801bd7002b44803c0986dc0024081a55b00089480182690f4007a0800ec30727b880400800c8913eca8802c03b6e0002e0801247018da4827e148a7800060ea374000a4da8b8002a6857f4002609f5c1d000008808810fe18012808000d30184488336080027700a6dc816e0835cd10002608006080005908fbfc804c1c3a04003003fc0c000245dcd8003a08004490354548036104e9800300801445028c08809e483e8c00060535900022080671f01f9bc80600802f29002ff480a4080238f00097c81ae08000e308000e902173901dc0806553000290801e4f88d4000a01bba0004a,
  0x87e654005408001671633048022080f4450001088030080649f0048a88030829d88000203ce9c0082080006197c7a0801e08006bb002f1c8284022474005408074fb004ffc8412084ac7d0000f0804808000830324c0802008040bd024200801c40603800147e73600024672568002a0809e950007e480cc1221740018080e639000fa4800a0813f610013c8803c0809af7007f5080140516c800227d453401380803b2300234c801208001af080044f01c951002008013df00445080103b3670000208000bf08000e33cfa1d0028087e5d500002480b4080010d05abac83441d951c000608000a308000e504610100280801091008e50803c4a6ce8001804897800147830a000040843d8001a041ad40016081d1e3000258805c088beeb0000408016080003508008dd053db5002c01c4a40010a43fac00320b5707f00000880fa79e09c002c07b4c4001008004ff070bb4800e08007450034f08042,
  0x801f9103d74080800e45c0002808004d5ba9e108110100013d248450808a5d244c01445af6ac016e121088038e080015b00e1b480ae01c1a0005008006fd05c54080581cac10002001d11000040800595118128801837fd280048080bb3d0065e8803805b2e8003a0804c9300036c81b89308ec00721968700094080455302212880ea06d404004a4c3fc0000c0806703000b68807008036ad0009788024080010f03ee80806008000f108004cd03504100141190f80114080089b0575308258334640011a8deaf4007e0803605011570802805ebc0003c080026b014cb8805a09c8ac000cc2aa7400300b0f4c00180800e7500714c832608009fd003fe080821a904c0050080629b000914801022df04001a531a88000c083b88b0001f080520800727604d7c803008256ff0000cc80622a6f98018a08005a708006a1003a4500360803bc3000648801a,
  0x801a2317419c80660801c73006a90801e08364400c007d5e4017408822c041408008c3acd1c4804208000a71529208222029aa4001e0800cb5704fe08016080013708002e701fd3500300804f2d02ebe4802a0802d1f010500800c03e0e800420801ba70726b4801208001b70800355025141002c6bfd98006a34bc840018080028d00d70480140815841002eac806408003590cb60480980801273012b2c803608026ef00adf8800a092a88500000c802a0800119080014b01d5b1006e08017b312613c8040448aac00540806c67004dac800c03a3a400e422fe240542ade29800100800eed131e3880140800e75011440801e0806bbd0024f48040224f1c006008003130a02e4837454ec6c004c08ae3bf00003c801208027730059a080500290800036080c8cf00256480240801e0b05743c800a1b2508002a35fe44000e080083f00582880d008002bd012f78803c192f900044dbcbf800040800e4b0200a08030,
  0xa2f6cc000c01df7c002c053dec0268080123102355c82cc58b68c001c58824c00020809d270041c880280800f43041a7881c208001bb71e74c80fe4a7f0800280805d4f00667880380803c71012958801e1cbfc4000c14efac006c16475c00281dedf4000208013bb0ad2e8802a080051700644c80540216bc001eade0f0009a0800f07400b84807a08002b3043ce8801c0b25f000601cbcf000320801639000f7480287f530c000c06b90400a8080015b029c648018080a03f0007a4806218af6003e208714c500018c810a0800b47068c18810e38488402f21af4a800b408000d305052080060800859008a8480482254ec0024080007130368480320be408004614a81c007a3fa77800120802ba90006c4804202f6b0009643ca5c00120802113152c6080280804ad5000930803c080017501e5b8808c0761000042,
  0x80501d0128d081860804d6500d7ac815e082255f0004488460c5f4780020a05268002808008ad0100c88042080004f411144806e0451280016025fec003e08421ab000170804008002e704b7b08024080122b219d68804a50644c004808465c0028043a94000808001eb00eb1c8066029f18001213d87c000a129360003808008f90085f0802404e59800162360dc00bc080101f085624807208058a9008da081a80d9410000e08040670013dc802e081e4db000318833e5fb13c000a035e6800201485e8005a1266dc01ce01b03801ec080010708001eb022ca1001c01a08800620803c6b031cf480700822133000714800c0801241001764803c085f2c00060801ec513fd58801e0800b57026dcc800e01ab70011e0801d8900495c803e09f544500000880242777f00082b48334005c7b299c000a100003d143340801402c8580016,
  0x8000b301d39481b25fc1c801000801f01004f38802a0803ad5001044805013d00c0670080011b0f9f24802c05741c0004086c8210000e4801e088cd79000048800e08b8fdf00004480102202b40020abd18c0096091370000ab4012c006c05028c003687d008002a0801ad50d4b1480084fadf400601b2b840034080007f07acc480080a8f8c000608064c100193080100800a99319a708116080130d0016ac81740804aef00251c80940801d690f261c820c080152b0127c482c4080092b020d8c82e2080040901d27080060801537089d5c8004080141b02403c80180800f6700fc9c802408128d5000204809008004bd00584480120800277301560806c153918003c85d0d0000c08005ab955f388002080033d0203548034134fdc00c2c147f8007803ae88002202df0c00a21632f000080806d31000c4080063dd92400361768d800c40800859002c4081f8,
  0x8011ef0ab4bc805645a9f000643e9e68001a080838f001b64805a9df4c0014a15808c0532090015700001881280b826800a88ac2c80004080564b00072080120800ac108cfdc800e08023ad078b2080540801cf900e18880060c48f400040800eb1007e3c800608042610042a8804208bbba300003c803008006ad035754800c08004a3007f44806c419bd400020801369002bc08028080049311d2d08030080001d08002695389b1000203857c009a5b30680024035bb0005a080377f034ecc81704550b40016080028301fb3080722da5fc001207bac8000808000598fd06880a0081b9b900043880543172500080081d575000e908274080080f016b48828843b588016e080011b0395dc800ed0fbe00126081f3630007cc80645df3fc008a080038b0059888026081f2a100029c80041826ac005c0caa9c00247024ac005e1da198000e1d0a8c0070,
  0x8005cf01476c802608a6039000070800a0826849000204800608038c9000d508036080dd9b00024c81100804e4f000424812008505e700016c816c0800949515484801a08039ef0018c8807e0807705009c1c802408c08cf00006480460806a7b0008e8800c08001150d8990804805cbe00012087c96700006c80141dce9c006408039af001764806e8f7d3001060745d400300bf58c00063516a800061e48b40056791f800076062d9c0054081bc37001c2c806208027550ede6880e804d38805ba1a33a4009a080023900723080600802f75018f3080060806f850003e48056080019908003d700e1c9003008085e10054c8807811c348000c219170002808008e92aaf80800c0800685007578809808039dd00053880d89f7b58005e08000fb0800101011e750018080045d2ceb84802a080745d001338803e0800d2b81cfdc802a39f6f8001e91923400361eb8d0002a08039eb045d6c805e1977c00012,
  0x28c1bc00ac0800a7f02b8cc804e09df1dd000018802408122d1000660801e045f3c0056080062300c9b880fa080037302e3ec802004a5cc0064087358900018c802462f8d4006808023f30006dc811808110b100171c800648e238003e0843aef000154800c0f38bc0106080e42b004d8881aa080025f065ff481e2080ca3700089080060800683005a1c801608017e10327a8802c0820b9f0007a0800422cb7800480800be100fbb8807808043eb001608819a84d2940310400374005416523400241fae2c003803094400401fbb04000e0802b4b001048800608006476b04bc803a0800773006ca8801a0800c5f2db8dc80340809413001fa4806c080562300b6ac8066080356f06a608801408011050541a0801282ea1c00280800125056514800608dcb89000060801408101590000e8806008003b92bd24880ea13b0a4003608098b10009e880ca0727a4012e0805c77024808840e5f251c0028,
  0x5d35c005a0f7da8004e08010030ab16c807c01aab4009008039a1031b0c8066080006d080024b0c65e90180080071f002ce88054080c895000120802008014b70780a0802a2beac400660807dbf001ac081982fb0300082081a85d001aac80c026733c00b00ead9403f421fd140008080029508005d1006cad0030080287500392c807e28bf98001c060660006c421968000e3d7a14002808002ab08008cb00683500780acaf4004a10f8b8011e0718ec033e080030502f5608148080078d0ff7b0800c0805c6f000918802c03512000820812469003654800e080268f020f00800a0800925003bf4805608023dd04d540802a100000d7eeb7c800408018eb00450c800608052ab0034f880540323d000562115ec00e412b42c000a08002a5652d28809c0314d0008a0802b690008c4817c15c17c01c201f2a000949a6a2801ac0800b7b00f6a081680800f29124010805a,
  0x5cf000010080095f15fa2081b0080003b05028080685f54f0006c080099b007708805208000c1183a14801a057d0000360801b8300331480a00936c3100000c809208003cb21b0b080c60800b650e3eac800a080073725d4308020082051300023080460800061080011b67eabd0026081c1870000f880220800bcb3773f4800804130c003014e1cc00180802a4f010a3c8006cc5a080078080030502718880be08004b10f1c2c8096087dc9b000030830208314b300009481a80be0ec01c4080011b027854822c08001df030e1c801404c48c0004045d8c0012080050b0095e8805008002bd08003f1014e290088080078b74e5d8801a080d655006b9c805a1ed73000460e754c006c31a12400020865cdd000038804c2f96d000c808005bf0044c080040803457009f788054a6e090001a03ee6c00060760700046093769300003c805002164c01020568a0020e08cd9690000548036080c09b00a338800e,
  0x800e1d01efa0801c029fe800c808533b100003881140820ce3000d308136080bacb00195c802c01df2c0048c4dca4000a086f77b000078808082d968000408010af057540803008009eb01752080200661a0001e033b2c01f2080024b095600801608008710d49dc8042926e50008406b23800446f2b40003408001fd100f6881a4880b30025a0803ec900f5fc81181afd54003e0800bf505ae30803c34b1180256080103915f2f4802608018d1100cc08004132c78000601c05c00360801b2312a140804a0800cb9009a54800a404c58000e080037100d694802e080631d009ae080c8a21a9000540df198008e080011b024564802608009491ac6008034144d6800780524880044080501b037f6080940801709026958844a080085305d7d48032080067f003e0080047efbb8004e0d3914003208097eb00c32880b80847dfd00013880380800833025d78800c,
  0x25adc027e081a35300011880720801fd3003d8480360809841006bd8800c0800aab0085c0806407f5a8000c080065300daa080e4080013700f16880a2080017f080048b00a8b5002a0a7880003208067910088948030100006b02851c802408089570016c4800c0800bcf01e0dc80640802275001af480ea110040001e080a4b900069c802c0e2fac000c0266ec0016081a47f000858809293ebac00a208017bf00ed80839c0ce858019e1aeb1401bc0800dbd0015c4802e08036bb00190881106a7458003a58d3ac000e08024410028a8805208001c11fe72c816807bb64000e08024bb0c2cd8803608018ad001574800a8ff508006c0286e00048083cf7f00051080141000029ba07a8800a15e364000c08028f701e0e48024097fa400c20801c091a3590811207532401280675a4027a08000c543a3b88014080546b00052080f008001a5061b808064080b56700295880ea080005308002e307ae150062,
  0xd03d401681a5f8c001a0802ce30095c880240800fad0025d080180800151065f00805e443dfc00380eebac002e0803b2300241880505e6e88003017448800420812ca1003a7c80d850097400be08003b90063d8800e3c38ec00100809e330001a4801808e89fd000024802408093d70025448026d3025800182f2c58001009412805f646794400f60b7160000408000532367d88006080801d00047480de0c3cf000deb10b4c00080801fb500664c803c28423c001208007cd8119d88028083ec8000e0481e4007c2fb2cc00b60804819000b18807007a0b8001e0d0a1c003008005c90119048002080a5a9000178805808608a500007880900827f2b0000a8808c05c57000100878700002080d7cb0002cc800a086d18008cd861a00076080003b08002870cc7a5010237fe9000380801c8b01ee8082ce08034190073a481e0,
  0x800338001008018eb014118800855a90800880805a13012198801e0800083080017f041f7d0012997c680012028f8c001808022670053dc802c08029d500232c808808000a70a2e4c80600801ebb00297c808402160c000278f4a0057c080094f0027b880540800059078d4080120806caf0002bc802a0804ec1001df8811e09faa2b00000c806608007f70c6fc0804e082a3bb0001148002080012508003d100c76100ae01f3cc002e0d504800860800a99001bd4800408008bd020d54800c08016e50012fc808428f8b40042070770006e31619c0016033a68006605aad400121d1bb800120882655000024800208018e50bf1d0801208f774d00002c804c061464008a0800049090b40806e0812c490026e480c42ec26c000c0804955004524805026b22c0028080370100111c805a081695b0023a080f2da237c010008003f10c591c84f202fbf80026b946ac000a0b43a8007e,
  0x80ecf5000990806e0813d2d0005848106490d88037e81a53c01dc06e45c00065761d8001e03596c003a01b318003e0e3a44003c0802b690308a480220cc720004a34459400822d2d48002a07e8c4004808e734009216ccc0001e29f1640016689a480036042d440038080009508000c713dabd00b40807faf00481c821408010b114ae1c817a080001d080010d2cc659006808004e1623668804e0800cf7010c5480960c15e0001c1489f800980815f7f0002c883400800dc70dd508805002de480006080541300913c8036080099b0b39e08030066400000c08c9c23000038809c07391000280800d0f017ca080540800bfb19c3f88030852738002a026514010a05c3f002e25becac011a0801cb5001c48803408004932749b0804218062400064f0e00008a0800a490073d4806e0802d1d001b5080120b2f340072,
  0x8044ad0117ac81c608008db1ccf08803e01d63c02200801565001bb4803c69d59c00182ca174003c08001194a0634801a12e8e8007e156a1c00de07c930001608008f547f2ec800608001a30156a880680b07f8001295219c0046025128005c2354e000d808003b90124d081b601aa5c020808010a30306848024051954002408047cb02817c804a06f2f001780841dc10001e0802008953dd000020803408002a508007c3008509001228e5ac003e08129b500111882ca0801c2d00ac3c80700800119027eac805a0800509123db080aa080033b44e1848028876b94003e02bc3000a0114e70001e080a4ef00053480aa080116f003f4080300800abd199ba0810e0539bc007c020ab40116080753d0072e08006087f00100002c802808011ab2c5c748002ca0e40003406877800420556d4003e0800fd9000de88016609a5c00062089e00018,
  0x8001bb021a2c80780800e2f001b3c808a080010d19aaf08020080018d0498b0804208009f5a5bd5c816e0800641162ad0833c8c8cd80034080152501c290800602934c000c154404006c087bf4000208024df0ca190802a080098f81457c804c0801b730173048012d54c80002a08006a3010d4c805008000f122ec14805408007bb006fec8040652f2c01280676cc0004080298301f44c802a37b3d8000808003e5003ec8808408000ad021020801802f930001c08006a104a928836e0800dfd00ae4c809a08003fd73c84880600befc802e873b0d800800879e95000038808a08182c500017c8030030cbc00f4080010d080026b01796500380808f5900065c8016027f60003008026c9000e40800e043b8c00244260740034087a8c002c03d094003604d230006011e670001e0800a811a081c80361eeed80082080035bc421d4801e08008a508368880ea080233300de248188,
  0x4eba000a80800481009150801e1c21a400500429dc00700812f4f0000fc8030a22b8c003e3f4258004608033670004a480a20800827540ac880501638b8007e96ba7c005808004cf33b2bc804208002ab37e6488060080015b0e71f880546387900012080008302b0a48006046200002408008510464e880bc03e9c0002a08537670001fc80040800713047b74809603673800240802f41001350814408001c9d664e882f4080143302fa00804239b0ac000c6dfc140056080028303bff8819e081651f0027dc80248988ec039c0b50ac004c0812547000174800208001df00ffa08016c64e2400bc0bf75c001e080002b18ad80801808010fd026f3080100800d2b161d90800208062db002ac480420803af301089880540804e2b003e00800626f4c4001808002410130dc802e080076d002f288048080096b38614881040716b001c007cb30017c0800cbb0230388022,
  0x10938800220321fc005a1dc0d000060804115003a2c801403a454006608000e908001250194b1001808000c1328220802e08001eb2aee8c805a082bed3000870800e080041900692c800a0666600038083f235000050805208001cd00d1ac806c0827b0300021c82a007e0e400c60808ec700025882e808026f5003678824c08006cd005940806001c080002008009770184c08028311730000208000f1523754808a0813b6d0014c880a8080016f03c328802208002699b930480600808365008fdc803e08002d7013ad8801205114c00340800f670c1854800e08006df9b2e20801208146690000c4803a08018b30f3c78801e136a6400080801e2b12dc04801e0804969007fc08082022194001a08046430012f8803c080dd39007c7080760413f40350111b7404740774340048080397d00a4d48006080035f0fea808024081758002e08002bd02349c805a08027a70700f88068098258000a08045ef019b3c8012,
  0x9374c0000c19ec88004e08003710051a4808e080013d08002bd00f0310012080b5ed00065481e8080760f00020c800c08001a501f34c801c08008230585e480142fede4000a08007b50038d0801e0801a9300183c802a8d7020000c0800923001d28809869c4a80064d8cb700078855ae0009213310c00464b31b0014c1af6c800a60f8094007805621401dc084aaaf0002a4819808001eb011254801208007570af550800a0835c090007448050086de4100006480d05bcd4c00060800dab06f2d080125191ec0026080032b05b4008076087a173000084820c0800f170d88bc802808078850010ec80b64967c0000a03342c000e0807aa5004af0803c0830c67000098804625010401f4db17b4041a08048cd018ef080106ff7b000303c1d70002608006f109eee4800a08003b30087f0800803c100000a18d1f40018d04a0c003e0deac001bc,
  0x135f38005201b024008a080015b459480801e51cb4c006e56b0580054053ec0006a020094000e01c8700006080080f179e7c8030081affb001eac801e0a443b500000880180ab808005202451c00f809c244003c0812ef50033bc801c11b50c00440804e5301108480ae0281f0007002d030009208847f90000dc86241d348c0028080698300e91c8024108e1c00b60dd180003608014d508d3dc80a00800e6b004d64802c0804c4b00118480460805471001230800c08c992f000078803210fa2c001c058bb400b008030fd000d7c807c0800e3b0022d48056276c38004c08000e9371220800e0ee25c004e080a3e5000c28802a08e054005808883c012e0527a8004c119310001e05f60404400801bd7001f9c82340c1b01500000480060803c89004940806a0235a40024084f6c00120801c090178808020,
  0x77bef0000e08002650b4ff4801001e7d4002a080092b2d9600809e08001cd080035f01e455003c0806a7500230c8042027ce8001213cab4000a080628300033080ce3c80cc000603af88002408013c30055a0801c1ceb580072024474001a080b7290001f0827008e310024cc489e801083691b8001008037c9000bb8808a0827c0d000aa480840807669018f2480480802c7701311c80600845d610002648158025b4c0024021c5c008408001914071448048080405d001e74813828378400760295b0006c2433a80014080014b080024b01c251002808001391158008002d98c34003408083ed000444809293e450005e19680c010e0854b990000d8801a93493c006403be5c0026024a300004080904f0002e8808c084d38300035080760800be10f4524835a080033b004b90823c080019903b8a8801c0800029056ca0808c080470501b93880040806779018b408044,
  0x396690009812592000040580f8000e081a0ad000b0c807602f6700026080045d0f1d6c805405b0dc00ac22d9ac001aa2143000b403ea08001c08010c904ce30805c08720cb0000c88004080010d085cb080740803e09031358805ecd1b8c0324080026505726483f61de128000808005bf00d688808208056b10014dc805c0804c0700a684800c16d4dc00120800e2f0bcfb0800a039984001a080258d005c18806010000473cdc58808a0800ec300791c8084080010d01e944806a022218000e0814c81000bbc800636aab0000459419800300812e410001088014080d141002420805271b2e4014a0806efb00667880ce08016150240a480189c6be4016c082b6f900015c830e90ce7802320804973036c248032080038b009320800ab9e41c006642af8000321f6234005e08001eb6deea08036080b61b0001bc801e08000c72fc7d8806608082df0003e480ae,
  0x800df3003634801601b69000c2080205f0055fc800c3a34b4001c082b249000594805416583400a812807c00680853a9100004c804c08006070b64cc8188084f6bb000184819c02639401760801529001d18824408008bda096e080e009f3e0002e08002cf115efc805a082fce90009908098080006b080009d3fdd610106080109d031fbc8012080026b5370f0804815cae000240213480090052cf800029b1adc00ba01ae0000340801d890038e8801a46d644005a7eac30000401d7a8007a080013d2132ec801843da04006a13d6d0001e08031d5003a2c80746097940118042b1c05720207580012080fee9000bec8070101c34001404e644000a0808f2300469880180801b73008028801a080063d033aac80060800185035f4880d00801af302a1f88006571ddc0114022e84001e07ed38003e0801639000fc480f60803d1f00b6508040,
  0x8393e3000238813c080179503c0f08078080049d01c98080022fc35c0012401b180064035f70000c08186590006a88002080152503eb3c80040807f6d01365c8074055cfc003a08005ad2a3d50804408020650dfe088096d44694013608078610002d081982856c0019264422c03900896dc0020080bcab0003c4804001f044000213a8a8001c08000ad080025f0f648100fe20d4b40064a5144c001a084e3dd000038800c084850002208007c30060848050080166d012734809008011831eb074804208001075b6a1880060c2aec000a08003cb0046c8801208076db0107c48032080276d03a4c080fa05f5a4000c08a643b00003c803e0800b51403ef8802a1e0c64045a08001af00bc10813a4b506c00fa4c31b800bc562d900082085fbdf00003c80200b234c0010080059309498c80728c7fd80030080015b9006788062238744004008049690170dc8014,
  0x9b3cbb00001083ba080334108e2f48030080004704009c85ee96c500000a2fd2ac003c27693c001e204528007e0802e930041ac8006060f900012042654000c08053b9000ec4802a080df730002a080021029ec00240870dc009076c934001e08021dd001348802e08004450749dc80083dc90c000417cacc0002080277300aa8080280bdb700018080003b080006508dc0100060801a2d006b6480389b7b5c000a080045d0429f0801208007d300d3ec8024080467b0006e48038084016500008c80360389480046081082f000c84808a08007eb002da880261258540004080b8cd000dec80180b35140068080163d002a5c802a0800151024b6080720710140084021afc000a08000ef0100e0800c09e718002a7292c4003008009f7068304801234d9100138ce2f80001e080028d005ff480de0805b97003bb8801a080b567000d348016035ad80020,
  0x21d98c0014082b04900076c805408039a1017b84841a080061702f2f0819e438d240052089ea2b0000f083e00800025080049d0a7cf100100800d0f00cab0803c143da8009808006650f3fe880160800b3f00618c80080408440040074424003006c4a4003c7306d40012080015d011a30803e2884640016080298f0150a8802c901fd0007c0800445318228801208000ad01fd4c808008005f311a61c8034083055300030c80200514fc009408000ef04a574806c214164021801bbbc00820fc108029c01fe200210080033707a080804608002a501557c805408aad77000084802406336c003e0800d3d184e68801608008410053648038080858700044c80d0081ba15001ee480202648b400340f7cd400560a3a55d00000880222470a4001426ca94001c080156519c3148018469e54003265f1400024080015108005ad00c3c90034456b70007808068d100af208038,
  0x80087194bfc480949b6f3400500802c8100e47c800c080fb47000154801e2413a000840803ad5001d488012092d283000014814a080017b080051100c9e1010c08052190002e88248081eea70001e8803409f030001413304800106395e800140800b290a0d2080400f3ba000360427a40038080050303566c807c08006a1004224800e08014592981b0802e7e8c340006032d7800ec08001cd0320f0804605c5bc00849c678c013e08017a50c44a082163e6574003001ac04001a080ea890027a0802a080143b0df37c80360800709626e608058080ae9b00b430816454380801ea08020290bbb3c8294117dec0014021344003450328c0008a7135c0004073e3c003c08001eb3d916480240981cc005608c1f80036119984000608233b7000760806a02c844000e74aaf0006403c948005608091f300afb4800c080036d00cdf48058,
  0x47f1000541ac7d80006080014b08001fd0270fd00180801d090016ec80243e47140050083269900013c8060bf0234002a08ccf002f40807ba9000538801003cf180108080a05b0001c8801e2efddc000608006110056708008080147108dec080061b47bc0084d97dbc00520800ed1002118800c0800af30042f080720816f370022a4800e081956b001bb0804e0800a85b120ec803c0800a31001cfc837008d33e500003c8140057044023e0adb80009c0679f8000c1a9850001e22f62c000c08342f700006c80122965c800147affb000a0080028da3a550801a02320c001e0801d89003a60813c081c339000378817a08000f100f3e4801408074390002248028040f5c005008e78c000608005150031308024156ad8002822b7c8007e1c9ddc003e0808d5f006bc081a408086390004a882ce08000b3080011b0bd985002a080001708000a7ba4129000c220e90001a,
  0x78223c00ca890ce800083f03280010633618001a080075106e3cc8058080024b060294801e0800185029118817a07f56c01c402ba54000a080c3cb0001c88050257468000c080082923f360805e0975aff00000c80b6087938004e08a844003c066bb4005e0800be100463880de08052db00261c81043307cc00460815ddb000e28806e01a134023e0801afb03dec080fc082668002c080d8670020f080220801b23039b94802010c21400160204c000bc06c4580016984d14008c12f914002408017d50098b480b865b3ec00662e7a0000780806b410005708042376734018808038e1048e0c8010020cf400320a183b1000008807808180a90017a8801e081768100034480d80ec3d400d0080937300a40480e407a54400e03e2214013208000b5080033d03269101900710700242080af33001bc480221b7548000c,
  0x1cd46c026cd7183c007e0800161080031303a661009408c9b1100001881940296b000280803ffd027b4080802a4040003a080bb1f000aec802c080004f04ef9480300800c2f00454c81a40ad804006410000496da8bc8096618ac8003e8eca14007e07e820000c09a8f8004608010f10b21c4801403569c00340800e5900b9c480020e45d8001e39d0cc0060080a3550002e4801c0800241027c2480240803161001704833ec82730002e0802e190005dc807ab32060013c6de9d800f608002a1080044f00f4bd03665557b0003008017cb06951080205e0bb0004210502c003a080019131fae8800e24a684002a3c5698001c08016a9029c1080600808e910015f0801e081d351000f6c800e08012370a9a08800a080016101bec4801e27d90800740804c930009e080900821db7000200805a0800f5b01b77c8046080260b0045c0800201e0440280082830d0000e482d8,
  0x194fe0000a7282bc001804d514006e080189d011c80801e080089f0027a4802a73c49000160842d4b00036c800808004632f16c48054080283f0076e480061bda000028080203306e3708030029d9000aa0809113001db4803c1bd86400240820cb70000ac807e4fde4000120800a6f0760cc802a0801ad501f8388004063b40002c0218d801d2ccd9d4004e081d9b3000468838a0800083080011b0580a5001a38986000460805777001bcc8086025b6800de39227c00ae01ff300004080c0b5002d4880840800b9b01266080081cc8d00042080033702ad9481ae1c05f00042080062f0325148008081110b0000ec8046219bd0001408010bb002d688018028f48002a08016450011ec8006081d12f000668800c1a29c0000c0801763006238805a04b37c00ee0e72b800660ed92400e60800dd52d2f008012080055717741c80be080336b0007e08156,
  0x8009590bb80c805a048c9000200686500012089d6f900001c802a08007612953d8803c0800283025120803408002ab104bc8801408be5000420800a130019fc804208002ef04b59881620801c3d0033dc817807df0400d20800ed500111080a40261e800e80800e9501f6f8800c0800f59185040800203487c002806b73c0086300aa0021608002f9008234822e080005302ef18803c08000df0ce720802208047c30037d4806c21171c01463bb8f8002a080215907f01c800a984270000e0ba84400600adbc4001c0800b2d0054fc8036080af7f0009f08060a8a5900014080018d7775f8802808000f108ac18802c0c16c0006a072a14036c080534b00eb7480080555a4004c080349100462c805a0808c53003018800e080069d011054800a1212a8043a6fc2d400240725ec00d2019d980016094bed300000c810208000ef02140880180800011080028712b2090014,
  0x80013320afbc8052080098f017460802008c5333000020805e6e9bd4005408001f300ed9c805a4a3b68000208377e300019c81260823f090005f8806a032a2400800806a91000314801201e50000280801aff0366f0801455a2a800165dd674001a0835ee10001a880a60267e400687394b40022a035d801d6080085d003c0484980803b5300250c80de080010f040c90808e273474003e273ce8004608564350001d480620800985842b88807008023ad00775880560800a9903aafc80460809103004830803008040eb023d30801406e0f800521f3d1c004e080051b00fcd8801411d1c00070080c3a70001e0802c08006830aa0d8802408000713b59c081c608200b10003cc80e402840403a43ef39c036408017a52a861c803008000f102682c802a0809d2d0002b8803808013d50267f880280f4008000c1c5ed0000e088362f0000ac80a60811d830043088008be0658000a,
  0x85ddb50000288186080529302a0bc8058080109329079c805404ad54000c080f787000144808a13b858004e08003df9c87cc80aa0ea5380180045ab8003a080119b2a27b4802a329d00000e080028100b88481ea080007f3683d08122052b2c0078080098f01cba480de0809c7f000be0800c5dab9800060c9344001608001eb05aa508066081089500171c80848aa29c00ba4f8eb8001204343401b80ef30c01f08ccfac0024c0ab8400200800c7701782480a6080828500fe40800e501814015402adec000c0c1a7c0012080015111b8c08014097e3800100801fe705f238800208200e100143c800a01de200026080052f15ae1c803608073ab000bc880700803c9703979880cc08d3f0005c08145630000c8800c084e1e50003e081f621abb4037a08119ad001100818a08008bd1f40c4803c080026508002e700c085005608678b900005880180800dbd6eebb8802a,
  0x801933014ca880160800623044904800208002511f310880060801079003fd480340800cf1003e34800c08002d705a41480180800301018dec801804a094005c08001c9009d9c81d473dccc01cc05a09c00ec08009e3d07edc805e080012513e780804806b370001a1fb0940022068148007e080e609001e3c8078080150502bf5c800e5866700040033150014a08019fd012d8c83bc0b617c0006080ced7004f88803408003d73f3c908006080002b08001b707710d003605b1b800260800101080017f0190b500c00818a5d000944800a0806b9301cd288002090dbd500001c80a606d21800bc080e2ab005cb0839a080c46f008e4480e0080172724612480126dbd78000a08406bb0000e480204a00d400120af84000460800089022eb480020800a130049d0800608000950a0c1c81600813f99000dec80322227000042050c7400180801d89002aec806a0802149006708804208489a10001bc801208000d308001b705cf110044,
  0x8002ef05fe008010084b91100006080629018f400700800a970144fc808c081002b004d3c806a0805a5b003750800e0d91e400580805dc7004adc805c6b6dc4000a064c68001e0c2d0c00e41682040066080fe63000c18801408016e5205cc0800a07d6ac006e080043f003e50803a086c7bd00002480080b836c00ee090e437000030803843a200008808014e30d4490800c08006df035c5880020805e570006c4801e0836c35000068806c08057d103074082fa511d740450066c340028083c5ef0001bc805c08000890800425041d35002275c360001a080016700bdc480d20800af111df28803a2136540036080010f0235088014357100004608007c9003594808aadcbe0000c080091d00d128800c0802bfd000bd0800e02d4640036773108001c080029300e1f0803249438c001608002cf00afe0806c080015105b068808643a32c00c408052a5002b5c845e136dc80048,
  0x800c5f01bc9c8030080125f00360c804a08006470036a082e225ec5c00840800c5b0ab4e481d495621c000a08204cb000348800e08000431099fc801c08d399900005480020803feb00fac0802e083fe5100003c809e6b20b8004c0800287080028d006751003c080097702aee880b00800871104618801c080002f0800067085e01006034cd40005a3ca194031a080158f001a78800a0804e6701d8ec80380802b4b0105c4802ec57a3800660800a57465054806c080004306e064805408006f10790448006024720006c08001b7063018810a0803e090005e480400bfa84000e3f33b8006406657000c60800fb3058e6c80f009dd64014408008530060b480260800ad90169d0801202f6d40016080d891000840804808008519e0490809007fc500014669bd8001e0bc29050000048048080050b005294836608002cf0070d08348080114503584080b40d2118000a09afec000e0ae988001e08047e100380c8036,
  0x800ae7015e00804603f44400620800a6100af7080040e5818003801f9a80006024d840012080006b022af88076080127105904c800e08202c30001008006080b1a900a3fc80be07ac88003608004930a07ac80aa05a45800420b165c0064297c3c0048081e3130000848020227fd4001e080095547b1608024080085f002c38800a07dc1c00360802c23005748801808011a50068e8801408002c56919c0806623c4a4000a08004c101ad60810e121b3c019408c984d00004485040fa84400366aa8b8001c0800f430809d08012038afc002a01b288000c0f5ee000380800aa912a13080182be34000060807dbf0073cc801008064c901502481f80803d7300351c813a680b30005a088a20b00004480525a6168001811adf8003c091710001485611800f4022260002a08c5b33000024804a599ed80018162118003a,
  0x8002ef172d7c801203f13800320ce194001c248d0c001a24b5d800ba08001c12ed1dc812619b9e8001008001852fd9d880d40a993000280800137013d4080a8079950000802216000040801f3901ee28804408016bd00efb0806608067ab00025c80641a792401202c1a14012008157e500222c83243d5ce4003208591b30002f0804e0801d87036ed4801c0801c731b722480c2141f8801f60806ef90067ec806c9f7aac0006137c58000202e84c001878bdbc007e83fd88003c4513c0002a080106905383c802a08513b9000038805a080008b01b6148078080205f04eacc803c08008290079dc804006957c002c0ec80c000608048010005a8808408017e91e2710801c7aef9800b008000a304af088088080010da5520880b40801777003480811a056d84036c08090df00087c81a6080335b00d1388274084ced900024080140800139080033b013a19000c,
  0x2fe1ac000e08006df0215388046080038f01a03480960802b4b006f00803e080bb27002ecc800c080051b02cd7480420801733001648817808005c9005e0880f8092beab000038800c041ef0007808037030008008088105630010e080045d0d014c80b408013430d857c81da249d68031e28971c001e081672f000840805c080009508002e30c52a90022036b9400023a034000840af2c8000c06f260006c029ca8000a08000bf06774c803208006ad1046f08012087a58d00008c8012080076d356e78807e0d621c003a080d6d900031881ca08016c301223c800c02ea44011a430c4800786ce5e8000408000bf08000e558d1c1000e9953140006161a380088080550d0023e8801e080149901e59480e608006f16bd200812c0801669000f9882621fd964022a029110000a08004699d3ac4809012db9c004e0800a5700bf40808682d66c002e08000bf01fe788012147bc40054,
  0x800a318e97a080085d913000120903c1f000014802a080832900348880ba08461d70000c482dc0811cbd00067c814256a2b800d808827800482d45d800143ec24000160803e87000f24802a051fc000142be0e8006c5e03c000f010cea00268081a981000390810e08010910028bc80a4088f6c001e0bedf000340801a17012fd8800e1883d4002a0801021463c2880047cb9f0001a0817e7f000334803c0803dc900869c8028066954000e025da8003603ca24003c34fb8c0046b01078003e87d53401cc080023308005e700a35d00fe0346b802f8cac968009073c938000690ea54001e080032b02bce080d2087c7d500005480620804451003c98801c080521b037c8080480804c55034a7080560807e6b000f5c800c03d57c0090085b3750000f48018080c64f000fec845a08051cb0015488002080022d05aacc8024345a940004,
  0x4e384004211a6900024848b6800500806c8f01781881560f2a2c001c080010f00e31c8002995c2005340a225ed000008802e103d1c018801c694001208009e319f028801c08002dd044a90807e06240c002c21626c006a196de8001808005f3019128805a5709240024080076100dfec80260800493354590808808007130051c0806603b31c0036080844100f228801803340800183bca48003c083479f0001b0803c08002390069a88002080ac6100a04c8028ab990c008c0802ee701150c80e208000fb00ead88134080031313a3e080fa0fa76402a208040db00bcd8802a085cfcf0001c480120809af30022f080160800d2106d734801808001eb080055d00d1950024080127d0523ec807e056130006e028424003a0821ae5000180821e0803a2b00a15480360802287004c88806a28a8d400c00800f5b00be7481045079ec001c3155c4005008003011b362c8022,
  0x8001c102dbcc805e0801b2f010b60804208002d70ce7fc804861d3c401ac080028705cfbc8076080033b0e31d8802a2a9f54004e1a24e8000c080281b000780800e0806b93000874804206d4200090110ec0000a0ce8bc000e082d187000490807c0802d71000fd8805008027c10510f8803a08013d50034bc8036019788002c080127d0011c0807c10b76800507cf6b800ba080023b90433c80ae08050470005f883a808712270001a88270563668000c246610001808001b1013d20807008021e5042900805a08003b9bdea84800c137574003051543c00b60c2db800ac0846b1700039080a82bb540006c0814765000708801e08014d505a83480680691e4005410b34c0004080871d00d104803c2921f4000c08020470360cc809c36c7d400180800209067f4480180824439000354802402007c008c08001f7178a448042080e42b0004608226081af9b0007448030,
  0x80fabb000518804e0240c400b21deae800780801c3300106880541e8400003801a630000a0831cd500012c80aaa82c08010806f098056a080543b0033a4800a0802e3f00eb5080360821f650000e480069e0ef8003e15eeb4002808002e300ad9480925f993800ae6b74dc00be74df30016a080239505c0a4800a08026b3001c38801a048c7400300808ce3000c2c8028100004319e03c803608007c3009e2880600821dbb001008805a093e1e100002480b6080015d08001850537c9023ecb7f84001e0b78a000321e32bc01180443ac0060080030101098c803e0a27bc900001080780ecba000580831fa30000f0803c06de4800441710d001da047bdc00e4042fa4000a080b999001c2080120801f49002304805008005db58d3e4800a02cce8003608017d50ae39c80560893b0023e08128cf00113483681330c4001c0dea8c0008,
  0x8000bf01468880443f4060004e0800dd33efef4806c196de400460542a000420cbd6c00cc03a8fc00380802fdd005dc480220801ec513af70804209e9340008080071f0036948048081257d001dcc8166080043f0b7ba0826c06107802a008002dd0fce38801003a27800b40800059080006d5742c1019a08007b521bbdc803a098a337000018802408000df2faf90803c08003a118e8388030080ac9300373880ba080004908001610374f500021e57800058080163900bb50802a08086e900d85480080823c11000134804208ee19900005880b20809527002f34800c1e35f4000e07c2d0001008202c7000210801a080166d00409c80480869f2f0000a483000803f4100c74c81d40df5dc00d608100030022c881b0080ddcf005bc8804a134464004808013eb0ce98c80940806779000fe4801e2cc37000720845be30003cc80ce3983b000ae0800955013774800a10c140007e0489e4003cbaf78c001a,
  0x89e83d000054806008bc725000024803804676c009a047028003c0800aed048510801e1dffdc007e08001af02dd9880140f14500034080062f003198803c03e8b000d208984400f8058a8400de2547e0024c0802be7082208809408001fd259e608174d5af98003c01d1000066080051700660c822e937e4801081090f800320801f67072e24800608000710d9378801208169030004b480040803ee100645c800208004cf096a58805808010e7010bd8803008002dd03202880440802f810021b0805e080718700045c808c25be5401fe080041b0991408282022d0c002e044ca00008558650000401f5780042080a061000204804808075070032dc80bc081f6270003a4800c089b72f0000dc807008b30d7000024800c147dec001a081c90100011880b408000d3080011b2587d103f410201800480c6d980018a78a88001e08027ef00513c800c08074390049d48036,
  0x80032902adf8804aa0e91c01304afff4036c2c1714002c080049301013c807e02e8b8000c08021b5000d7080047768c8002c05135002700800119a98110803a2d1be4003c02e7ac003208072e30065e0809060000029810a4c02e080247f01c6ec805a080013d080016f05fcd1003208016e100251c801e080011508001a3086a11007801f720000408000df068478801a080283101b7c4807208015c50160c0802208000c7074b14803c0805df10004448002082887d000280801e08000e903f23c800a0ca350005008107e7001f90803c080005951420880580803be3002a48808c088c90000c0800443009f38817a08001a504a5dc852212ad000030080085d002260803408004191e1b4880120804859021804801408001eb00d08480840a7894001e0811a23000928804c0800d1300e8b080a2080001f08000255540c540440680a40028102b1c000208016cf001a90801e08039ef00d46c80280801cf300198c803e080021d006a58802e,
  0x400a74003c080189d00862480460800089187608800814d7180028020448000c0800af3593a30802a080178d006744801208013ed02ef68806e080015103774480a2751fb8001c1db8c0026408037f1001788829a080042db5ba5c8020025904001c0d263c0002c649b8000408188270002408024080006b080015d197e6900661fa76c004e080bf8d00519083fe0802077026a7c804808070f9000fa4801e080cde5001168804e0839cc10000a4804636e0a00066154d1c005a08007cf00e82080140800a49011308803008002f5057908801e08018370032fc805a114fe8001208404290005b4801608022b70d867880bc206f20001809a5d35000010801e080368b00514480b2039cf0005a0800d210020048026cca15000c60821c530001dc81c6098ecfb00001880fc7761000042044a84015c56ceec00181691dc00f203c130001eb57eac003c0fc9dc000a,
  0x83fb9500006c80120800a61771a08809608041b7006f6c804227c2b80036080131909ca14800c01d994005008005172ee54483dc082466b00018c804408019b5000d34801e0818b65001b0880360aa90c000a08001bb0800281008fb9009c0b1c60006c0802fdd00178882280815a91001e78800808010a5005b288016080116302f97c80360800581004890800e08011a700333481509e989400d008080bd004f2c80960817f350019f880980801ce100825880181f4df800542e5380000a08001df01ac948032080112d005a68800a10d034006208031b101e7308022080050913539c8090080076163c474805c0807c6900024481fc024a5c00189dc01400065635200078080050b032e508002124364008a0800779041548813c43dd6001b8217d500046080094f022944803c088397b000054806003cc6c00440802c41021c4481c80819a3f000b7481020803b9b000c508078373a6000160803edb0127d48074,
  0x8137e300012c806e080006b49480085581b66d000240801795009428800a12533403020800db704a2f08004253e48006e02d4e4000a0800647094f0880140be0d0004c1c7178006208019a90017a4801c08002230f7b0c8030764e8c002a08002a10094988012083ee990000cc800c0801d210be26c801e080005902b2f0800808038ff01ab00802ec2622c00300800481009b7c8030080085d006fcc808c135c2c001c0db24c005648a8b8001008005031281a8806c08001190a395080c0310fb0005c080062b0031b880b2080006108000fb0302dd001268f13000a408035e7002b78818608011a102df1c84561581d00048081099300202080460800095262a7c800608c81d90000788012080439300f0cc801e0300180006065844006208050d5036fc881fc610da0000e080dc0d0001dc801e5e5958001808282b30000e88054674d10002808091f9002a6080260f242c0004,
  0x5c934009e08e80af000050805408003557141b8809a0800a97116e74808c052ebc003c0550f400362c3a38001e317efc003a34f5a8002a0811171000114803c122f4c00322a2258000c1cf64000460800ad93eb08c80140b626c001808003fd036454802a0805c8701a9788012080405d0023e4801608000f10becf8800ca5b3a00024080385f005c2884ee0801c55001d24800c671b4c004e08044bf00110880a008000c501678880b60804f8503589480a8080408703dedc802a020c98001020d8b8000c1b06c000cc08006d901b588802cc889900082091bb4000670d4c0000608002930c4af480b408000e9080018d01395d010e080161b0011d081100801bd90188f0807e03dcb4000408007e1004fbc80060802905000c008054080010f080023b0d48990030080084114d4f880360802ba50134948024080011b00cbac800808004c70061b4802e1878a80012891bf4006c,
  0x8015d70864d4800c0801c4f00340c802a080467b00076080421ec8b4002817a3cc000e080172311bab0803c08002bd034c288054081d20f0005b0800c073208001e04eb7400a008000fb080016f0c5455006c053f1c00ba08392d1000450800e0b854650000048016080006d023e388014024040005e0801b8300948c804e0800f29015a3880260b980c0082080014b25d0288066080022340bdec806edaef90017a02b7b4040e0801609001420827c080101f001dc880060854ded0000dc802a12b1e80012080d08100058c80b2100008902e800800c0800aed006d3880020800c257fabdc801c080074b0134ac803006a7c4001adc06e8003a08018c70010d480241cfcd4009c08043e70006e480621032a0001c0800949001d88800c0800d4f419a30809c08002f50057488006081b005001c14801a05fb18005a0801ee302af1c803434d3c4010a3d01c8003642fc64010c18c7d4078c,
  0x11892000b0130f00008a080478700fdf4808edbfe1001640800295781fb880ca13b144001a511dc004bcd5c3e8012686e50400b20833b0f0001f8800694eedc00066bcd00000e0813625000d7c807e08069f700117880640981600018080621d024330809c08003d132aa68804a265634002e080033508004250049c900a408005d1315f80802e09c545700000c8008080321d00052480e20810e4d0016b0807e024e1c016eb65ff8001408005932a08f0801801c060000608588850001cc80280800e21020544804e08002cf080091d005389003e0801d7b00337c803408002a500fc9c803e09cc580010080d481005f2880180800c250268c8814a03527400cc080017f029a84800e0801b73000a30852654bdfc00f802a6f4004616d3b8000211ea540030a475bc003608059450166a8804208199bb000d24804008773390000e4801a0805d5b0007a0801808003d1080044f00c5510012,
  0xb471340026080f175000148803c08718ab000080802a097c84001c080cbb3001764804a0223a0007eb2c87c009a080398302df30810a08002c508411c81c2081f477000bd8804c0802b970477008182080ba410039bc82f20801fb500f678806832942800463827ac001a01bfc80010081c6210008e880f20824e0b00014c8012087aa0001c32df1800fc385d10002633bf0c002203efa00002080089b01459c800a0801a21063b8880a4080199305d64080600803cdd000580801808000a3034870800c0800ce5011878800408005c9211cb08072047d54004805b194006608007db013f5082a808007e1006e6081a201fa7c01b01c2fcc004208004270c2b9880200801f67022cb8809606e1a400180421dc00300800d81298f9480101018ec002a0808eeb001068802608023b1005a3480160805c050002d0801e080326303ca1480b4080398b0003fc808631a2600040,
  0x802f83003d2480c6444a6002460803463002e1c84c208079390024b080ba2e6d7400062a1f3000280864b2f0001808006080002b08001070a9ac500c008010fd3d15d480323fef500132080629f00395c80040800c8331dc7c80385601ac00280d8804001e31ad18002a02aabc004401a95c003408056710005dc802a106a70001208169d30004ec8062b7971800220832def00020480bc044584001608195830006c0803c081af8002408007450b0d0080060804e0500410480080808351001c3c821449f2540024080467904446c804e0800b3f056a488132080040f004a648108080fbb10001ec805c0800f950132f481300801a7d0298d4835a13999800cea97a740054cfdabc0012671bf0003408026f50168a8804204ee64002c081bdf7000f0480600800dff0012dc806a080139f02b48881b8111488003a08011c303c0fc800804252c00521a7540013e,
  0x8ee8fb0000108072019a44000a09770610000188020722158007010621801be0868b2b0000d4829808016a9000b4c800602f100004a08055b70138ec8006080010d08002bd01486100180933f93000010806c35d9c8003a0804ec100039c805a0800b89003630801a08007550109c4800a080457d00280880900800ae5001b7880360800e350045cc80da08003b309c608800405efe00018080ec7b0051308006076f440104080163d02299c81120248e800422dc504032a08098bf00a7a0801e08001cf011dcc80383ec4d4008208063e90078f08032879f4c007803fdf400b484798400f0080023906c82c801801a59c0004b9ff0400863be270003a0669cc007203b2c8002402a7b00030080075706927080420800581003384804a13f1a8002a082d625000334806c077a6400600800115022624809008338ff000814802e08001250984308006b94d44002c,
  0xe679400c60a22f800340806cf5000780802a0b099400569c958000c005f500001603f3fc00060f097800540cae60002a021dd400080bd3c67000004800a0803a6d021978800608215d1000084802408008f5adb67480420b1b700090080030105e410801a080045d01048c81603b92ec003e445940000a3bf6c4074a08005150091c88030826908000e035f8c003c089904900002c802408100fd00014c801e08000a3044260800408013910197288002080375d05d5ec801008018f5000ce4805a080003b0a35c08152069134000c081f9fd0000dc80160800c6d4b02e880080818bd500011880700800119026ad88096080074555e2dc80a8080076d10a3c4802616682000460800fa30adde4803608f489d0000188008080010d011a5880360b83fef000004810e5cd650004c6a957800442e1b30022c03460800c6083af2d00009c817008b138900001480ae,
  0x8000ef04f2cc805408123d900018c800e686df8006408606d900003080c822ea4003042ec72802580d74d80054080071f524fa080320bded4b000004805e1d094000540b9f5800846ca65000140800409029438804c0cd410003e080032b005a94802403200c002219cf680020447ef8008a0a74d4004e080220f03cd48801c0800a3903b9a080fe174acc0198338e8400c6080082702f638819e0804bbb00c91c807803199c043001dc1c006c042a7400321a08a00034c46fc80012081f787001074801a083c3fd0001a0801e022c8400160800047080028325df29001e08010c91e830480260800e8f00f8908022172e3c000c04de8c001a0808f2d000be080400e00a000065ea9340036080072700406880060723e4014408000a708001c901d4cd027208fb100216193aa4021008a05610000a480600807f5b0007cc8138,
  0x801df9091e6880fa2d3b9400080687a4003a70ff5000180800397014a60803808047710097f0804887c9e0000a080015d14fd0c806608019b100f0c08014103f2800c00807f33000688832808005cf35ea28801e040c740024089273d0000e48048080003b08000972f054500360814ced000eb880120800b930053dc80086e00140004061e24007410f004007c7d2194024c080288107e1d4806c30a3a4000858bd04011825f9d401e208000e302b9a880642694900030080009d08000ad01eb11001415720800720800241080044900d2c50010080abf500015c806e06c1a8004c3d96b000a44e76e800240811f2d000260801c093978009e08d235b00008c812a1052b8001a080ba2500680c81200801c99064534805808018b9002274812208000c508006fd0203f1006c1a94c800060800e5d004e9480b8086464b00024c802a0800c1102e24880140869ae50000a0805854d470002a,
  0x21d440048080009708005cf03f805000caa2be4004e08001c9937128817a08240550003cc82b808535c3000054812c032b5c0006a3110000080801b370053b08018081503d0004c0800a080043f312624803e2f2e5000361291b400820cdd40005c080ff8f00057880280800e596c1128805ccce50000580d5ed0003e0806ee90004e480420804165018b30800682e5b400b2082379b0002a0801a08063b30002cc8070080059f014b2c832008005db0148ac8160080284900f174817a08025730eb1b883428478540078da886c001e08017ff0c48488008087187b000038803c0816a81000560803008000950aab40803069fc200052573744000e1d7920000a0802afb002574801802d5340014080356504626480a62f97a800920810cd3000c44800c08014bd0113848058080014b08cab4808008005d100b4f481e00c7302100000480720804ad50020c880e414c8f0002a60466c023a,
  0xccc6e400360800035080006d0e1511007226919c003c4a3d6c003211a6b000f607d86c0036024d58004c08044a104320080500800d03243fe080f6080222100a6cc803a02cd0000420802627007a048024086c04002a0800c5b0024608006080473900033c800ebacaa8001608001b708002a5014e8d00240805d55002274805408112e5000a2c8056081c8af0001908726080184d000adc80e40809fe500e20c80960800b7b0e67108052080019901fcd480140808df500049c801808002410169e481200801a050048ac800a0813bdf003120806c0800de53d0428802a1eb12400320bb570002808003298e6f80804e0800a21014ba480300653dc007e03db7800306052c80030080052f02ccb880187acd180012080e807000174803c2062d40074080006703f2ec8034080177b039e7c8194080022d08005a70149a5013605533802123ab7dc0024a6d6b400661fd260002a08012cd0ab1cc8040,
  0x1f250001819cfa000121705ac00720443a8000a2c0ebc000e0800a61121b08805a0808c0b00401c8010080f805000a748042080038b2b3590800229a49c0006b2fe4000180ca1f0000608026290259c4800c62bccc00d60820a3b00054080ba0800133080081500b8ed05cc59d5b400b2080e585000930809802bc6000a00802263000ae0802c29e1c8006a081708f0000fc80060f016800200800d4f003e988012082274b000dac8028ced9fc000c08183a90008948008080024100c83c802a08017330443988048032288003016571800e408001bb066bc080700a36e0000218dab4006c0800f591a188480b20801c55030a20803c080036d850818808c080006508001014baa5102ac0806dc300027883c64dbad4003a08285f70000a8800c08013f90010e0803c07ab98000808000d301734880c008006a1072d588012080dea100010c805a08001cf08008f90083c10010995be00042,
  0x8000a366fd80800609666c00602a4b84002c1b401c00d81ac05400469d4460001206b3340012080087117248880360834cc00d80802db3001e3c82b413e53c036608000c15defc8800a238d34001a7b74c000a00800355050d00805457169800060807e29002754803e0800b6f001630817a0802a2500070480660c3730003c1f637800180a96a80076080921500069c8024082164001808002a12cd9fc80440e6e24002803654c002c2d7e94000a082780f0000c08090082a5bd0002a0800c08008f967d928803e082ea1500005c80108534f400900803aa90075548210184fd4024608000b30436e0838a02a1ec007e08002e700def0803c080ab0d0061c88062080d6e1000f34800a08007cf00324080200ad7800046080cf400500f338c000a0801e2b0023408044088078f00015880240801ce110931080de08011c532d9948012,
  0x10000c70149dc800887e8940016080011508002570da9290044026ed000760800cc70045cc801a03613000120802b3f0005ec80165c7ae00054080002f08000d3641359001a05fd64002208022b711f880805a0417240002045e9800220800101b476ec800e17979800a25eadbc001e02d75800729dcf0c0054c2235400364fdb10006c082832d000758805a0877aaf000064809608000c505fc0881868080f4018027641c0240863ecc037ea7a55000040800dab015378804a084195d00012480340807fcf0004a4800e080b50d00895080160803db50004ec803608408d3000048803c9b4780004e0800e5900113480200704ec000a0d4f1000240801fe7055de880300801147001548803c0800f47018db080480800283011ee0800c1e4d880074056660007008000430800047baea01006e08615130000dc8012080180700d3008016080071302880c801e11ccb8000c,
  0x8009891136e08016019d04006c107cdc0020c1520c0012081c09f0001188022080026900e1e4800808000ad71b954808a470f9000165be8f400244f236c00721c075800740801c3d00b5f08028058e0000140863d7f0001a8802e08024bb00c534801408006cd00860c802e5f7918033cc0948001380800565bed6108494080164f179ca8807e0800a49043acc809008049b5000e3c807e08033cb0033d080106cc6300006080098509da1c80020802ea5002f20802a0282ac0058080006b08000ad049645000208010a500bac880420d6f4c001e0803b2d001888803a08238870001d4803608003550079c8802008032350214d8801c072180001a083572b00004c806aa232880080080077300e73880d0591ca806ba08002f9035b14808a080092b005eb0801e0802b97009aec80860801357006ff880040800241060300803c41d91800c803d6880096080041b02b04c805a0808e010010588022,
  0xaaeadc003cd06cec009686d52800800800b5102d98880b80b1c18006e08003ad0800511003f1d001c02dc0c002a0806a2b001260801a0807a15017d0480480802d1d085d74804207ac6802503947e80368633868000c080142f2041f0804608001c9054b9480ba0780f000084b64c000040f13f8007e0815d4900020480180803fad00599480120800067080008b05827901ac8029300006080521f00901480064abd980054157e50003a72f84c000808007f7158434801c08063eb0004d480b008b609f00001c803a152940014c080a7b100024880b808001e708001f303da59004808000b3080055102479900120800b4700888c80320800f950cb7e0804280e52c000608031d50005f08016c4c68c00380800191025a1480160802b6d0005288342c6647400ae080008902770884b2adee2c000c08007570b7b3c8046079e60001a08018e50023cc803c0a57f400040806593000a748026,
  0x801f1b0cad8880360295bc0042090783d0000188012080096b0afbe480080800ddb4f694c801c082f5310000cc804808118db000ce4808c0801d3f002d14814208018e50018c083180800167142230802c191f3800180bd4a800280800ae700b4d880f60977c401c8080368f00045c839e02300000120808b5700b09c800608001d331b4f0802e083fd3f0001a4801e0800277080031d0225d9003228f74400c008045ad001eec80d008cc1c001e02bf9800189a5888000808015cd00ea68801c0800097667b00802008017cb02194080120b4154001e2e68a000d20802add000f6480300258c4001e0807835000620800601b884000608017bf012a48803608117670046f4805e3a1ee000600800083080009592256102e2080007107644c80fc080035900492c80e6080ad81000c988012080faab0001b48010082a4c00ec0802c35015f8c80ea09fb37900000881060800c5f00f834805c0800755013424803a08013d51d01f0802a,
  0x800649003bf480442db6fc00c00802063005a04802208012711e03f0801808153b90024008038080107314335081000c7350003656874c0036080094fccb8088114c1911000907c5930006e01a41c004c0801393000da4803e0800dc919d48081fc046698000e08006d3004924800a6f8d480014080fe9b00439080b44a90f800640800b5103ff00802a080587b00c54c810408d32c01de84ce5801dc08090c1002d10800485ff68001a58c43c001e381db800600856180222080149f000e9c801e08036e90069c880340307b000200800fb50ad17080a0080004308003a9059bb10024587c580054080008b07c7a0809c0803ec5000f78800e0280ac005e951f30001e2e6f5c0056034ef8021c0802ba507c0f08252081278500151481ce0800fb3008390804e0806901000d0480100805f5700f6fc8062a627300010080274d06b130800c2c25180018,
  0x2132c0016080061f002a1880149be630003c0841d31000238806624376c00180828da1000be4800cbef03c0018933274002e080815300106881080857e71000048812808007d3031268813006667803d40803307005cf081c22cbfe4018065158c006077506c007c0a5a44006008006a302af5480120e8890006e4327e4002e082b111000198801808004a3036978800202965400b808002f5005dcc803e080010108001b10ac289000a045a7400140800c0b01453c800c08207ef0000d4802e0802383004788802a08003b90332ac802a080011b2aaaa0802608029e300251c80dc0801645000b04801297b1f8004a1a961400dc080006d080017b032d25005a025458024206b40401cc654e4c00e02a4d5c0030b03d34001016dbbc008657b5f001d4081b70d0000c8804608008059526bc80304cfe84003e08013490ad48081682c65f0009a,
  0x69cb44005a0d6160003c080183b07b5c88006080f8ff0035d480225c03880012a039a4004441344400525b1a48001e080076d00246c80300818c6500245480900801039001b54801401ad04019e0849907000068854008000c108002a50138e9023a71b3b4000603e27800400808af1011628802a08008e907f0ec80b48d3c240054080364d00327c801e2beac8002a0802da9004f74800c082f5c90002c4800c09c0ed700000c80361aaaf8003c080035f011220801e0a03aa100000c805c082016d000dac8072062b78006a0800b9300f3848008cf497c007e5cbf280046080ff07000e348078080058f6015848024080e1ad000e4c8012080019111e5c0803c080fdf30001f8821801f23800ae042ecc05c20801c3d0166f8811604793c000408004490038ac8012048ea0009e63bf8c001cd829040020080035b01444c807608030fd00084080060802a73009fe48038,
  0x80d55f00321c801e0af218006001ce48002c0800cb302da70812401cd88004208018a7001be4813e081d7f7000138800202a814004e0803c9700e798807c133410011404ea0801fa195964009a07a160043e9ff66c0008a72c0c006406e6ac0026080b82d000140800cb73cf8002a12dde400a6b308f8000208007090f9d54807008ad9b100005480060800bcf004a88804458aa5000a60800c8910124480360800527532428800c298ec0005c0d6958000608006110358ac80c4080e257000b1c800e080358d028138803c0800d2d001ee08024080ece70029a8801009c88800365dd68c006c15d37400c008003fb01b29481fa0800e9b1a11c08048080931900067085920800443aa79fc80b608036bb000aa0800a08002c500882c80140a0f64000a080018d4a4ed080320464740022080089b05e5788008552938005804a088004a,
  0x814b8700058880800800aa95103088300c2c798004e0e774c0004080139d000b94804e080214f14a348803218b6a40022058170001408002650a419880d201cae4001c1741a4009ca76c4c016a112a6000e808001cf0126f0806c25d9880030080047f0500e8800c08008bd45eac08018080067f0028b08042081c4390000b4803018015c0018080009d0e9de4801e080010701b3c0807e1bbf94003e9a9688008433dac000066d54c40028080064700330c801a08016072c8550801215dab4005a1333b80034080bd9500057081fe080bedb00062483200800f4702068c803a0b9040001e08005db0448bc808008052190022c480ac08089230035c480080809985003d04814a0809737010388820a080009d1ffa148070080640901e8dc804e18583800260730dc0018799ef40036080475d030eb080465f004c001808027d1005034805c0bc72c001c,
  0xc59d6700000480040814afb0004a480201fa71c000458ef0c00d8080f017003dbc818208038d70006e0839c114ff8001c04cc500050063ad0000a05e89c0002600a88004c0800cc70088e0804808006d9019cb0802a1559ac00cc2ab154014c08e743f0000148138259654001c1152240012149f4000a21e459c001e080d8ad0003c080ea080602f000504802608126a7002320801c080009520c9e88008080013308002f9077f9900060cbf44004008037a30012548006993e40001ec3b6640030039504000c08001a50097148032087a159000068803a0800ce525e45c801a080014bdc0700828220722c004e0801529003be0800a08086d7002afc800c0801dd7002a6c800c0c978c001278dae8008404ca1000660807aa1000e3480240800727002ae480360802d07019b3080180800329005ac08024080028104ab68805a0604ec013a060610013c,
  0x1a8d400200800c25980ef480220800313083880806e0800f07696404804208289990000a08246080009508000e525a525010c89ca24002a0807c73000af88002817ce401300800f4d011a8480de0801a6b001428800e02e3f400c6b13b60004208003f171764480041ef33c003008001e7a7af6c80140250e4002838d45c01680815bd100102c804a080094f03c338804c463200023c0815e0b00122880f008012fd2721c880ac046110006808ca3df000080804c08a528013a107c6c002416346c00aeba86b00010075cf0004a080351707e1fc801e2d7ca00010225e40006e084fae1000044815a08231230013b080122f6ed400ce311570001008046250004b0800c3288a800140b83f00006026c7400b808006cd0800745003385005608010f30018e881060350ac006e08019a30041008202082bfd5000bdc80a48e87ac00d210000132760d08096,
  0xb70e8000c08000ad040b408016b9ea64000e0316b8004808003d1080042700d5e9001c101e50001408021af0dd858800c0802683006e50802208000c708000f10528e50078079e6c001808000ad05844c80e68e0fc0034816033001c6081dc4b0006fc804e080009d05b24883c086d558009808121d90005388016094de15000024800802e6cc004e4000002cd7fbcc00a0850d4005c02e19c00280f90cc00020e7ca000240801051002b4880586313c8006e0800de54ceca4804c0801ac901608c80120b7c3000483dc74000126932f4002071b924007e3102e000de826f8401cc0802ce1023ff480ec6a4f7402a004caa400820802987067a70803001ff50012e0529f4027008124450000d4802223f4f000060800773002994804207c380000805a350006010d1d0007608124130004d48042240840001e,
  0x78d2a0000408456430004f880b00e2108013e0800eb7001094819c080029502001c808a13b1500114084b1370002288032081264100014c801e080210d01afa88018081e15d00033880d6081c7d10005f480f816c2a400a2080dbcb0051e880ca08024c50eceec804a0806a8d0052f080160876f090001a4800e080029301fd78807ec41a94002208065530010c8800e46c5ac003642a82000fa080d34b00033c813808007d309defc804a0800cbb0384b880160801591049d048086080f85900011083f0083c1510001d082260f8db4006008015491675bc80200215840022080013911a9008074038f18000a04ab14000e53f3d80022080002b0c9eac8002080006d0bbc6080940800161088f9880fe3376fc004c0a8a7401620796200050080277f012680800608003771504f4808413135c009a0fdde8002c131c60002eb97ce400140802f110005448036072d10000c,
  0x813a41000fc8806c061ff000642ab80802cabe3c2c015c0805afd00a79481340800971002024802a2c36c0000c080058f08005cf007e39000a788b44003e0800551005a0880240363d00082057abc00624847d800840e7680001c08014e7097a88803c0800eed0085b0804a03b23400463d35f0016805826002282e14f0001808e61ad0000608074ad6de8001c080031d32214080441ceff8001e080315d08e24c80120800f25024ad88088744be8004e080e09f00234c8032080534b0017f8804817ae980012036604011e08a4243000018805c33a360025601b894013208014d5023f70815c17c3880050080032b005138800c32f4a00072023d14000601c010001c0b659800c61e012c001423b694005404109c00125b544800c60800071080007f6fb92d0136032280004e56b89c0002,
  0x2f582c003a4c19b802a205842c00640800b112410d481260800257025c208050080094f011200809a0801b0513cecc802a08006170078d88054084dc03000090810468b5e80034080335b000960800c02a61800020806e1500344c8024080009d14c0e4802a082c293000268809608083e900871c803012535402dc0800e75278ec480d2249740004e080264b00517c8052080051b0178808008082d0fb0007d0802208008f50496148222082473d000078819e080288100ab3c81e80242cc004208007c30a4b48800a5f4c3c001e716b38002008017cb00c328801c036a50002a01f554002c1cc7b4002208006df0028e08006080023304a88c8032a40bd000221f5ffc00382994f4003a1d2908000808000ef03d5b88048080064100398880fa8501f4004e080386f027c18826402f970025a0800281080045500614d002403c5b400825a3570000e01cccc0006,
  0x800ec30173ac80062a8d00002a0800841ac96bc800822fcb40258081a4ad000184800a08006531a125880b408001f300ce708048031920001808bb90004205e59c001e080005908000df21f75140480a1e200044080067f021f9884f695c78400788909f4004e0814219000a20805ab0e1ac005008001eb2033b4800a0822045000c188032080999b008b8480180805cc90052cc8058080205f020bd4802a0605a000445d7528000a0ad91c0020187a74002e3d3f680006085a1c006e02b9c001200595000096081c44500127c801019a2a400020c35500076a23bac002c124b04002e158bb0000203dd240282080062b08337881741b7ee00120b07c20006c0801da7010e28800c08068690190108016c7f97400120ba2a0006c0877f8002a08001d3033cb4804e08008690651a8809008001390409688026,
  0x48ffbc000a080001d080006125bc01000e080035bbf1b54802801bedc00240b726400360817beb000660804e0fa6d4003c2cad14005c6f62fc016c1fdcc400180800959622dc4801a0834b770000588072087cceb00003480be08005d515b718832a03a92c02d605a108000205738c0082080151f014370800c08178070000a8808008002b30be078800408031190015f080060803fbf0071ac803e080812f000298807e1bf50c00ae0801ea10526908030080089b8917f0805408046c700a49880640803a1f005e2080600569a0008a7d05a40056080022301852080240444f80054097af0006408008cb4c8cd8801408004cf008240803001eb2000300803a51034580804e03d65400f603beb8037808004ff02dce8830c08015c101bbb080840801445003d5880300803bb90005d880060800ceb05f0748034080cbd500047480180805539001074802c080821f00f7b48022080033b006c78801e,
  0x800a1f02a588802409e610003008025f90030308014080e3c5004f28811208000c50800295016f75004e0801675001e7880301738c80002400894000a0c9270001208009c71f4694801a081716d000c988024080280d00073080168d9e34003e0bc1b80030080b1d300035880161ac2bc0014085f6dd00002c803c08010c1167bcc80180243f400225c2ab8002a22ac940086080091d0019b88040080036d069918803e0277c4035a08000b509fe7880520c9534002c13ee5c038408e71ed00004c80fc08000970210ac80ea0a2b39b000008809ab8ad54001e886de8007aabda74002a08004c70137f0803408004270217388006080349106a73480124c4b980006128a0c000627bfa000500802fed003d408054033aa8007c0a27e0002c048fe80058bfae28002c080045d004ac080fa0813ef1000c0c801406ea7c018031e8ec0048,
  0x8f3f7700004c8088080848300030c8360116c9402164a55a8002a58b81c000c2c505c000808000f1222b6c801e0e38a0005a07696c00161e5e80003e082e4b100098c80220802fdb007140803c0800eb7509a7880024e80cc001e08001bb080060700bab90018106e58001e0c3cac0094081a785001d6480300fb4b400260ac0b800060801343054eec805a03398802e8080328d017f388108080ddcb00032883341ea2c000081bbe3001020f1bc400520269580018081008d000228801e080137b01e54c800e080103f0081808082080236b06510c801a080019908001af0abe49007e043ef400160800685007c20805029188000a60aae1dd00000c801e034c0800860800f29015d3c8070383f1c006e2a2e1000040803379000948802008000fb08001cd0181290046080189b00b9dc814a08063d90093a8872e0818683001384800c0498f4001e3081080040,
  0x8001cf0b44c8801808002871766888032080076d004a8480520800edb2d096080020b7f94003c41239c004c1eaa4c00600afb0c001e0800a99cfc1b0803c0535c8000e085905300003480700800e952e764c80848d573c0066080bc41000be880a8083d50700004880200802141023fa8809408001c901fbf0807408011d7000e98804c08007570061b080080800fd32def00807e080232f00318480720800b1b289ea0804e08001f712433c80ee08005bf104fb88402747ec4002c4eb33c00160268e000124470840006aeb97000082043e0001e08075a1003244800c08009d9036d7c803a03be380038080ed3d001318805403a000002e08001910800241091255002408116b3000bdc80320816ba1002e78803c029980001008071ad000960800e081495d0018348060145ec4002a0801273029330820408ebe05000038829808003b300442880300801307005e38801408024af004970801804b5c00096,
  0x845665000034801208042dd0012e88012080394d01238c8040080871f00024c8056080931f00d438805e2786dc0008080cc890004c4807001dbbc003e0d7bd000100800aa900be508018080007108000c1030361007e09063c0002046660002a080929900083c80060823c2d000dc0801601b7d40012051f900002021c5c0078081578700022c8198080005905f884806408001b103d98c822408000e3079024804001a55c009808017a51b2bcc80e25a2d7803c808498f7000038800608002e341b9c4803c465be4001217315001141e4e28000a01bd5c003e0800cf7002be8803a08009a3d8ee2c800c0801e2b01197c8012789b88007e08001bb40323c807808019fd00c66c80ae0800337005e20802a081538b0000b4806e0807a9301117080ac0802e9d036f48807a0804739001a5c808a08020e7055010828608013d900e55c835608d3e800c40800a7f2cdb10805a08006850afd64801488358c002e,
  0x26af5000244e8e78002a11f3440066036f58001008004550227b880080843b1900017880240801763046db080280805bc900354080540c9f48005418bb50000808006fb080a20801e08016d9152f5c802a0d6bb000601844b000b40233d8007e0508f4003c080430f02b32480a808001c10166dc80a609abeeb000018821820e7a80202080151f003204848008112eb00030c80b6067298000a2d27b40060080132d26eac4800608006856d83d8801a0801ddb00215c802a08011a501a9b0803002fe9000340802f0b001f08801e080046958a43c8008080871d0148348016369f90004408002596e3ea8800a0806c8f018eac807a037940001c0801b05003048804a08110c5003d948018387ea400040802b9700fef480bc0800bc3012b9c8054080052f01ad44804e08000594f4180864001c500030008000470a0500803608002dd080050900d795001408466690003f48012081385f0005a8801e,
  0x800a7b0701b88084080260f016860803c4716d8003608008a50610ec804804833c000c250fec00780801b47003c24806205096002bc07e3d801a6034a8400700800f07353b5c805408015910147cc80960803347000768803c9cf0f0000e08043390152bc806618cfc80178100008901cbd881da08005d10058ec803c080570b00294c805005168c00106d0ac400123276a800202642d8005a0397c4005208023dd039ab0803808001850210808004080020bd0fd28800282ce8c003c0802a2f00226480120807fb50015388028023ad8005a0800f59004f8c803e040f28003a0816235000144855a0802c9f0069d0805a08056ff00065c801008002930d65b4800208000c5021ea880280807621000258803e080a22f00059c80be15a4700186077a0c0288080020b02dbf4800c080cc4000c0809d150001748026080204700e27880120806b95006694803c0801b65001a548036,
  0x80b501000a48801e0815dd900025c80246b5234009c080585500066481800806409000cec817801db5c001a0c005800d2d834ac006c0838c410000d4811e081a0830006008026076c2400120802419005870808e020664012c347ba401c808028c1001494807808149ef00108c8002020e180036150074000408000c50ec0ac80483e484c00fc9e8dac0120081f54100099c803212ce38002a557114005208286d3000300812204c3dc001c61e72c006e0c0cc8006a0213fc00361677d80038db08c8000c08001df023320808e0ef61c001a041db0001e0c63a9500000480241f7f14022e83fa1001383a8940016808055270008f08144d9ae280022058404008408018c700d9a4800e0806989000f80803c080016108001e700f539000c10000476c0e30805208001b10208d480381c1a0400341a5fa40066,
  0xa446e8009c08fb1f5000010801c0801855064d888024080f1fd0005108006080975b0008c4804a17c8f0007808027b900efc0810608016131a25fc807a08024850160c0833a1000151011ed480060321c0008613ec4c004c0800329004a948102080d279005cb883c00801ab102e998801208069c10023dc804408131990039a4801808000a7026a94801008002413b07fc803c0b2b840050d01464009c080503500032c808a0807e670065d8800c080585b01f060801008001513b35808078080017f02fc10801801c4a0000e0800dfd094d4480c008008f5002ddc803c08002c509d9cc80d608019990926a08038080483d02e6d080be08001b7080033b05184d021201e050011801bc6003fc08012470021488030080b1310003d8808c08fd100024454ad8001204d444000a020c70003c0c5fb8009673065c002a19c488002c08009a300c5608028062cd000063928a400fe2ec5280018,
  0x8003df0147c0800e02370400b808003130091a480080801393004b8c80161d908801980801f75009c1885e4080ab0d00c700807008015430010e08008062b70004002a930003c0803d1f000a388164196510003422d238001264b65400d40c394c00d006752400060800907b68470801a080068300a38480540663ec0030080777100037c807808011e70020ec801e6e4c98001e12e9e40016081de6d000420809c0802d4d03ef5880260866af10000bc8192080f3d1000b6880280825f750001688672080af57002634801206bfa0003c111d080054080003b047e808024030288001a0802755001f84808a07e4d0000c0decb8003c7627a0002408004cd02cee880160b349c010a080315d01509880160801cf90d0c8c802c3d328c00100800f4d00164480481733f4001e08065e30003a880064f698c003608af853000030802a0c5e5c004a,
  0x8052e501dda88230a4a6c803540800409079840801e0802fdd083e0480340812aff00015c80e00803c890008b48046080063d0280b0805a256a1c000cb7db6c006c022fbc0032061e58002e01f3a4000601f86000026304cc005208093b30091f8800808147e3001cb880a00d0d28006208002f501f8ec800a2b15b00008080161301760080189743b0004208018fd0e182480100800dfd00135c80600801115050064800208195bb0003b8806408000590a12e080b40813e1f000738806c939ea00008080690d007f70840c080025900c10881200803e650041b880fc080001f080006521ab0100ae06b24400e008003b3009c94807e08017ff15c26880167d5cbc0044080a10f0005d48046d579080078034cc800500801bd900305880549f0a3000d2735fbc004816e49c0064080169300336c801e12c738001a08005d1005834800a080cb650020d08014081c145001c488004,
  0xa7d6400120800aab00bbc080600804e9100038080220808fb7000534807a0800f25005618803c08022f7013f10801801eda000121d1524001208003ad003e08801e17875c001c73515c00720800851046e0081aa0989a4b00000c80240810e4000e0806efb002b88803c087842b000110801e088fadd00005c8036080238302772880300801a51062228801e080055d0acbac8016080029308005bf00be2100380f98b0002e080685700156c80ce08008230051b882500800095c0b89881c8080ac37000a08801408003cb005ea0809c0a3bdff000008804e082fb9700004c800cd38b6c0022080065b128af08024072a0800320c031c012a08000e502fe5080563fe0ec001604a538012c08003b90be8c08080100007f26ccc080b4233648003601ebd4001e2316700084080440b0004b8804e080280d0a13fc808e080a141001a1080540800089367548804a080f637005fd4801e080004308001671c3e09001c1feb40003c,
  0xb3278800ec099bf00054080089b0d84b880282a63d800265fb9b4000408006a1003684807434f634000c080030103f44c80a20800cfb0a8640803a0fad4c000c0800af300ed5480081dbe8c003c0c557fd000004801e2b9930008a10025c00a008069c500209480c0080321d098664812012da7c000e6122c0020408006df003db8817a080065312bbe4803408004a301019483061e9630007808a270f000060809c0800c6d0044e8802c08000bf04ef5080d20fd294003a08cf32900001880060800517003ccc802c22067c002a09ef8000d0404be0007a73e464001c08050b7000e04803c08095b100062480243466d40032093658f000010801e021b8c000c08009ad005564803608032ad011d708004091518023a0800d55004014816e08d4647000048800e4990540024080022d0d0acc804208012b90336d08018059ea0003608c151300004c8048,
  0x9fc548006a080d5490028ec80d808030d100459c803019578c007a08000fb08001a301757103062fc5cc003c0800935046774804c06561c0014138f940070082702b00027c80480800be1001a348024080014b60ee7480540803f7d0055a480360805b2b000a2080362181fc000608005813197b880a20a961400500800e710043e4800a0b1d500104080ce93006ce880221e63e4001e092e35d000018809201a75c00a807c49c00d60804db300130880980822d0f0001d8816e4cabe4005e0800617006b40817c08020ef09432880be08055ed0002dc8060387b4c000c0804d33002d0c82900801069001c54800a091bc0002c080723b004dc8800c080023304921080b80b3b2000200800191084da080460625d400020803b2d00af9080d20825ef10004ac8010080033b01b2ac80ae01aeb0005a349254047c080bd5900017c801802c15c00100806bef00029480440800d0f2df40c8022,
  0x801549001130812cb4f11800e40cfd70005408004bd158f4880480f68a8006c0811d53000160803c041d58001e05cdac00488677040076082dc4d000450802a0802267000e7c803602b3500090061b3000de09c19e900000c800608001fd01f4288014080071f0a9f60807013b90000060807faf007dc4801e08017d525fb18808408d090006608001e708001eb056eed002a08006f1014970804416e0f8001008000832d98b8803c0801dd700153080e0080dcd500011080c401f48800a4080017b66b4e0803a083efc50000b480540494dc00603be3a402de0a043f5000008834808000df18dd98804e29aebc0030080f35f0030d480340801a351815e4800c08002870082ec801a084418001213d29400160892c2700007880660805deb01efcc800c17624400b0080013702b8a48040080080f0399b4805a080568300abc0801a12b63c004608016a90b0b808014083a24f0004d880a8,
  0x3d904000c611851403360800eb900941880821c017c001e053bf8000c775b300006080274d024aa4803008001393b0424800c2eb33c00a426296c0004080c6410064bc80541277f40002080042500b33080d60807b77007b9c803e08026c3001a68803a110e5c0014312b74002a0800edb0057088016a5480c00c008007e10463bc800608002b37364a080086587f0003c1133a8004c0198000054080089b012dc8801808003f10500b88476080bdeb0003c480909a89ec00d208041bd00050880ca0800287007fbc80660801b4f02407882ee3ffb94002408001c9017b4480020800649020f30800a0805a950053348026080025f33ce9080360381ac000c90fea40088c275f40030080062f014574806e08253d3000340801008dab75000060804e352b84000208013d9147b00800a080245f037af4808065a7c400780197ec0058082121500030c851e,
  0x800eb7017598802602363c001802e3ac001c0813aed000ce4800eab1da800540800449004ca0800a03423c006808039af002ce4800c08008290d058c802208096a9000ba0802c74a448000a0800cf120b8b48006088d63d0000488006bafccc00600800283007cec8068094fcb3000034801c080130701095c806c080037302727c834a01a668002e035c1c00180808fad0005948092080017b03c68880b4084ee1d000130845a779c34010e4f2fc0004808001b7051390801a080097702b534807c08002b3006954800e2c9698002a45167c00280804a8f02a42c80668110f800200bd68800040806fbb000510801e08020ab03c57c80020812b87000230800c08029690015c880280804fcf000d08806c45ef700030082403d0005d081be08025b100836c806a7c03800068106cf000061523cc001827a564000614174800763cdf8c012608003ad8a195081b8,
  0xd08908007604956c022267f96800202fb5e8002a0794a40006080018d0169a880240767b00018080227302a5e0800608053f3000b14807e08001a319f9d8807809328ff00002880cc0a434fd00001080a60800e7d1c005c8018080011501a8bc804e45fcd801640805cf9001910812408006fd023028828ac7b94c017e0802f29033588815e02063c004c07077c003c0ba9e4002a7f89d8002608008e900275c802e080c8110030f0802c4abad8007c08002833d08c0806c0b8998000e25bdfc002e080006102da5081040800515836be8803c08006a303a1b08018080dd690065c08004058b78000cbc66a00068cc04900006080181304261c84f00668f4005601e84800280818b350009d8801209b544009207a0600012aab2ec0364080006103951c80e061fd4400040800bcf01466480020805d5b0008488004072de00024,
  0xa24020007a080107b00a1548076080055d002c40800c0d6308006e080c96b000dfc804e13a03000104455f000c201ab240064080067f96a16480980220c400eedbc40800ae080661d0017c480c876081400e80801aa700a074804486a2e401320800fd30883f081c2be19840216080016f08001a30497210132450f340022136ae800062d023400426ae8880054080003d8b9b0080b60f33f400d008024cd00a64480380821d4b00014c8024080163d007b5c80160324f0007a10fb7c003a022668003828f0e8006a97f4f4007408007375677b4805278f6780012066864001e0fbec800cc081482b0007e0805a0cf2f400a808104ed001d948020082543f0000f480ee613ec000960800b230018cc855808690c500003c8020042c4c0058054d440018080d685001ca480120858b7300006080080895d00054,
  0x808ca70038d8802e0801df900560480300816eaf000774800c08004c1003264801e1a1dc8004408022250014308004103968001e08002d700c66c807405bae400c0081ca4014a04b23001e40800611007128804208006d38968a4802c0807a65018bec801c08037a3060dd4801a7769e00186080035903fa94804608000d3080012502daf901f80828d6500028880200803cc70018c880bad53cac00161000053440448825a080fc590001348028081997f0014f4801a0800a1f0b39c0804008001390366c08018080092b006510803e07b3f400280800b9b0ce3c4801e081a82b00052880b6080ed5b00077c807808da91500001c805804fe84007a080103d019018812a6ea7440002080153d005fb0808808006a3266d60800246279c0028080040f0cbd5480e4080051b002c7c80ea01fd70006e083063100013480e401afa402bc0804945000a8c8068087304005a492c500046080098f00a32c800e38da280064,
  0x8018e5001f04800c2774e40066080a3db003910808a3afe8c00343410dc002413fca40098265c5400060216d00016437844002c1fb7840036080151714c240800608017e90f8b7c811208016eb00291080020782e400360800c95001520801008011c302a30080f2514894052e8fbcc0003c080881f000608802e08001991571dc804409560c007e0800883002498808e8b653c0210080027767f44c8072570ac800480801b73001ae8802c0800c7300b260801014afc00014082827d000338803c08000c503e6608058080037752b2d0809c03bb98000c080009d0fd02080505800002cc8b48c0540d7588003c086e6e9000020801c0801da500334880140813d0b000880801c322b48002c023f30005a0bc9a400cc081cba900010c81da0808b570010708396080bd4100853481f2080026b3554e0815608345f5000104801608120f5001ea8800c35be900014,
  0x28ad9c012e0801b47000988802208007c90059dc8014a6fd2c005a221978004e080092302fa14801002a81c005608079d5000ee08018082ca530008f08018296500004e0801fe1039cc48076300798002a0632f4002a0820bc7001530822e0800313409674805a0fec4000120808f83004f14804a08015670039c8802a0800a1fab3fbc804c08f214024e1b0580007808001c903101080520827e8d0003cc80b0080824900978483040a0104002c1362ec003c98f80c00d601d4a8000608009eb3d497c80440e4344000c05df44001e0863f8b0000e0801e08004090187b4807e1b7fd8003c0197300058082820b0009c0806679dc7c001e3b38c80054057f9000e004205001cc0804409008148828e080327700180c836608053ab004e90801240680c003c080016700b5a4800c08001c100f62480240679a4000e08002d7292b088012,
  0x80022300a114826a08003714b3820820404fbe800cc3f1280001247048c003a10000252c74f88072080008908001a328e2dd00383169540004586f8c0002052678000402fb8000ba0820b4b0002f48006080020b65d600803c08003f1011e6880fc83ca900012506f7c002017b99400520800577008aa8804e0ebb0c00261c1ba000a822bfd002aa080058100549c804a087d18009a0800d810059f4803c0e786400fc0804b770052bc82e808014bd024774801a0814021000140800a22464c0012363888002c08005a70099d080282ddc2000ba08014e706e304800eb44690008208049ab02eadc806208037f70117388054039520002816815000900806e77000450804a28de9c003008086a5001d9c807206be88003a8f5b8402f008006d922b5e4805428fc54000a0812157000978800c08054d1003930806208057a900088c8334,
  0xe724c006208007c3033d10800c0806521002c78801c08000ef080022d14fa010002080018508003fd00d9c5001c080101f1f19f4800c0d1d2400200bcf54002803204c00380800a4905754480584a50bc00025d2bb8003c923d8000160460440122169c9000a80ad5c0020a59c22400842495a4000408c6ac003e080016f017a2080300802a97008ec0831803a750005e0800b1b091cd480ba6a842000b608008e1029abc83480b074400281bdd6400060808d91003708801e914eec0006080035b00fcc0801a082f36300076c80340879b5f000024800c081704100090c803801be54001608010f3049cb0800c8d715800182a57a800780803d790019f88006080048bc5affc801e7383f0005039a61000f60833aff0004c48022080067f032e2081ee0800f0701bd0c802e08197830002e881401ba65800ee03809400f80807393001aa48054,
  0x8665000040a5198001a0808da700044c8066082f1f5000298806a3fb2d402e808181db0010d4859415e334001201ccf8000e081b05900025c800608007cf003770800c08010694012a880162feecc003e487870004611a3cc00080df24c000c085c153000164806c04c2a4003008006bb005ec480400380dc0062086f343000040800c11db080078084fccf0000f8800628d444001c09cc99300000c802a08084410001e0804a03e36c00360800a9f2ed9e08006080319f0004ac80544fa87c000a0edee8001a08009718459fc80761dab58005c0389800172531c2400260644500760080ea4d00249080860801d99001a3c801c2bae14001a08001c908001df014969003488dd30000e080267b0007c480360edd88002a01b4cc004e4bca88007e0804a1d03b71c80181cd8f400040813d830000e4805a3442b0001e,
  0x8068590003b080040805083001c6880420802b9709a1c480780806695001cbc80f80806b2700142c802a080d5df001c30806a0850ddf0001a480187ca0f4003266f8f8003a109d4c005c036f7c001c0809c5f0004448012684fc000720801b230e3574802408000fb08001153abf9d007a09a437100002080d808568130001d080040800a81002f288084080027708002b30377a10038132950007c081a6ef0004c880080dae78003008002a5021ef8813608022f704967481100858b890002b4821a08017ff00dae8803008002e71e4ff880200473d803ca080020ba568c4805a0800e5d0925e08044080017f00f308807008274c7000348806c080f18d00042080560665ec005408de6c00b808011271d21f4807a0adf8c90000088004256aa000140ffe980018439b9800640802113001140803272d894001e0803eff0009a08010081e2ef000c00800c0800be90eb39880620800265014cd480040809feb007ac4801a0cd7d8000c,
  0x80166f0067c085040b0d1e300000881a4,
]

theorem S0 : RSFrame.seg 52065448000000 52065448997924 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404510500504114514114100514100400414410114510114114500104110414010014504114504004010004510014514514010514404551550014515550115441115514541455455115455514515551144551555515454514554554415451554551555550554411515444515451515551555514554515155555515415515551555555555555555555555555544555555555155554551555555415455515545555555555551515555455555551555555455555555555555555555555555555455554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065447991808 0x0 D0 7549 = true := by decide +kernel

theorem F : RSFrame.finOK 52065448000000 52065449000000 52065448997924 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404510500504114514114100514100400414410114510114114500104110414010014504114504004010004510014514514010514404551550014515550115441115514541455455115455514515551144551555515454514554554415451554551555550554411515444515451515551555514554515155555515415515551555555555555555555555555544555555555155554551555555415455515545555555555551515555455555551555555455555555555555555555555555555455554555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065448 * 1000000 ≤ n → n < 52065449 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065448000000 52065447991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065448 <= b) (hhi : b < 52065449) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065448 52065449 RSData.cov b hb hlo hhi
