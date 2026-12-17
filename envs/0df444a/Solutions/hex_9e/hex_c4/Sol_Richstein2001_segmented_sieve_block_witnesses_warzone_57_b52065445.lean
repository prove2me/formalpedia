-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065445
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:08:31.906288+00:00
-- url     : https://prove2.me/submissions/8e432864-209d-42da-948c-e8992c47b6af

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065445. Every even n in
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
  0x578a400160800305116328800e3baaac00ac0800557010be480aa20a530005405691800d20bd76c004608e683f0000188012081282d0005048044080011527d364801c080000d336ffc80380804a870015c48012083515f000080803a0a689c00440801a3500088c805e08094e100a9f8801a0800d3f2a54dc8016081a3800c8926d28004012d1e8029c080006108001c1036be100ca08004c10b6304806834372c03b80809bbd00288c80fe7111700010608790000e3e25140004b621ac007e0866df10002108030090e5930000308006420894003e08149e1001018803408001d300f0c08008019910002a08ce5400100800a39490dc480020800a21326798801c5c4c00000e2c566c005a0e9b900042081e39b0002a4802208024dd003738805608010fd006adc80040bb8240056080762100653880342a71a00012761f1c00ce0803be3010e209434,
  0xd3a89000040880fab00004880500804f7b0003f880280804159002748801805d648001a81a49c00240800223283f5480040801a2100249c807808009a30435fc8048080010f0800239085ee50020080c707000d9c800608113570001a880900e240800760805c0b002f1c817c2fd62c0066081c43b0001e880f0080373f000b788012080d08500535c828e08133910017a8812a080076d004cec81100e9954001c0802149000c0c806c080467b00d14c8062080ecf5000ec08010c74e200012022134000c080550700054c80360804c1b00478880060842e3300006c801a073028003408008299af11081700a6f90002209bb14001205b578001a06bf8c004607b3d80150a5d878000e08002c511549c8028084c8400505c9bb400240800c83001b74801e12a4c8011408000c5045d30804803a76000d0080149f031740810eaa256c023c082de1b00013480ac08000890c69fc8008,
  0x8002c50800337018619005c08012313522e0802e080b1410005dc8072080645d00786080800800043080065303d4e1020a08032b7000694817208031d5002e08804a0800347008324801033395400cc08001e7080035f01875d00140841d4900010c802808000651782cc802a2b3ef0004a520cac0042080011906b878810215dafc013c07311c006008049550006cc8012035e68008c0e018000b47922a8000c1031000054082b495000608800406ac50000e08136270016848012095c90004e08028db004264805e0e032800bc16e2c00070100000d080005969f4e1034808a08c70000308038027460001808002b3da6410805a080fd6700043480300239740012080af4f00c748802808ee48003201fb4c000c100003d0ab89c800c080a6ab00856c801208023a7082370804e08578530000c4802208009e3007d1080080800a7500460080b8080090703d7d080960802af1005694826c080084100674c8100080002f08d75c800e,
  0x80014b0e4fa081da656f8c03e208086630003d88008080460300048880760c6954002cbab7d4003006ee24009608044a50461688004080013d0800313012f010018d2b0d0002c081d1c10001a8803405acf00014080c8e3001a38800acdb0b4002caa95f4000c01d114003a0873f00054080815f000eb88006138204001e0800371004e00803c08002a10a1d7880b0082dc8000a033dbc006c14f004002408010f106420c803c08008e9005ae4804a01c5f800640800dff0452a0803e0804e6702537c801c0805fc5009624809202927800fc5f9510019024897000c80801d63005d20803a08004931cdc048018304e0c008a15e3e800a8052188032408021350053d0800201e0c40012070228006c080015d25c330802826ca0000cc0811939000138804402be2000100803e23000840801408023630148a8801609287d100003c802a,
  0x1f6874008401b8b4021c080319f0812cc83d6080047f5d1458809e096a14f00001480a2080064dc786f8802408011150012508006290d1c0018049f3c0004080abd7007a04802a9d92d80008150d18001c080002908000bf0651310036080059f4501bc801e3dfd580006080010700efc4803e08000610800151099101002e4c63bc00140815e39000724809ace791801640800f17033380813008003770692a081e208006d309521c825609a530005618ee9c007005ac6c001e432fd8006c091a70000c080007fc2f718800e0800a81007ad4802e028c800008ad6210004c06715800420801aab001be4800e081b3890002d8803c51b2c000463f7ca400a4080b2ff001714802208e77db000018801a083092f000344804808000c7045b8c80340807019000234802001f20400d80805c2f000ba480f480847c001e0ede88003208aa3810000c4803a0800fb502e6b08098,
  0xb055bc000a08aa32d000090800c12b388001808019991bdf988020080214f00552880a20801e4d001dfc8034083563500078c801a080e6bd002468801e0801d7b0baa7c805805a5ac00a208001c900958880360807a4b01722c800608013f906ae00800801b9b000240b26033000008800a4670c400060803b59003d6880a208032f30005948084038b5c001a43fdc8005e08005ab00414c846e08187001460802fab013b2c813c0802fdd001734803004de74008608000c142df0080520d289400780801b7f008934801a080061f00af28804e080007f08003b902591d004c08023e304c0bc803606e748003e080061714ff14801808005953d5de48036081686d0003808010080055700a9e0806c08018eb05c4d880060290340006080affd0014108086080595700028c800c07c9fc0012070bf8002408003b35c05a080100fd5c000cc080b8bd003258808c08004e1094db080225552c4005008002d700f13480b4,
  0x80014b03bdfc808c0810ab70006d480123cfa900016080156703240c8032080259f0043a0801c080016f144af8800c025890002c066188000a08219f100078c8036080152900583880480802add00631880060800ac1017f3480f2080a9850031188016a3254c00240800049d35144803c0801147030d2c801e029130004e0801247000da48078080013700fbc48036069e2802be669804002603cc70014a019ad4001006731400540789fc006208001f708002c5047ef102460801d2319808c803c08088f300c37c8058a90ac400180b538c0032022c88001c08010a500f2108024049b18003c08011a5006750800e2c67f4004e20ad7800180814347000f688004082cc4d000600801439efc800340685b00110080022d23d8b083d0a6b15000c80802ff5001ca0801022320000300800655002460806e0800fe9047cec82a012d514000609243d5000028802a,
  0x24a6c0066080079f0021e880042adbf000060803c0d011724805a0800151080015d011671001803b9400104080a0fd000448804c0800373640aa0803c0800a67043d28805002e978004808003f500a138801e49114c001e08be89100008080ca08008155d3bac8080082341d000454849e09969c70000108144080ab1900189880ba027f7c00040503f4001e08030fb0012f080780800653256380803e080071f29809c80460800305406c0880180802807000918801a0f701c00400f9864003808023b100b11c800c0bef2ed000004804e3cfd70000a2aa5e400cc1cfddc006201ff0000280801091074370807893bc4001ca08015c500a0dc82dc4b737c0070080181d00123c801a198f2000b408538e100020880040805e9f000510805a02151c00da04752800ba08bc1c002a08000df080023b0157c100b293cd2c002a080007f080008b01fe790066916e240030080003d0982748018,
  0x802fdb05992c802e0800e5700b100800808009fd0555d0804608027ef00aecc8066080da7b001ed8802c08027c10092c08078211850001e028a6c003c0a0cdc00280800685164a6c8042121f98000602be6c002a1f0f9800a8080041b1058888078080bd1900142881a6398aa40052116ad8046e080394d000f24804a0f3748001e080050b02384c802a030928000a123c9c001408005b3080073700511d003a0b962800060804ec1007b6c801a0803f5900716880060803f0d0006a4800c032ddc000c3e6fec006a08006b9037c0880da0897ea300001c801eaa9e1800780800649c77528808e080a543000d5c800c0296ac0122080017f054b2081240802c8100b9e883b00800d01001b68823202772c000c0710c4003c080922f000444800608b1f23000048805c0800101080010f0750810034080416b000b88806c60cfc000320840f2b00008c8018080377f0419a4801208002935462388042,
  0x800971001b6c801208648b90000488032058844002808260d700006c80488e16c4009608002e71e49988018bc1f1800303bd9d8010a08df3400e2042ab000360432e4006e01b9380070080005908000e3057fa90002080856f001b8c801c090db8d00003c804a4f48a8004c035ca0003e08eaa4b00002c804c1b4d04001413ce34000a216db00054088cf800d4083361d0001c0803c08756dd000058803001e478009c08023dd000e30807e08001390316cc809c037bf40022851a48020605be04030c08001d31ecb14801c16a18400361ae950003c080064d18dc6880420800281016a94802a080059f647fa08020ad9360005e080f93100246c80064b556800ea08025f906342c800e08002690538e8800c080135d11131080720808981001cb48028080153700f9b4808c080018d01a92480661863e8003a8e710c00060800d3f0038e8800e,
  0x19b79800fc06cf60001a0802a01000a94804621ca20002a038f7c00540809a570027848024a93c7400260800107010ff0809a080254b0035f4804e080017b0b1300801285079400060800151023c70803808008cb032e60806c03f21801c60800a6701d1cc80da11271800342510a0002a080faed00018c80540805461002bec810a08032e9000bf083705e8930001a080052712e314803c0802f41000514801601e6a8002408006fd88d430800e0ca12c0016081a55b0015d8801eab374400060800329ab93c0803208000d3047cfc818008008c303d63c8054243fa40034080011b02c2a480864dcbc000309226a000700d7880004a96e85400240831e0d00086c80580f3aa40024020d9c000c08020c5003d2c801208052ab002b508066066fe4007808052450044ac804a0800a9900592080f007534000dc0c8ef8034408007ed01a900800a,
  0x9ec15b000008800608128cb0001e4809c08003df02fa94817405e7fc017e089095b00003080180801bc50008a0802c032f48005808002e32e0c98802c080125f02330080ae082a3dd00018480060801a2300531880180b133800b40802345000800801698bee400200800af10148dc804e153998001e17d96400280802e39013e84800808000df027d9c800c06df24008e080549d0130988030056fb8005a08002a52e953c8084080250102a7a4800842b83c02dc9710ec001c08008050b877c800c0821049000204806208604d5000050802208008ad1dd834802608015430348e0804808001391c8f70800a0803d750054b4807208378f10000a88018091aa4f000048805a0803341020f7c80421d3cd000326a2a4c0034080016f01bf6c80d204b3c0003c082d8d7000258800c08a89b3000090806c080021d013128800c1f14c000080808c0b00041080fab11e6c000c02267400440696040082,
  0x801541008d80802809ea90001a089153d00001c8006ca471000367d8c940022aa2d400002080c911008d8c8012056498004e07bf5c00120800463006bd880540801ea10011f0802808001b108001c900a7a1008c080f9610005488142080055700fe7c827c18000170ffb7c800e03d690003008016e1089bd080129f8fbc000a10b468002a08423af00008481aa08097f70001b0816e080010f3554348102170a900014048e380048137668006c3d7f00000aa4c0c40026080013707c2e0801813aa70001008000891eab9080e008069c501805080100800e27005730810802aa20002601ac6c000608472d300044880ea2aab9400288b3fd4001a054c10002a08030fb00ac1c803c080096bd3f93c8018081cc8b00045480060919880064080090701fc2080a208019db00a7ac818607e3300012020274008008328a500014c800c080143b10651c804e,
  0xa907c0018034a8c002408a70400127c552000300800ce31ec80080820801253022e0c802a08003a923a5e880060472a400b008352b500013c803001ca24021406ea9c00620802813087f10803c084a8bb000058802a0814b0f00028c80a608db58002c115780000a36ba8402666d9ae000f457ca6801ec0801dd7153360802602f72c0012083f2f900055080220719ac005a080036d3ec0e8803608a2a07000054800c137b4400c208036bb0010708004135b58000cc113d0002009eb3000340822e730006a880622b2704023272cd80008c26ac68003008a87090000b8800608163db0000a4800408001670233c4807a2d1100008a2baabc002467f13c00160af0c8000e08329990005fc80820807f13000df8806c080002b3b56808030ad1ba00144080020902317882f40800065080028102dc31003608027c100be748062,
  0x801f99124470809c0801b91014c288036080025717427c801e08004c10db3f08024080294700208880386bea38004c0801f0d0021c0800c4ba3f80050080b3ed0014f880c608065e30056cc8030465a6c00426b64b8003ab4df1401a401d2bc020408016e10651fc800e0802ce304f8e8804c586260000e067774013807d3cc00122f8f30003c080059f036098804808005e76d353880cc082dcf100007080660800d3d0472ac80a20772c0014838dc90001824420000141314f8006c041b00006c080048100ee488004080166d0b3ee0806001cb600002080044504e71c8060080050b0c6a1c80280800d0101257c803e0800259009dd08022043584002608002230076408060082bbc7000080814208001f315615c803208f5e8019c0397e000060232d401b208003d7013cf080120802c7701d27c809a0801c09084ee881e0a53618002c080047f027c808042,
  0xd8278000a100000d680064800c3bf7b4002c08008f50022e480100801b6b14dbac8018114bf40066080075700c378806203a9240250371d24037a0813801001ea081c0080016f0128a080380687b0000a0802ec108e554804248d84800320801e8f04de548004026a540038080223900a3ac8016088a2db000030806e080048100787480ba08009d9002140801e09f74c000a404a30000c72dff8003c0475e0002008178210007a0807008000530474c08032080986f000554802e080a4f3001e0081e80800119080013303bb11005a068fcc0084080113915df24808a027e600034080206901abf8802602da1c03901dd3dc018a2508a8008c08031ff09022080281d8770004e0803d3700399c801e83aee8006c0238200012125484001e671700000e047f14004e080044308008a5004589001c0503d0000621141c003608002770108788054,
  0x9c9bd700000c80240800fb500f6e48096080602f0054a881220806c67002564804c2a1df40066080f6790005108038081b67d0002c083c614caec00ae0800f25001fa88054080576d017cb0801c0800c0b00403880a20803277049794802a08df60003c08057ef0047588018024078003c052d4000180919855000030803ec6a06c0006080049d7bce3880340807dcb0007e0801ad2617c006408003730800595004bcd002a080005925cfb080122cfc940006080075500462080261b5b04004e088173d000118801e0ec20c003408022a3026a3c8104088387f0000a481d40807baf000b5480280800e8703b7cc803c082f41700083480f8079f9c001853cbe4005204ca5801260cc65401a40534fc0032103de00006083d7d1000124800608003a103450880840801697055c408060080015b015700803c01b47800ae0814a9500202480702edab400540800a57002dfc802008004c7d276ac8066,
  0x8005d100408881060801a8701071c800208014a1074668802208007370029c4803e0800419192c8880480a60e69000008803a08308210001a4816a080f56b0006d081f68ae1e400e4082dddf0000548020080e71700680c8042080045d799708803a0910be1000024803c5503a4005001b49c00dc02bb54001453fbb40006080038bb35cc080240801159179e188072c7bcd4005e080065b0094388002049d540040080949700d29c806e0394880082080002917ba94801e080074b006ca880541c713000500819b250001708090586bb0033c02aa5801421698fc0008080441700bdec803a080e7e90028b0804a0800827053e84803a0800aa90056b8800c7f74300032080094d0332b48132077b580024071860009cd38358007c08006a10039908006080004f03e5bc806609820800ec7199c000160bb6d40026969b180046086d3c3000024800c08000ad03609c806c,
  0x28cb18001ec6e2a4000c08c9c4004e1f62180006026ed400aa116d58027409435000b60803c3500f2848004080c3d3005c34805601fe10002e01d22c0054080c17b0005ac80060804cf30005a0805a080033d2e7c64806208169330003288042da99d401c008376570000fc82be0dc8d800120a3224000c6e3ab4000e03695000481b97c0003c08036b9006bf8801c080152900315080022a93ec007608001af3592e0800e1f1794008a080410b02f990801608043270030b4810a080549100061082d408034a50005b8800802b8b8001c646d40008ca0b808001066d218000e08021a10a4df4802408006df8fe82c807208432d70000408036d84a24001624559800180800d03063ca8803e04cfcc00ae70f1e00040084c00300006082d00801fe7006000802c0800713015118801c2445f000720b92d4001a,
  0x21f1dc00360804f2d00f9b880764601f4004e08006ad0a374080562b6004002203a770002498029800868e649c02d40800f6b00305481880802e370030ec809a020610003c0c7c9800022063540046030d68003608003d195148c801eac9ce0003608000493addcc800e0803cdd000658800c08008a51b604080640a34880006139b24003208010210ac9b880e4433240008406baf8000a0800a8b0beb5480120804223001980807a082ddf900026c80a2023f180046080074b01058482ba0800a9f0315888072081884100127c82e20800685279620819864c0300028b720a0001218ef04000c0803367084684804e083b6210002b880180800f4d048618804208012cd1bf984801aade6a00004080156b013518801809c2e35000018807e9ef4b400500803c0d00082c800c2df88400400e901c001e0804d1b001ae8800e2334d4000a,
  0x6346c00f60800a4905cd5080048ba2f8001a08077b900033480168eb918001e0810e1d000264801e08000ad0800175352e9100480e9e20001e08007090ca68c801e080003508001b73b3a790078a51488001e080285b0035f480240802fcf00263480a2080ebb7005c70801a080005308000c70f45a5002e080122303ac2080420800b150bd894806e0801b83002bc080040853d290001c880560800a6f0846ac801253e47800820665ac0002080013902b66080041ea128007808000431b6948c02c07bfd0020a08004090036c484601fcaac0230073924001608002690102908002adc45c000a08e2780012080247d0264fc801e1dab880038080f38f0033e88084080002921c8c080940802359006b88800c080006165400080020b8f7c001e08099e50022c08052080961f001f8c801a080528100f6b8802808003fb22a5388030082237f000588802402ddb0009e080a5970009348028080a3b70007a480260801d710bcf4881f2,
  0x8007d3010aec800601d0b000360800aab0189f4802409321c700001480ee083942d00048080020803c1f02a8148046080058f10b5d081ec7463b800140358f0002a080743f00020c8012080011b08a9b8806a0800d2b0962648014ac901c002e0801127043c2080c20a225401b401e8940380a77614001c08fd1d5000054802a357ca8002cccd630006a032a3c0002081dfa500056880108c85a8004a06808c001e08029d5001e388024082b54f0001c080280804d65008eb0809c495018000608322a50002948050028424008eb327100002080015d05a4e4800608001617878a0803c040f8800160800557030f9c8014080121d0392cc80100377dc002c332a7c00241c695407441cb79c003c0821383000584800cd03f0400340800dd50155c4804e0d26180032ae0164002a0866b53000080804e7169d4002208004093886e08032,
  0xc24a700016089487f00002480840805a110041348030263fdc005c7b36dc00ae071f380024080049300566080104b7800002a0800049384c3c808438cc1c00180800b3f00237c80c008940af00003c8080083ac7b00016c8070080044501e0b4801407833400160806629002f40801e35be6c01680464f400d494758400420800a3103608880460801f85003e94802a0803b390021a8818e0802ee7001f5481a40ba34c00d08d1c44000c080326f06a4dc8020080151f0034fc801e08000d31373f0805220ddbc00420801fbb000e888098380c68002408016b5001670805e08016f902427c8012082e2c70000f0802c460b58005e687d44007a07b2c8005208000fb488c4c80e4080169f00189c803e0802fdb06c4a0831c8a11e800a273260c00200800083d9e8fc80280802ac502f994802608001b70245688064540d8000a21a1d4400080800b6f0a74f48108,
  0x23eba0005408004eb0129288012b2ca0c00282a3b940006080029302428880146d3e700018042f200006c82ce40052026070013e08001017e2a9c805c08006b934db5480520808c47005b0880d808033a30193c8866c165c9000200838d00006080045d0056a4803408001190b955c8026080a1110007d0801c0805e21003078806e08004a31e163c802e9fc96000300bc28000c00809031002100801a080018500d8048022068d18000e08000a7080023b019a8500060b186000120839a3700005c801c08002330102fc8020080026b007acc800c0585bc001c08007e100d2e4802a0831bf70003608054081a9c90015d8800e08120370038ec811e1988a00014475808000408005f300ff30808c080052f028be8807802c64800420a43fc01741ce83c0282033b7802ee062e3400124aab780046c7ca7c002a021588002a15f864001a,
  0x800449003644816008045f50003cc8060031fec000c93c87c002a0800dfd001ae880a808001e700b8688030080032b36b98882660ca3b0d00000480a0081756d0002dc8092080191b00a7f88048947638002a06c7c4001c01c404000c5ff16c001208006072129d0803c21271800260801a890019dc802a0801e490035f880c008006c5005af8802408002e30091f0807008009f5005c10803c08004a929815880741db13001f85bfa8000fc080b7550004a8806a72818400020ac750004201db84002203ece800081e3728000408018670028b080a43c1d68007208057ef022b7480940800eb1001374800c08052b101832480780ba744008008008bd98b78c807669031800ba7c43dc0096120dc800d208006650353dc841a0801391000cf0811432d4f8000e0800fa1182ce4802408029f30018c4801c0970bc003ccdccbc001a2564e00060,
  0x80136702219080060ebbec0006084fc55000098806a5ef2cc001205184000380267b0001c080224f0012d8800609ea84f00000c801805532c003e897b6001140803c5b000e38804608000a304430480500813381001414803a0295c800244d1e100074024a18007803e37800ca080819d002dcc80200658fc00100fa9ec004a0800209027fd0800a2a37d4000e03ac40003408001eb059f88803c08019b5002b2080661f283400e4081000f001fa480804dd07403c608003732a80c081440800581c231c8809c123880000a081988300219c8090080044f49fdc4801a0804f75000968807608002ef1dbeb48006100001708000df21ed61002c09e7f800103bf328001a0800095080010101d7150010080011508004cd02646d0008083d2fb00020c8040583ac4013414c47c008408001b700bddc800a084802500024080129ff81c0026189d10006a0cdeb40224,
  0xab40ec00140802ed309c7c48048080385f017624805e183780000e413fcc0016164fb8001408008e90df750801c767d78001a2673a4001cb10e34005607d24000460801675025cd48032080115900b530802e153e04004a0801ddb00242081b008004c10800611004d810270080ecad0004a080b83d7c1002160800ce30a8a2c80c00deffc001e08003a14b5b08801a08053ef0009c48058116f7c00020801d750f5aa0801c01e7c800ba0334bc00bc08012fd3b23f48030998284002a08004ff040408802a080648d013324803022d4ec00300aa474001208028df00cb90800408001b111296880268fd734001601e1b00038080067901fc608072082bde90004dc81060802ecd0007b082608de6b002d057b6f000483573800012208b8c0042082b94500053880704c7868002c49da20005808042910009f0802a080016f0aef0c8026,
  0x5d2bf8000608000e5080028304059d000e080172700595080540801279002528808e092694008425a4e400d401e2cc044a7024b8001c0802429005370804408046130039c88010d0be58001e08c568d000054806808000e3080040702ab750016080002b06a3b080300892e9f000030803629571c00260e13e80052080037305f484808a08116fb0003c0803e1e490400be08016c3002a18802a0803a79001974802445414c00540803fe9021e3480540809eb3000b4c806e081c47700010080280800833940d108020660e90007c0f4db8007408001eb08003550118f1000409f4f8002c08439670000d080040818b29000378803c080041902865080240377e800060533ac004e0b4cc0013209a61e900000c80f21b2a88001e08019c70180c480f41188b400060470b80050080069d2681a88430b949d8010a08122ad001dcc80062169f8002e07e5f4001807a58c0054,
  0x8000a7018db080420804c0f008ff4801e08001390dfd1080780dc920031a08020c300115c80dc08007130227348014080197905427480220800ad90014b8803c084cc49000150802608001670f2bfc80040805cc300969c801ac5e01800826419dc00020802c410718c080940800cb90106f8803e082536d0004948060084acf50000a4800401c19400600800eef05c91c800c084077b0000b4802a08000bf080010f068b3900440800095025760806603c634000a021cc0006e1ba99c00109cad0400061123680074080876b00a730804e06dc240070080095fd9cc2c809602938800b60809cbf00874c840c080089f1c9f5c81880800053a5cdb480e408b49e500004c800a08023f9007ea8801408000490832f0c09a0806b270006b4802608242ef000190800413cb180030a720c800b45954400030080078d0032a0802608000df01727c8006081f5e30001588024080151f0024408046518a24008421b10c002a,
  0x8003a15170f080580cfb40006c0807a590017e880481acf58003e75fe3c000a0802f5100352880360dc59c0098080a4270002e480300c9ab4003408091c9000d5c801208037070366c0803809b2f9500001080240809665003db8801e080da51006694807c080025900c80480da086120021008006ad0ca580808a08085eb00dedc829a01a288000a08001fd0588fc804e15a098000202b2ac003a2d8af0008a028974003208003cb0050c8803c01c520002a0801bf7002dec804e090a8e100005080c00803c710019d0800c0801837005f4880be0a07c7300000c805408000c10136a48036083e881000048804213a094005430c62400422c3b6800020800b1100a0dc802208001b10501f0807204a79c00de0801c09002670800c221748002408620090000308078080055104c6e08024080005903c4f8804e080298701c704803c03173400382626240078025a3c000a,
  0x65c0ac005c0879cc100002c80a0143f4c00d4090ae9900004c809c08001752a9a5480840454c4022e0804087003c508076344eec002a080c893001b30800e05e5ac00220801337027bd0800c08066410009d8803c0800a133085e0802c0372b8006008005c9125098818ab37654005a080013d00b64080d808156d7000870816a0800a21005c14803a23e3f80018080011b796de8801a0804b650063ec801c0801b05001e9c805a08003a1008d48802a62bf74001408008f5005834800a04e5e8000e1e01b4005a2cdba802b206e91400f01f4494004c08000e30a1bbc804e0800f251e4e60805a0cd98c0050080010101040c80a2a4fd58002208021350048248012080039708004eb009a2100b008012710730c0800a0800d0f00de248020080de970052e48076080010d06b40080200800b1b003d40803608019a900149c807e0800a9700156881e40801b731403108186b04c54027e049208000c,
  0x3e848010c80ee30018e02ed24005805309400020800727115ee0801820e790003c03ff58007e080031304a77c80345b7f1c00380800a1f44a62c81fe080010f0d401880ea079dd4000c1af80c001e08004e101c00080120806ebd004f64803a08014450016088014180002b4a4ac0807208013070a87c480d80815ee90008d4802a0814ab300182880780822967000508800c0813e77003370801003def0000cc43548000c080002f095d00800678e40c00c6080006d080018502f83900429dfbb4013a08714790000b0804c031a28010808005570030a882e8080065b151368815608007eb0114fc80180d75a4002a191bf8006c500d9000680801391004a2080ba080cc2b0063bc80ac54f63c0008083df490002b48018080014b13321c801c08008e100ac4480140341840012032c50009073831000480568a0001e08836270000a48006059f380046,
  0x80089f001efc80300800d8b10b5ac80620969faf00002880120b4f4400b80a92af500000c80560800d1f08cfd8804208006cd00541c8208031fbc006082b144000e03f03800181279e80004210f0000260801f5100a4248016022ff8001e39f90c005a1865e800845bf2f000a86f63c000d4082145100015882101a11a800e409b69000660800fa10b095c8094081997f0000b4800c08001d301d09480663cf468002417d090001498e56800700a8c1800206399e8004c0800d2b0022b0803608002f5499d3480366284b8006808016cf01ab18822808006d3047de880e20637a400a8082784d00069c80240800209011f4c8036026130002a085962f00003c80620802e370005f88010033c1800c208037450015ec80a6081ca8000e52af9c002a08001bb01b7888064080008b81cbd0800e057f0400ae2fa12800d8,
  0x9729800a00800f53014f2880081acb7800360804bad00559c800a08192d30005888024081651300015080de0fe6dc011c45f244001e1816c0001008003fd02a8a0805a08002d7130c2c82128b8a580018123cf800120805fbd013da4803008177c700049c8018208ef40006080302301e8488016374364004809a71c0126020910008c08072b30193288048100001f69a7a880e40800b1501576083c00874c2d0000e08084b11f480018330208007e0814c8d00062c801608058ab00030080240803299000468805a08002f90a4e14802a5ae790001822ed80015e660d9c004023223c000c049494003008514510000848036080244d027ea0801208064c1015b1c800c01c2fc004808000bf08001df01cf15003008002ef36480c80e6793568010c01ce30000c0fc948008408008cb006e108026d932ac00d87a6ce40252081b5e10000b08142,
  0x1aab4000216cee800340e9d000008080004708000a306f131001e0800ce514fc44802808017e9002ae480c03f2574003e0eb198004c05e4700054080005908001670793c900ce3cc4f4000c05de54002a04ca20000608002778e66c480960802149058ef8801c0f30f0002c080375d04c3a88012c20f9c001c080036d0519cc807a39aa08007208000c70138a481c0081360700081c804e080201d152d18806e0801e0705a15481d832ee240008052454009a1361e80044096df2f0000108016723fb40018080260f0010d4803c08002bd0185648084080052900fbf48086054298002e080044501a78480d2080e9ef001ab88012517404005601c168002e09316dd00003c805c080a58500040c80340d72740032083f39b000058804c08004d5091c8080783426f0004808003cb03e700803e0800c0700766c8012080116f3ad120803a080c3cb002a6c8026530860000c,
  0x80018d00a344804842a55400260800a970092808016080438b00099c80120800b0301611080060800043485de4800e8a1eb8000a43ecb4003c047ed40020082c69f0009c4805408032f9000f5c8006081093d0002a8806c080154100a7f082460802e19000cbc844ab901d000362530f4003a10c890004e02406c000ece8f580052080189d000f2480180806ebf0029ac800c080122312924c802c056e7c000a083385f0000608018080014b080030501041100cc08013ed0011b880020802011011bcc8058034be400980800af10841dc80063687380076366a4400720f0948007a08010c9041fcc810e0800493009ba8801008001bb142878800c076b9000a210dacc007e185b50003e3bf404022c1ed8fc02ac080812f006e048014081aa710008cc808820a84c000e08001bb00ebd08058080cb530014a080621bc884004c08008ad001a34805a0af7100072,
  0x19dac000202a7d000466e58cc0038080031300520c81fe080028108007d3009819012c08021fb05560080101345e00008080039718cd70804c08002590800287010b790054081bda9000570802a080a72d00dd3480267542b000102631f000240812fb3000798806e0bba6ef0000048096080008b02bd808384541e08000408087c70065108006080156b022b0c80140575cc007c0800841007a7c801e08f5fbd00001880543c9a20002a08001c90e772c801e0804ce700a6b08036080037144306480360800a39002e38802608023c50201ac802808003df06acd4803286378800580577680072080015108001f30640d502c6081f9d9000f88804608009ad288a4480300801b5517f4e480140804dc9001f04808a080017f00a45080a005427000200ade30003c2b6ee8007608bdaf300006c80560801087001d20800a0800259080028d02057500300800d8106681c80260801b4704772080281abcb0003c2603b8007a60829c02a4,
  0xdaf34c000c0820efd000564804e0823a8f00009081141d3538004e066d5c002040436c00583178bc0008020314012a0c9e880086617a1c000a0801241007a28803c0816d53000cc0801e0ea834009204d3e0001808047bf004750800c08052c700152880a80bb448003c0823b15000250800a080108700204c806e08005650068e0802e081cb43000444806608063eb0269588062080ca690003ec808808008e925eaec8068028ebc022215403001c8080a4590008c0803c72df58003a08002510c96fc805408002f5345a2c801408000a709acb48082080003b057c008060193ec00006b11f740014080083308008cb0020550004042e94001e66fac80036080b477006ffc8044095894001c08272390000fc800e080063d378c80805808000a38236b0832a0800d85028f8c80e008007c30403b4800a1145e8003c080023b020970807472ae98005e088494009c,
  0x801ab904e12c801a0801e0b000dc0801c0845bc90000d8802408064670026408090348720004808016b503e0d08152033904007c0801d71062c04819a01ad4001f20800f3108389c80ae0807063000400801208006b9058ba4801c0800eed16b5ac80500a321400280800fd3047acc800c22e42c00440a9c040004080276d016014801208024a10020b8800606cbac0074080179f000e8c81de0bb6f800420807f3d0063cc803e08015110118788096080137b0bdde4807608000b30899a080202b58e000300c028000a20801ce10021d4819e22ed00006a08070ed005f64803e082b853000670801605628c00120807a2d017b208066080a111000b348018083f4ed00057c80020b8ba0008a0802c350007dc82040d13a400ba01ba30001cb84d48007e080e95100048c803608012bf012150805408398e70000d8801e08d03c00260800185018100803a089d6c00420793080072,
  0x588968049c0806f3d0039f0801e02a7d40002872a50002241af5400142e5bfc0046031938002a080060700f294800c0b721c00300f378c001201fc08000c0812d250002d08026088a42700001c81e60807a9f0001d8814408035bf000ad080720809ac3003f8c80520807591000e588074025e4000463478bc0036352f3800060800b2d193f5c801208031b10028988024812d30003203df1c004007bc6c008c02b9fc000a18e7c00038080094f002050800497aaa800ae01f104001e0803d0d0003f081520800757028fdc800408000b54fb7ec80060803e29033a68808008133730005088070080017b01dbc8803608006cd002f4c80800288ec01060801619005e20802c4a01f8005211e82402d0080f7bd00279c804e080033b0047e88020080008910a42880300808957005648802401d5000012080051500c5548030080010d0800281023dd50004,
  0x80060705c3cc82d430b06400300677dc000208001512b2c10800a084b82d000054802a1000061a565e8804208002693cd3a4804e032658000c131cd0003c9c2d18006808043cf00f35880040803c43004a40806617f7b4005408017d50e65bc804a0802e2d000f9880820800d8b02298c80020814ecf001bd08018080390102e5808030080062f00f560801e0ab0d400e80803ff100449480360804c5700ffd8801e08001c9d2e214800e131c90002a29d8140132080049302c30883cc09e50000280833f6b0005d080440801a23221fc8805408005d1002d80803a093a1d90000248048037a4c00260800883079c3080ba0340c40084081a25b001004800a081ff9d0001e08032080189d004e34803a08008a500b23880180804bdf000be88102080394d0065f4804e0801f75021f78806601d22c002c080483d000af4805e08098b100ff4880140292900004441f78000202ca5c001008010af044994803e,
  0x8058bd019ee0802808032ed0058b0802a860b8c0012160b18001e6c1f2c004221046800300c1a58000802c1c800640801c5500df208018080094d02bfb080622d5b3c009c080444501be44805a08001fd16f0008016477b4c004801992c003c8d5e5c004e028410002c08004cd009f08806008034f1000988801c769560009808008c3014d70801e0403e400fa080009d28a280825a0800f0d006314820e0ee9b0000601c3ec003c08000c1080063d01ca65001a092018007808023e300d958810808003d70854c881dab7723400166a0e78000208015d70686d4801e080079d14abc88028b7c4f8000608095b1002b148036080ad3f001530806608001cf075d5c8032081e44b0000e0807e14224c0124087abfd000024802a0d7778000e080031d007d8480d84105fc0040528bac000608011ab135f90807e1cb5c40014080004308a91c8288,
  0xb3637000900527d000e008004eb01e7708048080010f011120819e0800eb74f178c80240832bfd00094c805e08001e70124e0800e0804937000b3c80481e530c003c1d2d9c001c62958c003c0802cad00051c80360815a0f000f60808413d1d8006c09bb80008408011f51963f8800e0801fbb00e41c80a6080044508004cf004d11000608024bb00fa8c80260802da900d258802213ec84000c029d3c00a43019dc00480fa064016008817c02300481f4007e0800dd500707880b403fe000100080017f0dec0080ea0c822c007a080153d00f2088018082853500012880240373c0000a1c44540066080026b815fa0801203000c002a6095b80002085598100007c81f20800fd1094180800608086090092fc802e0800a670090788006345e04001e080038b018e70800c080202702dd38801e06933c00e63496f004b0080f8d1001df080ba05692c001e,
  0x80177706c99080420804ecd00461480b6080036d05b820801608009f500e3ac80900337ec00020c8ff000727b769c0076062dc000c0080016f0b6dc08194031eb800fa08006d90199a48254082845900005c80060800a8b0100908004080026b4ae8a88012082e01b0000cc80260800611018538801c0ad4c0000c3474480026080006d09d18c80726a77680034080babf00021080721114ec005a080307d00076880de080089b337c1480960811a130020d0805008004bd005d70800408008410040f8801a0980bc00120813847000bb080c40801549001f988056020b3400340800269059e2c8002080105100ff708010080327503813080680801475008080800a0814ae9002604803828931c001c08005031042a480b032f3140046080023b027e888056147ecc005e0800d130b5d708074080007f080099b020ff9008a83070402ac08006a10cd87c80a2080102b002df8801c082899d00072080780ea0900030,
  0x89a93f0000208088080089f05d45080729b6a3c011408059ed0118bc80da37a3900016080025f08002cf0086dd00a802bb3c032a1e45c0002439d3680114080058100da1080a40a3c48009c051d70000408bf89d0000188014080071f029560807e0e62640010080006104ceb480140305fc0048233204003405f19c003208048550061008072102f14004808009716b03b4800408012310ad3dc8038080156b01a504808a04b800023472bf98001208002b32021b4800a080b6390001e0800c035f88000208059db0005e4806c081f99f00074c808808006d3002b2c8024080205f15a35c8042080080505091081160800737027e6c828e4046a8001e0a80140058043e54000805ef94001608002a50277e08014305f98003c080187d03368081c006e400003c080017508003df0321790006d37a6c003c080085d31d67c8006769c38000e08044ad0117148046,
  0x803167006df881140c02d00078080011b01dbe081b206e864002a10000e9092338800a080b17f00783c803c591c6c000e01d98000120958ecd00001c801208093950009388028080023b007878801208017c924dcbc803202b5e00018062b70001c08117f70036d8807a08000a324f30480340800dff39b07c801a70ece802826d66dc0390089a8dd00001c803a10b510004e080033dcdac1c800830e7340010080d15d000174800e080614b0019a8801608001cd1693ec801e03c780008a08001eb03a6d4803c081005d00041480240807ebb00072c80c21687e8003caeccd000dc7649280072043a04003808c0a9d000094805a62d7d000780800acf001a0080060800b4763afac801c07aff40026080698300023080460ed60c000ecb4b78000a0485dc009c0801b2500111c802a0801951020fb880b608012c12467948024081216d00026c8016be5c780074,
  0x801d7101d4c08018080178d01a0708038080812f0155e0803472871800c6069744004e0bb230008607aeb40034080a28b0001ec8012080035b23d918803c2056800002080504700911c80f434080c01a6304288040808054eb00380880160800d2d008484801208003010ab13881160a8c14001c01f41c0060080021d00e37c807e38da38001201a79c001a08006df258ad080d209307c001e22dc90004c0800e9b4ab2a8803e0800a612807b480a80818cc500035c802208002099ca5488006080079f00c8dc803e080413b009020800a08000c1013794802419ec0c0018828d14007a2148e000e2080076d247f5c805a93cd08008a27fb1c002c6a954400b21c0f9801b20802ea30019c481c8a4205401440d9c64001008000b52d2cc480303b2f8c002a080486d040b7880180801f4b001008804e0808927001e548006065070003c,
  0x80ff2b000300805c040bc8002808004bd2a8e38802c08093ef0072a080040896b80054080097775c0908024084050d000198803c0805b01020550800c08001510fee98804a8aeb5400540806b050177ac804008001d30df19480029a1d88004c01a040006e11033c00220863563000120801808032f302a51082ea080655f0003a48006080005308000c119e0b1001604689c00242acb3400024616a800664365bc00160856981000060801a068aec0016080001d080020965cdc1002008001b7008180802802d1b0003003c1b0000c082270500010882160ad814034408004d56c9b3c801008025f709faec80120801933000cc0806e0803d85003134800c031cf4009002a8840028080056508005a7007d1d0038080094f066e54800c0807faf0153bc804e0805d4f00bab880c00a1392b00000880b40813d330038f0807802cda00010080023381d5c0802a62eb0c003608007d3355080802cc1af680034,
  0x80021d01683c80b403c74400500351c4000c95fcd4002a0800397478940800a080f9fd0009e4804e0eab1000740800e2f00cfb880400f1578006008006f76c3d98806808146e9002938800c080083306eb008060080038b3f5d4080220860b0b0001ec804448a8d4002a08031b10090a080040800641018468800e3aceac002478e2ac001806f1f40034080011503471c805a9e6898002c0800b3f00715081ea802f74028408fdcf300001c80640800515030a14806002ad7400420800a7b125bf8800eb3d5ec00344e67a4000e02d5a800360804a570003dc8010081cbe300176480b00815f3d0002bc80660216d002080801f0f084240800c46e9180054080001708000835418010056106f84015a08000432068e08036145464001805d3b4002a0800c910015908080100e10001e08000e902f1ec800c0800a99004024831839837401920a4d12f0000088004,
  0x81ae9d0000d8803c378210006001bb70022a0a39f400360a0f40b000010804c0817735001668801e01fe6c0030080059300423c800208043930226a8801ed40a7c00d8c090040082912af801580800f0b002c08804e083b4010001e4801605e7d00030080007f0356d08002100002b487034809a08002e3058f6880900860d4f000048802a080609d0003e48134081b4400423fe1f800d608037c90182948048080061f003864800e134920007c08061e1000b5880780800089080074b024fd9002a08841a900011481d40504fc005c4f087c004e062b48001c7f43100012025be400720800c4100553880800800d8b0039f880ae47e5c4007cd1db7c00c25655b0006c2e8bc8003c0837c9f000140803c08001a3313be8800c3d4fb00064080b465008658802409ab600140da7e2001724be09400de146400016a0800c5f00acb481fc,
  0x8003fb00ddcc805808003970048fc802a080554f0039308030124d100098080353b00046080b808028db005d90805601ad740130080048b0123b4808c021ca4005a0801eef007e8880e40801a69000c1080ee0809b9f00021c802a08002f91fba2080140a1f78005808063b300ccd8803617e9bc022208002690107e88032057044003a080353300054080140834343000058805e08004eb11b79480c0081fb5f001314800608003370656d08014080107b005fc8803008002c517b528804031ba6803687a9df80004080ac15001170801a8227f4002412839c000a4228e000080ff4f0001e8ddb1c003408029030c06fc800808001d3070fcc805404048c006007873c000a0485a000200807a6900172080e80ce0700350080095f002cb081020800527004004808e088950003e08080030002ec807e23957800041124d0000645519c007a08000df061fd08004,
  0x80022d03e17c807008ac6db00003c800e2e06400076082d81d00095480660800e8751acc885068778dc0012022ac80010080e65300040880800803f8002405c2d0004208006bb013fac8012080055d12c15880645b9e0000a803efd000c21196a4007e01aef00066081ac4700130480460894bb900001880380805d67000548804c0804a3900ce70804254e3f400780812bbd001f2c806e01e28000160800bfb004adc8060080028309cce4800208021350219d08016d4355c007e855ac80014090fcf900004081140803daf00c5d8804e082d41b0002a4853408007ed0126a480b4d508b40006756160001c08002f500ce28803c0801c73004e90805c2b32e800582f35f800185a9738002604955c000a07f1e8000c08000f108001e7026be1004808002811597b0801208000a702850c80740800e950022048022080d6a5000c00800c080094300970881ca08029bf00a5ec8030,
  0x8000ad13ff3880020803ca7023fcc8028080010d080015b24c3e5004e08078250018d8811c08183bb001030800a08002930283bc8018080524b0007748018799f44009811b2a401f8c4a4d4011a080222b03ac2883ae0801c33006a9c800a052a88006008035ef04cfc8803e03e29c000a45cc48007808009350d6998800801f9d800100800653085d8880260800e2f0033c4801608146cf0001b080060800bf50bba94800c0808acb013a04806008005c9002ab4804808f73c00506d612c000a0800de569eda88036080143b007f148024080008910dc0480868a6e7800360805209005dec80dc174c5400420802615023e2080180ad130003e08117310001cc808408005b3003cd4802a0801ef700e97880d056a228003c02c280003e0801a6b00658c80220800a9f4715408018081f415000150800c0800337080041900a0f902120800e2767b41c801cb6241c00320800bb901a6788034080010d00f810800608000a36bf6ac8044,
  0x85f1170000b880f00803d370616d885220772940010024f3c0002080d04b00023080ee4e999c00600e76fc001a08002a5442b4080126095a4002808358210001d4801a080099b002908804069da28002408001c916e4b0807ebff34c0032080c3950009108004ce4a08005a08024790039cc807408001af0129bc805a08071c3000758800c082f213000200805a0ca31c005808038dd00dc14802a08002ef0ce898801a0874ed900002c810630004801440809581000180810e080135d0018fc803808002830a42f480e408027b300088c804628c020014c080144d0072888076080303b00177c806e0d70c00022080240b0adbbc80d40812d0d0000ec809c080052f14d41c80be08001f700c4e0800e5d7b5c00a01dbdf400081cdf3c002802544c00600808c1d000204804a2e24f0003c0801b59007ac8800c081a73b002200806008001c9080031300fdc100120802f290094b4803408000170c0e04801e,
  0x5ea000010080044f010b6080a404e148000608080db00058480183915c400105ab10c005c09400cf000014805808ebca900002481281e1424003608007090105e8832a0800463008b0480c408ae64009e080016701d90080280802a9d00db90801a111efc00044b9b7c0024080745d0002ac807808169c002a22945801ca5c28c4000408042b50151d48020330fd400061a77000016080238f00180c803e0803f67009bd8805e0801f4b00f3e48066080a11b002c10800c08002e799d0f88062080047f004aec81c00a400401460802f0900d268802203140400500801d7b00091c804207e2800040080008b08000fb034e0100182a4a1000840800d2b0206b8805a048f84000e081dfd10000f8802208002ab04794c803e0b28080024080b15b00a0f0807202de8c009415eb7400740db0ac00100804289008dfc80780802a5f0026c4800e0800aab169a30803c,
  0x13eb50033c08017d500f9388004080c92f000b108024085bae3000078800c0873b1f000090804205208c003c080739300aa04800c080028d011bd4800c0d0f8c0030080098f03e2ec806c080005908002930b1dd501a008019c7007f3c80583fb814001a38ee58002208001fd015b4c801a08000df136e70800408005fb0029e8803c0800071080009d066ff1005002e1f000340800c9d007cc8803c082106d000510801a08000d3029464804e11372000060806571005c0c801029430c00320d63d0031e0dbcbc002e0293b8002cb10220002209090c1000024803c08ccdc02e408012731d3f0c802a08006ad00d8c8800408011e7005100806006ffc00032164a7400c40800a310ea2f481a608bafd90000988064080013313bfc08006080c46100225c80780800aa90016a4800c025b84002008001b108004d5016f0d003402007c006e0821a8d000088806a08008cb04b83480980800f470198dc8052080635f0165008080,
  0x80040f249e9c807c0af5cc0006080ac610001e08014080055700390880223101f400542d71dc000e4423d0000c024398001e080e0e300022c80460802ba3059c70806c0803fad0096488020be7608002240140c00240812d2d001c44801e08000c10e67f0804e080b37700732c803e080b7d3004778802e08001f30192e4802a3cbd18000608208210007ec806008001fd00b22c80ae0a59c000a40808c27003898803a080003508001511ac55d005a08011fb00ef10819a028fb400fcafedac0196081cdc30000a88228080076d53cf28818833da48000a096b30700000c803c06969c003c08006110058748008081188d000c1c80460889d710000788002174cdc001c9833ac009e08049450006808040782700001e26337c00260957b7d000028806c0cdd60002a40ba3c007829cd7c005e0814ad90008a080440800a313ba48880828ce014007a081f1f90000e08288,
  0x8138430022a48036080036d044f28807408024c5014950809a082824f000084804208000350800359085ff9005447283000982a1840004e04d1f401740809d3d00094c83520245b8007a0803ad5000574802e0803ba5000408808408000df7eb1c0811c08004a30078e8805e058e240048068fc4001408003fd03b6b4804e0825bd3000e98800a080b443001e848006081446700013880061c401c00120dc818006e2a0604004802f774004e0b7220001e1e469402208c964c025a1475900126080048b00df6480e80802029051fcc80320840d95000050801e0820947000604802a080029308002cf005f61002a0806f17009e44802208013ed0031f88024ca2000003c2f2d28005a040bfc000608004c71679e8802601d80c008e0800d2d012de080c20831a2d00010c802801be64001203f738008a080067f00459c8048081077d0041f480626cf70003720800d7939023c833c,
  0x8006070ab06880a07654f8001e6aa87400320800071037d988018080269f001678802e180000d61821c801e059b50002602b504000430e31c00265833100012072e2c002e0806e170033f080380800805022420806c0810d9b000548801008000c108001010238090068083ead1000148801e080017f43ba948016080004fa668f080a8089aaff000060818808002d7073690843210e374008808822c700003c805c0a7ac4004c8f310c008408002f5488ba480300872b210000e480843b5ca40012080019100b3b8800ccc43e0007a080096bd05acc801c080003b080015d16524d000e080399101971880420bf324008208005030168f0802c372628000407c7700006080031301efe4801a08330e3000550800a0800257053afc804a4034480040860c88000c998310004a08068870006d4800417364c000e08314030004b8801c0801dc508c280807808004cd004290800c10fbd8002a,
  0x8009ad01aaa8804e0801aad002694802608003d70074e0800a0803c85008bec802c0801f4b007054809a08007e119c7408020080cc0d007580804810000e314bc90806c046f28001660b7b400027d9228003c0801f390032908028080010704026080a410a2580150339f08000601f1bc001c807f5400480801a5103ef1c806208e7d130000208316080e7170007a48074226c3c001e08010af0010108060082b79500023080460800241052224801e6601980080b9b2380010080bbf7000138810814407800600423a8008a080025729714480800801999001c0c804e3cbff800a0b8006800ba22c05c009e0801025004d78803a0501cc015208001512a8ce080c0080004f08000a30d1f61003408023c50158b8807a03b8f400d0021144025a0800449c62b30815a034e5400f8038a34027a1f9f08003c08008515552a0802608077cf008624801c03f1bc0002,
  0x8000479b0fe8802a08039bb02bd34803608002a1035b9880320802a83000d7c80f40fc03c010e0523e00002081eeff0000948022031668002c0803b8904ae4080161d27c40078080078b01c1dc80144c6e1400040432b4001808003e500903c800c3320dc00180e9904007a04535800b83232f801161978ac017e06c330001808000e91a814080060800e8f2e79dc802c0bfa50d00000480a008026d50add0c80380800a9300433481726275580122081e09700065c832e08004a9010b18800208008dd241094801c085ae5700006c80020b47a80022164d840092080229f071480803410000433891d880805db0d80034080009508001cf025b910012080003d2f95a4806608010f3003540804438df38004e08033a10025cc80040803095017eec804209b8500038080302300a66080760802b6d00390c806e02ac0800120800bfb00bc0c8084194864021408003ad00597c801e,
  0x8f7fc000201c7000058082afaf0001b08042081af5f000594801a080848b012098801e08064f90154b48258057a6c00d008f3ac00180803d7302a90c8024040a94004878155400021bce00000c3d58a80004080b327002520805a6f6924000608003970086a0804401a73800821642a4004ead7bb8001209fe48700000c800606a8a8006281f4f40034082d24500081c800e082f7b300008080a2082487b000dac800a04a26800ea089f4cd0000e480060800185020f58802a01cca4001404a744002a081979b0000f8800a86ad140006038ec8000e0635e4000a2198e8017a0391ec002a08000530626a081e66e9c0401a60868ad70000388012037a8c002232d8a0003c0801949148698800e0800e8710c66480fc080017f02ae5481da57aa6000820800fe9004be4805605ba90001811b9c0001c,
  0x1f52000121e25e4003476d01c00122f2dd0009608002bd535764800c080008b128afc80440805449029c0c805413618c004e08012b50d26a08042080032b5471d480f02067f402200801d6900465c8008085306f000154801c08002930131c4802a0800a8b08a66080180816403000630804202108400549afd4c004205b680007201b4bc0080b74eec025e077fe0012435bc6800020235f400160804be3000c7880aa07bf9401140800577005bf480280800ae74a6d84805c12dc7c00100fdbcc000608098f9009dc8800827fe08009408001cf90fd8080021a3f14001c5789c40158080332b005f5480580802a65001b3c80267afcd8007008004b100820883c2278be4010208003f500ccd0801c08001511bb0e8805c080020b01cf40804c34f8d80002080165500701c802808c212b00003c802008387010000f4802e02a2b8005a,
  0x9631c00300805a010069f4804e080082701e6e0801607ec9c00623b939000641515a80054044940005407fd88000607cfbc00322edab8002e08001155cd8ac801401dd94008e08114c50010f8800c0804de100057080240806ccb0038b88018080074f09a188800608004c7028bcc806c01c4ac000c081b1210001a4800e0801a87014ba080460c52440012b637f0004e08000df03f00c80c2045490029a0c847400960816a5f000230800a100002940239c80686352fc00963280a0001c62d618004e080a52900056480e608002cf1c86808022080114701fe0c81f213d7480014080109d001b50801e080401b0106c480785941dc00600bddc4001008029d5001ddc809e08046c7001dc8803a080062383acfc80440800b9900747480220804505000b8880240cb22000d81cff50019e080bc8f000e7c8344b937440006080010101c8e080c0,
  0x800503007314803cac632c03f008000a30b43e481280370ac003ac09678001408000e308002570b23c1001e1a6bc4003c01b2a400de080026508ccb0802808001fd00c6008056080010d053b4c801209b4ab9000010804608007cd04a36480560800d0f3fca18800a047d0c002603584800600274d8004801f888001c0803209004770801ab2b094009a080006515d7888048080281302bdb880f01eb2980162cfd2cc00ea080089b0056a081f80800a39357ab082e208002ab009f9c800e11fe100030080283f0006d08034081a2db000468804a080079f002024806a0802ce90730e0803208005cb034d848018090d35900001c805408183b9000134802a08001a300d7b08028ac08c00006275de4001496e344001c0a2874300000c8002080020b00893080309ca9d0000609870400ba081cde700023080585bd1c001d004a4e000240474580252080083f00b614800c,
  0x305ffc0028080068500279c805a0801d95030b8880960c0abc013408007c9002d2c8006080009713a968802e080040704e8048012080009d06ec88809c0333c0003802d5f0000a6d72d4004831254c006608008414a0520800808007610907f0808a0800d3f00251c803c07e5cc0022080028702c70080540524e800a40c36b006280809d9f00e64080660535d4002608006070e1db880221f70640096194028000c206220004e05417400080286cc000c08017e9002f8480123a01d8003c0811269001cc0801c0a099800e60800cb50030f480960800757005150800c5f9d58000c08004a30032e0801008b38270000c0802c052bf800a608003a1051d44805c08db5db0000148058080a03f0084b4801a51fa000100d67400005c0809c2b00069880280802275002598808c0346a000120803aa506836c8034087bc3d00006c804e14c8c8005a,
  0x80340f001138808408007f7008b1080be12fffc000e0802ce1014338800a087e251000024806c21dbb403a40826e6900009480ee08002391db9c88042080fcfb00048c801826d7bc00081cb074002208171f5000de080367a7c9c00380bf74400286d398c0032051250015aa4c16c010471c99c001cae378c007809626dd00000c800e08074ab0033b080420801a6b097e348022037ae8001a08005abca265c812608026830e9d8881f06080b8002a95aa74005449461c009014fdb4005a0800b93003a38800c022380000818cf50004808003a91730e0800c0fcad8001c1aadb0005c0800647b32718800607292c0004080507700041481820c754000a2081378d0008fc833608000bf0256f0802e084c10900042c806e072278001608001bb064dac8026080a1c3000160802e03bae4003c02d774001a130f88001e,
  0x801297000cc080247104a800080807c69009a48803408002ab0fb400804808005cb035a30800208003f108007e10045dd00baa19fc800b20835d7100018c800e6cc0e8004225280c020a080a7650051e0852847581000a2080d6bd002f8c802a1b4be8007c0800d011dd90080360c8a0c001e080831b00235880120803ec50024cc807a0805c4b009940801008000c1026b208048506c70003008600a700009080060811b150001bc803208001eb1812408058082d8b7000090801232e86c0036080246b061980808c19feb8000a1a48dc003c0808e750071f4805083909c000403c1ec000c08010930365c4801e080022d01a22080145ab15800040307b000d2627f6c006e080007f039d10804e13b03400160ed708001e036c84004e080396b027ed0802008000830720d0801815d8e0001008001a301e900800e08332ad000094808401d11400e8080341b0108fc801a,
  0xb06744004e0873b5f0000888024080504703595080060805db90219ac8022084c3f90001808024be5048009e080183b1ab7fc800a0811093000a68807e080480b0038ac8018862ac4000c08038990045548032080dc9f0019c08004301188001a05ebd4003a08065530045f0802008017cb00c05080180801a4d005260802808010c10be3b0806008004fd002d3080320b13d405fa0800377137ae88010082848003c0801e2b0023a0800e080a9b1001d14800a0a83300006080222b0047048026089f5b700003880640999f00048080121f17cdc0800c048f18002a0804e8b00471c809c8ac744000221d4a8002e0809d2d00504c803c080040700414c800c080003d08000a72e99ed0080086ef40060080312d00082c80048cf1e4007208001b16c3600800208025bd0115c4802e100003b0a06e08032067b4c0034080363503912c813e0800a61224598802a01ccec007408012b5001ef480220803611000fa8800c,
  0x80c27d001304802802733c004413428400100800a970090e480324009d0000a080c55f001ee480420800fb308740880320802dd3000814800406d0a40006081178b0038a08078081b983000150801408006d30cd658800a08006fd005d3c807e08002510125e8800e0801159004514808a08040b1000428808a0800407019744827401acc4001853670c005c08041210046fc805408004b1003e3c802808050c90005f4803e080102b4b49708144080234500627881a208001eb02c7fc81ca08005e700785080f45fda38001202b8840012080401b002760802c020258000a080630d00339c80560805a85008f488096344c5c00220224b8009008000d3299598803e080e68d002e048066423f50000c1c09d8006c08006fd00518080060ca4d400280801e0b05a75c80360801a6b1310b8803e080a11b00061c8040080d28b00395481b20831ac30000688258d6abb8025008001e700c048806e0c4bdc003c,
  0x80028128385480800371ec00362b42c0001c09b02800ae0c3cfc001a080595d004088802a0810cd300556c80309294c4001c08059030018e480cc01dc1c00500805c75001b7c803a08000c1041be0805405026800920802363002c7484e0602dd40084033af4004608006c50b9dc0803c191478002a0d30d4003209611000700803d79061a10806808004fd161060802808001bb10ef30803c14e9f800d2082d7ab000144803e025eb8001e080e66f0038cc801c0800f6b0016d4800c1e1644001809d4ac003c0b1cb4000e01b568001608054df000384804e0800dc703bca0800cc9c4f8002c6d6210005a08596510000bc8088068e5c008a02d0a800de0800e2701f3ec833e08000b308002570ef421023e08014b1007efc80680904d7700004c800c025bd400760976b0000608003770052ec802c019d2400f00801b4f00c7e48060,
  0x17b6dc00042b217400602d272400320800d8d058d6880780adb88002208002ef01dbec80243221ac002c579ae40244080003d0702e480740801dc509a844802a08337330001108088041580003602a3540012080003d1a04f0804808cd9b7000060802a0800b1bbc3d84808c1c4194007208005db03eed0801e08006f100412c80a646a538009608aac2d000054812c11d17402c40af9bc003e04e4000018080166d00f2f0815408027b300190881d601b7cc00600aa09c007c08016c30013a480245055cc0026080b633006eb08006082e1ab00014c802408043b5002354800a02a408002c097168500001080163f177c0012080136901c32080200800df30ebfa080486aaa10002808001c90c8d008050cc51e0006608022e1014d44822005927401dc02c2b40058080011508002f9094b5500260809ea10019a080702add400030080276d0925e0805a,
  0x80181d079a94809002f064001a02a6b8008208038e1000864804e08020c501fd288104080c8dd004070803447d22801b8077168009a0800167080017b020c650018081e54700009c817408003a90366e4802c08028310052ac804c0809c2300017480060b1030000811770000060800419145d74811408008151525fc8262080031319e0d8800e080067f0112dc802e0800f59000ff080022f74540042238cd800960883fb700004c81802a0ebc000a080a46900bda8806c0803853002c10806808014450035e08210081b1b500010080f00821c470000e0804608000a322821c801208003a113623080a80805fa10034e0800c080083f0543a8800208054610007648010053f7c000c0836c35000474802608008f902db80802e08028ed00474c801e7bca3800541185c000180522f0003c0800a631c18688008382b880244025800004a734edc004613242000a808018131fe150801e08012730c4f5c8080,
  0x801885001098803202996c0012818cf0002e080aa3500b0dc8018022b6c001e0800449004c9880320baceb300000481500804e85000d9481501e05cc00420cce200016178e0c00268641d8001c08005d543f4708092081fac9000c148004080a295002f34805c08000ef7b352c8126031040001c3b03b8002008011a102d218805a080041b3cf01c80400800ae5250f1480c0021da40018083907f00051c80f80b21b400e2039f9001943120f8001c080184d0024908012024f0c007809696c007210dfb8013e0801a1703384c82ba080df09006358804224274c00180907b400520807f3d00627080440800067080027726055900720819f3f00021480d8bb7714002e06d1e80008b4ca88007660677400500800de70025e480369539b0000a080016f3fe0c480420275880014080002f080044309b5f1002a0800bcb01a47480a6032f100042,
  0x4b120004e0a2aeab00000c8066080127911f9e880bc0800c5b28538082bc08057770007c8812212f95c00ca34f2900036039d7400020800b9b00d0c080180804ab100103080046682380098ba2908006c0800be900e68080e20804e67003abc80d2d43ce800fe0804205006a3c80ba493b680028080a31f001908802608116b90001dc8042081a2510003288040c444a80050043ef8001c080002908000f117f7f100480800f4f0059a0807e588f840036080024ba2fe5880c60800d3d00164483560801e49002f008018164fb00024080738100299880420801051039a1c8096081490f00188880be3eb14c002a189bb800b60802d1d000d9c8018080ecf30011248082057ee80038080092b1e4cd8804c1723200008080025116f57080823340ec00c808001370109e480f40800e9b299e14804208001b701c290806005c1f0005604c2ac001608274d500037880a204eccc02ee,
  0x8010b12b17cc80080803e1d04340c800a195cd800b40809bf900bbb08068080468d0108e080240485d8002801aad8007e082824d00087c801e0a2ff0001208002ab0b76e48006599d60001409fcc8003408063c10011d0800208032b300ce9c8052178f080036080189d003d44805c588e3c00220a3c80007e08070e500182480480813e6d00023480e404be4c00ea072e8800b0718ce801c62caa5c023608004270e65008018080094d001f108042019e74003021a0e4001008001c9080020b009925002408009fd0057e480080742240018084f7c002a0e0570001c1385e800800800599510bf8804601d8440014a2e02c02527c35a0010c42cb58008c08086a7001e70801c080049d004d58803005443800025a05b4002a02ccc0000c280b88002207992c000c08000a703af5c80022918680034,
  0x4c4480010080657d000438804e1fa48400d208018350307f8805c0800a4900e74083c408034bb013d2880060813c7f00021c803c07d67c00a41f810c0010080102b1e56f48138080161300b9f4800208789a90000b880060807393002c7480220817e450000d880540eade0006008054fd0007e08012837b9400440806d3f00026c807c08092ad000a2c8014046e5c001211bc90001cc612180014080064700e510801c1830d8004808001332fd9d8805008006117b7618807c091ab9500003080c208026150009dc801e30c6100006085100500007c80640802c590095dc805a1d8ea8004408014210f6520800a0650c4002408003d79c9c9c80480801e4f0050dc802c0808957000b5c810c09ad7b700000c80980652cc01c8080007103a0fc84bc08042550006348066084e44f0000408010080007f05d2a0800e23d5e4002e082d1330000788054080004731e300801e04964400080e044c001c,
  0x1affc006408036bb00422480b608003b3123400807c450918010e080359902ea1c8008668434001e0803e630007a0803a7a2a4c000211d6c800280814ea5000198800c080325d0053408060096f00000e3296fc003606d048002208e993300006c803208054e9000670802a08023ef0e206c801c591b1c001402fd3400302e65bc00be08002390d0d4080e0080051135b48081363cb244018e081fbfb000dd883580801e250349f8800208aa84003c08008c370ff9480340dcac4003808014b1068044809608004a9224ab88040b9f238003c08038570064b08038080033764dd20804607ca7c00320f6d700042089c4e700001c80283e040c000818fd3400a0080006b0800097026a9d00200883c1d00004c805e0fc63000fc080020ba49a4880020806d27000284810208017ff0034d0801208001b108004fd01f8350088160dac00bc0800a670064ac805204b6000014,
  0x8f1d8000c080121d2d76b0801a0801bd7013304806404ce5400c00801271356e5c80ae08015cd001a88834408002cf21fbb0800a08003df02699480540422c400320bfe9000280b8fe0004a030d4c00ea080020b010e58801003ff7800422a83940014129b44000a33fcd8001808230d10002288014082a61f000980805a40252400460816439002c4080180837ba10001b080120800373119d24802c0806e150002ec803001aeac008a080a7290017208040083537d0000608014080f9250027688040080e791000a6880d4080079da75df080c60807b8b00334c823a1e7150018001d7b0000a0827ccb0009e4803013257c00020800e35002618805816ae6800300833df30003d8841017309800400800b037980488030031308005c08000fb08007790123d1003c7e06b80006081a4c1000304804c14958c000808002a11173148016262248002632054c009c,
  0x801b91009aa08046081474004e080075700d3f880620802c09000fdc8156081e305000638808a023f14008e2f46d800300802ce30128b8801208006bb004674806e08004c708008330031a9007c4b018000140845c47000248805a0812961000ca480580805c3902d384809805fa74008a08004e1013b50809008183110004d0803c0801d4b00c6b880a00815ffb00010881220800883019f24801c5c5cd4046a08001910181e8801608001d308001df05ced5001e10db20002408007790ab018808c0813f07000140800c08042c500036880340801069000fc080440bc308002e35eb6c001e01b36000720801a7b0011348020208e04001208b3da7000038802e2dc894009c08033790012cc80786c8fdc00180800f67035484801e08039910031c8802c033fb00070515c10005602b62400280806f9d00ea9c801203aef0005c080cae5000898802a797d44009c1703b400060802a550317c0831c,
  0x80065b756bc0811e519a7400060807b7100e178805a1c91ac007a08022670021b0803a08001a30a18ec821c6438cc022a080091d006b90822c0216d800440800eed5e045080ba0800cf701351c80c60805d79000530804c023dd800180efe380020081d429000308804c3156f0004808000df055ec0801a07a2ac002e8e1f10003c0800e8f002748803c0800089327840800e0803661000d048022026a6000148e395800b40803d1f008f30810c0d18080002453014003c0b8ffc05d498cd9c007e08007c3045948803ea99f94006a0837531000048802c447e90000c885c880006683e7c004608001e78cb2c0802626c68c00720802069006bf08028047dc0000208007790025b4800a080406101735880240376e0001462c578000c08088430041e0800601a0bc0016080065301d718802c08023a701f750800608132cd00044c8072,
  0x6b6fd400480807aed0002a480a80800b473d28a482741411d4001e0802f45008c40801e08009a923df3c80680c5b9db00000480280595bc001a081e2bd000d30803c0ada2730000088046081cac3000ffc815808043af002194805a080146f001648801608000499183b4801e0800d4f00b8e080182e35f00002097edc003a08087b300a30880a20800a49005604803c080017b2c577c8020080d9f100022c801608025d9042e10802c08e01e9000038824010b5d8035a0807e7d0002b480520800cfb01b1e080b0080008902120080580801ddb0f95d0800c080011b08004eb0172c9001408046390005f08022d56d8c001e080018d06dad0809c080b70d007a5880660c6e040060080f0ad0002ac80181a2224001208000833a2e8880080807115000368802a08002510653ec801c0821451001254806008054710086048038075b5c0012080017f04f418808e083ad8d0000b4801208f628002435a6000006040f74003e0803aa50003c8809c,
  0x51c80005208166850003cc803c3dd514000608018b907bb88804e08000c7055f2c802a06c7c8001408007e100514082d43a2288000e2f6fbc0070472fd4002c18fadc001009ad1c00200816a15000184802e2f38c800560803cf7000484801e2c9320004c080184321d7e880ae0805ddd0010d48012209958005a5af2ac035408004bd03b12480147131040036091e399000038803403b970004a0800a6300e28480220800a7b06d008805004a1b8001808035c3001178805a0801c2d000afc8078080f257003c34805208101bf00264080309098a001040800bdd0140a8801cb634600032094e94005e0202800090262c2000501054c001aa29b56403760800d0300168080540800269042588803090bbf800246be4d0004808001cf02616080123b7e04001a080247f00210880060694c4002208000df300378801a,
  0x801aff03601c800c08055f300f5cc80f6147ee0000c17b95800120800e21003a84800a08038990011d0802008004c10193d080ee0803bad01edd48002bb2190000c080008908000a3536a29006c7b8240001c08029a7007698813a0eb5bc006c0800dd5002b1c802808006550154d480c00800859b4293480ce01bad000580800be103de608146081e04d0000bc8040bcb1f4002a046140004808003a9052e30801a0d8884005e10ac40001a080d48d000b7480a2029c98006c9eba500040c0651000c803766000420806f11002b9480060d5c1000940815c1f000a08809e080011508001371219ad004801ab3400645e9c2c02b406a68400c40c28bc00120800047301c8080060800f5b1c2c548006084abdb0000788020cb082803000818a7b000c08814e0800a1331a214802c081b4750001dc8036080082914f8a880d8054f58004603e4e4007256cbc80014,
  0x808c8900034c8018b617c40094080065b26028c809008004a308005d10035dd002c0812aaf0003a4803c0812fcd000814803408007bb0034448032080094f02a968803c080001f080007f57cb01007001eba001680800239dbee508012086ff250000b4807a08002d704cf5880300800419431ea880841f25f0001208007cf00436c80a808009490018dc803408617a70000b483a224315001ca957dfc000a0299e8000e082af4d00090480580811b6f0001a4803e08037f1016640803c08038050137a88012080b6ed009e0c80222032e0006cc61e18006208d6940058099953100000c800c08001cd0112ec8002048bc8002a0802ec300383c800608060bf003ea880400850e4b000378807408044bf000730808408006b902c578807e0f730c013008d4f3b00006c80ba0800cb90c4458806e08011fb0425b48046081e1f300015080020801367001d9c80585216f401aa08f462700004882c4084e3830000608078bc46f000c00800b030479108026,
  0x8000d35d28e8805a0801709260ffc80126af2e0000c1719e8003408029870073e080380808b210004708010080112d0d4bb080063de5dc000e26eb8800180800137080035b02fe49001808010c93bab68801e024674000c08284b90000ec801208cd62b00007080ac0801b83013c9880cc0816baf000120802010fae0000c080fb4d00018880709ec77800366e4624007208008bd019b78804201e84c002c0800313008a04802abf2d08003c08104cb000f1080fa080004f0ad06483e40808a6d00eb8c8050026d04001204039000240800ffb2711d8803c0ebe500064183e88000e080224f001574806008002870097b4808a053b48007008000c70fb6e8801208000c123244c80021ec9d00006277ff40004335274007408016f705fd3480304017ec005408dfdc001602be00006008000894c89c0801e020a6c002a082d059000b70802608065b9000604806c,
  0x80d55900174c8014080175d0056d480580801df500264c80781d823c000208342310001788118093b2f900001880620cbc440082bf7270005614035400a652ea08009c0800125080025903ab61019e07f9740030080ecdd0002c480f008032590006e4805055401400060800b11020a68800408088eb0001b0810e659c64028a0802b6f002a4080460800b6f002784800208038ff00223080b808013ff0027c0805a080051100c38480142d088c001e03da78000c054970002a1d816c001c21f69c00081dcd44004008009fd10f08c8020085a7ab00005c803a0802089001ec08002080013908006a1010275001c08000c50800337028225004408053db010d74807837ef4c001c081d3c30001ec801a39e7a000240800acf2d1018801607f1dc005cbe9504003a0801565126480803887c7300088081ccb10009008216080010d00e2148060048b1c01f208017d5006f30846808052bb0041a08014,
  0x803e23000e04803c3cb49c001e08013f3064a40802413afe8003608008dd00af2c80420800517614028802c2a8a70000408004b1012c188012cde9fc0030b63d3c006e080005908003050e1bc90034080d7090001e0803e0808c47001dfc805851afa400ea041e200038136870003a0800e8713bc9c80180800f67005cdc802a08015250040f8800608000c508334c80da080134f08f758807c78dec0005cb57fa800400eb638034e57863400120802da1004338803c081619b000150806c08000679725e88014083fb1d000050801c053568003608000c10aa9ac80aa0802ab900b138800c08058550047c080b8082dae70003308002083ed6500017c805a29948800120804ccd012574805ecaf90800da0dc67c01b0026e540070080074b4b2cac81220800101080015b044e01000408024290013c88086080adf5000e148024b10e8c0018080020b6f095c8030368cec0012b57210002e,
  0x80e76b000e6c80660a8bd3900000881f208988405f8080166f001e3c80542e1304000e43e080000c28ad98001c3654900084080013905476880444e862000160803dc100297c800c10a10c002616d0f00034bb21f8002a7f8444000e01b4e8001608006f70026ac805c1f4c8c000c08006bb06c2bc801c082e0670008c480425e2a8000aebab66400061e049800140bcd50001e080492b000e8480240800fb50c36bc803a080034704c2a880f2051a4c00e203fcf0009e0801565004db4811ab72e60049e06198400240801dc500160c80060a74b0003601cb5c00a6081a42b000c78800602cb14001408000fb01a3ec80365f6728002e08000670c1494802a14f8c80096081a80d0012548002bec70800400800265169128800602f514003c080150b00951c804e0805a5b004698800815a388003a,
  0x80468b0003a0802e08048590043a4819e0807eb90001f880a808007eb0c0288805008242ab000398805e08004a9003b34801a080739f00093880b8080058108005e70032b9000e0226fc000410a18400420bfaf0000e0803cc700657480062974e80036bc42bc001c02835c009e940178002a20000073477a4c05801d6ac0032080008908002690749e1002a081201700015480360802029001ee0801e08002a10192ec804c0801cf3016044803208001f30094488142081ec9100090c85760801723000e888086080cedd000734805e0800a63049170803e0804e6700076c8004080049d00372c8092929438001e08022e5116624805404648c0022080007f13ba20801e04ae140056027c58001e090943b00002c800a0814a2b0002e880bc0805c330008f08034124ba800185f1a980014b19530000c0800fd34f7248801808000c52162a8800408156610002a0800e08016450085c48058021d2c008a08000ef08004a301b001000e,
  0x807b19000a14805a0800949003a988044acb9b0001008000950800175036871001808738bf0001808072081418300059480800801db70008fc800c02adac001c08007c3db810c802c08001f749ee74801099cdd4008604dcc8001c080047f04e3f0802a080902500176480800802a55001f6480b41203c403ae08166af0001a8805808107c3001fc88150080007f04e918808c08004e100b0f081560808b0d0045c4805a08067450011308046086b0fb00003c8054d92f5400060801cb7005eb0801e08000a308004090488dd006861aadc000a0a743000560d05d400c0817354006408000a7080010d5917a5005001f3e400a8043ef400be080f6890000f08036038ebc002608013ff017bb8801008005b3011448804a080010100e76484de08092870029e880182f7e58000c05538000386330d0002a05780c00642304b4001208041b7047310805c080025902390880060800977005cb48016080a2c50018608020,
  0x80018d080028d091b6d000869f2ec00fc0a9bac01d202c6a0000c080015b0492488032080697100230c803412561c0086080611b019210836008088ed007e10801218f40c00182fac04003c08d995700001c805e0800773039a3880780f98b8000e055afc002a0b1e38000a5e4544001e0800293188d188012081506500018c80420800fe900273080240800c61006f48802408005fb00c300805a20c31c00540832bb500093c80420529e00020274d20002408004271a6908805208070ff00a79480ea08000430d93e080ba1f4dfc00d401dfa400be03b77802361f13fc021608008ad1c1f50804208008330aeddc80a208012c11e78c880583c9528003c080042503ba00801a905f5c004208005ad02f4b8803603409c001208009fd0038a880460801d890b1bdc80bc08012bf001ff4802289d390004e080539f01d604807a095fe9f0000208004033fd80066,
  0x80b8210030e483aa0803af300057880ac04d73000240800dd5774ee8801e08013870019ec80d2080004306b9588066080018500f99c8008080560f00d40c801e0805245011330800408b9080014164960002a08008e105464c803a358cf8001408001cd06a2108030384b9000be08f071500003c80360819c130002b880d28867dc000e0b3ea8007e0537c4006a0804111042c48821604a94c0056080306700dac0800c01b51800520806a3700485480da077270007e042a1c001609de180062763d8c003615839800be0807a230072b480d2080138b0033a88002085f7910000ac801845ffdc00480800b5d009a9c800a0cb700001408002b340c1a8808a08006bb018794804227dc40000a0800463016524805608018b30075808064068cb800c2080963100679c804c080497302d5dc805008068d7003a8480b20836e5f0000488050399238003c0800ab5007180815a,
  0xaa028001e235bcc00027dda78000c7da02000100ca80000487372500042081b91900051c81e60b976001da0898d710000248068080563f02b004800a0806a91010bd8801a08542dd0000ac8048079e8c0028081b1cd001b6c804808028bd03fb64803c08058ff00eacc803ca1720403180f5bec00685f8114002808003370047ac802c9c698c000608006176e50408040033e400024082b2470001f8800e30fd0c000c0805e31004e8c80360800737002078805408009710982d08070080357b0005d0804a084c52f000284800c03832400b4748c0400a008001f7099264825a035d9800c01667480058579858000208040b70007b4801c0800b0300534c801401f51c00100803fcd000d4480020800199dae0d08004080230b0b6dd8803008011a522d4d88008080201d0a5ed880367a3554020208b679d00001880b0080007f04c688803008015b516d3388136,
  0x800ab504fc4c802847450400200801147015a4c8010100000d3602f4804e07d13000b4080332b0878588002080fa2100010481540803f6700684c802ace3598000808006650756e8807809da08008e1f0e9c010a0995f80196080314300069c819e080050b1bbb50804875c060008a08000f13ab1d4801a0803f5f0025b880d00619f803082e69e8007e08008dd0094248058aa6afc003201a128000c084fab30001008030081bddf0002e0800a053484007a080062b1993b88012080058f008f9c80a0081bf2f00041480f8080037103cf648072068aa00042081b87700008c80de03e720001084a50000420801231054144803c15acec000e517fb8002209066c007808003974c1334808a080015b080028d091e6100080a261000467a2a1c003e080008b0800623043919001e080033b00c45480640892bbd0000b4803c08535e500003c80c018195c004207b5280048,
  0x388c8000802910800540821e8d000160800a83dfcc00300826f0f00042c83f8080490d004d548036080204d00a270801e0813d150032a48046081fe3b0000a88012080eedf000b04800218b9e000700800b8d0832808114a7b368001ed64fac01a62208100006078ff400520822f490005a08008989b1000ea61b2e400c60b0770000a080003d363594804a0491f8005e080846501035c8066080076132e380800e54ef8c004608041bf031bd88024080016f01bd5080e4b69958001e05322c00ce0800a8502ef1080a81daca005b208046df02650c805a8e48d80040080082939b238802608227330000d4804608066f5003bd0801408160970000f8801010000353733988018505e180020045418000a0800277005f7c8038c62104003a381480000c08029a1001d88800c08006470090f0804e385b6c000e08053ff000d2880409e63b8000e,
  0x80dfb5001654807e0801051069500802a087ca7d00002c802a084b5270003288018196fa8005448f880002e08017a5005694803c03b0f4001808023830163ec8038083d3af0000748018234b6c004ed77440004686856c001405030c001608bfe000260800e5732170c80be082c7c100034880bc0d64e0002224ae84001a0fcd880006501944004008091130001bc8054065ae4003e0801afb00308880041a7150002006cd9000160800dd500476481b00800191080026500a0a504b008007eb003a8c8120084a5c00200b9cfc0054035a6400061e42b0002e080011946a58c80f802394400520800047129c60802c08002bd01cc4880180801c191560b880061bd90c005425030400066073280012080664100112c80a61a03e80002048c4c00120800cb9014a40807008005cf03af20800805c750002a3a456c0052,
  0x8006171fe060804e3b8f8c00020800059268480800608079010093bc80641e425400680826e9d0004f48058080a22f0003548078167dcc006608019cf0dcbf0801a67e634002a0b558800a60460a400660800101082d7080305c63d000c80800fd31e59e080880800db7006b7080080802e5b098240800608ef92700004480163b2d88009642ad4c001e03b6a0005a0804bb300e5ec818e01d69000c4c550c800a808002a50b29988030080a7ed00043880c801c318016c080099b0062d0800808003a176b760807e0803fad015de4807e8d2a2800ba25b7dc0016082a335000a08804e0800af10ce07c8030080026908c52c802a08000c78a6df880fc01aac0003e10ad34001e0879ecb000068800a0fbcdc002c0800b9b0aa6ec80d20802443012128809ab67624010408021af005ef4801c0800dc9009ccc801223736000b4080049300c6d8800cdb8b200572,
  0x946ec011008128cf00014c807008021d7004af480120800049080010106c00100740501580070042108001222bd2c00c2031fd000d2080bbf90009d4801008609970000fc801803bf94001e0877e00006080d4e1000114801a080ec29000220801e08003014d6f6c800a0800cb3007a1080182be2a00006080158300627c80b408004271a535c8026080005910f7e0802e080023b011d248006082dc9b000198800e05f254009a08399f10000488038331d4801f001b01801500800fb553086880fc08032750009c08014158a98017808005db3c25c880380804dcf0055d88060061af8003408000e51521f0801208002873fc924804a0800067032cd8802808005c9009dc8804408035bf007700801c10000710e4a98802a0802c2f015ad48014080855d0002548012080220f0012e880180801bd10753f8806a08000c52d6e648090080161b26321480680803497000a8480660800b6500b6a8829401cac0000c080006d08001156ddd590304,
  0x800cb501187c8078080448f001574839ccb812400244f7b0c00c4080041b02ed04804e05a9000006080895100456c805a0eb2c00038080052f12b410803008293a50006708258808340012008001072e568080340258d800740432d00018080276d000b0080160219cc00120800337008970800c080044f88d0e880240803749001ef080c008006790d7bb081f408de38008e0813b0b0000e4807e08070f900d4d08018083297b0002a08164371428006c51e300000a0827e9900060c80142f6b94009c0807bb30026ec808208009a37487e8802401b6c0004e0802b69008dfc801e04ea080002083e3390005b4800417dda4000608002cf039b708012c456fc000c97b33c00360800abd001d58804a17e40c0072081ad31000470806408010af41f92880140800295384f40812a0250bc009e0a1c90002e080065b0165b480868b6df80390cfb5e80082,
  0x870b400e0081cf5d00016c8004290dfc00b608011e7001db080b80804c73002e2080620804679046fac818c08060530098b48016080fa970002588048518058000c08040250012f0801a080e915000adc801e080010f6bb480807808312dd0000508028080b23f0012c0801e0801675009f9c80128600a0002a080021d03e364805c029e7c014208001850326d081a4024858003804c1a8010c083f3af000180803c0802b3f00079880422ceecc0014022b740072102c38007808010a5002b88802e37131c0062a49b780028236c58032a08136fd0000fc80200806d9300217c80223743400054080d0bd004cf88038080c1810013b88010080135700ae488014080141b160e2080060800137011d64803a0812487000a208014038a5800060859c5f00002c800608002f512e4e0801e080bb0900017c804808018d700aebc800608006f1008ee8802208066b5003894801490539c001209bed80012,
  0xc9f654014002a59c00a20800593012f7080de021934008a030020005805be300066083b08f00003c80720801723039d80804e1a451c004e23638800d408083cb0016a0810cd5f138016a0c9094023a08008dd00cf40800602306c000ab4a4a0006008002e304b72080120825055000d14801a0800d8d214f18800a0800527203f1c804208e5c9900003080180800167009fc0800c953508008a080895700066c806608011f5034788804e0dba2c00380c437c00181a60fc00c004aa4c0066085ceaf0000408178110c7000ce08002950c8a4480220532b00018080011b475440817008001a501586080223add8400b408007f701704c8014082338f00092c80400836a5d0002048002080044f006ba8807c0814075001410807832dc6000a401bfc8007c08023dd0416a081100a964000ae08250db00034c81f00801639000eac800e0334480052,
  0x8099530011e882960800c5f04b88480120800851012f8880240800e2f001000801804ad70002e080899500216c801a0804e79000dc080040800f290068e8837a6aba34000a4c15b0000635e47c000eba97d8001802b10800160a7e2c003208186d1000118801c08013d5091710800e08002c5b51104805a08033a10083c0801c080da0f0014288012080061100696c8032ca1f8000ae0804a8f0041fc80e2080b855000ba08282080005933183c8026080074f003a90802a0800647201f34800408008dd0176948074151cc4002a0804807003218800cbe2d600006237ecc000a17124002fa081857d000ffc8012084dc69000078802cae8c90006a22f3bc0026093cf0f000010802808284590007e08002082faf700026c8012026e2800060203a400ae100013900b6b0800c0915c090000288016088432b00006c802003da7400d20800d2b006cb88006cc397c006c0f50a40028,
  0x84eb2d000038805208005cf00c60c80020676a0001c0803df300a758800e0ca75c00284f04c400060801d350af050800c0ae64800088dbfa8001c0363f0009203718c001e0206500018389bc0002a080010703a7b48084080aefd006e6c824a0800e6b068490801808003a92b91a08002081686d001904803608033eb0010308034080f9cd0005288014bb44a0000a99cb0400a808015410c4cec806008008211110cc82b20800a3939010882ba14ea2c001e0800fd90052e880120800d6914e484801c429dec0014024ab400062528d800040820c450001b080960802717007ca480ec080124702fdf4810808009ad01ea9c818008059030006bc801008063c100540c800e0801c8b03878080246827380022080c24d002fac808a0800e574781a08030084d6a10001808002166f0c0016026e50002a08035bf00045c804e0774600074b6484801f6080003b101724817a,
  0x8000a37a857880260800bdd00172480ba0ebd38000a080335f00f234800808022ed0a45dc80064349380090080365900995880300a4e48008a135d4c0036080006d08000c503a2b9010e06c76c01fc080064101d93480080e792c000a0804205001f80800c081ee800800cdfe800040451e0007a08000c70538ac8004081842b0001d4800608008f50593b88054bea670003e0800e09011fbc80fa0800cbb2504408248080521f015df08226035ea4003c080078d003f9c807e0800aa92b33b080320800a7b003aac8064080028d05bfa480620968000006081d6f900023c801208061cd00043080a207c34c0018308ecc00280a81d4003c50a8c4009608d7dcb000048803e0800be106edd4808a067aa800040801837018f30802626569c001c08005cb100ee4801a10f19800640701d0010e08950f900006c82a60801c4b0381d8818e080007108000e9046a3d02b60806b87001f20802c,
  0x81473d0000f0809602180400f2080c065001480803c08011d10033f880a21d4f040154814ca4007e0f9ba00030080257308964080ce080133704c73c809408128d500270c8060080006b18804c80867817500030b135f00012080153d1bd46c8028080003508000836d074d00547cfb240012080a6e7001950808001fc3001f0080101f0291f081fa0badc401f808139eb00016c801c0814b4b0019ec8038080bf8900055c80100804d81006bac801acfa670005208001f311bdac8060080d20d000174808c080021d01d11c802402449c003a0800cb31d4498806e05275c000a3c3fd8008a080060d0420cc803008006c52f4e948054057e940032093cf800be0801c730705fc80120307c8012009eb980192062bec014408608bd00006c80da0802543002428800601ddc4003408a9e4011080132c000c7be564007c02d57c010e1c753800c0,
  0x811fff001ab8804408003e505df8081140810a8f000188801c0d5c60007a08009f500d01c80101c7334005c08003b3043bf4804601f2d8006002cb68000608520c00cc0c52d4000e01e298000a0806c77011dcc807e080017b00bc58800e510fd4010e032300002a88bb44001023fab4003e13abd00058080006b5762a0802c1f14380010c62898003e080037708c32480de458c500094080064900a54886ba0804b85006204809c080184d00549c806c08017b91a8f2c8056727fe800180310a800280805cd7002688803e08006fb039b0c80301dc92c001808004930052ac80240c161c004208002f5037d008006076b74002808000df170034802c021754003a082688d000a3880060803055000cb4804268bd58000e0803aa9033fac8088860f04014008002090b4fec805e05b260004205ed0400a40d1d640142,
  0x800679008b5c807a0805999000358801809e52800cc08029e3000c10802e655d1c003ec59888002a4af1d4001608009ef016068808a080010f015a44801208008db01da60801208009a9c9fb4c80540801ca5001bcc80420802d890093f0801808054350047a080b612da6c01020d3c10004ea9cb94007c080574d02e65c81a0552bd400be080cedd000d208126080008305261481e00988ebb00000c80626832f00046aaabc4002608001bb0f8e58803a03d65c003c0802a9700d17c8036080033b06dfe0801a10f564000446d94c0020081068d0047e4815a1d7090001201b3e4002001a02c001c0800b9b00dcd480b6106d78014408013f900a4e080125503cc00a62fd63000140e91c8003c01c3f0002a0821d8d00008c801c033744001e0800bb90068e8807a080597b01eab48384081d30b0007e48052080115f014f5880060876dfb0000cc802a,
  0x8e19f700002c80060851a3300008880360832d950002cc804818ae4c00ea080872b004d3880d804c498002815fac800722fd0540054baeb5c006605268000620d3b34001007608c01fa100007f0910b8807c08027af068e50806808009eb013220800c08016330618f8804208003353804648016080748002401d730000c02e6080062410464007e065a88012a0800269033ec480c01ed17c00c60800119017bf88050562bb8025e094c7b900001c80720800283196ef8801c08003cb0097e080620800d213da4ec8048080055d0221b4800a037fc8000c1120e0004408008210e2b08811a08010c92f7304817a080035904f330804e465dc4000c08004094ea444803a3d7bc8000c08787000541a6ef8003608036d100075c8020080026924aa2c805e08544df000060804e0807f1900096c80121388a00230080003510e28082760800199313e048034,
  0x8036f700494c801e026978006a05c3dc001e0803761004b788012822d4400180807a5f005b8c80140b587c006a329478003e68b06400a0080158300111c802c028304007208942001080800209007150828008053ff0367b0805c0800761002428804c63a740001208016f90e5764801e528060005c0aa39801300558a80204080004968cf4081e812a0d0001e0c7b7c00600d38140010087740b0000b4807a1b66e0001008207cd0000c08020080004f5edf80805a06a0040028041e74002a082abe9000288804e08003e504086c82600800a8b08c20c80040838a9100024c8002080abbb001c40809a0802b13003114800e0d2ad0001e2842fc00a0ad17bc017a08002090b220080120801949064e0c801e08044bf00a0e0801e0825fc001808130b70000fc807a733b4000240859659000028805a024e3c003a03cdb0000e,
  0x84cbef0002f080a831d000000a5b4e14001222b7f80026137aac00404f2c24004e08002bd01b8a08044195218002839247800428e1bd4000e0a37d8000a080096b005bbc81fe16c548008c08000e3080039703b5c10024030aa8009a06735c013201fb6000447687a8001c1bc7e000080fc790010e08001c14b18bc815008001e74f4ddc81620bf6b001ae097e6c001a0800517008800802801df70005a031884006008010bb07b5ac800c97b6e400080246440066883318001608f1cbd00002480ce0801fe700118081560800c95004b2c8076080501d000708804e0819eeb001cbc8006080229f006b4080060804e0b008a848002037c700070282ff000302653b0012807f96000a008005810959a0802423e578007203126c003632d0d80242080a18700779c80c00800c4106ab748048,
  0x22e3c006049ecfc018c080121f05424c8068038c9c02140a9524004e1583400020080017501b08080180800a8b044e108006080035f00481c800c08231230000a480060801915003da080220801b73127e3c807e02bfe0009c0357a8001e080c371004e9c80060800cb30aa0a0803e0802077007b64805204104000b408007ed00c04881b80802a6500d028808a03d51c009408074e10010a480860497e00022080010f0132fc8066109d7001260805297001fec83380825c4b00016c8004d23bdc00264fd800001c0806b8003c0802b33025ef0801a0802197005b9c802e2d9240008c0803599000488802814386800ae0e07e4002408007c3062994805c085b03d00002c803008018c700418c816008a290100006c8078080346d02a4ec8048080910300d68c807e080012501716080f83c5cb000ae1f493c00fc5fd1e4007e08000df08001610195a1005a34ad14028e,
  0x454b0c0032b25050009a5928b404a6080009d037970808230e46c001e080a75900561080440801d69190988805a07851400180801bef00089c804c080062300666c800208059ff005518800c02c8f00010434a900140084aee1000050802808004c10032a08014250dc8001608014e705046c80c608077cf00ce40803603662400388b485400120533c000340800a13027df8809e0800cb900755c80840800337021a34800a057300000e18447400940802479014c4c824603cab0001808003d7170d00804801a6d0019238e58400140c4e0400240f2b4c001e9132e0000c22c92800900802ccf0079e8801801eb480054470b7001902c607001ac080042d168988801208035bf008f54806a621120006809e96a7000010802a080577d0098e4801808089630005cc800a0806673006be8805a0d4b74001a0821cbb000f508052,
  0x800449011fdc803e01e670001012b970005c0800fad012a2880700803a31001458809008032f9000be883d4080452b00743080061ce6c4004e2ae4f80024209f6000160592a400120800dbd005df080560248bc00120800c2f51f100801e5ab6a4001c08229c10000b4806e0374b000341bb5f801200800e350e84b880e40800f1711ab408056a9d8ac00120811d0d000f108070080decd00045080240800f5900ff78826c08049e1001c7082100abd70001e08030c700313480780809cbf00569c803c68c61401260804e000c60800097890bfc809a080080f07afa08006bda164001e084b64d000168804e0802e25000f6c802a080009501867880020806a67002c8c802e0b305800180b7a68002a080128f0ef7e4801a0808bf7000af080480844f770004c0804810ebf000dc14800800440fa0300172072f84002608006df003d40801e0361640058,
  0x80013700da2881be092b18b00001480285ffdfc00fc0dc914000208028df0277f080a608002579c27b480261e735800100349f80042080c2d5001af4807a080128f00a0c0804e08000890b96cc801808b4d5500002c80240802a5f01246c803402ce4400300800cb9005424805c08fe6dd00001c8124080021d00cd4480800816d2700016c800c08002390e67ec80100800d6901e3fc806c08642e500023480327f47d0004c0800ac1637e18808c08020690082c08118061050008028bdf004120a2e25d00000c80bc080202700f8ec80f6080831b000568801e082106700013c800457c1a40002aa5c40001c337c08001208e79bf00003c800e0817df1000908800a0800af1001ca48032099405f000010802206906c001e0800047270570803604f374005c080009d08003b90516a5000408006f774eecc805c0800f4f032c4481ae03b79000f8080006d08002390274a100063fd124008208097c3005a308012080083312e7fc80f0,
  0xcda70009e08001d306520c800c07865c000a06b448000c08e470007e0802c0f022d94846e0805f630004c88008078b38008808013d900b7188090573dc800320804a6b0009448028064fec000673966800200800a57661a988078080031d16f6e8801e0800dc7134714807c08037df04ff5c80140479540006075440004808422c3000310800608000673561448018060164002e0800577005808803231bf4c00720800f4d3d6570806613ce4400282713ec01d002ea8401cc76fefc001e01dac00078080010d0392d080020804043000b2c80040802ba307fcd480420804b6d02ea4080122bb69c010e080158300c000809008005650239a0809644d1ec015002424c00067eec88001a080485900385480120800a81252590805408001510d076880060809f8900412c8024090ba400400800de7035b14805c073514002ac1ca4803b8,
  0x808ab30004cc800a0800dab0f19e0801e01d6340026079748007008002e70278b8802608020e3034cc480460800fad0094208044d6be68001008000470583c88008080045d00486880641af0a0000c0802a550734b8800e080006707b81480c4d643ac00ce1d3c38000a080e16100182480082b5dac00acc66ccc002c0801b731f3e8c80b40397e40010080050903348c80fcae5d0c01741b183c015250fa0801603992580086080085900700c802e08008290026408090530d60005408000c10800133081829005a08006cd005f4c800208002e719504080060801ce101403c8016c7a418003c080022d080031d034651000c0800d2102f2c88038080035f08006a100525900520800067025194806203e1200030080119b15b240802202cd5400f20889cb90000e880240802f57078190809608016390123f48036396ad8004e039494005808000d3080017f0f5f650078080d43b0040ec8020115ab40046,
  0x80565d0059b8802401b5a0000c0326b8000e0801949002d4480420803daf0003e8801e08066b5000c9480045e0e3c0032254bc000220800949156eac8006083c33100009080261a5354005208001613a2c0080a4576dd800420801a2313616c80d8428a740066022a6801fc08028670012c0828408003130068a8800a0805491019df480860802419013048807c080010f0312608002094617300001c8028080116f00333c80600801aad0061448066080146b237540802a279d5c004408053ef028b74804c0acd94002c03ea7c00168541d8000ece473c000a0800ae502f5c880020dae94001208086d1006f708066606e5402260800067038b088008040d68005e080040f00858c8020079ae4001e0801fa5001390802408000ad0339c88022861084008a1806900056335f44032a08211b10000b082820802f0b00466480400800925005f04800608375c10005a080b6,
  0x2077b0001491173800be207f5400380805db9029ccc805e3ec3a004440800097080029301dfb9003008016ed0abf78807e080bc3b00018c8042080472901c2a880262ff96c001c08014750e8d6480c60800313124cf880420800259080033d00d70500244661940032148138004608001670800191054895000808006df0028ac80fa0800cb302d8b88002a904fc0018080051554a15c80185f6404002201c08000e60800d8b015b848016080e9830010f880084394f800a208004a90160cc8004082c1590009cc80420801b2f00094880060800359087b04800e080187f0bb2808010080004908004a30475e100f220688400c008113dd00016c80060608b000cc111d5801b408403002dc08003b300937880ce802a9c01f801f63c0046080014b080041b01c561002a081199b002f34804a08002dd016a3880a609feeb300000c8018080e5570000fc80062caa500024080644f000348806e267f8c001208011a51c63788040,
  0x5d854000a08000c708001370dad9100260812f05002554800c023b7c00280800295015edc80141000067201e6c801e0801d890b2318802201e3cc006008000713b8c74804803f1d40066301758004e02a8c400080802807000c448036064cc0002e02bd040078080041900ede48030080094d01d3ac8236080023b06eea8822e08062510147f480dc022eb4002a0800e4b008c40802408017330251e8806e0803a3100c274801ebc2d20003c0802ecd0291f8804608000534c476c80020806943000ec8802e0819cdb000144802a08001eb015978801205a0cc001e0800db7126fa880181236780030080017b080026b00bdd9002a080521b003e3480420800a3d0017a0800e25d65c005208022310025e0806257ea8c010c08000e304ea5c802a080008b08007eb01f411003e081d1e300037480044d2a640014356b9c0040080bc4100777c80080f67fc0076072b58000e5f8564008e082827d0000908030,
  0x8166a500071880760b0f34000c6438b40050abd4b4006008007f70d3b1c80400812d9d000a44806c1b327c00840b5ca4000808003f508563c800a080026b02c340806604aa0c00aa0611e000640800e21001b4880365d22d4000e019a90011ad01a5c015008007c9005f3c80521c9ea8003808042b500a778800a1c746c001e032148002c0800935001e40806008035bd017300800a09b349100000c804808000c10174e4802a023418003230eadc000a089fe45000090802408007ed25f06880060bffdc008c08b24c00280800b29010a1c8006152688006809b9613000008801c0801a23001440801a084ab3300007c80160801541004ce080180801afb016650809c0e8b48000c08007bb0b9e20812c2160a8003c1edcb0038029af700312057fdc002e0303900020081f6ed0000d080dc359a1800d4487db00006,
  0x171cf00020080032b004850802e25c0ec005448a1dc001e0801fe7008b50800e032444002863743400020800bb9001b80808a08020fb0b6914808e05a0f0003203193400c008014d50030c484bc0801de101348c804c5cb9bc0026188dd0002436ca28001c080ac570029108008080008b1af180806c080110b043a9881c202a7940004080f137000954800c0800e9b0c6a14802c11ec940028080085300423c800c340b0c006614ba28003e08001370863fc802e08000950230a0800c0812c95000dc880200803457010528809404b0600006442434006e196fe8006a1000017677484c02c08004a901297c80409b471400420808df7000948802a0801327003ad4802c08008adb456b4809a05c0b8002a080132d031d1c8062080024b0288b0800c0345f800706a28e8002013bf5800404398a8023c0800d69001ae083960307540006,
  0x184f300058080015ba145a0801e0812eb100191480320801c73015040804ed507cc001820f3cc001609d33800ec080fd97000550801e080353b0007e480be08001a3af9218804808001c1013668805a0807b8b00e10c814c080303b00e42c817a08032c9090068804808043e700143880180869c3100003880524dc7540066b7e2f800e4080008908001af0310b1400e3ab2e4006a041a0000180311d00128080247d02d28082a0080028103f140805a48143c006c327f940028080c22f00021c800c080068500282c801405312c000c080085f1ba4e480420800161010c48800405dd8000ae0b9afc00d831c7dc03086e88a4000a08002a1b43cf0801e080012511db7c804435a5e4005a0800a97036a2880340858fff0002d080aa0802b27003bec803a094fe370000188006080078b87177c805a0849ba7000048802608de22300001c80c4a5086401d03cc554000a019fe00078,
  0x3215f4000c081a21900041480a20806ee30003a8811c0807d9f010d80809a080007f06294c80c00800d812dee14800e05e7500112080035b0a2e34800202e288001c0229b0005a080131902058c800c08080e100615c823405e26c00980812373000334804e351950015408191e100013882b408018df06a0408016088dfaf00006c80065d646800c08e30c8000808108c70045688006118114003050f7dc012c08005952266e4803a08004e100474080020800c61286e7c8010085e0c0036080010f0b87d080123e6dcc002a497568001407499000960fddfc00660801b9d008e7883582946180020080c455000da8801c0c855000540801ead016e4880c6085770d0002c4806c080017501953c8062801da0002a026b9c00340979bc1000024802608013eb05bb0880040c597000ea0838aa700009c82ee080036d0a7d608042041f7c000e034ac00018,
  0x8070870005f08004080016f0142c88026084536d00046c80347e34a401823aacf001e40802383000dc88146023fb4010808074b701002480460800e7504f8c0803608145cf00098482820802beb00fc3080080214400006229c84002208bfca1000090801408036f7015f08804208018c7013f348040083738d00005480140813265000d7c8016022dd0005401b858003609000c001a049268009c4503d0000c080136d0063e8806408001cd063b7082180809d31000860805405222800160740c4005a080721901342880084be4c8001c1ca7f00026086acdf0000bc80460800355019ab8806e08003fd14b12c811207585801040800b8d0022d0812057521001c04c6590007a32aa6400fc080017f00a904803428c2fc00060381300008037400002e08000ef080041901ad5500327f9fc0007803c5b0007c080009517a6a8803856e978006a,
  0xd43b80084081047b0049b080a80805219000600801ea703c4001e1b9b280020095a58002408001f306e500801c0800f07067e78800c65469000e0080e75300029080880488a0000c55873800060805c4d000d2c802a08004d5145cf8800e08059ed0012dc801008003fd1630148032080010f056f688004080029300c9c080300896a00066094526d0000248012042570002a080bc830004d480ae0800139121d4084da058b9c040e0ab5d0003e10fdec0036080152521d448803634abb400100800e352ba5ec804208210850003488002085eecd0000a4800c080044501afec805a06b5e8001c811e300012080be8d00254480020ae6c03000008806a080085d00852c807e08000971359a8800809b6f8003c08045050056508048052d600028164f1000600800419009c908032049804001e08007e183941080a20e8f24000c08019c7138a04800a08003470323408128,
  0x80368b003e648092081382300067080e2083d0c900003c80840856cad00020480da297430021a1981bc00020805e9f007cd8807c080008b080009750cac1007208004cd8d2fdc807e0810073003ba083300805c0b019c80802008032b7005cc0806c0868a80078ba7e0800340813d0b00015080060879675000024800e080189d00f698803c08015430011b0801e10222c0024915e3c0016080020b05d8408044147b1800360e7e6c0006080fb8f0013c0805e08009f700405c8048199c44005608001914e4418801652beac00ce53330002641e6f68021002c91800360b1164006608024d700ae2080f008000ef0800397068f010040080060d159480807e0a7327100000c8026080517100104880a20864c43000134807c47a5ac000c081b08900012c8012080269b0039c080540800dd30277f8801205f67c00549dd21400b4081a1b900159c803c080154101c4f48054080f8ab0004d4800608016d30031c88030,
  0x202e00024080028d080045d0137b90026080457d00089c8252080266f0a8358802aa007740004c617dc0086109e40003a1a1c9c007a080745d000ef8814208024a1006b6480560801bd10600b880220800a8169afbc803c0801915115d3480120818d310000a880120f1284005a0555f000140d54580064053e80005408010fd3072d8809611307c000e276850011408bef6f00005884e6081405d0004fc80a24214180052080038b928f5c803e08e70800102896c8000c080063d00ba008024080022302b008805a080023902dedc8056080503f031a98804e080085300a55c80100800683b01624801a08014d5003568800433a920006653d57c00304184ac006e0a0ce31000008805403bff00046a44564002003c29c003a080303700b550801e200a3c00269ccdb8008208006b9007314800c080108716fe24801208032590036d880320803ea10006048058,
  0x80abaf00039c80360833cc7000060805c08001f7571c2880287b973800a2026814001e0801835001c38806208068630002bc801255009000f04fa9b000160ce34c00f00800e5900210c80620800a8501984080ba9f1cb401f202e08800e408625730000a0803608d471d00005c80d60800df308cbf8830c458370002409dae8001e6625a4006201b36800161467b400c80800eef15d6cc801e9c5050000601e58c000a08003ad0096f0800c18dbd8003241ab8400160800fd3013908804a080055db8f42480fa5b81e00050024ec00016032c9400f20a1060500001081ba0809cd70021b480061af310002008468470003108006080006503bf4480f60df6280022083617f0001148032080004f0f4eb08010019cb00056080051708007ed00314d00340800cbb29358c800208034810007b88100080086900598881ac08003716319c081ea080059346c80c8006,
  0x1118fc002e080103f000d98800c109ec00048081ddfb0001b0801210afc4007aa1c4880028058c98000e89d40400360801edd000a408024301b880042080136d04d23c806c08133bd002254801c0800aab004164803604a328000e037b4c00280adff400d40800acf0155cc805a9c3970005431fe8800e408015d7003f4084800683c001080c371000a608000659e5a1c8012080007104fbc0800c0805597002088801e0806ac100044480382166640046080004908000670368d1000208012fd00234480880800d6900327c805a03c738002c0259f00016080036d006bf480422936a0000e175a44000a07e7b000120805c390002c480ce2a32b0001608003b3005a3c801e0800c2f0063d8804a080028301f64c80c4084428b000384803e044e90014237a54400560809e8f00c0808004080ec6f000be8803606d4c4003608001190976e0802a,
  0xd1f31c004803ac44002a98c7f00062036d04014808000350945848068080046994a8e480040801c8b000a2c803c0b709c00420490c801080800ed50639d881880800aed27e27883ae0801e6d0ec884802810b66c0014080163d05d9ec802a080085d00c1a0807c0804307002388803609bd12300000c8042bc61480002116bc4002a0888ee90000e080060b6174002e08039ef00b2f8805608003a908008ad0043e500788db8dc004008002ab23874c800608003291477b080320c781c001c026fc400180800de7429fcc80380298640046be7cb8000e03fa54009c2b1674001008000bf98e9a48036527b68002c0c67d000dc08004fd0032b8829424a8f0035a0801979021cb480cc0802ea3000d2c8054080010100f5f48050082ece500004c80180801ae300235c803c12344c002a0800d810cef6080061ddfbc0076057b88000e01ef44000c,
  0x8003051394288024067e300008080dded001c4080f00800ae7003e2080180801dd7002650806a063e7c025485216400a6080116f1d93b8806802d148002408000e9371d10808408020c5000808809c13cfd000240801aa7000f688006427a84001c2c0c94001e080cdbb0006a8800cb2d4f0005002d4100052080019910c65c800608040a904c6208054055ab8008c0bdf20001e08014e701a9e480760807d4d000bb880360e6e44000e08012d1014ad0807001a6d00174080264b0432a88026a572ec00728601b8000401d430006608005fb00990c80500800295313db4802824f1bc0102080e3230005d08318d2780002f6764b9c000a0800043080026b061e01001a5829340006080092500d0c080040800623532ae8801401b1100012036ff4003c08001250800257010295004e4a670800360322cc001808181f10005e480226884280102,
  0x800119080013d082fa50006080a17d0002d08120029cd0007a080539900440c800c958f7c002a080e2ab0022908018080002b3bd20080b8080b56f0008d08092579c2c007208176030001a8829a01a4c4012c58dbcc024608115eb0036b0805808001cf08002690168c1003e55cbac001c01a9c4002c0305cc002e09be98000e0800407080042700b6ed00280800df3022ecc80ce0dbc50006a08001f336fe648006c97e30001202f5a4000608029ab0008408026b43dfc002a0800241009f20800408d6b59000018802a0221640014565d7400580800a1f0037a4803608f100003032b860003604476c0042081141f003b10801e0648fc004e2fd8b800501343d8001608000ad08001eb17109d007208016bd01726880d208053ff00950480f0080daf500126c801e0802d89004278809e26114c00760800cb905eec0806c080002b053e6881740800083468480815c080008902536880d8,
  0x685814004608000ad53a1f8801e0490ec02162cd1e003120859de30000848032266e580010080096b0180a88032032b940030047cbc004608080410110b880d808015d706d9f8807802f47800b0114c5800120801b650626b4801c0801f7500fa14804a080ff2f000188800a080051b139ecc804aaf3330004c0563e800b40848d0012c080127100664880081ed7680006124654003c0253fc001803d76c00881f5b7c001a045bb00030080074f110590806c755f08001208001df01613c807815cea4008808002f90a2cfc80c2080065307c9d0828c66feb800a4081afc5000350803a0800509003d74801e08005cf2121c08020476d80011208003590052ec811a08002bd0075a880080800c11a3f8988046d19c940014080059301456c80060d9208001201c9b4003c08001eb00d39c80249d7564004208040430021d0800a,
  0x80f4c3000174802a08007610033908012080006d2901b4802a08031db02ce98800208047bf00838c8046080402501f848804856c05800bca2196000243e6eb8004c019f80000608005cf1d112c800c0809b9f000d7480300802d4d00056481b247b4f800be0806c65013df480b406b25c001a080d685000c80803a0802383001764803e0800059080052903d4f1003a65471403f60862509000270808a080021d006d74803e9fc820000c0800313004be880540800779035360800a0e84c400d43908b400840819fd30005e4800c080151700227c8004097aac004218334800900800de701459880600800db70ae1688056080252700fcbc80e45ed56400160801c4b070a588002080933b0055948024080014b07393480c00802b4b00968c80cc08082f900023c801007623c0020081828300045480063357c8000aa37f3400563872d8008a080310900329c802e0802ba5057f18800e080a8fd001a148024,
  0x8002e704b16880080800185014c48801807e3f80034b5221000240800c830b3da8805408000a303e040803c1874b80030080184900229880920b6f24018a43c5300260080094d00a690801c1ea638001e456c0c00f6081bd7b0010b0802408070c7000348802c081409300101080f00867e310000d0800a080bce10043ec81d008009ef001ce480720592a8004e0801d1b0fea4c803c08011a100b194801c42be4400600800d4f0017f4801808008dd0066848020080008b0341fc80220800b9b0023e880260669c400828e3278030e0815a5500029c800602224000220800b11002994804a6eed68007c047d9000141832f802ee0811a3d001c7c800a08000f10301c88038048b1800c0080b82b0003e8804e138244001608001eb08002810122a1006e1dc6bc0018035e54004e069ea800426ba05c005a2e1fc0003405782800120808cf300105c8078,
  0x1f25d4001e0e8d50003c08c154f000028800a08000a71103dc8036085948300028880380288e800040806593000cc080380800db72354b0800c080041b018de8800c08017a5001160802276d334001402e3540004080362302db64806e0802ccf0146f08012080594501e154800c080399b00b92c801e0804bad012f28807e15ffc400280889aa9000054800e1302500114083664300021884380803d3f013a0881f0080bb6d0005b8801a08005270049ac803408002a50097148020b5871c006c0800de56896cc80120802b130107208028080ec7b004830802a08798bb0000fc80420801d39007e78801e0800b2d46effc80d8850f8c00140411bc005e228948005408074a7003000802410396800362f706c004e080094318a0b08018080040f01ea8080740803ebd04e3b8805408000a708000ad03adb10040080015b02d5d0801e12c534009008000c75175cc82a803418c00300800be100152c80186bb654002e,
  0x80026900e760827608036d100831c832002dd9400306b687c0012080015108ae50804c09a95a900001880269ecaec003a080fc370009d880540800119282630801a080afbb0001f4804602b6b0000808006470221e08034080015d0156a880660571bc006c6b33ac003c0801fa5002454800c051a8c000208d800004e26e67c001209c2c0001c4cf788002c67b71000760800dd31fb594809e09258800240981400054081b82f001168803c8c3720000a3369fc004a4e2948008a080298f036b148072080d0bd00188081b408a7dbf0000788008b9f5180004080003b045900802a495d8c00145d87a4001c01ccbc0062065ab8058608036bb00f93c81aa02fe68000c080de61004c50801e34467c00020800cb9003790800408cd6c3000018802c748bb0004e0800e2f00580c808208014cb0cfb70800e082e92b00059c8024,
  0x800e4b013ecc8012080004308000530a3291006c09d698003c08000adce5c20800c0800239041b0880060800e7d18bb8c80ae0831c9100012080e60656ec009c080422900dc0c822801fa54006c0805f5d00515c802206003000780800aa925a10080201b16400006080156702dbcc801601f9680002080814300212c803a0800b2348a2308042080e7cd0058bc803c0ee5cc0092048bf00028080863f001f2083ce080854b006a94812407a90400120803dc100199880380804a4103e858803a08003370ea48c80121210b00014028078015c5bb7f001f010fad000aa01fd2c00180800191062ccc807e9400d0001e0804639001e34802817bc8c001208055f300a0e08032086240b0000748046087da3d000030803c08067e500136880500c3bc800644d12d0000641a264002001de0c009a83c2b0002c080ffa90000f88022743e14011a08020e30274808030,
  0x80d523003f84800c02d4a400060800059096360801ac3e144000612eda0003008428db00020080c414a49800240800233023cd080a808008053d89608410080134f0034c080100800d8b01a8e0808002b5e0001e56c374002808000e332181c802007aca4001c080040f08007f700474d003806019c00160800029080017b79e001007801d5b000780801319000d20800c0c43f80014080130d006260804813ddd000ae0801f7500153480249d267c000a08029c3071568802608013d92ff48c80060610c0006a0806f9d00996c804a0811f39000538800408004e1080075700399103d2082384f00111c81260800595007860800e08012df02a88480060805eaf00186880180a29c67000008801808000e3026848801205385400366769a800760d584c0032098f68006c08000c5080015103322100a8085606500007080b80266a000260807655000334814a08001010f5500808a25ce7400060c9a600046,
  0x588a2c003033786c008c3f007c0004080492b001854802a1418400008080023908007450083b10552080135d00a9f482d007d00c0022b63658002a080010d1d6a3c80120801b05001d70805a02397c000c080100f010cd4801808039eb0108548018080137b00a9bc801814a9cc0078031a1c0014bff774003c72cd34001c06291c0020080080f022e04802ebec0b000321346fc0046080468b015f00800c084002b000078801808012b5004728802c0a90a0000a0820d4000e213a10004808018e50098208076230094001a08003fb0bac80800a0800f4700e2ec805a080b0e90013c880a407b6700226080485b0436bc80f60800115444c48804808064a301105880b608d7f401e002f2dc015a08004c70741d880920800949001a8480544e37040088087300100002480860800f250018e0800621d034001c0344c4004e080002b08005170ed301001e,
  0x692714004c09abe40074080045d080051100422d009a08006d9100440801a08043f1000424800c0898c7d0000bc804e563c6803b408001a50129108258080009d05ef40801008002950310e0808a085ac55000114801e080000b1459508006080565d016a04805a0800f6700a470800c0801079006108820a18b0ac006208012c100cda0803a0673bc000e4aecd0000a080bbb1000144801e4fd6400002080c1c3003634800a059c28003208003fb008a04802e1dd0a8000809ec613000008803608001010800161040c3500b2479a78002008007cd0020788046081dd6b0019d482940b36ac035009d09400044261bc00749e843c00220ce940009208008270037b4800c8d82ac004e0802cdb006658800a0803541033dec800e3cf06800180840b3d0000b880ea0b7104005801a9dc002c080039700ae7c801008000ef08002e301971d400cc9e19c00061693f800140813d2f0007c08016,
  0x80028301031c803c03a924002208193f10025c88240080130d1290188068078b98000c080118d001ae0807208102ad0051dc80640800251010e24804408451250002ec80480800b3f10489480366cf350002409bb563000008801008010f31eac08803c02cd300030085a21d0002108018021e4001040800aed0104f8835a21dcac0016382f38000602c2bc0006036fc000aa062d4400b408005cb0d27f481960812ef5000168801203d17c004a6393200034080ebb10001f880260801cf900491c804e1fd29001de08004a9d35f84801808fff401c40801b310eedfc80b2081cf5d000be8802a71295c000e081b90d00099881687536f80028081af17001a888066080d1170001a480260803235015dd0801069f150001e02f3040014085ce400a807c59400fa080043f04ba9880060f8f4c002a5a9c1800541a688000380803335000d70804e,
  0x4c0dc03a00802ae3000c9c80aa08c990005a080792500031c804208011152b2868802a7e3074008a61ac900070080061f0478b080444e42f800460b0934002401f68c0036080037106f948800208003011e42a4800c080016f0d6304804208005c900d2b88004085b4f900006080029676e400100be4c400de4596000014146ed8004c0806053001d40802a08529ed00003c8054080ee7b004a6480c20b3440021649fe1403460244c80012085c33500006c800c0800c8907e8c4800c08005ad2aa50c8038080568f00e08c807c08640e70000e480921cdeb80042048e0c0082053460006808027550ea05080e808008334ddf00805c028f1800481b89a800040800397007830800608056f300fc9c805ad4b9b00050099550001e08165ef00047c809001d1ec000a0804603002220807e080017b23840480e408044ad00060c813208041ab00aab8801a,
  0x8000290eb200820008012fd10de00806008018c701c340800a0800a81660954804e08003f11375b080382775a00006805a0c002208005ad30cc90802608009a32d6e2c802a5b3cd00018092f00000a080c3a700015c803e08222cd000370808495ab68006008008f900405882b2080068500352c802e0800e350057188018080028d06a638804208012bf01c82480087b0d3c0012080004708000fb0bc201000420eb18005a080037700e28c805a080088300ce70815c01a5f800ce0800e2f644c0c813c8177dc024008000970317f480181432bc000e01f0a8002a563d94007008397b100006c800208025270065c08010080fe09001c208030080403f001ec0800c08002c50800851005119004a08356c300055c807608002ab012ee882000802fd1003988800a0807361000f0c8042080003520eef0803c7249080020aec6e8001e080284905da7c8078047e1c001008001510a5bc4805c1f6544000a0800a9f005dc081ee,
  0x8003cb004ddc804808001f3011544816a08019c70009d0803c08031730032d88246169cc400cc212344028208004bd0c46d0807808010e714a640801208013af23cdbc802e08560710000c08014081b9e3000bc8805e084da4007e0800a7f448b60805408079910014e8800c0805f77003de08036090e457000024801ecb8098000611ebe4002643be600004416238001eba7cec00200fbd2c00fa2b5f1801620a449ed00000c827250000028e7fbcc12635182400de081d7f1000ed8815c08000f10296c080183bee1000300817e4500131080400804a7d0128d080140800ed10022e8801c08000c52dbdf0804e08012b50031748018c2abac00ea0804b13028890801e0efcc4004a080eb090003e0801c08002b302aeb8802619039400f004a7c4000a6bf29801260ea594009c0dfcd401b068a36c011617e1f800ca08007272a5db48062527f800040,
  0x80d2f1000ea88124087118f0000308036165c3c005a73e4b000fc06d5d801580811f0b000628804c08000e30365108032080c4f10038cc81f829050c00120812fc10003b8807608005b3008c64803001a1840006083faff000060801a0d3edc00360800355080040701688100300814b7b001f608154080671301df5880080800593005c08817408001370d6180804c08006ad0077b880240802c39007e60801208001cd062874802a0d3578001a080025f8b423c806c084af09000044802a28d048014a361a8c000a0801d8907a3a0800c29b278003c0805347000450800c080092f0071888056085506d0001048046033540006c07c1e8003c08122f9000210803608002950224f4801e0800dfd0722288042076c5c00380800d6904e134803621549800be0800f07003954802a080160f02d2588002080280d003dfc80a80801a231a7a0c802a1d0050004608027b304e8ac80063a6248006ec1c84c0064,
  0x15912400100c927c016208daa530000608110539bc00124082a6d10000d881fa05c5dc00160801181000e888062081a5430008bc8018080d6a500091c800a7c0d70001a3d6c94001805a7f40016080a39f000540809050a1200024120c48006001b8280026080017f00cc5c8018025604002e1392c0000e28a24c000a080229f06f990807a0baccbd0000048030963dac007e0214c0002a3f391400180a7f3c000417826c004804fa4c00cc08a3e4025e080017b013fb083c808012470a31c080060c20b230000048012080b4670047b080828f556c0020080ca690007348042087d245000028807608018eb0178bc800c0802c9f027f9c8102080022d009b40800c08001615287f8802c6557b0001205ecc400420a04a8001e080e95f0001648036516b00004e1e251c0018c1d3bc0012672ad0003c,
  0x80007108000e342ad75005a0800199014168801e0800a9f43bcdc8018080227f016d74800a04a56800140800469003ec0803008011050899608070080099b3a1d00801808000bf080030106bb51401a080161901e74c80062001700054081b5d7000ae88028080058105209880783a8078005a0e286c0032080266f002ff08054a335f8006a0262bc0120046d9400b00882940054080138718830c801c087cf0d0000b4805a6356a00014067fe80070080394d000d688008080283100ce688016082e1c500006c807a2a2a28015a08001916e2ddc82a0080028701251c818c08008410026c4810e08013eb00378080200801ca30b20c080480802327003d108028c56fa0004208006a1032904801a1854f8001c084da470000908026134e1c004608003f5025878819201adcc009e080098001e35eabc002a0800d3f0cc548801e055aec002a08000b3bd6658801008004692b6128807a08072d9014c8c8060,
  0x466050003c098f88008c44ed800004080131908c9e880082a1f480004081f72d000c60803010f800003e105fdc0024080020b0372448078080018dbdc7fc800c03cfac004e0925180064080071319a55080081011400034080007f68dfa8802c08008f9267400802819851000082454e0006a03f51c002a08003fb2d52f880987678a80052080004f08003a107bd8d00740807e7d0175ac804008aea3100002483c808008ad017c84802e08691af000030801808259390002a0800611c67c000608000b50768488006080035b1cb90c80e034e2a400220800821020928804262c34c00120800371019bf080e60800f9500f61c806a2810d00002080023b012fac8052080060d0ab558800808e2e1700002880ae748414009c0894a400220800d1f001da0801401f118001007b5e8008c080110b00eec080a220e6cc0058083f235000474808408006f131113c8314,
  0xd7fe8012205fa04000c080001308002650caa6d00b20800da33cdf688054023e500062084b0c026e081e83500051083e408058f9011b08800c021930000c253ff8001a08013f307693c800c446a4c00040d50e4002c7abdbc001ed22e10002a1d8d3c0028080015d0800337037e9d00c60802e9d050f40807203e37c00140c578c1000004808208003e52eb4508062059d1c000a071598003c08001c100a6e0805408d2e1700001880363bc4cc001a025a78000608005271d31ac800c849b3c006024682c002a0800061083860801208017950218148042239878000618a5ec006ccf1c34002a08062ff020f80801e080061106e4ec800a03c4b00026080285d01747c80480801223097a54803009c37c00060800b5d05a1d8802e2c36ac009818697c032a659ee80322080669501c284818c08025f7005b2c80300817a1d0005f4801e,
  0x8018d909b6888018080ac9d0001c880120800095080061f041515000c31bf2401384bd4f4006c0806ccb00e5448014080cbb9001834805a0343e80150055e0800d6080314b00266481680b35bc0182c5a3b801ec058660006c078ce80010d3fc68001802d288007440b5b0002209e9ac00aa10fee8009c080968f00038080642e0e48004208008e17d076c801e04db9800620807a590069c480060fd988004e1042b40010080048110c1dc8098082164100008c80543346dc012a080051505a6c082124b184400c0023bdc009a10be58003c0818aff0001b0800c080fe80030d6405800fc080568f00078081d65f242c00de2653d800f6080058f25454c80160800a49090600804a5fae0c000676e260005808000950ff330801e23e4f4001e0c2508000604fdac008c080de970034c4805e,
  0x4a522000100803d6f00888080260c280400340828c790001748176080017501be2081d80807dcb011850801e0802f1101746c80121f85d0004235e20c00ec0800fd30021d4801609b478000c03cdb0000603276c009e084de5d00003880180b12680006064e140040761b2c0002080047f00963880120f9a640012082d6650000a0808a080307d011adc82ee08006ad0029f0807201d474008409be3c0006080009708000fb0a15b9003a080025f00636c801803bf040006080c119000378800ca58610001e087654010425e43c02e801c6f401ea6c2ef8006e0ec834001008000354a0cf4801e0803afd002df0801e059d6c001e01eac8000c023880000c223d880080080364f00a76880fc081364900013080a82420e001e6080f2930008b4804c2e905c001a0801343005d98801c0802c0f006ed0805608004cd004f94805e,
  0x8004a30408f0803009c570003c0809017001938810acdc7e4008208045c7001260804824eeb0000c05aaf8004207d754000608296dd0000d88036082d91d0008dc802c080158f0016548042823b20000408039010653e8802a08013eb000b4c801808b62c0006694698003608002ab0059f4800e08001f707b6408012030df400160d1c10001e080032902384480b408009f70094a480440c80b4000402502c004a04595800660800e9500107c801c102f6c0056082656d0001e881507009b8011808057c5001f68803c0802acd002850807208001fd00d3ec800601af40003cbe32780002ce57bc008808006532a528c800e08167810007b8804c080153d05e680848207235c0012080508300638880048df2d0000601d664000e01a638000403e820001a08202070000ac80a0d33ecc006008470930004748018080157f04f71c800e,
  0xf9f1c002e08001cd2eabf88066080283f00dca480200800119080025902a9bd005832acfc0014048964003c0922c4000a3337c80006145a9401289cfdcc00d20855e6b0000b8807e7d918c001823c02c002e7b76e0024c0802a130802f8801808000710a405880ba213354003609c233b000018803201e5a400828d0c30044a0810cb7000e4c800877bd54000c0802b3300c3dc80820955b000364bbbec00440293b400168e4fd0005a252714000e08003010b67208024114da80042180b3c001c08004ff0e922c80742b12c400063f1588000c9e9dd0002408083d50029f8805408005cf00a22080060801f490538fc8024082dcef0004dc80cc08a65c0004080059f4b5ae4804e0800047080006d3734d1001226a3fc006841d4ac00a208000ef08000f1023ea902d6020044022808001eb12dae481020800e8f5905888004,
  0x8000df012540805c3314380004080001f08001911cb78100680875b170000d0803a08013871d2f2c800205dd48001c0690000014064e380084ce1790001003789000380800b290b4940801e024854001e0805399004f488010081634300016880120815bed00096c800e16cca8004608003e50a2ffc8236081eac70001d080e20802d1d014634801404aa1400060806839000b6880580802ae3007548803808009fdcf338880ba09ec14000ad28d9000320801ebb092cd4800a08000e507f788801e0805ea5000bf4800e8b730000720803ba700086c80f45109e4009e49013803220801f9d02e53c802a08004e1003c6080066b41440054080b44300015c800608010510014a0806203419c001e0801e2b00682080180800de52f093080580dd7c000261c8494000a08003fd011be0834808b1911000030803e059ac40028188ea400020810c8d001600803c131738002a,
  0xe298c00660803b03002478800c9bf25000a82b4ac0001a72d55c000c88895c0040081cc3300033c804e08007db001f08801a057d4c002422f99400280203f401e008093f700554481bc0805dfd00216c806608000bf062e088020046288002408000530800185070781006a9598140092080510b000fc8811a07b85c02d001f15c003a08000710af8c0804a090214001e0803ae104387080420ba7fc001808111fd0026bc80240805d7900134c800c085e2c000a0285180030232e18003204d8dc001202eba0005e03b154001a086bd000222fff04002a08000290b57588024021ed00048080091d699300801a08011ef00d1d4805a07f3a800e826eff80036084b1c003008006bb0158648026083b4ef00005080300805e1b003f50802801cf8000ea0a809c00660869ad9000060806c081ab4f0002288564,
  0x856ce7000290803c7876d8003c4803800048080055728ea10803c0d4378003c960500002808000e506e910806c083bb9d0001f8856025eae8015a089ea4003633fbb8001a0987ec002a080004908000c703a91100120801df9024e1480183e9d5c004c36bf64007810da9c00a408058ff017be480303ba29c001008007b5006024801808008530035c4805a080788b0002b880441e21200004080e4e9000eb880500805e2b000b9880760f31a4004e080001d080008918fe71405008092e7000b908004080015101a9e8801a08006bb002fe4800c44a5a400062b75d00036080031d03457c801208001df0092e0809408023bf0148f880aa08008331d51a4802e08063c50019388096080022d080049301a1b501be080518900122084120802ccf0013bc81040801b31050b1c803c080006d02159c804e080060d04eb60803401b7f8002008004b10f696880c60801aff005504800c4b6adc0004391314000c,
  0x30b3400387550e4005208019990057f080840801c9902b4b880440800b230a45008016080010d146ae48060080718300030c80fe62b378001c019ce0004e0804a5d011814803048000037fee948002594b60009a5cbadc003c0801271009f0c80066fa518000e044b9400040b3ea400381aff14000a37c68000080d44d0003a084ee4100030c80140801d99023a148022031c50002c080187f27b858800a13a424009001fd6400b4081db1f00051c80c6080122320517085cc0804db300038880586997c8002a080787700048c801208001cf77e770800c0800f0b0a71d880920808675001c0c8018080015d00c5a4803008082250009d4804e0803383001fb88004080043f05ec20800696b0f400840451ec0026066080000408373db00010880361fe024005002af8c00d20802d71005a88800610181c0058c9684c003e08006470ccc108090,
  0x80dab30007b88010082e57f000168803608011050c9594805402b8fc000e3a9fd800240802303000d60803608cf4f700005c800a0802abb01aca0802424f7c8000e080640100036480280892a01000024801a447f6800040800ae70180908038084888900038080f0082a05f00026080460814c7500057c804808003b99562448050234d1c00580960fc01da03dc800140080025941d100802a080224f0c85ac804c0805e69001194803008004c707304480980800e2705191480940801d230691ec802c080059f0ef504800c42c284003a08002770107b881e23eaa3c0010080326f05463c804a080026b105800809608027b9000e54800a01f8c000260d540c001c0801bd701ece48012044b6800320817fb30012a48088085e82500005480446edaf4002a0d4948002e08136210025448026080011b05ace0806a0d9d1c0116b2d120017a12742403600802cff001c1c80424413580022,
  0x80018d1f9c6880681049a801ec080079d0b21b0813e575e94039c285a04000c080361103cfbc801c02856c001408415f300018480120800aed99e8a0805e083bfdb0000cc80140800a9f0f32748024097c3270000148036080e34d006368801008023f312b6288054080982f000300800eaf8d4c0004084dde500009c80d254cdf80012080009708002dd017afd001e02de8800860801607082bdc80583a8d1400068d5bb0002444ec98001e080c7d50040d4801e14b7100014082d2a7000058805e0803c3500347480c00800bdd314bec808a08880030000a8805408006413db150803802ac40002e080042d006894803607efd8003c080011908004fd020e8100a238000036109cc8014080f0f100010480463df7e800840800d3f074580800808012cd0301108016080b663002e44807a08019790130d082a44cd718000e080011b0ac424809ab60118003610fb84000608001610138c0802a0800eed296e2c84fa,
  0x8340d9000258801808009f700244880620269b4000c08025970048f480220204a8005abba7e40216080178d029e0881ca08000f1080016104f13d011ab4ac4000821274dc002a0ba9a8001e080037100ef7c80142802740042081a98f00028080467b878400260801c4f0007e88078080157d00a408803408026690b4c308008a07240002e6f4a4c006808007372d789480160797e8004408009590075208016080188f00650480260801993001958801657d17c02fa03fd38000627c4a4000202f82800580818e804f8080016f2445788026080042d0f8b7c80060e1040000a0800e9b6e4ad4805010d954002219c60800380830203000838802408009fd00b770806608026ad02618c80a008056330248dc80080c15ac00701d3ed400200980b400100804d9b000ce48014080020b0c1cb48016080366b006c60803e0c8324002408054fd00247c8022,
  0x83d65b00016880303655980140080574d0002c8811e08000a30188f4805608023950056e0800a080073762e47c80c0080059954258c81f4090f6400422965a0004208027c5004354803a995988023c08085fd00047080360800dcd2520d480040482040026ab4e1000340859c750001088024710a00005405f47800480800827c72588806c08000e36bceb08006132c9c000c4bee5c000e254fb0004601d2bc00ce0c5eb800300803a1f00a19880240802a13004d2080780802ff500a97081e40800223012018806e11e4e4004cad2c740062081d951000290815c08231d30003e8813009973bf00001880320803b2d007cb480400800af10282cc8048118f14000c1bd92c002a080036da017788036080430f006ef4800c06b094000e36be580018080303b000bf88054681b80006008003b9011ec0824a034bcc00260800493005b608010075cc00084,
  0x5e2b40056056750004e08000f11a545c803c0800655106dd48012812b5800180803ec50007e8803c070d9000060803a0300c9f4805a080edc5001310807002853000320800c2f0183748030080b4950001f4809408020ab02481c8068024c7c004e0934db9000028808a08039bf0005ec802a0800e71006e508076080a9df00054c808408268b50003fc805c4437c4005808120950001a480f20cd3f0007e10d71400a2080010f0151308022080009d0467ac8036031c8000660805e8b02702481c4080fda90004048262025158000808073c1004df88040ad0e98004a080153d026884805e080397d056da880260805cc302191c80a202138800100835c8005402d4500030028d7000080a5940004c08001bb0495a88044080021d3a6660807008000c7011dc0800808007cf0157308064080003b08005930bf3b9001208000b3017f34801e08040b101489880623a0cfc003608085d30006288058,
  0x18fb1c012e0802345013fc082c4080549d0020c8806c027a60023a1d65b40046080f99d0005a0802a08e41c00480532d400da080045d011e888028080067f0b8518804403a25000b4080336b05afc8801c080002908000590632d1001a082a0fb0002a4803a080110501e798800c107f10005a05031c001e081df45000120803803755000041e36480024080018508002dd026161000c0801afb0034988048947bc8005a090275d00002480bc1b98b4001e50b9300088080db250024c08014723a1800340800209080065500ad7100d2305034002a08079a300058880a8103e480036c39e1c0012080259d062f28802a0802c0f027fe480360801b731e2718803808c38bf00005880e408e510300002080a60803161000b94811a0800a39a16ee0809803437000a202f414013c8a078c0234080128f0342cc80c60800dd3364500802006ca4000400800c9500174080aa10b2fc0028,
  0x18fb4401da080ed3d001808844a7e762400360800d4f01eae8804e024e54001608006b900600080060801247000ce480300800185080025f071b15000c081a465000ec4805a0801d4101f338806c0801c4500ecd0809c8344f80080080c3470007d880787dd9b800fa0806a690003b4800c01c22400140802da1020744802808000950315cc803c08000fb080045500ee450008445504000c0c26e400100800071043ddc8014080052fccec8c807c041f4c00e408001f77f68e48006d493700020080c15b000cd080e40b6466700000882d40287a0018633603c008c08005db00644c806c4cb224003408002cf03575480121c7208002009a118000c08008c3031d008072080024106228480f008019cf0b2ba4801008003fd043b5480241ad45c006204de3000480800191042b8080225d270c0008080ca55002f5c8088080cb87000d1480240801ead02112c802c080b6a5000184801608001f31f6710811a,
  0x2b6ac000c16a534000608006f700d8688054082235b0002f080400801bd70686d080060232d40042452f40011a0dc04400a2da8d58003208a7c4b0000a480f40ba1ec0068080da290006bc800608016090102a080422f4c7c0004d23144000208007b500221080b408007734aaa88800408425290002a0801254ecac01040800347068b9480fc0f115c0162c68ea8005208083b1003cb481b84c672400787f9b9400520855b47000090804808013c3007e008014080033b01ac38808808226f100007880080857a9d00008881ae080291101176c80ba080215901ce48808617d86c017401df7400228a6b70003602d00c001a080044536955080a008008f90048f0803808206650000a08028080138b005730805c0800641915f0880280800ffb010758803e25ce0400100801f9700b70c802a08002b304ef188042b4689400020812dc1000370804008008bd1188f0804a,
  0x468b8c012c09058c00880800b5d0703d480020800727007e68800a08008db00a6a48012080013d011ca0802004b6e0004008094630002a08038161b1000300801b410110b0805e081f89100017480240800133099f24803c0800f310b8584812c0807edf01311c8014081631500014c809003a42400640cfda4003e0800a3d0015b082ce08f85df000054801a0801813060820801608000df2845ec801403587c002208004810710b880067a879400bc0800425009c74800c9d687c015c0a2b9c00220768f0009608000710f19a481527323a0002a08087b300046c8066080b54b00098080465d783c002608001b7089d98800a081cc97000114800c080480103b5148054080b91d000174803e0800137080026502a149006c0888589000080813208020470dd4bc801008016d900d0d4801e080015b06aa4080d2080590302817c80302da02c00381ee44c0018080682d00c19481a808064c70023948384080846500219c8014,
  0x811147001fcc816602872802ca0807ded00b724804e0758280012085939500006c800e0800d03069808800c08013ed215c6080600317e00108791270000608022f70158ec8034080267b0166a48026219c100018080a09d000ce080068505d400660805747003d8881f20314d402620893a0000203c194007608000a30ff2d08002098c57d00001c803008000bf0697e48022027f48001256724c0066080013d113d788068080bf7b0028b880064da0a400240ed9f4007c03795c00260808e1f004c308082080079d0108848042081e9f500010880e60813d8d0011cc8154080a0fd008ea4807eb59458001802c148000e05c11c007801ab04008803cf0c01460843e002580802209000b5080e208212ab00012c80f21a5048006408007730f8f40805a1e51b4005a08242e90002e880260a738c0034a42f5c000205eae0004e,
  0x802f270036b0815612a2f4000c080af2b000404801c0937bc0006081cf3d00010880240813b110009c0802454ac680002125794003a08000c5d6a100801225728c000c0ba4140018aa471400360849037000288807408007610ac3c080940800cb5039a98801e08001afadf3c4803c0800e2709c654802a1112100008028300002e0819e910000fc8036080c18100418880140826ebd0000d0808808000ef018f00802a080045d00fb0480840438cc0008080100f06692c80820800611007e90808cce1c88014a080051100a9c4813808021c11175fc80ee41e7b8010408013bb016b70801213f84c005e08006790048f080200800241012d70818c18b168021a1024d400ea080f5fb000f3080064c0bcc002a0801a6b1d99d08080098c50001008004632b54b080241145b800080cdb08004679725c001408047710240d480060800065080014b0a8809003a2858dc0008,
  0x801475001fe4802406a13c016808000e908000ef0b9a7d00720cbe18005e01a06400123d70e802ca080280701784481980800a6306170480084ca5540028081374d00021c800208000e96ef36080120585d400543c6f4c0060270d1c001208016db006af08004080160f00307880620800eb700b2ac803a0806b8900aa708048080022308002bd0475e1001416fc8800360804f2d001e9480180803cbf047e4c800674525000e408001d3021568800a08187ab0009fc80300800a7b01c05c806e080b5bb0002a8804e081ba13000dc48150080dd6f00038c804208004fd007dc880040801003003e10801e97dab400620805eb7000dd080301a4d70017408005cf189d48803008098c90032c88082102cb4002a08016f701cbf080fc09e6cdd00001880740801b83051a90805a0f33f40046080002b080007f5ad6b1405c080946900021880940726f0000c0279d8003087ba1800e0080a76b0015e8804c0801b051847a080c8,
  0x82d773000100803c02466800c40b4300037a08046df00079c805e03e010001408000ef109798801008000c10f4698802c055ed000581c3e00003c0d1f8800120800c11003c0c80ba07905000080800c31930320801e08009c70046c48012080158f007580805e0805ebb01062c800e0854b3f0001888054080033d05a20080fa024ccc001208008a54d42e880440800c0b015b60806403bd48000e08060ad000b8c803a0435a800540801a890127e080bc080037102b948802a61171c004210f450004e02f17c007c0809589001c2c80e61f91b00106080000755077c804a47d670002a3a0ad40040080003d0800097043f7500720800059100638800e0800acf0052cc805803ecc400180458ac010a08001b70b83a88084080011501cb40802e080076d0e0f04810e08118a90011b8811408072670025e0809c3ee6f8000e62347c0036a01c6000063ec7c40018,
  0x54c1e8015003b69800640e4cc000360de2dc002a0a2f0001c8080017500e01080de080040f0750fc80422fb530008c1a67b8028c8a39000180080065331140080b00802cb700a1e0800c0807b37009cf8800608000ad08000df184515000c0800971054d6c8054080075500d7e4801ec6c880004c0800065080031308b7b90002080037705c894800c37dbfc004c0a995c003608001f3d8dcc8801a0802e6f001aa4811a08122d10010a0802a08927af00001c8076081116700012080422a17940096080489b000cf080d8081c63700024080e0082c07b00010080ca0804337010dc4804a0802d3b000ce8802228de8c00200801cb50008fc8022075b10014415a63800480c77b801cea43a8400208f261c016892ac140006080eaf50053c08028020c100062d12cc4001e69e75000a62a88a40050081a6390000ec8022080373f001440802c08526800b4,
  0x80007f02e800802c08081430002d88010080090700208880380772b800ac01bcc00044080121d006ba8800a08096e50001a480128865000060171b40024c08080a500e0e880c00800d030012a8801a05d494003a080002f08000c108748103da10510c00720800101080083f015ed900245b70e000060ad05c001635500800120800977004ac4803208001d3012160802201aa2400060800cbb020a308008080bd8f0008808040080026b08002b3009f010032081988300046c8024082725700016c8010080024b012fb4802608001610d0d088066363d04022e0800137080039702584102d607c60c001036deb4003096b8d400060802ddf000a0880020800e7d001e148012634fa000343213d8002a054e1c003c0804df9023d54803809373400540805437014b0c80302b7834001c0801253000f9c8050080783500025480880fa40400f0188f6400080808e5100092c8052080676f0136988008,
  0x80096b02e698802c070de0000c08005090932f8804208008bfaab66c8012080028d11e6a080640220c8007a6b71b400d6971e08000e76e0ac0040b595240020091a7a90000448414bb426c02be5878480034080610f00081080020831355000184801004950c00140800a494105648070080050900f2dc806208049df008de0804e0801e710091948006557d08006a0800d1319c83c808a0519300048080519700b7c08020080d70b000e808024080ef71000ad88004080102100d8f0806ca2bd18009e692fd400108c7354001e0800035080008b0ebd41006e081097f00010c8040080036d03dd7c82360531b800b4081385f0006d0840c08008ad026fe88036d5e52c003c0810d93003ce4805008001eb08074480360804b65000628800c087c26100005080124da704001e080016f01e35080280804e0b010bc0800c092fb8000295696c000c0be72c00120811b80034,
  0x37cd4001e068f400026080089b03fdcc80045ac7d4004e0801915013b308042d8450c00201aad9c005808003c703b73c804802a6fc002a9e4258002ad2291c00180803509005a0c803208020510009708016080011b01b2c4808a08007090e93d080740800281029b28802ec4e12c00300806e9f001224800e0800815518410801058ffb000ae09a133500000c80420801f670b2fb0801a0801271265654802243e138005c080055190416080760800db703513c81dc08013c3009494804c0801d2300e3948008997f4c002808074e1000714809608001199801a8801a01d0e4011e08005f309175880ea08010e70ff42c8330042dec000e0800209010b68808a037624001c0800061216eac80a4691574007e09030ed000028801c080003508000531d19310020080010f0800151013511001e0805c290101e4801c2543dc002a6a2f48000806f3980054080560b001850800c03a3d80040,
  0x2972ec00520800115080017500ecb900140800a1317b2e0802a080004909854c803c4d93fc000a90b340005008024190c8da0800c9f2728000a044454001e724758004208d975d00003c80ae219d98005660be7c01840a10acd00000c801e068f2800840807f430001e080960802113003d2c815889996c02e20866c9b0000408016080145900681c801a08138950024e0803a080042d00690c800608017b3001920800e08029030007648004a1388c0042098118002404e4b0002408008c30025f880aa184a8400360326380030080263502688880a008008ef014ef88006b11dc40050565f3400460801df500123080685f4640029a243f1400f008031190181c483cc0811e3d000104804e08001250c0218802a0800a61006bbc8004080e4d300552c80f00800c070f37bc804e0807361002220807e08002bd00c294803808003372c489c8006080011902ae68c00a08307c000c,
  0x8003ad006824817e080009d041f8881dc16009001000836905000210803c08003a90c58688176,
]

theorem S0 : RSFrame.seg 52065445000000 52065445996934 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400405051110004541400450410550504401051140151054414510410004540410144510510411414014100411440011005410544550010410100045455410511100144414414554054545050411511450511504505154410014415100505155511015555545551154450455455551444451554551551554455454555550414455441514554555551555451515514455454451511514555455551511154155555515551455455554555555554555555555555551555515555554555555555555555555555555555555554555555555555554555555515555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065444991808 0x0 D0 8679 = true := by decide +kernel

theorem F : RSFrame.finOK 52065445000000 52065446000000 52065445996934 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400405051110004541400450410550504401051140151054414510410004540410144510510411414014100411440011005410544550010410100045455410511100144414414554054545050411511450511504505154410014415100505155511015555545551154450455455551444451554551551554455454555550414455441514554555551555451515514455454451511514555455551511154155555515551455455554555555554555555555555551555515555554555555555555555555555555555555554555555555555554555555515555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065445 * 1000000 ≤ n → n < 52065446 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065445000000 52065444991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065445 <= b) (hhi : b < 52065446) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065445 52065446 RSData.cov b hb hlo hhi
