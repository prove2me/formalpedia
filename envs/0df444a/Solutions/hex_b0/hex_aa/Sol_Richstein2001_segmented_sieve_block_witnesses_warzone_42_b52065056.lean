-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065056
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:23.733998+00:00
-- url     : https://prove2.me/submissions/eee94de8-ac84-4fdb-bd1e-90c9f41715df

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065056. Every even n in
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
  0x35ec000a6081ec4005608d298005a1bab5c000a174a8000663fbeec005008003fd01207c802a0801327038e40800a02f034000e081969700049080220803b1100233480b4080056502679c80380800d55038b9c805408193a50001fc80ee080430004808014330016e0809208dd3f90000348004b7930c0006941e38004236f32400740800281a5ba2c801802913400580803dbb000d2c80b408250eb0003e482f68f8d3800fc09862e700001083d008011d700c570800c0800d8b00e8f8802a08009493b18dc8038020edc00049a60a4000c2cb47c003208131990001f080043c706800141df960002e09bb8c001410b2bc002808023a7002a5480180825c63000324800608005d10b1e70801e08048ef0023ac8044080a1ab00b60c801c118b54000e8786c80012080038b006a3c80160809469002fe8801a080467b01075c80a808f104b00004495b6,
  0x500b400d20817263000190816208047170005448060082d7730000648022073f6800120800a7f03f6e4800c0e1e0400080808bbb00677c80280800107080020b013795000c0808f23000bac804208008234b80708048080004f054d20809c118cc80216080048b00683480320800db701eec8806a08027e30423b481ee084abc900006883300802a6b00afa8802a080505301b1ac80642eb51c003608000c701b3c0809c08001af040c68801e0800665c5b8cc80860808eeb000440803008031c700602080b208018e500468c80aa087e6f1000028804608001df02d0b480120ec958002001da38000a0800dfd0db09c80660800593004728805c08003e500ffe0801c0800469028248805008006df0110c880f001980800100800dc90a6c088024080004f080011b05d0010008046270001c08002571433b8802a08030fb00291c805a08002a1039e1080448de39800f0287a5800ca049cd404d0084958b0002d4800a08009d900bd00804a19dc740096,
  0x80173301638c8032080c12b008f98804e080179b00188c802217ab58003008004fd83d1c88054115b900030080114722af70809e8f8e8c00905a2b1c01ea0830c85000060803008002bd04c5c0801217a0fc001808075bb001b54800603e760001208006bb023cf4800e08029a70aa2a080420827a6d00007480d60800347018390804e080004708006b9066a45001e082823d0001688044080012502dbf0818615af94000c0800a7b3a456c80340802d070098dc80440800f4d028b2c802208000c501528880620810693000e0c801c080e63900279c80f20800cfb065918806408025070079b0822208000e3207834816209a3779000018802a080214f00d08c800665b968001e0800e4b21654c807a81ac4800fc6772000270270c20010808146990001d080d0080075508967080680800f43001760806a01d04c0062080b5ed0003b88046080023902057480200802383033374801e080b309000a008082da4c24000208002ef0279088012,
  0x8007f700ca20827808006c51e5f508106080d0ab0044c483aa08007e103df90801e080013d01e62c80300c3bec002408033c103b5b48088080020b04dea480720a8c180044080166d001850804cb2df88001e0bca3c005607595000220800f9503f684801a11d6880006676f4c00648b9f5c0080d46ecc007c0800fb3135744804808017c9211a3480600830f4001e080006d9bad20803e1ea2a4007602dca8009608094e100920482f017452402a608002ef005d20816003c4e0004eae0f9c003208011f508b06081300825ad10000c08042186474002c0800a934cd654800409dbe4900000c803e0800bc302ada0800a08004d50046148030022df4003e051310006c08008dd1eee88805a08089c3011084800408000fb09138c8038080048b21339480ea2dd23801b00801d6300149882760801f99000c64819e02b27000540800c5f0153f880709d6c080006,
  0x257db4000608000c108003d1023821006c080003b080048b04d659000e288cac0010080514900426c807e04d0100008019a8000f602100400a23dadb0002808000a702fd00807a0cbb84001c11bdf400304e6aa4001e3807a80014080243d002810809a080a1a5000fcc809e1fa36000a202c98c004c035e1402840802a1303db04803a036df8007208000bf7558d4803016fe9c00121816e000120c933c000c080071300daac8252080540d00750081a403cee8001a0845ddb00035c80a8080109d46be4481da52d680003a080dcc001e0b35b0000e8e393c001e08001b10100a8801c080477d0009c080300806c910005a080aa080001f8fedb480303f6ea40036030dc0003009e020003a080099b2c0c94803c35e6bc003606a45800380800fa30125c88054146f3000d008002a53525f0803202d9ec0166,
  0x4fc28400208fca94002a12c590000407bd38000c0800dcd026bb0800209ad3c004608247ff0002a0805a0826cef0002348060035b2c000c06104400124c3d70002006847000ca06a674000201fa98001c1fdb20006205413c0276051d1002c408003010091a88222084234900007c822e1bbde800940800a99009f6080141d03f800120800851101e6480046285b4000604b180004a08001cf02554c802e03b550005a090294002a08000e908001850a5ac900200b109800100800335025f68804208005c9c98d0c8054080098f014f1c8014034f3400480815ddb0018ec8034ba56ac000c080fa2500078c813ebba74800ce08148e70002d48510808294000408c505700006c80a4080020b7aaf5c800a0800517005478804e3a78d4012e0800a7b12ce908028082df59000a20803008003b300528080120807db700216c80d8,
  0x5f540038e08011470915cc80860d0ee80412190e2400080c4e340072029f8000ba083212900090480180a390c00160801f49033a5080300802d1f01d07080840804045011e9880260f0434002808001af03cad480128bd5f8000208011d1386f14800a0802359030f90801a05d9c40036080166f00dc708034bfc9b8001407c7c0005a08064750010b480fa085cb8b000138804e0800ddb033aec80380809517000e84800602ba800046208a7c003c22173c0032080008901f7c8803c048f200006080245f007fe48018086a49500013c80540800d2b006de480060803215012af08036080187101c874804c18567c00da924658004e080909b01104481da01d048059e08073df004a6481827c3a780018080457d0016b8803c021dc0001ca6d9e8000c08000b51b09f080080f8b600012080c9890002ec8052080356f0016f88018080130d000e288042,
  0x81a32d00044480181d205c0020080f5830007c48060085bd11000244800408005b320e4f480360802a55056d4880060a6014003208050c900c668812c080017b2cca20804c08095cf00aed8802a0800fef0017dc80080801b4f00152c8076040c08005c0800a815bf040808408042e3009b48804608010a50025d480200807e7900e38480420842c710003988004082d52900072080541b8da800383d0408006408000ef907080800e0804c7f001d2c8016b299680012044004000c5854bc024208112b1000448828014074800ae419c1c006e3f1cc0008e0802ea300234c8042081758d0009608192081c4a700018c81ac0803821005a1480400538740038080668b002e7c80183cc7ac0102080236b00b50080340814e49002dd8800801bb78006c0e88500052aadeac000608001df02af0080780800959021b708018032520007408006a38bcfa8803608017a500137c805a08087c5000bd8800c,
  0x8000352e33c0803090d8e0007e046b5c02be6db398000a0800907004d1c800e17262800641b96f0006c0812547000be88092080232700065c802a080394d00082081fe092766700001482a63f3538010827363801560809b350008bc80400800ed50d43c4800c2e6314004801cfa400120801e0b001ef080440801b6b0676a880346c11a0000c4bd128002a08937090000e480320ed9b000220825aef0004bc802c1a39e400e22ec0b000020882ac003a0800b571fe1f88006080ae5900960c80cc08071fb005274800e06cb6800d208000e527269c80d8025dec021cab149c000608005fb005fe080040800199234be88036080bae3005e8c800608001cf0397e08006080048b5c9afc801208054a9015690800608386a70000cc804a01def007680808eff0013c0806a0801fbb0157bc801e43119000240205f8002a37130400121ede300012,
  0x800cf10053c080480fff7000420c1594019608000df01a70080a49124e800b403065003540801bd1002dc8837203d49c000c12ea5c001c1a39c4000c0926dc001e08028f70007e0800608000e30221dc8086080d6430062a8802804597800802e3168000c08005d11fa9608012647ec400280c1bcc004808007d3071cf4804e0832a07000600807e08b2f5100009c802408015f701a22c806008008a557768c8012093a041000018800e080202d00084480580820671001284803208000a30187b88054081ee53000200805e08002cf0ce49c80ba08002e71043d0804e083bf7d0000e4802408016e1012c6c8024080e68f001fd4807271a6c0016810d8b0016e08080c901317c80740415640096053200007609a3cc300000c81380804db1000654803002bfec0060080b9d1000ccc80144009b4000a5165b800381f1e180058081f7ab0006a8803208030a30016dc8042,
  0x8030df098790807aa81f04043e199f600004077778001e570204001a0800d0304f2b88018c39418004606564c004e0800287013ef08128080077300290080780800b150ea77080160803bc30003fc80fc11a99c0042168a68000c080eacb0059108020080b98d0001f080e208021e9096a2c803e08008bf542bd0810c080008305bf088006080023b08002e3009f85001810b32400020801dd7001798800a080024b006b1c808c080249b028d0c84d8090242700003c800c090a6c9000024804e08028d5016ff8803202b55c002a4246f00034095eecf000018801e0248040018080064d020f4c806608005d5004650800202c9140016080004f077ee0801e97e69c001e16c908007e7b7e2400180801a3f03d76480140803419003c348054cb988400060802629024620807c08250a5000828802a09414c00180800d8b079df4801402bb5c003a08004eb020da8802690734c001e,
  0x8002330890dc803c02adec00060800fef5bd958800212459400660a89e80034084630000608008230065f480300a8101b00000c80061907b800080a4578001605a81c00fe31ffc0000408008a506c438805a080132701d6ac801e0805cdd000fd8802608004694660cc80180bb6cc003a031368002a61aba400300262d400440800d690056a48166080980b00051082be047d9c032003f674002a055340000a1e411c0042153a9800200801aad00e99880048b22a000680af6f0001606bf9400140801525000b5480222695c80008b6f7080006080cdf7003f44802408004cd08d97480d026f334010ad201a00048080298f00bef08174080083f009d488046023754001a96a0d80082080059940d0ac801e3586c8000c159a5000c85d3a400046080094d6e3f34806c11f8ec0126,
  0x8096ef000658800c080387d000760803a2b56e4001e0805c89029250803213873c003c67e694007608468fb000078800e08040f900136480b2087c37500004881a008b6e730000b88570043f580052080175d04eb94800208019b10012a080220800f4d0615fc80320800d0f047be8800a0800f7f07d3dc8002083a4d10000a080580808ac10019b080380802e070017808022094442100000c803c080621d00ae0c8090054e64001205a780002c032ff8001c080629b001d7080480800ffd1228e08050081122500074080c601f124006408097d3003eac80060250e0001a08053b9001934804608003b300c420801a08071e10013c4802804a22c000c05ed040098026744005a0805d310009e080b2226f5c001208012972ceae8803c0376e0005a033414002c0891bc00a6080def50028c881c208000a7015d7481e245c28000f60804c5500190c8258080b5e700b05c819e0577b800be,
  0x819cb5000484802208009773eb2a880080ec4c800040820a110001508036082e50500009c803207456000280630f0005a08265810000848018080238307935c800808032590055dc805e0805957001020807803fc90002c080f6530001e8804c01f140008c0800565a04f4880060802b4006c080588d02642c8004c0512400060811f39004350800208000b30800295051fa5007608021d7068f40800c2bad1801082a4cc80012029f1c0006081ba090007988014080250100d4c08010095d60005a03ca2c043ea7bc5004c408009f70048f8804e08004bd0139cc802808005d1080065500483d001a08017a5001eb8800a08005ad04bdec80180811179000534800e080085f027988806a1ff23c003e08002bd00b6088036b4eaf4001c075bc400381d881c000a08035c30005d08048080080f00b5e080029f21ec001e080368f03dd208082059e140008181834000c160edc001e,
  0x1fdfb800202f6db8000c098e8e1000010811a081698d001864801008000830cee8c80f87930e4004008087bb000cfc83267e9ca00352080189b009cfc8038080c487002dbc800a08005f330df3880122c7174001e0332b8002408005779d53908084080f21b000bb8803c389550007a0800355007564802804e2c4004208000e30523088014080f0e90002e081000805341015120801226cf1c0030080040f011db4800c3dfc44005a3bf73000620705bc000c0800c5b0ab5ec801e08a928008a1e404c000a080161300a5f08068081f6eb000100803608c3d1900001c802e03cb5800440802fe7007d308058080208906db008014080019100db88805a030d5401240800053075d7480247172c400662242c8002005c318003a16ce0c003e062288018cad8e80047a0e7d3c02680801ab109a86c8002114f98003a2094b400bc,
  0x33b100048080013d150000812812cd700106080125f0654e4816a1ba07000184dee20015a032004003608001250cac808018080090700f330805608001df12323c801e0800e711f643880460800407c78ccc81220298a80202082f623000234807408046450022dc808208000a70438d880ec01d5d0001e2725b400880605040014080022d1245448090080015d03cfc4809008066cd003f7480900815adf0006ac803a08d949b000078801e0830e9f000a14804e080004705be908024adfc8800a4080003d0800175611fe1002a0833f850000dc80280802ce90191f4806c03009c02dc08011a529a9b4804a0265180042080201d01f57c858604f728002c080019108001fd07eb51007008001512fd870800c0c4ea80026080006b0a279c8016080016716d100801e0806dcd0003e4807a0806553008150800aa63cec007805ad74008cac5b6c0006080166d0016a88048314f68001c0800053080026902d1e1006c,
  0x954ca800d24da3840014026fcc0030801074002208d6679000018800616551c002a0800bc30364f880140825e5f000160801e0821b4b0000ac80a6080468d01fcf880c0aae8a800aa08091bd000fdc8048861c64001c02943c009838b7a40048080015b00bbfc80105ff8d40014134f5c001e08033c1004df8801c15cb4000b008004bd048aa080580899551000030802008026dd001570801201c564005a0807b37015b388016042da40008080016f09e0b480480809f230008a4805e08001df024990803e4091ec0036090974500003883a208011d70255ec802208004d50cc66082001378600034c6b988010a59d64c007e080031302bb98833a0800c3102be6c802a2636a00024dbcf48006602c9ac002a0800337328de880500801723002318800a08179830022d4800808003290127dc800c08108c1000124803018dbac000a080141b039a08800c,
  0x8006a100abcc803c0865ec008095288c048cb1f5a4001008003f506ab248002080136715c95880180803a79001ca8801c0815dbd000150800c5c2938001208251290001d4800c2c1e6400600800223080026901593d008608175a300161080580803259035640805a128484004208005933adf588158132958007e080ca4b004dec804208004090f353880900b27d8000408182390007508014080769f0006388016080017500c69c8024080009704a754844c021ee4007601cb90004808000e302b9808264080037124421880321ff45c00940800c9d005c1c80bc08002870b2dd480040d6bcc000c037efc00360378d800424aecd4001a0a1db00072069d7c000a080036d3aca5880080eeaf80198080010108001f70893c9000c0458e000ac0800115026ad8803819a3980004080128f00105080080801f490187c0801e0802ce1012f4c819c0815b41000144814608018c704934083f4,
  0x8234d10002a8817208072c70010a482420aa750007008003a1033630806614250c00260800565377fa880280abb58004408020ed000ec081680c367000c40800c0b009c78809ec1cdbc005808007cd00308480e40a278c0018080254b008d9c805a0382500024080003b90fbb880360fb5bc00240803a03001adc808c08001b703242c8004041304000808000e903be3480160800e5703190880500808785000968800c019fc000245d99b800120821ea50009dc80160809151000438800c08000ad1c4a9082ba08008dd56352482e6422c7000380800139c7c52080040801cf301ca28807e5f052c00240800ae51a7e7c80080800c6d00128c80240200a4004c8ee444001205ee0000560c26d4000c1b90a4001c02b92c0042080018508001eb0097810068032cf000d208401fb0003f482fa095b2800180801ec5003988803c0800c2500bbf080dc0800c411772b88006,
  0x9c530000a080112700456c804e0853837000240801e0802af102568c802a080008b4a6a30805a08f7fc300002480360241b00068080a55b0023c080160800469004ee48026403ad8000a0800161834b1c80441c15c4003408150df0006fc8002080015100b6c0801008022db00aaa080362a6c840008175e64004e080010f0800251058869000a080030508004e100495d002603b88800460802f510017648036137d90000808006f1021f208028605a9000488c30400038080240b0009708084080293f002be882b00808f5900f2b881b20806ceb00100c80ca08e59c300003080ae0800293010ddc80f608000ef0800133303ac901d413e90000301d8620004a054d04001c08000590dea748062080071312011080300802f0b00065080049c92280014022a8000341b9138006e04ab040004085bb4001a08000710349008006150194001e08008f90101f8809a08010af001134808a01c8f000bc,
  0x80bc1d003520800c09c4ee70000088016080004908000d3057ce50062079d98007e100934002e0525c000508ab1e000d808001bb0bfb3080045f26c8001408006f705cec08154080008908001c90287290008cd33280024080ede50018408006db12a400400568140002152cf00138081d7a3000d40818c10d3d801420801d7106c62480482b74cc0026718b0802520800ce50ef7ac82ac08039dd00badc803c24da3c002402e0dc0030051b840016080001f542a008030088238d000060802408a2b230000a8801408155290004308022023c4c00601416cc0024080110500258c80302b374c006c080063d002724805008002cf00c1ac8034cc0e6400120800d0101248080a2080028700d704817003175401b00431ec047208930a7000078800c3c9f00007a1d7e9c00580806a670010bc8042080615500691880060801a350028ec80380800af300fbcc8036,
  0x802f6f06725c802e0800757009ee8800c0826b000244e20580066685074002c081600900154c806a08003f1d0a7f0800808005cb08aec080420d247c00120800e350070e880520801505001bcc801208f2d2b000030807a080891b000374803608078ad0176f080520806b950003fc80480820e190004448092080ac8b00c8a8844823b878006c0800f6b0016b0803c080116320a3a880063c5cc4000e08138950000d0805244da8c0050080068503600480781fb2d4004c080f9cd00567c80c808000fb03d48c80540805aa101c39c80ee3f333000ec0807d03002f4880600808231000998801c08017c912cde0802453f9e8002c08000b51bdfc080a0080002b0800277054481006e0871a0b0001c4803c05bde400dc0800e3b0686348038088c64004c355c5c024c92d60c013208019b10c51f08164080005902d3c8803003ad78005a08132d9001c648136084e391000198802a19a1b400063187380014,
  0x80d4330013a4801a020540000c080217d006518804e080109300848c800a08005ad006b888014080019908005db00c4d10072083139d00055c804208034af0174b8802208020ab01b09c8002532120004259a8e400480886287000034804e080063d12bdd0800a0801b65002ae480680811e150004cc80f6081792d0000a0816c08019a3049968810a080046901b2ec82c808037450125c480085b1cec0036392b88009a0801b5900705c811c08001e7080023900ef6d0010082248700048c803808024dd0012f48094080178d000dec8014b0e57c001201e89800161318bc0060080010f42d6ec80320306c8005208045bb0015cc80f806bdd400de0803f370003e8808e0800ac10f81fc801e3e2440006008000470646808036080d531000c3c80020820335000310806ca24a7800ee0819f390006cc80aa080076100309880cc1fb1f0052e0806c67003fd4808e074a4800080844da30001b88040100001d20c6e8801801e5b8001a,
  0xc8dfa00004080358d00b718802c08008511e4f40802801a2b00060b750d0004a0803d43000a4c806c080152b000d8480160804a4500919880b4080089f89bbf0803008004c1019230807201e36c004405f20400dc08114405ee080015d8ca690812cb934a800e005fa58005408013d9003710800c088e7b3000028804e0800bc30b034480ca09d008007a059c3c003c01c2ac00460806a7b002cd0800855fdc00078085f76d000050800a08000ad1ac19c801208020630014e8806e08b3640082340c08000608002c501527c806ed409b00004beeb88001a0291ec0036178648002208027d100b7b4802a35f550005008001f300a510802e0233340098080341b0347e480ee0637680606747eac01f203e7d8002a0800841030a8c805c08004fd0c4e0480220800f29144e88800e028c7c001e0d607000524a6ea4006c,
  0x1ace000184c96f000424cbb2c004c9a2b1c00080803b030058548006193268001c0828f1f0000c080b603d77400be0800a7f01dc288102081213f000114807a126620002e0d9b8400620801e49001940805a85d87c002a0804681002be881a803d66804f20803ee700245480f894a024001608005d500f258801208000b30936e4807208003f501d2208044080025f793f88800c0809ca30010c0800c0809e47001528800408009070046e080927734ec003608009ef0f3df080e8080001f080008b18a74100b60802b3f0006dc804c091e6c00380b13ec00301327dc0088080401b000a74810a04a07801aa29c76402e80813a570005cc800408010a5015dd48054080160f00faa4804204995000b408085a500f738809c083264b00015080540824a990007388050083daad0001e8806a208f74001404d7dc00cc0801a35000f7c815a0810693005940804a171d040006,
  0x80020b6052148006021a80006808005c98845308018081855f000380803408009eb0a234880081eebd800242c1a4000100803929067da080800805e39020ae0800a0802ccb001e9c801a274058001e1fa4740016080078d1018508066080103d002d84806608007e1003fa880540800e170f2e50802c080082900645880b20808a85006c0c804a08060e900416080725f951c003608023c500e270802a08092d70023e48046080004308001855e39b1009601ce2400360801d39000c4880243edf9000060807f1500a1f480680c7f84006a0800e5701cf208020080003d04cba0848a2563bc013e08007570050d082cc080011b37fd1880040adcd000020801f3905e9cc80360800fd9015bc0800a0d2aec005c0804bcb0007e480e408024190013848024080029347662c804c0800515025224804e08003779c8af0805008053ff003a30800606f2a40028023ff40026bd2648001008018b900238880540226200020,
  0x800ddb00792c8002080029308002d700da51000c08008cb6005d8801c0803b230033c0805a25b924004202572800e60802fdd003c4c80523aaef800500804ac3001b58807c0324000072080023303668482ca0800e4b0071888014a4e5e00070080b5e7004f8080321000025cb954c804c080003db35344802008120d7000824803a1619d000860713bc018c08930dd0000dc82083602f401a603ea50000a046be4003e0536c00018040b7001ba08000b508001fd01fd4d00f2086cf370000f8803a092e8c000208002590147408010030720002a1654a400a808092ab000c0c801a0a8268007c093b10001a08071c9019f048022080092f0d7f888002080368f00283c8040969564001e08003fb03f34880923da6e40004023acc008c14863c00be080075103fdf8806808007b54bfec8804008410150002e8801e0217bc01d6129e200066019e6405a4,
  0x80009502952c8026d5d730002232ea7c00081a872c001e080009d3b8580801c13b1c8002c0801e4d0a0510803c080021d080040f00a869000c20bba0001808019db008db0801e0e07c4001007abbc006c08000b5098154801e080014b0429c080260800c891eadfc804808010f30238f4804c0863dc003e08251e7001130801808bd037000020806c0803c710017088082359cac04560509e8012c08003d1004a40807e19f614006007311c00180800b6f0b508c801491282c005401ba6400123ce920001c581c88001a31709c012044bbbc00f009c33b100001c801208059750093d08054080083f6e0638804e01d1ac00600803e1d025d5c80060800061029560c004080ce4d006d0880b00857c11000188844808d798005c0815eef000c7080122f560c0016805fe0006608032150226ec80120808a6d00b2b08026080fa97005b54801c2fccc4000c,
  0x60574004608160730000d883b00533a8002aa7a314000a124350000e033c8c0018081e2bd00007c800c080062f11f594803401f794002a34c7100006093cb9100003c805c0801ebb04c40c808810af1c006008012c100b994808a080044544e48880506f63f80016080187f03e57480424204c8000c03ae60001216899c009608002091e7ad080aa0c9af4028c0800d3f0266dc80301c46ac005422110c002408dbb0900003c801e08174fb000258800e0197540012081956b000158802e0817a53000324802002e5f4001e143fc000040899bf30000188042030a5c003c05b98c003c02286c041a0800191158b5080fc0800709041cb8801a0800fe9001c04801806b0ec006c080092505ffb4805e3b8ce0004e05a0cc0014032614003008002510172dc800c0813b0b0005748076082ad0100007881f201de4402dc,
  0x8011c306944482ea0800e712a8e8881180801915127398804e35b38c00328da5e8002e1a031c000e08014a10033d0800408065f3024df88012100002fc7151480a4257a7c009608012df0192b0809c08000ad033dd88022086762700015c800883b46c00102666f4003c08706790001bc806e17ba3002640805e49028618803a0b86d400f0119a0c002a0801fe10398a080780257100066080047f8bd96480500801fa5019d3c8012081300f001ea0806c080085f02bc58804c088cfe9000030803601f65c002c024bd40024080026500bf8c82261a584800140801877003ad0804c0948cc1000018804e0f759c008c523504001c3ff78c000c02c91c009c2ffebc000c082320100012c80b6080307107e9988094082c8430000f08110081156f00079080c4080bb1f0002b8800c08009f5004dd0802c080230b0031b8806c17bc00022e080074573dcb4810808007371340a48078,
  0x80015d016038809c0800089080008b01d401003c019e7800023d8ed4002208008710027c0803844ce10001808535490000e0801817233000060c6f74000a08294dd00009080120800d211e665480620c12c8000c0803d970004d0806c33b648009001b4d8056a08015cd002d64819808fe03f00002c80543b2a0c002e0276900110059ab0002207391400141a0ef4002e08000a3726bb880180fa158002c0ccc200022065c1c007e0826ffb0004e080180804393006cf0800208000b5080022d0ce2f50078080032b012adc80248916ec002a0592a0003a080023901a964805408026f5008a9c803630a938000c1f9140001204bcfc00600824ac002408012b506fb1c85ea3645400036080a3c700209c802a267280000c08f5580064bf56e00002080300107c99480040512c400320805bc901703080400806ff1003d5080a2,
  0x80052969683880120cbefc003c080413300b8b480400acbd9500000c800865feb400365d6ef0001808003b3036be08082249e040078080134900408c8014080866300327480960d169800220afc2c003c2922e400aa080067902a3f88226080045505048481a47b909c00206d0994000608008e129f4c8801e07a0e40066080398b047920806c081f9fd00011880040810dcb001080803001c4a0003008001670b78408080a3f04004fc080056509ee3880a809941d9000018801a0f76cc001608002ab28c968802c0800065063dc0803c08006fd0e0108804e0804b2500046480585a11940176198770001008009ef3d30b0802667d4f40016080306709d0f8801e08001cf16a2ec805c080217d01c24c806c080089b005654805a08019a31e0a7880123eb90c003c0c5744006608005f30073f0800c08007e10094d8803c0802d1d018e00801e080016108003d7025055001c03aaac002a,
  0x817eb50018c08006d3ee04001402db5c0042080064110d0a8807855370800300b169f9000008802e01bb6400029cab08001e025cc400180282dc003608003d12f2400802ac311e4000c019844000c01af8c002208007db059f5880c2025664000a0804e2b00a9e0804e0925e4f00003c805408f4609000024802c0803023068edc8024da2814004c080394d021d2c80860801f49000968801208005f300c884804684e95802c408117910001e0820a0a340403ae084a2df00021081a41174c80030074958000c6129f0004a08026830f38448006080136d2460b0800605080c0036080a28b000f08807208131e300128c802a100001379b760804e047fec002410042400883eba34000e07da10000408001f7192d08809808006bb3e20d8803c08003e5007b20801e080c6910002e480ea06a030005a01ff4c004e02fcc0006c,
  0x80094d016fbc802a0b0f2800c608009c70016bc81560801525040bc08134080075700863881de8ef8e4003608000e90e9af0801408dd93f000058805208000c50f035480ba7efdb00078080001d097680804a0d20ac001e0800ac100a7f080360825abf00016480420802a6d0cfdc0805a0802c17005c24807e03fc50005408003b30204f8810c250dd001be08093550082ac800c02671400040806e9f00dbfc803008006c53222fc805c1e9f6400be6a42e00050080028342908081fc19bac801140800fb53022e080d8080353b00e43082580800011979800804408051350026c8801c139d4000323611540012d99058001619d3f4000c10808400321fd4d000300800373043fd080289403e000020b8f6c007808129070000d480123ed39800361a856400540800d210fa91c8046c3c8b800cc08008a50066908102453abc0366080327700ec408480,
  0x8039cd00a5e480120800269017d7880060800b510741cc80069daa6000180802681007f50802a08001f31d3e2c806e45ca40007c03c198004a4cd3ec009c02f4bc00109e316c00aa08b448001c0801f010008d0803e0821b0f0001f4804e33ce6800c0080158f017228808e7b85ec007805f4540014080283f00244480340800abd19704c8042080058f00d638802c080085912a9c0801c02e3c80066088afb300002486fe60fec00196080005302b5fc8026084ab8007008000b504cf6880f208150b500151c8010080008b1d9a548018080280d00107480bc02aa1c00181f1e1c001e01ffd000360803109002b6c802808000590702e4800e01f508003a5802b400500948351000014801c029e74001408067ab0040b48028080e6e30010bc802a021a20005a080c1e1000564803e0802bcd0118308030077fb00318081544f000260810c081202b001068801e,
  0x19ca4002a57da70015e08009ad00523c801e08002770063588010080004306fb58809e08918bf0000bc800a4474c8000c1acbb000c2081b26b000094806409b96cd00000c807e080026b0061f88008063b4800b808003b300a36880443c6040001e995854009a0800b1b130e9082600800d8d0851f0804c08006110800727004069002c6c4e20005862331000183c45c00014033ff8001243319c00946dd814000c0808d3700611483c89e771c01cc0a8f840008352da4018c02f29400880bbb0c0018021474001208073e500ba0080620801e2b09c0048084bf036c004e0663c800043b019000180800029082b6080680852f690000d080600803059059e10805208009a300639c800c3fbcc400120c5490005008002c51d74f080c61524f4016c081c05d001344805a0880e6f0000d880140b9350070e0800a1f0025cc804c,
  0x800e8703122c8012078fd000480810f750026c0801808000df01ff7080ae0878f970000348070199254005c081190b000134800608024af0008b080a2080038f01700c800a040038002613d86c0004080019102e704801407138c001208821d5000028803008077410064488084475c70000c0801115000e0880421f21840112bfb9b001b60dc884004a080051b02fe1080d80801c4b03ebc0803610352c0060080cf9b00669480e408051170004cc819208017410022d8809a080010101ee64803c3d866c005408004c1d59354803c083712d00057c80b00801a93084194809c0838b6f00024481ea08008dd004fb0809808000a7419fc080100800d8100dfe080420800971002484800808486cb00005c801609a4a0007e1c695c0030080051b002cdc80142077e40264080999b00222482920819937001530821208006d300492480068ed6c000400808ebd00f0c08048080002b0537f08012080017503d32c8054,
  0x8001751d3454800e08001af15ed5880041de3b0002a0c806400fc08005ab802df4804208000e300fc0080200801f1b001f4080360800851024cdc8046080019100f3a8801a0800eed00652c80540801549001394805a080037702ac68801c0806a8d009f00803c0801ec51011a880560236240118080050904e4d48024080294704d04c8024081144900189c80e483f7b40420080207d07530c84fa0811da70001a0801808107e7000bf08016080660102427c806c088cb250000cc8002080096b0272d880120801ea102c5dc803c0e758c0060081112b00029c800603358000242c8dc800400818a2b0001088024080091d30c69080120800e75162054803208019930025188024080a9a30078e080100800007080003d8a6d814054085d580038080052f213158802a08051b900484c800c32ad6c0004080009d06678c806e0800e8f0044088004080085101659083a80817abf000e4083600a5c00004808006b90131d0814608c027100001480640809e5300102c8014,
  0x803bff003d5c80360805243018120812621549c003e0802ff50006f88676080132d07cb9c802440db7400422e482000200800b9b0062e0802a0803b210104a48006081060700064080a00800061043800807808062830077108020097d8d10000108076080b9f900021c8026039d48002808015170024a880660803b590053ac801824ab9c001e01a67000242800003591ed8805c9d29d000846b1158002401acc0000c081b529000e78803c06bcf000120801c27050b0480400800b65003c0c800608000290800115057a81005c664ac800d8080b6470007e8801608010b10277a4802a21d098005a0237b400300800c730033cc801449168c00180ce65c001c08077b9001b3c800c080025100b2ec81521e60c803fc0800e4b00af4080700820cd70003608326080bd8b0003348034082d3230002dc802408006f700e184800e01bd88002408031ed004f00803408000470651a8806c0804045050f408066,
  0x81646500072c804208001190fb9a0805c0586a8001c0447f0001e02a0e400021504900028080401b022e60808c0afcced000008802a080bf5d0016ac80040811e570017dc811488a2a400080810a83000b148030c2d88c013808028bb003de48094080046301d04c805a0800dcd40675880b60787c40024080149f004d54802a080009d2e1bc0800a08004252eb954806208018670017a88016169374000c0328bc00660800bb71fe138844001a2d8025e08d3c2b00004c80de0800e27025b20800a08013ff0b73cc8026066500007008004fd4cd6a080300762c000181b87900006080d4950054b4802a0800be103a110802a02c7fc004e418d40000e0abfd401fc2124cc005057e9d4008e08420f100015080261c14c4000a01f710002608001a30433dc801208004090f5ba080040800aa90014b88024674b50002408045bb000468801a171e5c0004,
  0x80680300f834801408268c900017c81724e559801c2080300d0166d482160800fd103f73880c608029e30006fc80240806e2900f59480860850bfd000128803408005c9161790800e08023a70c63c4801ed97f4800180fe468000c0813951003cb0801e08129fb00068c801208026c9009670806c0fe0d8019e080e611001abc81d40802fed0a44ec81b434e8040018267e1c002a08013eb026268804e08004490da10c808c08029ab0056d480307bc0dc002a0941e00012080069d8ed3848030082c54002801f7640006842940009c06d8a8008c0801ae30065908400080569b000e70808a08084af003474800801bddc00781bed4c00280808f530006cc802c0803ca7002434801802732c00a0082c7e300006c808c08740c03b208007db0134b88008ad90c8003a08001b1198ffc802608135530000f880184e2ff8001608004450167348006080144d007e90800e081177100172c8028,
  0x4386800d808004a30d01d8807608007db00921c80248854bc001a080008301eb90800a080010100dd7c80e403879c003208001610112908064080751f0005e880200801af3022498805e0800061080023307fc8d00260801951218d4080100260a0005408713930001c880aa08022b704b2cc80c608032ed000b188028080033d0699d8815e080004f58e6348030080b8c10007cc825e08001330175f0801c0800e21003ca884380de31800245b6b00005408002ab07fb788008027da801362c0394000842353c002a082e4ad0000c8801209b0d3300001c800a49b540001e080375d0593c48002080089b00230080640362b8001e301bb4001e19cbc000e60800bdd7057c480781b826c00701311b4000608003df004698805a08025b106654c80180498fc001a02890000a008002930066c080ea01d634001ac488980054080128f016cd0801e06466400ba08087cb0006a08016,
  0x74e34000608039910023d8805a08902c007e0800115064ac8801c08008bd047af0803c08039e5057c7880200934b800341318b000f00811ddd001bf080c0080043f00e07084640804e9501476882c80800119080023b010159011c099b2000180800dd32319b0800c644308000c0801e2b000a40802e02031c00420800053080025f097da1002c080004718a798803c02335000220a2b66500000c803e0801d3f0c87b08042083997d00017c80120801e4d11e8e8801006e7d8002c0801a8909bfb08052080041900515480de1c68f0003c082001d000b88803808014e700e0088034080018dce040081048f45a8006408067ab00087082fa08004bd4f733483c051eae4018c5d14f4003869ca340004086206f000024800e091162300001080120801087007954801808001a510b67c801202b4480006c1184c004808088cf00b2348036d819f0002e689ebc004ecdd6e80014103f700024,
  0x1fb180026086794001e08046a9002570804601c4c4001a8fcbf0007e0802abb0106c480a80800d877df23483ca149e50011608004698f09bc843601ac2800180801db3023ce8804207c89c002c3feeb4005a024c68008458a69000460527dc000607bb88002c08c600000a08042d3005ed4801a08412af0001b880a008009fd5c3c5880360800c2f00c6b4801e08399f5000390802610a63c000c5fd9d4002408000296a29bc803c27716c00220802e33005328805408000fb011ac08056080768b00934c80420801e89001810801e01ee9c013008b014022a94ae60008208016c303756c80d8080055d0093b4801e08016690a5f9083ce088093900004481540800f59005d3c807e080006508000c702caf1006c1ad61800061f7f7c002c080900d00037c806608003f503ddf8804ec250ac006c0800427ce4154801c360624007e0802db30078c0800e,
  0x80049d03bf60831e0831a4b00014c80060804c1b007ef880460801f4900090c801e041a90003c0800293011fe880120eb68c001a5e5040002298a78c00420801fe100fb5880200803497004f888094986a9000240800841011808801801cfc8002408007e101e8d0801e05549400240800a390b20d48018080e80f002d248024080561500210c802c03dea4003a091278007a080f37700028c8072684050004007a1300012080370703d1948122080024100eb78801c1a2ad0001805baa00012084d14009e1e908000100803c6503d3e0800601b24c005408005cb01aa8480c60946e001160567ac031e03d3b8035e08008f50185c48002080b04b00018880120800115080016704a77d0096080004f0800599036e490034080013300e34080060800c612f2e3c8066129558000808da1b30000388028089889d0000188144080358f000a80800c0815c8b0003788006d77c240072,
  0x804511011f94800c080e4530001ec801a267a1800460804bdd000ccc801808079250007d480b61d1310004201f93c009640c5e00028ac233000b40313f8002c0882c9d000070803c0800a8511f0c8803a0800305034674806c082c7b900012c83ec083ba6d00025483c4080a85500498c812203e518004c0807f61001470801a081e9c70000dc805a080094f6daee880b8083c7b100028880685fbd98001807f5b8001607a34c007e080003d080009703aa71002a911c04003c851124000208000350800107d9f40100600802a2f01c340804e030a040010082dde500005480360d49e800240801b8309ab308024080ebed00034880440800c6d5a4f00804c93100800420800107080022d01395d0002d812a000ba08194db0000ec80a008045af00132c801e0de0f00054081663f00199880300c8898009e0487fc00061bdae000180804fbb0078d080cc080d397000358818635335c0396,
  0x80011504c584800808025b100560c802808000b301a8d4801a082477b0005f88028085cecf0000a8806809c4165000008815008007271bc2c8802a080130729093c808208421001b608395b30000fc825a0815ad5000f508004080011b0abeb8801a0801acf00fadc80480800617018c1c80b2080038f289b0080623ab89c003c083c6e900016480220800265060480800808824810000508016490464006031dc34008402aef40098080396b0093c480ee080a37b000690826a2223fc00c008126890030fc80cc08010b1005ea4801a17d8b0001e05adac006c0d3a1400242f735c003a0800eef00b58080a801e2d0003e9ef4c4016e0679d800f408006d300369080ba0801a7d00276c82120801345001148800c080028100c1c0801608047a5000b9480240815bab00270c8002a3275803b4091574100002080d8080058f3fd6708088080062f0027608014080086901e2f8809608073210035d48040176f340024,
  0x40a68800560823c51000e5480640c31bc0008543ba4001208003a10215c080280894a330000f080121097ac02d2080037718bfc880302c37f8000408008330081c08020456e800046029664003c05dbdc00420a912800029d45fc00525774100054080033d05419880845dcd20005008202ff000500802abe3c9c0028080245f0a94dc803e08006fd0751a0801e02a76c00780635d400ee08063f50199c8803e09401c00dc080015108002230bfcf5006ca38e4c00aa08737bd0001288384080ed590038b081ae30fbac0006686958002a0801d0900317480140a0a3c001208016ed0083088004080137b011820806c0800047080006b04bac9000208074e1004abc808e5d9fd800e008027190109e8836c0bb5b00010080001f099cf0806c080041b0043388042bc0ba4006008173110000b48036085fd47000048801a4cd45c005a08890090001408022,
  0x96528001212c5ac000208385cd00041080160804b8500b8bc806c0800241080027700b9dd00b67598c0014808001df03a89080fe0988ac002408021d7111fac803a080052f20c23880660346d400021e6c38002a080a603004784804e1968f800a00800175080024b012589003c080082708f280801208000fb08001373aa8a500120aae0800140fcbf000640800cc701acb880cca4b11000324292ec00a608000170c600080f09e69a0038a080092512d0bc8068080a29100218c804808010af00817480760801de10080408050080c24d0035e0800612bf8c003c08079b1001ad4801e10000591c942080a6080003d08000b511cb8d015208024c5096490805e397974004407c9ac009a0800c31007de8804e0f55ec00260800137080045503f61100122c379400422dab0800d00387a8006e08263b1000db480de043a9000100813f99000c30800c0805ad3000c18807a01d83404de08016150082c88030,
  0x3efa00056315b14000a08004ff5c3be0802a0dfc2c00805d794c016608001f301488082ae08006650ec0e4800a056250007408123eb0004d8802a0809a4b000314801c08006a1175ee4804a575a28007c0808f6500099080f0084fa1b00015080ec080008308000fb104699000608018d70184fc8030d0cdb4003c08003f10800745005dbd0156313508003c0810f7b002210801e99302c00580800b57848ebc800c271cbc0054083c7370000fc809ca556f400800b4914019e0519d0005808007b501428080da0804679010d1480ba43db2800c6103f940226207a80000c02e8180024853c20002a89e7dc000c048984001408007c3038e248064080022d00705c806e086e30f0000e8809a8a005400385b0ce4004e080fc59000b788046080038f00ff84800601be700098118d2002f80800481005190828a0800e7d0011bc804e0769c00034,
  0x129f680094782b2000a20839c530004a480020806079001a08805a08014bd0016fc807e028bb8001c072f900090082fdf700081080e4080004f08001f30ddb0902dc08012cd3f0990800808001cd010180802a0841a6100005c803a080166d07ba98809e080046300655c800a080181300cc18804804c9c8008088c768004c0801a890009c08026041f5400fc815d2c00ba091e8ef000028818408200dd00018080060824f9b00018c800808028210010e4800608001cf0088e8804808034c9001298806403c000000c0ae9a800563a9cfc00280800065069a2c801a080164f01346886160801387074cc48032047d2800ee08039eb0543e4804a080830b0011488018083c80500033880465e5bac00500c4898b000004802e02460000142a6428006c450d0000120800251215d2c801c080160900261c800c100009710f3748036ad30a00170080042d005fc0800a0968dc00029307a80064,
  0x80004f63b00080041c1298003c080130d01098080260205ac001c0800035080017f06f415002a0800c2f002d4880660ba6240060020904004e08000354b558080d408027c1005b1880400d21980030080051b02d498806eaf77340076080037108009710040b106300801633026b50807e080103f02646c806e080485b019b6880160703bc005c01a864001ecc4538008a08234170002ec801ea8f838002e1ee9f4003c080017b060924803e080826f00278881120dee6400500802e03003b5c802e080019906448880c608000fb08004c702e4ad002012baec00b208000ef080010102fad9000e4815c4000a080609d00055880e4080011b307f50805c080022321b458800601d62c001e0f2e70005a3b715401380801a2104e82c80760806b23001aa082366b3e0c0040ab98f4007e0863cc100010880680aafa800640800265be52a08014084f3090002c880d2087387300005c81067415580200,
  0x1037600042080a7fb0076048010080a457002424801a222ce8000408035bf00cc00804e27b16c001e3e170800380876457000038818c089f1f700002087c0bb6e60001a1a249c0054aa33240040080138b06263480120630600030080232901f7408020080026508003b3019a010004499cc8005008012470135e88024046690000a0802ba500344480125daff8002c080077901ef80804e24cfd40016080e6210007c8800c01e4e000180221d0012e21712c0040024c54003c01fd34002c03157c0006081fb3100047880400802f41001578801408071c30037308016021da400120800727370440802c151a98028805d368033c3af2e001a40a37a8021408000a703fcf08032080019900a1cc8054d747ac0006112f88001629e704009c08070ed00bd5480060801e0b00187880140800655003040803a35598c0026,
  0x800923001ce8816c88ed5000e408632800380353f8008e188724000e08002410102e0820e09a95c046e69da5800140bab000042d3c0fc001804ecac0004080031d007524801e0803ea10287e880e073c348007008006ad005e98801e02e7c40026776ba0001c083f8870003488002080187100428c80242368f4001808065e301369c800a08004092c95c8802a08e95c00260ab6c8004801b1580010502f0800da0801fff00e03c80ca08000975c2380804a0cbd3400760800035080003d0d140100122236d402480ccbbc00220800a8b005e68807a08351110002bc801805ab8c02ce080013d0800287073f39026a08001c1925824808008004b1063094807e11e7d80018148f580004117cc00008080064100271080520f903c00085ab4140022080c3cb007b18801e08019a300309c806218416800e4084430f0000508048,
  0xa0004d00000c80241791b40042037818001a0254a400760812505000c48800608040bd030f9c801a1cbf8800160800a7510a2ec80060801387002a6080200803215001ea0801e0801b6b027484804804421c00be08d706f0000188140135b08000a4154ac009e0680d80004080013713cf80803c019c38007e093e75b00003c80020f2c0800a855c28802b6154734006c04496400382bee2402fe0800dc905560881fe0516b4002c72a6ac0054080047f004b94802a0811eff0023a8809c082298b000280800c1c4d38000a100002f568bcc805c3954dc002801a18400320f975800180800ce511dcc8800ab63a54003608054e9000c78806eced4f4000608006fd05b390803608018c104cf84801e8a755800282098f8002002c398004e08047dd02879c8006d21bb00040080006d98fe50801a7f3f4c002a,
  0x4275c0001e080585b000bf480b4081233700021c803208078fb0002088070080031d123c78836c081656500138082dc08000df03e0588018253308010a1dba3c018a12b2b0016208027c508706c8050044fec00101b7fbc001209ed5010000188038085999900005880363e8544000c05931400c407f7c400020830367000058803a082f63500030c806e86e7c8000c084361f0003e0806616047400065d0ea8001608011690bb53c80322c0f68001e080059501c0048042080092f1a133880d208015f700859480640807d8f0068048014080235300098c838a5bb9500058080006508001670527a1021808008c3006a3080722c604403cc1a20cc00284d6f4c0036c8275800060ac9c7100000c80120818041000108804806a5780024620f700018080006b08001eb02ff41008c1445f8001c1800011577a70802467cdb8001e08109c9001df4802c08040870007fc8028,
  0x4c98000720800edb649a34800e080db25000380801c793038001402242000ca4a106c005c624c94006a080006d0aaa00832a0802a6d0255e481401709440012081a945000ce8800c08fb539000050807808003591900008034080150500871880de09e0dc02b20806c91008178800e03612400281e482400180800cf7001314803e03c9a0004e084103900004480ba0800dc96304f0808204e3b400cc0807b1d00039c80f00804b0d00048c80020800a4900a9d080300d3cd0001608004810056ac8042587dc0000c080085d02ec68801e08000c5080017b07644d00ec056764023e0810895001728818e080167500e8e4814a1614f800a808230f9000c8881fe0800833017b1c80a27cf8f8008208001910095c4800c082dad300063c803e04fac0001c0895ac5000018800c1ab7d0000808012b30b1d60801002afc0008c081159300360880041e01200002080d531000c34802e,
  0x78c540242058838003a081244f00012c802609feed7000008800c08011c5011170801c081bfa70000a880420804d8d02069480ae080215b14902880480810a8f00016880260811a7300430c802e7f6740003608039950047c4800261be30007202ea84007c1d5b6c002408079690008048054080107b00633c805608012710207f880300801d5d00aaf880120376cc0012081423d0011f08006080146f01af9c804e08002bd0051288012091bf6f00001480960674a801080801ec700b9a8805a0801c2b0244c481c8080018d08005c901258501da0800e570b06f08288080004f080011b038b61005259d48c0030083a5cd0005f480300a8e9400780db984001e3c609000326b489c007004373400440809a8b0009c4806408010210670d4801e080064d002940801208298f7000504800e029b0000783094d000ac04543800300844c8005a048edc009613c39800301c045800cc,
  0x22968c004e08005770fded880ba0800be1589a64800604aa4800420b886c0018829374002c08001c92566fc80064008a000583047d0002a080009542ea6c80740ccc2c00942ecbb4002008003fb0742ac803a08001e70800301014329001a082e11d00020c8010081892900111c80a40807aa1008864803c080082902442480f408010fd17a15c81aa0800a13002c28802408043e1047b8084b008007cf5d3720804a08018c705d83c8040231654003e08418cd000050801808030370372a0805401c14801c60650c40140080071f011e4c800a036018000808001eb01bd2880820a13c4001409b9cdf00001480480800b6f01fe7c8024081edf90000a480fa080444504ce30800208008f5002ef48066528040002ac60efc004668d2a0004a08020ed0009f4800a080490d002ad88024080036d0212d08026118ad4006601e3c8007cc0ac20005096ae4000e27860840348,
  0x80b71d00203c800a080040f014088806e2722e4003ab3a768003c023fa000cc080008b7b6468800608000352a22a4802028896401180800a6100cc6c8368080a39700e4c480300499cc0016837f30002408001d3080048100cdc9005c08004fd0869f080520a48ee100000c8014200c3c006a4e381001b808005b3005aa082b008004ffb69c40800203b704001e218900002a0ab0d40024080089b0e486c800a041f7000246292c80054080003d5557e080680944e2d00001080783d42a0003a0a47cc001201e498008408008e997fe00802008006f10a64c0802e0805dc100264c80240803d7b032b74808a08016c300562880da022a2403cc1bf5fc001e34d080003a279f8401980801d9500c6b4802a08001a33e28a880c608101230011ac803e0807a57000c8081ec0801c1300eff8804865d388000a08028f7085344807208003590095a080020802b330036748004,
  0x5e5318002c1e223000520801d09000bdc80360802c690061208020080015b0258a0801c05659800241385a0009074a240000c082398004427a4e00046719e74009808006531003248082080010f4b01e0813a01b3c4048608091450075a0839608025810cce5c803a08001cf01f440800c59daf8004aaecee400103937bc0002041b3000062e6d2c004c08021f1000774800e2bb910000a0800d0100168c80360800509003030805c080062302a728800a0e8be4005a080c7e1000630807408007276ae898803c080001f07fd50800a0ff564003c04c2fc00360801d2104933880300800b8d001968801e25a7b4006608056750213f084ec0800425027f188302084c57f0000348006ad8298002805e2180068081a2c900032880b208017270320c4804808001850380dc800e319a18000a029e5c005008019ed0010ac804807b32c000c,
  0x831c85000198807eab61d4005c080051b02d3bc803c2f722400960800419003fe080fc08002f59551088360021088015a302acc006831ab0c002a08009a300523080d202ab84004808004cf05c7bc80580a224c005a08018d100214881a610717c000c1abcdc0018019f6c000a324e100054071ec8004414cc60003a2d849c001808087c500068480120808c5d0081d8800c1e4500017c080319f0211e88034a5fea00132080004f61dba484a0080201d09f604806008391bd0005b4800c08012b91a9ca4806618add80006080025f00628480700802f7d0009fc8084b7e9c4009e081186d0001788012080049d61d6cc802208002410f36c0801a08059f50062fc801e082b1bd000190810e0801edd003df4809a747f00001408312dd00005880ba180002b0b881c8078206df4001e1b6fe800040800397008eb08008080164f07e02080421a7e84000a,
  0x80268f005e88800a2d1eb4004e08001b70169f8803c0c8bb0004a080cb650003ec800608006fb041db080549f720800a80905d3100002880345e35f0007a080d67b002494802433f284002a084bdfd000200803008000e504ff6080c62d1cdc007235f9f0017e08d0e400ae1ba7b800029ceb7c004806797c01540567cc01520800d0f12086880b40800bb90054b0802a08008cb0136e480700803bf500c27c802408023c500ce048030110cf40048284c7c00120e7f0000203bb3c0000a080b0e9000a8c800808007610baefc804227e16801f008000e9341b38811c08000c5094a00808208006a10022148008ab602c02fe082c47100021081440671e8004408028f70141e0807208d781f00002c807e0fbe000016080011b0505bc807808003ad02f3ac804423781400227389780054030c300036374fac004824663c001e,
  0x80738100084080c0590c4002700208e005b408002870effc8801211c1bc00101aee6c004808002d737968c802a084d9230002708002080098f639314801201dcf800646f31e0007e08503cb00006c811c08025190049e4804e0803d1f050a50803008021a107921080047ee41800420802beb001b9c800ec0275800240373400040080030508003c7008041002408016390022088014724790008e08019b501cf5c80bc76931c01120800a8b019b488026329b3c008a080885100c3588022080065b03507c8084080096b00c7148074080246b0399a480480802f0901dbcc80344574c4000608032cb07b480803e0d5de40052083a901000060855e0ccdec015608001cf0800655007c3900021e1bdc00240801d3f00912480660801cb50460a0800a0800e5d3aed8c80e008002cf05050c800a190a88001462db90001c0808329005238801e21531c011008026dd00577c8012083e0330005088030,
  0x80585d001ae080700552000020080028d049b408004080b31d00925880d20276540042578df0000e033f640016080006504639880800802c170084888034080009d01bc60803c08225ad000078807808043b5001d88801e46edbc0008063c4400540801cf90027bc809601e248011e08011d7001a4c803209893804081c38880094080039708004eb006a810392080215f00ead480820256f8001e039aa40006080008b08006490309910024080b687000198801808036070231788002289b1400c608010030048b88004100000b66180080024c817c004002273400180800dc9173814800203d80800280da6e80050025528006016f46800780845f310000c88036080157d02981c80420800377376b58801c08083d500048080483fe850001e08002b3107994801204b510001a728a2c0022101ec80074080032b03ac3080880a0aa0001e083df7b00003c8012,
  0x8000df08005fb00ff81003a07d88c001a0801421000ea8804664d5ec00c833261401f80800ae72b635481de080059f80f250803e0827dab0002748016092f28004e08000c705d54c803c1a7c9c002408037d500dac4800c080024bb43ffc800875532c005e0800125cccc7880560800851006e6c8028080591b00e8a480020800eb701bc38804e36ef74007e0800d79001550806a15c174001e1bfa800054082a5800d80800d8b04837881080801aab017b6880ce54b6a4007830cf8c013e08023c910961080be1c63d40002080004f0b0450801808000b3c81da08004089fdeb000048802408002e70869d080440802659005ae8805a3ac9dc0046082f1790002b8800c08054fd02af9080249cc6d8048208164c30006648088082e3fd0000b4806208003e5114d7080480800095080030109e98101260800805001bac80040800955003edc80482addac0026cf2cf000d604278c0030080245f004bb48032,
  0x801475007838836c0800527095800807808031c30132b080226eff7c004e0816e83000690801804b60000ba1069a4003cd2558c0002080353b0014b082683acec00204285be800540803db502b050801a0809b2f007d4480182340040046080003b03bd6080680803f590209b0815a199ee4001808004a9003ec4803e0817dfd000530803608002e3023e5480480edc740058260a9c002a499e9000e608299f30006a4801e03e46802988948e801c8080048b3ae5588030080095fa589b880420839847000144801adb49d000480800859004f008058427c50006808002a1007e80803c08013ff29a8688018a0a0a80006080121f0ea81480220803517001638802408015d7001d408060b8f38000323c9e0c00cc01cea404686d26a400104d7c24000c08004b101bb348002080031d008b58806cd97560004095d360003808008690049708018,
  0x8017bf001538801c0800013080003b599401001a0cf6dc00400734040012080b66f0001688030080166f0df1b8801808002ef00a098809e08020fb02173c80dc0801d3f057d8c804406e2dc01960802cdb05f790807808008bd1d250080320800e5d032bfc80a808000fb03d384804621abc00030080049302d960802a0b8ee401fa0638d8001808000ad171728801202155c003c0808957002b84801c0805297002f3480ae08001df018738802a080503f00e25c808a08008f5389df08098050c2000e20966cc00263908900192080074b051e14817e0800eb9000f90803808146cf001d80808e1b993c021208000d3080032b0341c10190081abcd0001e0802c0a0c62900000880220816da7000174800e080156b02240880ca0800f4f00d17c801a080708d003b608004080ca75003b28808a0800d85210684809815308c004219edd00012080005308263480040803263063ffc8096064f980024080d7ad0004508024a0dec80008,
  0x186c980010058ae8001408003e500c8008078080909d000410801c01e4c80068080074577cbd88094080c73100096082120294dc001c081109300410480780f6594007880925c010a0801edd000ad0806c778b580010051528001e030dbc0084080be8d00012c800e08050b700f12880100813931000438800206975400309c30ec005808002ab1af19c801409b5cc000c08002330564dc8064080bbc9000a8c80208187640028080010d24a074803e08afe0d0000b081800801459000df08138080026b472e8080362f445400ea0b5e400004080753d0038e880480800e7564cd588026083c3f1000454804ea193c0005e3257dc01703d34cc004c080610f000354807e080d2a7000db0802604eaf4000c04c0e40022944e980036080321702ceec8060188304005a134028001e0800b23002484807820f70c01fa69c6f80258,
  0x8002d709b95882b80d04b80066ca1dcc00480808bf7002004801e2059b0001433a5f800a0bc8a2800fc080060d029850804e08007b5405e7c80ba25db2002c60800e2702e1a480100803055001c8c8038082060f00008c80b20800c2f0c0960802008000291437a080640811ca5000528801e0508d40068080357704ff7c800602e540001264231c002208000d3404e68806252dd5c005a27556001020801b250077cc8040080015b08001bb0c0f9d406e08002c5005f80804e080062b0b037483be0b3a1800665acd14000e0804d51036b808024085afc5000118813808064390009e88084080055100bd4080880803b45001590806e0801e8f07c6b481560d43980012058a0c003421ecac0006080078d00e730802a082b22500030c811601c850002e75b67c001ecfb7180038080386f0063388028082ccbf00007880d208001df335ff4800c08016db00147c8210020d3c004a,
  0x4af40001a080890b0040cc80160801d1b0014a0801e6508ec00c82e1fbc0012082e6090003108054081181f002e288060082842f000bf880be02a00c015e0806c97001550801608000611df5ec808408021490429cc80300801e9501773c80bc08011c506bc3c80423808c00004080004f080048b0bc1a9008c5112e0001608001c904d1fc81f20583b0017402e8d80018080273503ce588026675a64004e0f7df000d6027084006808001d301e34480240807dbd008a7c800a0459a80006080005311835c80320804bbf000e388018080018500cef8801203c4cc027418072c00d42e4d14012c080b1730001e4804c025e2400aaccf3a000f008001153a1840806a030fb4002c2820dc0022c580b000960800e571e0264809208008db00778080de01cbc4005e0800ddb2b1c28806e597a34001002e3ec0026080b32d000440802408016e5000ef880d0,
  0xaf302c001a0805461004d98800c080312d0008c0802a057694002e020b500038082dff10001a080220952bc002c08019b5001214808e082202d0001f8800e080254300ba4480c0029a2c0096089d79b0000a08078080006108000df09e7510106080691701eedc803801a71c0070080685d000fb480620809787001f30809a1c3d04007a1a6d0800ba080392503df0481e40800c5b001bcc80ce0807255014a50813854f860000c080e58500032880b830f558003e51ce4400960803e2f0037f08046080025915345c800ca77ad400060800469003b40802a02268c00180800c25039c6c803608020ed069630801e080062b0167dc806e0dcaf80130080cdc100391881a606376c026a0803ebf0014a8801c0fe100002c4145f800221f8b9400c808006f1015f8c84500801229001e4c800608093c70005a8802e08034ff0110f48012080c2890001f880066c597c00740953cc003a,
  0x5d5234006014d96400e2080337300207081a007b890027608018b3000ba4808e0800b1b027a9881c401d80000220800d3f029d54805a08009e3010cc88098080004908001f30497c9026e28b18c003eab5f8000760802ab9001794807a924220003c0804b6d001a98800a0800c2f040404803804bb54002a080109d0100d0801c0801f390efbc8801808f1c99000018800e080161b000b5c80180800ce3097ba48016080002b08000670879910018080031d006b40802a4fb03c002a054b5802644c5ff0001a29728c018a0801e6d0fdf088540080fd510024d88042084c54002c152edc00180816ed7002cbc805a08003d70090b8802e08040210160d4800601a2e000740337e800840819e23000830800608005f300592c8040080833300b304803208300770004008006c044cc001e0800cb90034b880180818013000a88802e020ff4002070dd34001c63768c000e080089f2fc3688046,
  0x8038990014908070081a0c5001b90808a34ee1c00d80c441c000208051a1038e7881081a5da80196081e04900038484ce01ee1000660801223163c148014081a4e3001cdc801e08015050105a0801c1f4988003c080ba0d0031b0800c034908000c0800f4705c88080444cde2800a0082d3ef000a38805c080187d004300803008004274db9a0802843b51000085d0d40000a080017f0a1004804eafb210003e0800257013b648054084b7270002fc82f408009a309dc9c810255f180011a0800949041a8c83b842df4400f808377d100026c80340832f5100093c8084080046302c88c800e0c7be000040800f43034ed88024cea5700032120d64001008179290007ec8030080413300051c8038085ac7700003480640800119b4f5ac800e08001c90a07788028036798000c045d5000240d3158001e03afd400901e31440038080028154d42c804601c6b0003e,
  0xe0594000408003fd003b7c83ba056c400012082b555000654800e08011c5069e8080460802e5b011a248038026fd405500805f65007a1c8138080f7b10030b4805c084845b00023c800406c38400020800b154c6030802aaa8a14000a0801ff3000c1880123bb3d4000c08000470701dc8002122908003c0826303000e908006aface4003a08011590028b0801e11d8dc000c0819201000ec480260801b6b073d30801e0b1d3400a69c6c18001426ce40001208fed7700002c800a25dbc8009e6100e40714080029501450480de080092b02720881140800647049ac080ac44fbc8003282741400060801b3b0c2e288034081c5130017708012092afff00000c803208e6a80024323b40004008002650b91c0801a19894c002808017d500d2e48012080205f001f08804208008bd13abec800c0e7d74002c028d9c0010835284001808001c948c00c8062,
  0x5e9cc8002a4b9a14001408007b5274544801608027af0677d0803008044f9045db08060081d7bf000db08114080007104405880080a3ed63000008804ece9e4c002a080043f0820188030595da8007608012d100411c800e080018d06ea4080e819275000421273d4005c22517c02be080075701eea8802e0805efd00bbbc8048048ad400080246bc001c06948c00360805209001f3880241c54500006cff27c0012094ce000500800595009800810e097c040052082865d0000c080d808006b9004dd082d208089d101381481020d3018001c085a4f9000030800676a34c00d2080030503ea0080900800e27003c60800e13d93c002808000979e10848020a36fe4001c08014750356648008a9fc04006608001b100a3a080c40801b23038e38802a08d324019a67ae3000164f2c24001e08002e7030c488098045ea8000407ac70001a,
  0x8001cd0327f4801e147a1000100800fa303fed08050080127900f730805e0b68ec0024080028100efc480c22ffba8003a11a5dc00480815cb9000774805a15c270002403e50800780d3d880264080011b14a75080246c6c780038bebb7800b20197dc0132019d10001a01b9140082463de8001a14eaec000409ee14004402fc6c006422e42c027e0800313015b3080b80800f0d0192c0808a0800b9906f24c81dc8349040054466dbc00060253c0001808006fb073ed0804c474fd8002a92fa540014080ca0700314c82260801df904e57080a4080013dcbfe188006081798300058c804602b6b0013419fe58002e08266450001bc8006080009708000b50b9a010030080eb31004f20800e2e7b7c000a035670027818e680004208000c108000ef03109d00d6078bd00218084c3bb0000a0823a034274000a,
  0xd816b0012e0807d450181548036080cdf1003f888010112c38001218b7b4006008008cb002ab4800e0809b630002c88058080009d08000bf035b390020b4d83801d222779c04dc080006d0369a4802408003f5006c0480160800329031d58808c0801b2f073cd0806c038258001008004c735ea28804e087ff31000024803008023dd015c8480d40800c8300fddc8088022494002a0802b990011d080680202c00024080067f006b08804e36e60c00160800043097770805a02f01c006e0815061000320801224220401960cf45002b231380c002459289c001403cd840030085af7f000034801e0801f39000e2080480803d3f0284b0804608005172ac45c81201ccbfc01ee0802f81001ee880e83d5eb8000e2ebe740048b18e9c006c6ce26c00420800167013bd0806a019f140012080a4ef00ce58802408024f70009f0814606082401c208005bf003e8080ea,
  0x80067f0938a4801c02259c0188081fd3f000fa4804608000ef9df42880500822625000238801c54dbc00030087b3f100006080a4089c9bb00006880e20da24400aa080024b173d80803448be0802a6080085113f4dc80681cd884003401af9400144ca03c0006282b20004608453d900030c805008014cb0066448142082780f000150836208001f3011a64800407170c009e08000c712cc0880340801b470009c080320374fc00301afa2c00400d2b94000608011a5105bd0800808089ef0004a08040026be0017c080a6df0015f8805208ae59b00009c8050080148d0810ac80465e9d8800d80807669000438808c081b0370007d0807c0805c6f0141a881ca934aec00a8080132d00445c80b8080321d00789c813418503c0024c9c8740034080099b458814800e48caf0002ec32b5c001408075bb0053d4803c33babc00960279e8002808086390009d88084,
  0x4eb4c001250c7c0014408070cf011bc880243bceb000241dba580062080015d00bb7c8006080cae50003588054c4bc50006c081d567001388807608019790071c4806608008410cb160804408001990d42588460020b080110080098f400ad8801601e54c0066080007f0b01c080600800089080011501c2010002086b9400280801459004014807412c0340018080538f00091c806c3e6714003c1aec94003602e868002e08000e503645c80444fafe4002a0800abd028460801201de5400160800047233f70800e08509d700032c80100800175046014804e3938b8009c04284000f0080017f0364e0844a6daeec00c8081ab370001ac80100258840020080289f0990d4805808003d1c9f33c80c8080ba17000ed4802208076db00b9e88038020a38004208007272e2a6c80240898b400b208000979e86c8805c023f0001d401b088003435caf00002,
  0xc24e8007ca755f0002408000f1014f28808a06faec003c080152b303bac8060080a7d10006fc800817ddac005a0370b801f6080087100cc5484e215dc48002250f79c000e08008a54c2158800c4ab15000880ca9e0000c1a00e80044028640004808095b700c19080c408090fd0015d88002080020b008c8c8090080035b0130e480300e227c002404d11c005a507ae8000a0805b49004c5c8042080327700e250802608009fd01121c80280800b9385f614805a062dc0009612c84c00ba0959a0004a3ebbf401240e97fc00300800623228e1c802609014710000288172056e8c00da4043800036087af9b000044800607c79800180800fb5017b488058080011b08fb38805a08004bd17064c801e081e44f0007f881b8080044318a53881180800e5d1107d8811008045ad00113881200801a89012368805e0804e0b00060c80860801ecb06ccd08106,
  0x8001a504fd4c80500862ac02ec05ebcc044a0806ddb0106f880620bfc7b500000480222eb6600026ae1a8c002a76ba40001c0800a99068088801e94ca6400500802c81012f34804e24f8f0000c8a1588003c986c00009002ace00024080838f0042688028d79cb801b6085be8f00015c803e08004ff3d09a08036080a5d300089c801c081b09d00009c802008002390093c480b208058a30280f8806201c6c400c00801aff004444807e050948001808020891670c88154080007f025e008030062ca001340853d8009a03284400080801f51029f548082163b90002c0802ae300f8c8830a08358e10004a480da596c30009a080107b002d9c80f8082fc7100025480120718b80172019e24000c5b671c0006080010d0800199091f810038030d70000608031450018c4803a9331b0001805e02000440921d9b000028804e0811f0b00041c802a,
  0x80a0e500b37c8044080130700295c80280830781000204808c08001bb05cc0c804e248830002808000530376e080180801565003f9080063fa67401260806dcf019998800e431d5c0028080396b00ef04803863e8b4001c080c18b003414800808de12d0000148018080c0d700617c801c080169713a12480b408000df0236c4808c07909c0084a95c64019608071210034f8800282307c016008011a12608748416086b62d000028803408037750004808006080103f00162c801a0fbfc00088203190026001ee5001440802195002258804c080108701989080980244a000460d3374000e08004a9004508801ed963c4000a08001e7080052701ca8900420339b4004a1076900010080266900177080140805aa900101880821cce9c00120800277023760802c08008ad456f98800c080082701a57080b2ad63c4010e020f70002a0801a89032e5c803003e03400300807087005dfc8054,
  0xee720001208004630090dc801e08057af009040801e081a8570002cc801208000df034120801e3c99d400460800bb729da388002080089b05f5ac80069d4728005a835a74000c081386b00058c8034094c9e70000248032084075f000070806c58eff800480801d3f0018c8820a08002830a618c801e080116f00111882988cdc18001e080d39300084c800c08003a1005fdc80480802dc500aa7c845e34e8d8003408019a9034b008014082393900056880640821c8300015080020804dcf001d54801e08004a33b6110806a08005270199ec80320801223092e28800a08c0cb900003c80180804e79000354801e08497b10000a880380801327091f28802255ac7c0008080060d03c814802e0800f0d3635e8800c080051b021660807a03c134007608027c1042900814a08002b300666c800e0322f0001c081695b000af880080845a8002808565d3000078823c098a400010193fe006bc08007eb005d888012080055d01b65c8004,
  0x824139000f28803a03585c001a080051b0057508036080015d06a0c480cc08091bb0006c4802e0800061080040f0765f100600806a4b00b97080c8080040900862080dc91aec8000e03175c02940821bc30005cc822c080006104a2bc80b008004c718176c829408003590800397005e4d000a080085905bef0807a081c4dd000704800c02b42c00040802f0501d0f4801e080080500d560801e0298bc00de03aea80008080077900b8188010080a6910002e88032514324002e09fb28004808008bf002cb8807408d0ea100004080a2021034001601be70000808009f701d9c0801c086579b0001c88084080044f08e08080ea080413b001a94826a080531d01eb288062080d9a5001694808a36ef00002e0814aa9000894807e0c25380008100b9801365c3994001e08000e30a593083ea68c07c006213e148003403d950000c08002590232c880141b9a70003063ae70000aa45e0c000e,
  0x82137900054480302b3b94000c77f6d400060800a4901a96080c4080d50d000378801a080bee500724c80700800b2d0079bc80261695680018064f58002e080f9a3000294802050f054000a08002770186488020023738006c1ebf0000820ac9d40038080088300ab648006080061703a18080601af2c000768405640006080136715379881087e4cc800200800821017f98807c0834c3f00018080e4080388f004ab8821c0800bfb00738080020800ed10094b48060bd14740066080a1ed0002b0802408008ef9d25f880ba2e6ce4003a080c365000240809c0f9f78002008a4580018080dcb5007948806c178b40000a7041cc003e08000e3080024b0128b140420c899c0018083434300004c802e1bf120003008000bf7ae140803208004c10040dc8180080062305737c80fa0802d49038cb8826408003c706dc20803602beb4000c1ce0e400261aa470000c,
  0x5b6b6400c40f480c0006240f9000140800b9302b3b8804008c5dc500004880261571a40076306e70000c080ac7f00076880da0802e6f007864804809bfd8500001c8048080366103f154802e2e4d48032a197db4067e081c5ad000498804208016a903015c802041b0f4000408007db0f7aac801808e068f000054803e08029a1015a40801601e15c00020902b000240802f0b0206988064669900000e0804ecd00038c80c40cbd540002080b9cb00a44880060801a3505e304800c019a14000a080018d09b0a0802608009eb5983c4803c080006b0f0a548034080201116b714803e23588800580f72d800a8993eb80086088d75100001c800601aba00024080009501d84880360804d05038ac482c208008a5017ad881b80800709078f88803c08000a30fa940802203201c003c08004930039cc8056080089b001d9880d608012734510bc83fc3793d400065386c80062,
  0x801d5303ccf081b0080150b02ba70802c0b494ad00000884d83bf2f802760865245000024804408000c10bc99c804605fe08001204b924005008007db1780cc800a1d1e10004a080051700c69480127476f8002a080064d0029748022092760000e08165ef00173c806c08008cb04cc84800c24bdec000c0ae49400b80802221001d34806e06593000f00800c25001d50802eb8a634003804dd1400521000059adf9a080b40800bcf00685880060801b590b813480380801fe105bebc8112019cc8000e0806553007834800c080123700181c809407926c00921ce5d8064c08009eb19398080020800da30076b4801e08019fd0101c0807608004490a0dac80120800869060e10800208000df01f504800415aa3400120802a6d01ad008260082d331000140803a027cfc000c08006ad1f7034805c6f12d4002408024bb01765c804c28da9c0008227f9c00060804273000400801e,
  0x80010f05314c8190080013d080041b02ab3501a60304b8000a080319900269480080800119394784800428364400a8080048b013374802001d7ac0028080010f74955c80f0033eac00260808b090001c0805808003011a17b0807a0f07b401020800061b0ee38819216c694000c08001a579799c800a25d7d8003c0800b5d002b5080420800aab001c5c80140800fe911312c800a0800025129d50802c08d09c3000038805e082d9f700033c82ae080027705d0e0836c18000117914b8c00a884e74004ad01f20001c57c8b8008a08002392b55ac801e0332e8001808019c7000c78801e09bcd4300000c8012b5a5f8004208007d3015e048176080087100a01880061a13d40070080397903ff84800e5a61f000060802a2502452c803c0bfeb400700800755096cb4800608007570edf6080668f21f4000808005ab080092f002e3d00ca080017509303080140800b6f01650880665957e4001c68ce8c008a,
  0x9eef880016083f18500021c806c0800a49023844800e01d9d8004c2d3960000e08005e7110c5c80120850a1f0000a080902f2b8000b21a064c002012cc7400400800347ad9994803e0835ab50000a080548880e8005808003a10bbf6880800832a9d0002f88354080009d02c4e08034080269f004d28803208805d500001c802208002230160b0800608003c70c414c803c080079f00593481040809589001eec8256080044503a1288092b662ac0258080658f005c9c800408003e500732c8006024b10003e0d546c007808017e102b5348034080611b00eebc80608688fc003840222c00181000035cad02c800a080ecb9002fb880360285cc002608f6b0000a3f4a94000e085580006c4f4b18001608806f900005480060800185010ef0804e080015b01db74800608059b1000378804e080aa71001164800cb247cc00c20385d0011408001a301bf68814e0802b27000da482b4,
  0x800161018ac4810c1000071134b8c80d8052c2c00149da26400a8084566500019c80580800683074964803e172c780070505ab80014d899d00082080039786097c80500802db50044e4810c0801c990236ac8060ce9b14014433902406c80888607000134802e082ba030006008006725394008c20b084003a08006530b3d7880d48c3d40002a08000df10d57c801c93d794000c0804a2300698480a808008ef5a97a4800e08009070067d0804008004bd017cd0800c080193304fd58800e39569c00429d5e18006c1d33e00010084564300048080082912f0004e0899ac900008c803c080064141d32c802203fc180014080119b088070806a61b87c003c29eb54000208090950031a080e40812db7000a288078080010f052828810c08c4f91000030826408016d90035e880b408004d58f2e6080f208001330800527028455000a0378180038080599f00027881d2080a09d008c1c80fe,
  0x29c6002fe685b0c025408002a5041d5c828e08126000120c5804500000480160801b6b022b30808004c2b0000a0988d3100000c801408cf0d7000034808a080038f04a380800c08025b100fbc8800cbd7bb00004082d48b0000d8800e24cc4c0016080014b00c60080061a8164000c64db2c00ba080830b000468802c0802bf30146f080ba08199ff000094800a0517c8001a028034009c394a2c00280f1644009811d754004657237000c00801d2300369087e8080032b00664080cc663b08001c02f2b0000e5ae294001008018d1114fcc8002080154100185080240811d350045e8800408002413425a0803cbca078000601eedc002c0fc3d400ac081ec43000f9c8008019cf400241889ec000607c6a8001e4c748c003a081e691000d68806e08003050a6dbc802a03483800220807439000c3c800ec0ee480012,
  0x86320b00010080be05054400680a225400360641f8001c080014b00f0f08018080001f080004f071b21000ecd2a340034080008308000c707146d005403ed2400ae081a4c10000d8800c081485d001a40803e08041f900057480240816033000364804c08019ed12c96c800e23db980060188c48014e080332f03a35c809808027d1043814808208b059100007880482a5bf8028a0802d610004fc809468d9cc0174118e540168080098f078d148050093cac019c08012b50b979c809208011a50087c88034080002b115590800201a32c00be0810d2d0005d080e001ab10001e99a34c001608001b70228a8800808047c30062a88066b1b23c0094082b9630000cc804a080d2fd001190801027ff9000140a5e08005e0800e75002574808a42e02800fc0813e6d000600808459ff5800920801b410181dc80189abae400940804ac300132c80380865dc0052080143b0288488044,
  0x1bf504004e0260e80062082800d0000a4801818fb0c001c442e9c002a0801b590da1488014cf4750003016e9500048080340f00b0c080067c4d8c00ca08005d520ce20800c093ecc500001880060805b4b0036b4800e08013eb0030e0807e0800469006ba4803401d75400480842787000054808c35eebc002a04d0000010080006b0b2b60c3ce080185502396c80f6082354500098882ac0800b5704490080ba1cfad4005e0838c0b000630801e6cf27c001808001b70206c48054081876100024c80660800761011130806c08074e1007d58803808001cf08006df010aa90034062ac0003c1598e800960801ae31cb72c80da5f4db800280e8de8000e080142f007f3c801c080007f0602ac8134080062f003a048004080007150f91c8038080028d03ec1480a08a993c00f218ca4000a2b178dc006408016cf01125c80b0081ca690003bc817e1e9a3801a608091d90022cc8246,
  0x80179b010a28833e080707500a59480181eea5c00062bbd90001e082705f0004b4800a080009d080010d082f210038080d375003e30801601ce3c00240994ec0066022bf0000201975c010c5a4efc004e080142f1dd8b88018080059f0123d880660805245022e24804a23a0080052412a1c02a208003b3036bc0822e03f0f4024a08017ff1c43d080480806c7d0030c0802608000a7040654805a08e39870000408016080028102f27481a608005cf0800683003609001c019d700048020a0000380802e330012b0802a08005d1ad2514803c080d53500026c804e0805eaf00bfd8800c080553900d9d08016133dac007808018d900d8e48002081ec4f0000b08004b030e800182c5638009c080011b1c1b808078023010009c36a15802300ec668001858f708001605454c0104035e1c001e091ac80054080055103de10806008008bf56275081480806db700072083f6,
  0x802b4f00af8480420801ef7006448802a0801499015cac80400f19ec003cd89f6c00b408000e3121d04809c08002b32282c4806c028b3c011a24f6300014081cba7001bf88072080020b373a6c868e08031a900157880267d7ae4002a0800e95002338803058892800280b15580050080268306afb8803413305000209e79d0005408003d1007e38801e3e8aec000c0800137056194805208000c5017fd0800c020ec800082711f8003408007db365dc0812c0d58e801c808018b9004b7880140cb570001205cbb40006080958f002600809a08040f902142c809836ab1400b828de5c00cc10e4d4002020a4cc043c03c77400120800b57368538802a0800df300672c805008006f7005674800408005f30410ac80900d653c007482897c0016080010157eb08801208f5407000024803806a2bc0012243cd000d808014bd0011e0813c,
  0x80074b233d0c80020c3da8006c5fda00000a01fa640030adbfec008008031ed0008ec806a0d5918003632892c0132064e4801a009793d10000288414080208904e880810c078678001208010733df28480182c958c001a080ab4d000460803603bf6c00100800ad903e3dc8096084d75300007880aa06b59400700870cc00140865a2300004480067d1dc000043e7048010e0b6d6c00260800b2914b8b0803008108110003b0802e055efc00260800551787e08801635c52c00060801e010b15d08050080607900037080be0800e1d0665948170058edc03ba0809efb0004a081b00800c31004b408054080091d04944881e6037364002e080007108001b71a04f100128ac69c00060800a1f397d40800e2ef3f4000408037f70008dc80440806305006284806408001070759cc8090080015b0204fc80080c6f14002e0800d8738b8c0802a0800b1b0610bc8020,
  0x80510b00d40c80cc087b5ef00007c807e08014a136fe6884f20805077027a2480a2080386507543080100800599008af08024080571f001cf8803601a76c006e046840003409229800ae256eb4005a872e98007e2969f40002153a58002406110000700808d01001c208018098c7000602294d00054235518007219a27400860800d03018ab8804e08108b30003ac813e0800137080064701bc81023a0801c2b00100c821c082fca70000d48204080260b000f048012080003b08000c1d5af59001627ea24001808071c300033c803e164590001208015c5006574801662a480006e45cf7c004608bc3e7000078804e08012af0039cc800c07713c003689d3d800420805c8700030c80ae08537c10000488054082071d0014108104080045d09e46880ae546c04004e0246d0001697422c000c72d974000671d360002a0814a4f0000e480126d44a80066,
  0x1ede800480800397008338803caa36e0002e08014b10013a48024558e040006080acd90002d08026080788b007d2480280802ba3004e6c8036a5a6c8001e080138b0016a4801a01d3180048062c780070080033b04084881f433fce000420800e874a50b4800a0801697001548803c77caf0001a080035909001c806403d8cc0078501444003c085687500026481640802a4f0787948562080abbb000660803812e51000361514e4002e0a7d18000e14f66c000c080091d0057bc801c11bb3c00d20800a2179fde8804208010af062a6c801409064400420660f8000ac7c7ac002c08a15bb000034803a0800167080040f00cd6900622276bc002271c10000600e484000969ed6e400020801c81002470801c080253d01cbd8803c091aa000960801d23025e54816a08002816909a0800c080069d039988804008009a902d4c880b4946620001a,
  0x8017f3070b4880d40800d130b14c0802e01a1cc0002080202900c6208022039d74000665ed700030080009508002cf023671007e42aa640092290270006673591c003008010bb031c7c81ce0b84d8063c07cc70001008004e101809080740800f29016af8800a6a8b64006808005170544dc80040804c930047ac80180810fa300096c803e08022f7009710801c0851b7d000288802a08301910001ec805a3a04700014535aa8001c1112100014080351700842880160954b400420800151467e68807a04463c000a0302d0001257579c000e08000490a615080d0080e80f000930803c08048b90027188048080007f08000e9c1d899019a08051cb000ddc803a080009703972080064bfe6400380db5a4023a083c5db0005b080b20800edb00e63484c448d3e4003a02ffd0008a081e2230001ec803e080035f006f408072ac45b4001c080049d00555c807802e68c0026,
  0x8037a3000f7c809a0809fc7000b7080140800071089fc8804208005fb00273480a0080021d053184801a05d9d0007604c85400f693b028024e025054052c0a9766d00000c805a03bfd00006080087106119480b41c4d84004414fd44001264d2f000764ef6b4005c0833ae1000794800c13634c000a080044f08008bd0036c1001e0829d4006e7cf7c80058136578004408000d3080010f0249d100d208041bd00326c805e08014d501a91081645a6458004008000f1129f788008416ab8004008007e153e2488062081eabb00046c849c0800c110056c4831439178c00045e40dc00140800ad907aedc801e080127d00cb08807632780400120d9ff8002c023e40000a608db4000e083cd8d0000d0801607bd2c003cc9354c0032080041b39b9f88028293808008a08016b5004494801a029bf0004c263ce8000e18187c006a,
  0x4ed6801220d3f04009a08085db0016208014080817d0120c881321000565004eac80a263bdb00468080060d2cf9c080e4081331f00117880482c6a280028081fff3000078800c405a8000b6080006d080031d122075003c0fead4007c0ba53400de08000830651a88066081173b002a3c800c01f94400326066a000b808062650030f08060080657d00255080d80800cb50353408050788b60001c03ffa800240800f5b2e63e08044089ba80046120ccc00440800eef0052e480120800fd35851a0809a08010b100156c80d208f3e8004e0800dfd64a2bc80fc080058f1599e4806c0817639000564804a087808008a04a89c060408002930e2b3c803008003f100de6c800808008db01ee548070077934001e0800161044160801e080489b00f38480860802629000f6880220800fb30a74b4800c0800f671cadccc0800828d17000074800c08001df029aa4802a080013d2ec190802a080063d3b5a44803c,
  0x80314b036470803a0d7f1c002a0800eb1038568800e2d3adc001808004fd4fb93480464212f0028208067bd017214846208036b9045228803e0206b40018080337f034384808413784c0022080c707005bb081dc0800de751119880160ae29400200805cc30004ac806ca28a7c0016080064900a218801e0802141004644800e2c4310000c15f6f8003408023dd0024f0803806d94000d80800b890b60f0801c083f8dd0003d88050026d58001c0800301022b00808a08001a3021834800e4e7e7000a804448000ae7ee9d4029a08009eb013330808e05970c003208005570031d082b808002f5c0b90081180800e9b0092708060083d9f90003f080600806869009330801e6860dc00a80801c450946a480481a98d400120800fad0138f0800e38018c015a4e2ac0000c0da6880036080109d0ab894800e02aaa00036379384006608000e901edb88088,
  0x814321002860810808001df0800259043911000608001990c39ac804c464e74005606e780002802193000b41cf728003201ec1c03280dc07401322a2c70011c08007cf07caa8807201df3c003a080398b003de08036080046303e6048092080008908005bf035e31002a08002830069048070080eaad00011480380801391080174806658db60000c82f148019e765a9c0084bddd140022620b80008a0800e5700e3ac801215466800120814cd10004148054080889100027c801e08039b3004bc080602e5480000e05c1f404b0080b047000f5c81740263140058b6c6c40050a23994000a059148001e497e8c000244f8d8000a9c99cc0006080112d009fd880a812b1a8000208233830009c4801c54ee5c0006080d70b000e4080540d9b180024080069dcff51080240802195002508801208000c71f7dfc80360e45580134,
  0x843903000048800e0800c9132773480520800a392203088050080065b00dd68816c080010f5da260810a08008e1002e5480040800f0b00888c8050087844001e02430800760a47b6d00000c807e0806fa30009c0800c0ca788001408000ad024b8080121fa044003408013af01190480200800773036ae480060800be9001528800619f42c0028b0b41c004e069cf0007e01ee34007a08051110008c0805e105abc053a0b3190008c080095f0019a8800c61a4a0001094d7c000a80819637000210801e08b0a6b000024803808058c10073fc8096065c18001e06a2dc0006073ff0004008002dd13275080620fee04004e14e970005408001cd00b218807e128b1c000c08005172e6c84800652c4f80066080007108ebd48012406a98005a3fea7c00044af4e400060804283016d70801a080116f05f60c80300801fa500577c803c0807e730005ec8042,
  0x807f1500c5b4802e0dfed800061f7934000628b0900014080759d0004d8803408f6163000060800c01c6f8004e2eef5400381282dc001608000e308003fd01e69100360801bd71a934c80560bb0a80046080098f003da480360800139061380801a0aed9400d008000b36eb9bc8036029640021224fefc000a08003b3015c1880448db080000acabd2c00120801d8902818882ac134eb002900e8c70015a045234007208011c50eaaf88024081afc5000090800e08019fd00188c800a01d940002408001c908002a1074959005408001d337da308020a04fb0001e4512bc003c070f94002264c608002409b550005008006a3878e30801808165e5001280803cbf9f6800240801093001040803a080503f01d8a48066080009d08000b30ff78100080804f2d006af080ba398624007c08a180d0000cc810a0800b030017f082a408bb8dd000078825871ef080090,
  0x822b1100039480e2043a5803f6038d5400e055cdcc0028081c2a100017480020800035080004f09de69001c28566000ba0877a40170058c4c012408000170b4da4800e023a080042080007f028f0c8076310b4800301d0bc8011a08526e1000054804457e02c002a4af3480030ba5d38002a08009a9066c7c801e064dc80042080312d0151cc80ea080001d0877c0803a865efc00121d9148002c0803cc70056b080ba0806da500031c801e0802a9d0192e0804c0bd7c8008a0259ec002637061800e408045d90067a08046019d04001e09b4279000018800608001af0d5bdc804a1800011219f2880180801f750087588420b35ca803a8111c08000446f6b000b413fc0800202a659800224dd23400303cf63c000208023d50036a080247baa9800280801d63001ab880a8082e4800020800f070059248048,
  0x8000650334a4805608022db013120801e0877c4b00002c8018080c487000b448060b2594c003c83644c00522bab380020080187f0027b8801e15baa4005a16f70800300da63800760806fd701272c80320810d0f00021880be0b9724007203a878006c08000bf014dc08104081737d001568807006ee9800ec082811100058081e6081d5270008bc80300ba50eb000004806a92a780000614d0e400680818d310005a4802e08130eb002808803801cc780594034f700034080000d13a358802a8a089400067e6ca800500800509052a4880160314ac000c080023bcaf374800208004e1007600800a080405d0021b4801e05dbd0001824618000684a29d0010608365f300018c804208000a35d606080f0080001f08001250dd7c1011008058df002b608148786450003e0800b7b30a16c804803baac00540851fc50000bc802a0b8718001c0801471001530801a,
  0x5cfbb8000c0800223058040803a0800c91005b8c8080026534002855862400180800089080015b02b795003cadd69c00148999e4007c096e33b00002480b0080121f03100c814e8cd3a8001e0800755011fdc80141fd23c000a080419300c240806645ec640008097dd402345eaaa4001c08006bb011a6c8008bb090c0010080083f0134f48056080058101c3b885940a4d400004096eb8004208007eb00285c80360800c253624d8800c4c9e3000120469bc001202b188001e080082737ed44802008258290000a4801c08016f920df3c800208444e30000b0801c096d98006809561800400800e27058d88806e02ae6c01260803a5b0158008016b7c7d400420e12d0008402a4c8003c0800455025410802608009d90732bc816c080006d22a94c80920811cf50004d8809408004d501d8e0801a022d2c01e4080fcc50049148480080025f114144800c,
  0x1deb9001920800595060d74804a086beb100008880be086970f00018c827e0584200012478024004e0807de90080e08024080076d003d88801008001b1010248806c08004cf597de08048080ac45000ff080140c17c8007208024dd00291480122164a0000c043da800060801c4f0060f480a2080132d01cb98804608053870102e48006080f19300066081100808335005500801c089f45500004880920804613002834817808000d3010be482b2080b9ad003ed0801828c0e00044051ef8001c080006b07d82080200800de76b7fe0804ebf0c5c001e080624b000c088034330c6000200800065077620807208a74c0046b467b0003608001df26736c815c02e89c03ba08008bf074868802c081bc0002a09e6b39000014801840d05c001224cb080028bccc2800148541e000de082122700011c816e0750f8028c0800af301f6b08062080097747cd04800acb5ae80020,
  0x2a9fcc005a080016717d1808044114998000cb76920001608041bd0287c48008080204d013934801c08026c901443c802c08089ef00046c80121355b0001e0423c4001c032ff4002c0801f51016b74804c03309c000eafa750003c0980980010080276b02cb38801a08001330800463019595003024e6e4003a080240b0042908054080933b002c28808c08046c901cc7080b80800101080010d021421047a0800e950010d4828a02c4b8008808002095989688032080161303767c8096086c87b000028800a08020c300281480320800be9056680800c08023c5040e08801c032cd00062084f20500007c8028080011502c24481620efa780006080035929f184803c0445ec0002080074b009010800c023318001ccf7380007a0806d31003ca4803408006498da8cc80a408017632797cc801e08659930000e0803c0811501001648807c080003b47b9b082546f662800e20810cd30001ec809208070e50077608148,
  0x79bd2c009e0803023001480801c0800c73304e188008080025908002bd00711900420800bcb455504800a08000b5022620800e1585f400460808acd002268803c08002950f468081380220b0004402a48800b80800c8301c96881460cccd40430081c79f00021c81081f403400060812365001950800808008bd002000801808005db030ad0805a0d3e9400060800a8b7c7cb0805208031d5000ce48050047734001c1f5e7c003805b54c009408352e500077480f8080013908001f3059e0d00041dbc7401020800125080022d02b80100080874251000050804e0803c5301046c802a080063d00af0080040d1c88000608005fb006a2c8086080259f0008e080a008021c7061b60808001fee00012080021d00bbe4806641add0017e0830af300011482a654d8180026c80a8c0070080a76b00125480080467e4000408001070109ec800806f65c002a4a2fc0016609db54004808820e50000548498,
  0x8349930000d08060080034707b2f0802806540000120811e1500153c800c080003b080010773f71d002a08016c3003330808c08069b3001e68802a080254b04fe4480b4ac53c4029e0199200128425b30017e0800f6b02ebfc83e60578c8001c08589c70001b0806e08dfaa100004480100810f3300018c800808079390015c480d22c8a2000460806817004dc4801e045b58002a0802ab90c6fe4800e024b78002815e508000c251ac0009008001f30f19e08012080083f61ea5c80080800355025c4c80482b4edc000c075844002e0801bef004308806e080156b015f7c806c0804be9000944800617ee28005e0800c2f002e44819401ca44012402bd64022436b43400fc0836b39000074827608174d30000d0809c0828b01000e3880a008140830007f880204e45e800b20808fab000ce480120857c7d000030800ed2113c00640800cc700782480802511ec00824ee3280036,
  0x100001f3b7e50810c50cda800029d9f7c0154082244b000d5c821c080004997acac80686c79940030080467f01aabc82820d288001e40810001001098800c08059d100366080365841b40018080226709d62c800208001f32d55008052080279b007f1480200800d692dd454816cb141640018154914001408000ef08003b9021875001e08048a1001cd080460814f4d00200480261380f8003006bf6800040801db317a4b0807808098fb000180808418fd38013e0882cdb0000e4807a0802d4905df58816c0806b5f00123085360b88a4000a71a090000c08188ab00073880808e92b800340d08f0002c08000a30223188054c7e350003c16f358000a78e70c003012d464006e02b4f8006c292310003c09f9b8004002b968001208007b5132aa4801e06e7a80048080262900067880141f8280003025616000b40bc0980054,
  0xc70bdc01080b1eb400220800097bb02a880241c7c40001239a284000c080397901209c808c78ba5c00281985f402ea03c3e8028079cdb80018080061f013ea88050080020903975880a60820a5b00012c808a080518f004ae8803803b0f8004204d65c005a0800eb1019190801e080858700544c80e8480114001e08e947700001880440800b57013f6080545b96480028084978000e0805a290008bc8010080b72900545480ae08faff100003080860802b97048eec80280807d8f00fa74801e08015cd0022c8807a080112702ee7c8166777fa8012e27b1d403a802b3f4018008306c10002a481a2080428500202880140808c6f00c0e0801c080010708002e305a25900200de0c8001cacedb00030060870001a08001c104f124800a08012b501a4d880081a7848004c084aa6b000120803c080035904a1d880840807e470001e080620aedc4011806b424003e,
  0x1bd59800280690a800600800a8110123880120802911006384804a0811365000130800c21d288005e0698dc01140800d3f010f8c833208000e50682f08150161bd000160804289031d1c800208003010054a080520d2dbc00080859e6700010c81060803c1f0017a08050080016123d680804c05278800d2080338301db1481760800b510046d880a6080a4ef004524807a25cd98002e051bdc000e080090702e2e0804eb0408c009410ff5c00140385dc005e2819b8000202bb2c0090126f0404740807f610006648022a6e4980024c6afe0000608019db004a648042455790001202aaa400020802a550020a8801c0800745125b5080e60d5614012c080179b012d848124080217d0254f4801208001bb01e720803c610ab8000e080287500216480160491a000140eb958004c08177df0001e080de081ad590008dc81c403ac6c0060,
  0xb9e44003e08022e50333208040080164f07f1a0805408018b30808c8806e05cb4c008a19b74800040e610000a40801a3503aaa880065971b400be080001d609390801202402400b012f3bc0066080028108004eb00d2a100280824bfb000690801802f2e00008085061100017080528e5024008a08005a7121b1880c6067f5c04560800d2d04d7608012312a7400680a3d24008a0804e950149388004112530002c0bc8e8019609189c035008004c13c063480300807991003d0480160800071025e60801a0806863003b3c802a0800a8b00561880721148540022c1fb300032151acc0048030f34000a080013d0f09d88012260c340086c416a80016079d7c011665d8e0013e080085d02f0e48124080016f01529480ce080013d07f00080363af1cc00164b49380080aa8ac8002e0800dc900633c8018080137b012e348002,
  0x8001d327ef28802408003cb36d1408068080009502105080242c5028003c0800a75001870803a080064d0a4d3c801408023ef05ab3c80e408003b3ade2c48036085dba50000e08022c41eec006e08114710002c0801e7a46740006021338002e45db84004808000b501a544815e162550017408004d500b188816c8b9830009c08053ff0008888072ae842400c808457ab0002248280080063d0f87cc802c063b440142142398006c6464100042c5f1e4003e1ba670005e5faabc00084d4664000c0242cc0024087667b0000dc8016080476f0146e8802a08000c101f35c804e622098001e12408c00320773c80012080073703a00c806c095f84005e0804a39000cf0804208020330018b482005bb10c04fe080002b08004cf0c6b51008e08168dd0000b48020052054001c080138b01011c80660886165000090801e080094d003bf4810273b810002a,
  0x2a094000c087f0ff00001c801c08000bf080016705b915001e080018d15aba8802c080065300aa20800a0cd6d4002604e8c0008e0800779291da482240e62fc005a086f8b10000e8800c626c3000062dc1fc00ee3a3998004a0804f2501ce8c801c08033c1000b7c8084ba67a40014080c25d00140c80280839b3300060c80240854bab00006c80560809133000aa8808212bdfc00aa080dac3000dd0801068ec500054080013d0115988018082518003c08013432b3320803c44fec801920800a970132cc804a7440d001840834a8025808041f90004f883540805e850079b080740810e770021e8803c08002d7041f50801e08009c7008444800c0a079c005a7061780034080098536aa4080ce4813cc00180800935074ca4806a080025732cb20800c31d89800140800d550035e0800602287c000acfa8c0002c08002dd005c1880e20ac6ec00b40800493029a6c805a,
  0x2f1d8001402f2c001a402b8c800f6080a829001934806a081f537000108805610000353f596c8030037a5c02220bca68006a080046933372c804a033980003a08314b70001148006080443b00420080780803bcb0062d0800601adfc00240800bc3335e14808a0ce3280024082fc5d00006081042fc3c800580806a93000228817a0992dc00e00545d40220081976900024c806608023dd10bfa8805c2df950005a06088c007e08001d3c0688080400504000014081aa9100078880a21a03a4009403c63c00780546e4003e08000711918008078080025100f110807208019db002cd4807807f52c010e037660008e08001cd5b9e9c806c5012040002080010d0aea8880280800067080051b07ed39000801c618014211eaf4008a080110b065010801e080010d080033b01500d001855bd2c0048080083300222c800808122470020d4806a080116f0019b08566,
  0x8001d308003a100a83d004a080129707f550802227453c002408000bf0d5edc805608008f90c3568809a0804109012c5480fe0805deb0002d880d20228040012024e0000a008143fb0012c0802009f0800028346fb0001eceaf24005a091d40003214b0b4001e0a9d200124087b7070000a8807e03da0403144db334001603d6080036080161b1e7d34802402e20c0014080008346e31c800408002a101598480308f43e400660814bf10015d8819e29094c010809d59c02240800449004eac80dc5ebd5c005408009890bf51480120eade000140481a8001c080359900168080260b8dc43000004800a0b376000321236f400061ed1f0003c080077302c0f880420847b0100010480c02c72e4003c05611400101350b4003e08002650b2ca0817a08006833cca9c829427b594007c08035b7028c74802a080005908000c1278c2900a8,
  0x821c2b000d48803608112a9000944801e01def0004008008050028b0803cbd0168007a284efc000a08006790827d080080801d990113c080100800509216d2080cc68eba800382d9a78001c0800125013da0801408002a50753b8806c03c32000040585d800180801a9314e57880380800dcd354448809608023e309140c80be04569000960806c55000fcc80fe01db1802be23718403f0c55024002204e888003008046a90027d8803698c2bc001e08051070126c080c6080009508000ef185e450032080497300cef080c008005e753d970805e08cb549000084801a0797e0001c27d90800600801fa508b0f8807a12cd3400160800a994ef64880840e964000ba083ddb900003c8020a5b15c0012055bb8035208006830fb16c800e4ed708000a05ab640008db49dc002a08000fb2a1670803c08000f108008dd0136d9045604dc6c00428868280022,
  0x8007c9002a508004d17bb8006208000f10a774c807808002c575f1848048080151f0960ec8300080060d1182bc81080800b11001bc48060425144003c047cfc001e08035090861a08028080006b0800097269491009004dc70000608027b90026ac80480801475002d6c816e08000890db10880ce0541fc00220801e2b0147d880780b7e8800720cba54008a080020b085e308008426e60006402a7f80020080183b0048088046080035500605480622132f8023a080591700131c81140824ab50001ac803aca44d8003808026cb0007d8802408000e3080010701c3010024162358007c443340004e08066d1002c04802009f82400880803bb9001824806608003fd00df0880f00800b8900b268801488730000340800b991d155880180800e7500343884b6086a6c001a081e2e3000758803c08001852561b08040084a50011c578c6801060800c6d0411cc82121d4598004008008f55332088038,
  0x271398000208016bd006e2480961b3658002e77ac0c007a0801b73047f18812620c12c001c080045d00d71c80da5fbb80000c0800aed4b21c8805208004690037748018080924700423c81dc2dadec01b608006410058d0800a08006fd08007b50029dd002a0800ef909e5f880300808a850001988008095d580004ad8ad00044082774b000068823208013370241d4804a080bd9d002ab0802a02ca4c005208003b9126c4880fc0802a8300c72083960806ebd01310480260b8ad8000c08008f50b887080c64d86cc001808047b100d49c8024020e04001c0816fc90000cc802a1518000020080249b05f440810003dbc000020802a6d044e94801801e4fc0010080ab7100693c804827864c0030173ff4003c080013302493c8020065ef400300330a400280800d133af32c80080800185400334802a8658d001ea0800d4f0d33ec80cc0801591001674801406be340036,
  0x8001610800191010cc9000c081c06f000b40800801f69000280a5660001a082d175000134800451c45c00020800d8d04d8a0801814455001000802033005cd08012089e785000024801e0f6750000c02bf98031ed0872c00f2080010f051f6880460811ec900189c800e0800ec319aad0800a096a4400560804bd900055080fc146e4803a8080199700a3a8802404246000284886d00008058000002e0ad25c001e0803ec9008748802006f298001c0875fd1000030802a0576fc001808008f9003fb48024084b5290000b48020165fa4003a08001a30186f0800208007cd0dcdec808e080033b08a45080380800329052ee0824c3fc388020207cfbc00a20803001004e00803209b28400460802e930018308042080e8510060cc801401b81400400851679000054817c9c349c005e01b4b0003601e024002408074b7009084806096318c0042,
  0x80c13700a31c800a20b770000c08319d5000108800e08016db0191e480100800eb90255cc80140cada07000004800a31f260003c0915e07000048800608012fd0024cc80c8080279b041dd4802217a8e80054222660001a020b1c002437a26c00ae0350a800dc08005931bf510806cd3285802cc4edca0002e0801de11812b4801a6af4f0005a0800fe900b2348190080fd2b0001a4826405778c0002058870004608beccf00008480083c4ef4005a2fc720000c080321500170880100823437000078803208008e1a2fb84808a080660100107080160cd17c0078091eda500003c800e69021800be080007f3083dc803c0801d2300f14480085cea6c03b8080c1e100a0d4805605f16800300ae0361000008804008013270112f880380cd4f8003408008cb007da081a602fc0c041208022630011708018081ede100054080540eaa6800262bfbc4003a,
  0x80aee50026b4803602f3f805a054c35801060800821212c1c804a1c21e800a008027d10122e8804e0c543c0002c7ece800280c871800300800dc7018438808a0824ec5000b04802a0801b9d007d1080020800d87018cd480300800e59002924800c080fd0f0029b481120783f00002080159100e344800a08007d3b666888020080824500d9288058080bb2d006d38801e08003c7016ecc8084080649f0046d4809803badc0010080008902ecd4800c080050301c0a480a208008a5001f9880080801763002398800602a73c0042035d88002e03ad04003c3677ac00c00808d8500081c801204d1c0003c08015bb0ad0e8800e63d61c0010080d825005b2c80a82f8f7403de08009ad03180084880800337080061100c011003c081e263000088802408008510c50b08006266bdc00160800e2f007a2880140817489002150808808000355d7440802c02aa7800460b0844004e0300c0003e,
  0x8000df039f4880e408097c3003d8080d4112c28005e0805e130208ec80320f45e8001608239d700030c80860800aa9003280804c08014e300b38880440800125080013d00f0e10054043778004e3a6f9c001c19a73c001813e5dc0062087a437000050805e080c1030032f4801a029900000c29b5c8003008121af000668800c080a7150052f080ba14fd4c002408011c3001e4c841e080e7e9004188816e0801181001b0c80240823d910001a4803008003770c69b483180249b4000c02a66c00140800293006a94801c0410dc002c0801421002af4802e0803bb7025d28802c042ec0002405b298003008000fb080024101b98900242dc6b00030082bc0d0002f0803a0801e8900747c803c0802c570bad7480140ca5bc009608053f301e9b0821408004690044b8804408001bb4f7900800a176fc400120800b659023b8802a0805d05003f0c800868bebc002a080191b03e21080284b56400086,
  0x8018070198c084740c19f800e408083dd003ff081fe0804c7f0283ec803c0806c6501701c814409b3e9300000c80382e5a1c001002202c00380807a15006acc8034080085f00851480082c135c00f024688c00400800ce300848480260811c230007f0801c08079af000528802c01e56000601578e00018351850001215d97c000c8e5e0c004236f7900084c73e08000c08043a501f250833a080fd970015548026c060b000642a5b6800de0811a3b00012c828a0c3118000c080128f00fb20809611ccbc002e08023ad041bf8803802dad8002e11ce5c00080801f7514192c80fa09d3a2f00001881bc1900b0003808000e9025a6080420257e400128e4f0800d8080032b0800463009d19001008009e3016ae8800608006d32d68c48030080de9d00036c800204b66800041772700050080177b01435081de30b364008c08044ab0047fc839a,
  0x8008bd04c0048036bc35300010203af0000c08010bb002718800c08001b7192f00801408006fd1d3f48805830acf800380805d170025b88118080099b7cc3c8801492d860000c08002bd12f7288090080551b026ff8803a02dbdc0098080033d00f01c8028081b677000d1480621a6a5001b40979d4d000018800c080022d072ab0805008009fd180a1080c603216400640a1fa2d00000c80420804c990016388300080100309eaa881f2080013d01dc7c800c0822b1300006c80203a72b40006094f7000700804ecd019cb080600800af3012450804a08001d30c202c800a052b7800020803ba7000814800608038e10010188064080ca4b00285080140801b9101a8d880f408025f7001b0080fe08003b90e3a0480220f48c0003e069f740006080201d00b7e8803c3997c000a0080031300f780804408220a5000ba880167de3bc003208005774a3288803c08070270007308022d1dad4000e0809299003df080e8,
  0x1e1920003056250000420802e03007dac820c085a44b00007c81546d11e405e40800ad90e421480220820e2b000090801405b5580024d27e40001c0800a67819fa88060080052746c5d8802402d00000183469b0000605922c006828cc94002203f03000de08007bb07524c80122b2f90000e08051f501fa5c800c22747400061f4230000a3a86e400980e981c0006303140004008047a50015c0804842fed0004403ada8004e375b54001e063f10000408002e3022cf8801e0802f4100a02c819a0801a931a5718807e080006d0a922c801e0800409186460800c0279c8006a08194890001448042080dd7d0011108044085eeb500017880e40804bad0042e0813e204134033a08bc88500003080240808fb9000bb8801207ef3c00180f453c006e08002391b693880b21a8344023c02fa1400240800cf11cfbdc800c,
  0x9edf5d00000c81ec08057af00b93481520800083080026b09a841019c08001d3043c68804a0800e1d55714c8016080d4f900016881021b723c03680801c1300125c80220859855000210802c08003a107ffb880420805491018acc80060800167080079d00a7f9004e08034bb002d94802a0805d41009308807004c3c80024080033d3a61108024024f780014080319f0714408054628868000a082db53000054801807203c0066076a88007e08001b102c31c800c11e95c00c60e7f18009e0892a19000094812408005f307ef5480320801025001b808078080a5f7002710803608138c700218c800a1b22500270818e50008c324248012647e96c02ce08003c70aec90808c0801fbb004b28801e080021d3d8e0c80902147b4004e080f445000da0801208000b503e60c803607c57000044e0ac8001e080189b001f4480020800257420ba880760e14a4003603e31000120824a33000ec48026d389800010,
  0x803ff1009b68805e0800115015804800608002ef062df080600809521003f90801e080549d0112bc8068b5db34001e080a379001178802e0801fb5006e348018080040901088480323cfe4800360807183001a0c8034180414001a080139d04777080280800a3103b2e0800e2e97840004d3e2ac001e080b915001b00801808005030912f08006080051b006894803209b1d93000020800408060e90018a88026080035b01f8ec802809f204008c1ff0f40048081e8ad000824805808021af000dd4801e08e0f80026d0d3fc00102b6c74002c0313f4005a154250000402293800120801163001fa480f816651c055008006650040148158080132d003be4800608472db000388800c080012512566080340b77980014c1c3d0001238a3c400040441840026d8dd180088080041902188880180259380080084698001c08009d9002ca0803c1a7a080036,
  0x3b8f0000611e34c007208016b504766080120804625010ed480521210980036080016f5cbeb4803e30e35000dc0801a110e4a9880368da7dc0006080033b017e80803eb73ac4008e0802573102e28808008001514f7408805a1a4bfc00a0080660101b87c808c0be37c02920800805002f58817c08001f7843dc0800438d168007231410c00ea080312d00d500818807009000f0058d5000b2086427f00005480300238d40068a45a3c007c0800bfb06873c801e080253d107f588072080160909f5dc805608b658001e081fae3000acc8096080158300bf308034080033d65eed8803c08000e9176790804408070c3000ad8803c01e9700036080264b00f2ec80300580ac0040270864002c080c9eb0002d4808209fa317000018800ed4cb0c005208006d3171a6880060613140032080023369ba68803a080042d0bc664832622b1e805a0c49be80090,
  0x90032b000034810622e82800140801d69000e808022080028704529480b60806839000370819edb44540334080018d052aac800e08030df002fb080041f6b18004202c90400482eed5c007a080017f0116008198080103f0171b0806c080164f000c6880160b1abc0026080034700ab80800c3ffdb800400804c5701d8988018095326b000018802408036d107f9b08018317dc00024080001f08000e30d4bf90150167178009e083620b0003dc813c0cdfd404280243bc0016080017b678c4880120887e9900011480020217000028b103f00014080014b3b8c88800408016a900a680806e08110b1001ccc807608d68310000188066b84d6c004a12af8800180800517502298800a0c072c02dc080725500207c803014439c0062287f080012183dfc002a0800ab50049c08166080018d080044f0106ed01400231ec000402bc5c00505df2fc01cc3bc8bc00f2,
  0x4e513000860801ab1005aa481600811ec0236184b3800463431f40080475da40066080269b029860801c0914691000018803e080910300035c827a1252980236091b2c000c08001a571fa048016080152b006a38802602d34c00480801933000f4c8018d916fc0016080f2ff0004b080320808cb10119a4802a086f48003a083926300012c80c80803d1f0051a480040cb0040024080026b0130748048080047f00825c8006080085911e63880561099fc001eb44e80002e08070c70043bc800e050bd800240800de70060408070113ca0000201a34400a60800c770719d082e2071c3404821a6638002a081987100064c801008020e3045eac800e39336800280801607001098801208032f301257c802003ca4c003a08043cf003f9080da080153d00ef9c811801c5fc019241d94800260a7ddc00220801c2b0b3508801a01adc40048,
  0x26482401081751bc04bc19a914006a271ed80030080009508000e501def9001a0800d3f001c3c804008005ad0a0a7c80180d206c001a08092e700412080480802c93000d70805209ec52f00000c801a0ffe1800660808d0d00222480400825ae30000fc8026158e60001c080729b00025880660800295021b1c8066080247d008d308054041928014c08001916c0890809a0800761011dcc80180e6d3c02be08001f700ef10804abcbedc00f0080089b11cb7c819001bbdc02c0056d34000a080017f4d5d88801401d3e000160803df303663c8066082dd73000a08806246051400120802a7305d740801803e29000702103f0002411c35800121700dc00020803e0f002e4080360804b7700297480120816af90000d0802a08020b102f414813c1b510c00d42ccd64003c1841cc001c08013bb013d1c811a100004f22081880120664a4000e0801d99000c3880f4,
  0x4a7ea0022417096800dc080008308001c9120ae100540800ef900823880de6372b400920800071043468807c9add60000e1d3144002803d4f4003208134c3001e7080780800bfb4a5120811e08004431e02f481a008260d5000dfc803c0803991001c84805e2e9a70004404ebc800a82746d8000a0800bcb00a6a4802008000ef018af4803a0429f0007a08077e901231480d0c2d24c0068080150501049c84ce08001c9137e9080460450cc0012080067f00daa080060803b7b00822c803801c10c00460801ae31649e8800808061930005688094080112701b4e0803c01b91800da4b2854000408176450006e4804408030bf017cb480820800d79001c208048080ee0900075080300800067099b1081260800a930176348038b3d4cc00b20802db5015c30802a08005cb00aa64809e09b38000c4084df77000048806234cf0c001208540c1000230803c2139c80070080100f2ccd188182,
  0x8003fb080059300544903c083a168008a080092500249c800802cdbc004809974c001235d4a0003a0296f4000c27d29c003c0803533003cb4805a04cc98009e08013930276d480187bff4c001c30bb8c003e080130d11b5888048080079d70c5f8806c577520001c083899300016880180896e390000188038080cb53000848802a08312710002a480ba6b05c0007e080052f1160a4809c0806253000514801208290330005688018080afd50014f8808208001af01f53c8038023174036ca651fc00c4080276b0476948054080045d128d6c80740801d090872e4800c913c0402a60800f53027790800a03f0fc004a080d015000b78800626cfb4003a0800c950024788048035ef8006208079af0002848022141ed00042412aac004a0802395001e98804c08000e308001af036481010e029634016208317c50008a0802a5b1de40018db6e64009c1981140042,
  0x800d3d00409c800a08003c7199c68806e3ea92c001e496a6000180800a6311c8f080406398700006080061102949c80f00805d6500458480620802803014c008006137e540010083eb8700027c807406430c001c080143326dc54807437f6240018621fbc000c4b5e4c00040442d4001408b8081000044801e27342800821d73e400622ee6d0080e080154302cd54801208024d90a7cd080060808b9100051c802a080015d2a837080089582a0008408005cb0dd42880124f5494003c10f484004008007c30c81248042553ba8002c039220001080a180005a295764004808005fb00666c80020800cb50030588088080006b08000ef7f94b900500800971002e88806008073c1000478801e0803c1f00221c806008083ff00080c806c080298f00e7c481da080402b00044080a008019cf000900808c550048006408098c300282080241c39f800140b1b30031c,
  0x88934008a08c6eed0000208012056d4c0072080074b106018800a230de4002663077800a80800d2b049c7880e8100000bcc1db8801e71d4d4000608003f101dd9080062aeea4004e2b42680048c55ab8001417299001ea08007733aa58c80960637b00018b625c000480802c1700be5080723fe124006204ba8801840800053080010757cd81041c0800107011218803a359f9400081a2a9c000a08559eb000030801a4b4ce400060808bd5007fd0805882c740003c097ec6700001880320802e2d075fa4810002d09c0036080b1dd002bf8800606a05c000801cc94001ec3cfa0000a085696500009c806e1593d0001205c51c0090120a1c00a808017bf27bda480dc080bcff001fd480302a321c00300868fa700008484880806265005a4480c058118c000a0805149000780823a47ee2401380aa1fc0008,
  0x5e3b0c01d60646b800480836fe9000368800c084acf300007080062b262c004016746c00065192580062080c59f000254801608004a98fe008801808009c700292880388cead80058080faab000738805a957e04000e0800de7006b48800a0800ae5001dac8024080002b08000c520f875000608000b335b20080446dbf9801320801723000c2c80ae0366b800160800679009c3c80322ac968002e08893d100003c8066080002b080017b2b5001003e0804cf30005a48130081742f00147c81da1e633002d80800095080015d2ecac101cc1290a800de083e50f00006c80260800089080016701e82100121ad5d4002e044be000180800e2700bfd0800240449400f0080217d09543480120807b9b001f58805e08062fb005c3480c008766c000ea90b70000408a7ad10000a880aa080016101dd5c802e080bae3002b68801a080006bc7401481b407d49c019a0802e6f004178801208005ab0048f4848c3b0f5c000c,
  0xcf890004c09b208000802df6800c4824ca000c20465c40126080916700025083001bebd0003a0801d09001fbc800c0805a2f00308480500800c5b08654c8046115f08001211d8f400480952a4001e3033d800321528cc005409350a300001c804c0b07fc004e4e7f08001808069d301762880140fb6f0001608025810f14f480500842b2900011c805808009858f5374858a5ec7c00142072e7c000669621000180800287080032b0196810020080162500b9c0803c0804c4b004048803a01d1cc002009377c0018080856d00793c80160c3bb8003c080013d00fb40802c78c028006061b8180058080106903e62880b408625af00009080840804a2301678880360766d4006040bf3c002c08046c7001444804e080bbdb00126880ba080008b080014b526bdd00104bed84000e08003770079a8806008223f9000268813203058404d8,
  0x83923b000538814e04112402360801b9d02087082e00800c5b001b9080125916b4003808038530004cc800608044d7004310801001b210005c01e038002a0800607002df480a60b79a800268502bc005e080269f005e50804e88bb34002a03ce4000300800b3f00ee20839c084d82b0000488026c4d884002a0803d91004dc880360823bd500022c8006080327b02bc3080060807e35012304804808000fb0286c4801e080739f006ed88012c3ed1c0012080023901ac508046080758b00e01c806601ebb8001426dd1000be08015910db27c82701ef90c001e082e93f000498800e08004eb0ade9c8046062af000b40502c8005c127c30001879e9a00010080002508004450e13c1001409fbc8003a0fcd2c00860804bb5002128804e080041b0995d480d008051f500bcdc810a022a68018c062e30004e0800829061154801e08008cb00252880161c5624000e,
  0x80062b256fe080140803835004a4880420800269010ff480646386ac0018080f03500024c805a08029110012788038080002b080009d08888904da080157f1d3714822221e1a0002e083058100027c804a080049d29b7508010080a4f3001e90803003279000f6d3ae44000c08047cb000fb4800e080069d0076f0800a573e3400d8080003521da04804a080f02b00636880c625b9dc00240800737006fc4802e0800089030a68802c08025b1022e108052029d9c001e080013304eb108008187c4000040cf79800ce2e5904002e08085a90006c0804208105230041dc802a0943c80024307c2000140803d0d00dc188010054c78005a080001d07d88c806e22005804682f1388001008015b5001848805008055a90014d8803c08070c7005cc080040800503004d88803e080721900020c802e0800683045ba0803c08002ab007a58800c089589f00003080480802ec10a764080b00812e0009a08008831eec34804a,
  0x8001c124db00801e0800d2b02ae04802008002f5a7c48c80ac0a612c900000c80e086d4fc02c20803209004ed880601330f8017a08024f5002e74805c13b17c00280814b7900021c8062080a5c1002818807e46fb14006404e99c000655ed080002080074f0674b4804801f3f4001208b7c3b00002081a20800737030f0c802633dff000040807b77018cd8802408001251e2a008002080a3210009c481e43b049c001822917c002008267c0018028b5c0058369e4c014a080197900165085a00804cf1031c50801408017b9001588801003a038002a080016726cba4804a089281b0000208012080059f049f1c801c0800fb31e75e480440b0fbc004608033d300b550809808010c12132c0804e080135700a24c800c1b5224004e08001d32d1eb0800a2bc3140006080119b0064b080140800d1f0062c8805a08344cb0007cc809408023b101b27c828a024968008808009893b73488024,
  0x1d6508001e080cd1f008d0c81160800059218f00803008051a700a96080c03f36a0008208026c904161c80560800d2b22f2b0801808002e30200c080b401d7f8006a08005d5004944819a08068030056b0826e0800b8900f8ac807a0800cc7029c00812008006d312df4080a20800b2d00eb7c81ec0800265025cb4800408005650118bc8084b1f42c004e08002ab018d3880060dcbfc010402a8bc01c015b31c0012080001da02e408008264b30000a080045d3b85248038201a1c004c4a14740068a413a4001008023c9000ec4802604a528002a0802681008534818a0808077001fb0835c08e603f0000588024080595d010db080300808bf700043080e208069290011ac81080af3a400b608114490019f0801608205b100009c801208021dd002580807202373c003208085fd003c88807c08003a905f4c0803808011d10010f081000800883cebe90807a080013301e7f4803a6299b8008c08133690003708028,
  0x80003b080004f04789d010835d10c007c55908c002001d5c40036021a3000063f415c00221e1ce00008019d30002808000e30825c0802004120000dc0318d800240d5c00010409e6d8013e4c04fc02ca081fbd30004288214080003507674080300e1120010e08048e5004314809c080181d000aec800e0845f7d0000b0803a8da6bc001e170ac000200802a89024d00806606ad140004a796040002080b215000488809608016250fdcdc8030045c94008e08002f9023280803008001bbb053e0800e080863f00ee3c800c01ac9c000a09f8880042081204006e02f3c8044208002650800277006cfd0120080051500467483d4080163d1e3f7480962570e0000403d548001a2c8fdc003408001518c517c804809b49d500000c804e08004a3268b30801808002b303f36080180800551032fd0801e08000a31f78d4800208240970005508004,
  0x6e95000f621227c004e4f7a98013803e27800280800d2b0103c8800e0806629008ca48036080002b080010f51b241012408029e30726d88198076158000c0807de9009750801a18615400ac080033746d3348014081a94d00034c806a080004315e8f8804808000290ddbf880960807dbd00936c80d2080050300a1b8802ca316300004021d98000cc4f590004408026050bcd98800c14da700028031920005a0800b9b014424822a1e2e5800d208174ef0000a481900800e17008d84808c2cfe3c007225c748005a0803d7501db24800ca5fd8400300800209007cfc808205fb38001a0e20ac004e59f04800600812be90001a880e2080b39b00057c8030266f0403ea089ca0006208088fd0015ec80a003d7dc001a186088002e23e1f400060297c000300d9920001e080103d004cd480781ff32c00900703ec00f8,
  0x267548008808004490dace880a42f5f6007260800b7b1d6f44800c08080bd00eccc80b208b680900001880060209dc00240800295130c2c806c081e71b001344803c08018490013bc807e0804eb300ad58807246faf4003e0278a800185582f8001e080326f00079c80580801fd300818480300815daf002e2c805a0840a4b000258803008000f198f538804a08058b50035b4806408009eb82d67c80020b2470d000008801824c428000c08001a512ff20802205408400560803d6f0022108082080a57700021c82be080015d08001c908eb31039008007731807b0837808041330115e080240804be30005e88050a78568001808040f7001cb8802e080139d01155c804a0800ffb02c9c880063858dc000608003d702ce00802201f16400020800d4f011468801808002e7036368800a0203ac003827275c000c080017b10df2c803a080265900a488804a08008ad15f83c803c05ff0c003619b70000722f020c0006,
  0x805aef001f1080282912a0001a08098c30006ec803c080065b003f1c802a0fcee000220800b9346b78c800e080016f4f730080520809b77008bec802c08003371ac60c800a085a8c300009080a808007b51738e08008087d4e9000050806c069298003c080025f4f7bc0802a1a7c640072080546100b828809008012c1083968809a6df22400c0088131f00014481320802e5b095970801e21d11c02be0801a17002bf8800c08002e303d800805608003730047a480308aa9840024080006d04e9ec80f408021c1000bc4832607161800603b396800040371d00062080020b5870fc808e7cdd300030080cbdd0058b0802630a30400840801279002b94803011f60c001663bc7000123855cc006c33240c002008008bd004a24802a080017505d800801e630fac008a8d6a30004e0800eed0097fc804204bcb0002207b6b4004808015cd00120c8014080187727379c804e,
  0x807bc7003310802e08daff300003c80c608007e1bf9ef8801a080c221005c848006080055d335248802808000971278488062080010d08002b3080e7d01ce1c9aa8000c080052f01c880868808000b30898b0806c0800eef00ac988014a7d7f0001c02bdb8006e35389c002208002ab0094c880120809793000ccc808a080690b001fe080026cf4b4000a0905b230000188026089c74f0000dc8036279cb0001e0cb25910000048082085961700003080144227f8002423c2600058080258101221080c8080038f68f2a0801003ab0000320802a5f012ff4801241b9e8006408008f5004230801a080a5970025248046081f867000090802aa7ab3404e0102f54001808012b300e0dc84a40800529080094f002c4d001e72f858000c080003b08000f18c34f10026057904003006eda4004809532c300001480780801e8900607c801e0ad2780018bcb4a800a00800185036888801a08002dd02d8fc800a08019ab013a108020,
  0x217f28001602877c00ce037600004004f680002a080022320660480ba031a88000e0800355d415148060130f24007c08003130dd4cc80420800137637fe080120805d79000d748284194bc40010080368b05c9ac85f4080a12f0002f4800c8b6b3c0032080ad810047f0800608039cd00616c80120800f53004780803cb397680016080022d0111fc800218dd0800240817eb50004708084096a92d000028800408009ef04de80801862e0b0001e08004c7005afc807a080bd8f000460801c0fd848000c11c970008402c298003e080ba25000cf4800a0801a230214988006cfb0ac004808030e5039da48096a2dbf003de5ae82c01dc02df0400ae785ea0006a0800d2b00a734805008002d7037d8c801801d84c0016080061717ca30803c02317800547f6bf000141f1ed8001608012b906dca480320376b8000a08001190363e4813a,
  0x99eecc0028038694006e06c8e00022080067f0320c4801a08004d5029108802a0800b8900d574808408072fd000e0c807e0800eef0a7ad080040801ec70015a880060800d130022ec80681bf1f40010025d6400200b3ee4003a0290b800360283ec009c0801e4d007a9483a474ac040436080019107cb00808c0a9bc8009a080014b03e9c480c2048b3000281f15e000061c48ec002c08001610118ac807c080026b0081fc8060080051707c4c4803602ad0800080803a630003e8800c0802cff012bf08028080ebb10015608002562e34004c0ca224003207de60005a0800101080024b07475d008408248110000748046350268000c080015d09b8808030080564d0004208014086f68003c0800ad900e78080e8096930002c04f01802c2082fccb00009c8206081ac0f000448804c28797000140827a99000088809608003050187b48126080722500029080e4,
  0x801fe10332988036080676f000a6c800a027eb8000608154fd003534801e08000297fdbe08054080ae4d003f1880ae5d6084000c45441c001403af840052131328006c080107313d3a080180833f6b0001b082480804f3f00832080be0800d3d04818c80d408d3f4b0000148016080028700e2b0805a0804273000a44805a08002397801c8807a080015b08001e701961d00820800b3f0038d0808608ab0c0262080429d0256e0814c538b08001606639c0008,
]

theorem S0 : RSFrame.seg 52065056000000 52065056997464 0x410400000110510555041114555455515455555451514555451551555555511455115411544455555515555151551455154551455555555455551555555451451555555555455555555455555555555551555551455155555451555551555451555554451555555555455455555551554555455555555555451555555451445555455155451555555455555551551555455555551455555555555551555455555551551555555555454555555551551555455555555555551555555555455555555555555555551455155555555555551555555555555551555555555555555551555555555555555555455555555551555455555555555555455555455555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555551551555555555555555555555555551551545551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065055991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52065056000000 52065057000000 52065056997464 0x410400000110510555041114555455515455555451514555451551555555511455115411544455555515555151551455154551455555555455551555555451451555555555455555555455555555555551555551455155555451555551555451555554451555555555455455555551554555455555555555451555555451445555455155451555555455555551551555455555551455555555555551555455555551551555555555454555555551551555455555555555551555555555455555555555555555551455155555555555551555555555555551555555555555555551555555555555555555455555555551555455555555555555455555455555555555555555555555555555551555551555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555551551555555555555555555555555551551545551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065056 * 1000000 ≤ n → n < 52065057 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065056000000 52065055991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065056 <= b) (hhi : b < 52065057) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065056 52065057 RSData.cov b hb hlo hhi
