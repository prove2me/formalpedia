-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999599
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:26:55.043729+00:00
-- url     : https://prove2.me/submissions/0e6d1f3c-8302-4303-941a-4431a3223d1a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999599. Every even n in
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
  0x80410b00e7cc801e1b06c000360801079002ed4800e01c378008eb4c33c0050700e7c015415a28400cc08003b93f900c85be0807efb000fc080380802be7085d9080b2080010d1336a4802c2a007c002a05b9c000120f03dc002419c1cc00b807a43c00b0080ed59000d7c800c080006108000972a9e8d001604f440000c08003e5005e088006119694005c0c4ce85000004807820e51400641007940008080210d079fcc801c0800061027edc803e08004e101e398806611f8f400420811cf900015880362ec7ec001c32ab7c002c080c6850077a4803008022210c15a4807e0a2d40001008006533bcfa080361a5fbc0002080a897000230805a0ea7cc0076b8ea50000608011a1016ac4814416bb6400540800fd95d9b7c803e15b5b800300844e6d000448804608b39450000248014094c9c001c03314400120801f9d0047889638,
  0x800dc700610880500800841b06a08801e2568f400a20800a99017438804e0803cdd023d5c80520e75880042080151702f2a480140ce56e1000004805e08001af705390800202c6a4005e08000b30143d0802c06d558001e080042708c2dc801c06b72400c67dd3480002027ac400300800a8101ed6c800408708ad0001d480080800bb70044fc808216e7980144020550024208008f505d79c8052080e1ad0018a8804e1066440012080017f28f1b8816a081f9d90000c481140800815af655c81ec08003df0930bc8030080a49b00091c809c328574007c15711c00065c953800500801613002e8880b208017f5004c8c804e08007c30a3f98800e08000c54aec34802e08001d326e9e08012080aec500bd6c802aaa1f1800500804fdb006e78801c0803a1501afd080900dccb00002bd934c00a60849f4f0001e08008024bb00010221970002c0808d9b000d888004260550008a,
  0xd5965c00400bf0ac01b80800dfd174dfc80400823f6f000ef4802c080514700af2480840801cb702b94c80dc08000590800137199e3d005608022b7006ba8800a08058a3000384832c08015bb23293481fc0801607014d84802a0822f9f000180802a081f8c700045c802cd6d89400420576b0000608084cd00080c801c0496a4000635e2000008048470008a0801ad701d2048018080bae30024dc805e080102b1ee9d080ea090c399000024831499217c00226fac5000242e4988009e4e103c00483c3c14000c08007ed002eb4803a0802ba302d0f080c626c3dc001ab7dc900112324b7c003e051950000a0800337080033d00864d0036080485500cb10801808004d50ae000803208003a100e834800a08004bd6a87088014259be0001890883000a23c028c000a31699803f2083f2db000494806a0baea0028219ae8c01ca08013bb01c778800a0801c4500fce4801e,
  0x80010f8ac1b0804e0800305022d94802a0800a970028e08012080692f014d0c80120801499036c48805a0811771003ccc802006836c000c779f2c0076308220016a08016a900120481380224240100036024001e02a4e0000e90d72c003a0800b5d050a3080980800be10032e0804c2b49b801260800b230027e480540939b2500000c8018626c640006080073701d3288032080b2c300369480040801bf7008de48026864f20002a081f33f00016c80847b28e400060801ae300138880220d1a54005a08014e70018c0802408051b9001ab880b40802b6f007350811ad2b01c04f809360b100000c801a8b5f38000c08003ad0070a0802a081ff9900016480b8080015b080037100cfb5000e080160f007c40801e582284000a1901d0004408001b708fd6880580800305051a9880146e8cd0002a0253dc00120816e41000b3880340800025a62b1080180801f8502538080f8053d100012,
  0x801f7b03424c801237ed4800180801e95000b788042082bebf00005c8004082f4400201dee8c002808015c1076cec802603aa00001e779a7c005808058d500288c8014080158f0015a4803a0800d4f00184880140a0882300001080a2551c0c00d60817995000660823a085b5bb0000548204940b24002a9d45b0000208001a301f4d480062fe180000c08001d3007b68808422e5600012081d6330005cc808a080032b007c88803c08182930005508040080008b019e30802c0835e090003088036138efc0048500a5c0010080b49500468c80140804cfd03082c800c08016e10127c4802830b7fc00380800397439db480780801c3300133c8142080011502f9b8820a08f1241000054816a0808ebd0001a08040080118d1a12a080140a49949000008802a08429a70000dc81a40817071000104804e083c7f700068080780533500004080058f0aa7d880500802b3d07d15880285718d802cc080004910300080b8,
  0xb7d8d4005408d045700001c800604f298006a0300cc000608011fb02875880140800ed50b9a5080045062680024340bc0002011c980001c080002b0d441880020801669000a94800c08039bb01ae9c801008012fd02c48480260895f230000408070080021d00e6a08062080413f000ea480220802b99003df880801be428027408059210005d0832c0a6568015c269a2001e6080045d01e4cc8012862010001e08001396eb3cc804e084c9f900020880406a96f80032080033500c8ec801811048c003408479e700003c800c06f474001e039c48008408003015b4ac0801e01dacc009cddfff400120800ed110e3d880321024f400340800e75399234832472d674006c0a19ce500000c800208004c70e4da8801c080107903bb80800c080ee73001098802c1543d00090aa8cd000dc0800f4f0022c8838a080016f44f634823a05d870003801d1400042,
  0x80088300829880840800a6300da10801a0807ead00067c801608002415683b08008047ae0001208008e122321c8034084634500003c8044081c40f0002d4802a0290180022080c8cf0012548014a09034001e022f7000a06bbfb00248080373f0065c082280802b3100cc10827608002e3273a6c800408025f7003654808a6615d8003c0808885010170805cc53d08004e0801c4508bcc480a8081abe1000154804608002ef005dc08090080175d00a92080500801d63080b008018080185528d21080600802eb1006c10806409a908003808005032f68b88018143c4800281c48f800060800f0b013bb480120e39e8003c08234f5000390803c01a208000208064c100085c805208003e5005d30810e0800269079104831208078590030f081681ff980000c08057c5000348803602ef8c001e1337400276063864008a080016f1fbcc0801a0209b40070080207d04059c8158411f5c0018,
  0x2c8a300070084150004e3aff5c001e08000130ecdd880203e12080034080396b077310801808000a30cdf20802a087476700012c800208000291cf9b8805808009430062e881440805a3b0234908428080003d4d840080340812eb300034880120ce424001a0800065080009d048d41006c08049e7002318801e0800097367e74801c08001eb0104dc80020936d00012080045d00404c8082080022d2041f88110081890d001a48802408004c7095a208010080606b010d4080080a5e900016080008308000e39a14e5001808016a91b35ac805a08000ef097da080963ccf24002a080006708003d7072421001e08118c002a6b18d00012082d8710000b48014080013d05a9ec8048080005304e104874a1c4e60003608012b50017bc805806bd3c00967c78380018080691700c8e88042080024b05957480c008016d304944c8042d04ca0005c0801d75035188801201a65c002e08015170015a880360800dd300138c80600758c40012,
  0x8109330046808036085974000c55eccc005c382c9400100800f2500b634801a080162526b7b080a001ffb000e408007c3c4f3988282080607300242480f818e104000c1c6d8400100805747000834800c082fe5b00084c804e0800e3b03c9d8811c810250000a080377f01ecfc80a40801bd908cdbc814a08001bb0197e0802e087d065000054808c55feac0198082ab35000074811408009550023bc80f608001370783f8804608817b7000024807826d9cc00423977b8003208344350000648336072098004608064f9001ddc800609da4000369e5824005a0800fa7009c6080260802da900b55480346c84e4004e0801bbf000ff0801e8e4f04002a08046cf0009c0803808001a30131b080de304f1c02b20450b00030109d3000822d5cf4002a0842689000078800208003e501d84c806a08001b708001fd00c661000635e23c004e0802f45005808800808005e778f758803c,
  0xdc80c007a1e5680003a08002773445a480182f8b0c004a08004e10f5a5881a444740002f829571001e208011c30ee71480040af38c00080800dfd11cd1480640800565054d5c800809959f70000148066056c5000940805a2f0006188108080d8550001c882700800ad907b978800608031b100b4e4802c0810ff70015ec8016d7ee48004e08001af010b24805034cfcc0016317b8000860800cb50b5aec805e06d8d8001e096bc400c0939edc00b608032ed029ab080ee0800a6302664c803e97d3c801480471a8019a08018430048bc80640807091000744802608004250c80e080ac08020b109a3f8802a29cf9400380d3514005e051348004e0800e8739b3f4803c099cb4002c0801b5504802c80120a6b680066080110b197af4825e08016f902053080cc0800a7f26bb888300081a02d0006288028030af8000621699c00320802a9706ba38804c,
  0x8003f131f92880361ea37c004c3e4624001a080546b002dd08004ce3ce800a2081095d000b7c8048087c8b90000e480740808fc900037c80364d3ba000420fd5c4006608001df00bd10800a0801f850060cc803e08007bb0d84c080280801aad025770801e084e0c1000144801a06f88000460800ab50065dc803e08016eb01eb6880ee08022bd004554805c2f82940118080325900d494801e1b3f780008080204d04a638814e080120d00630c83e604e70000d02c29e00014b11148006a080e819002d9c80720801bf7051780818683781c010808005d100315c8098b2dbcc002e0806f650009d8801408030e507c1f0803008018e5004cf0800c1e3ae8005ab7979c0012080bdd10096e08004050f8800502216380006065174000c080417b00fdac803008f9f7f00004c803c0806c97013c1c80605eb5fc000a08008ad004cc8801e65682c0044d9ff9c0058,
  0xd3e2800300800e4b09048880d20814b0f00280c800a28197000143b65d8002a080345502d94c800403fabc007403c334002208032cb003ea0807277055c00840800fa70e5524803e08006cd00392880120800d6900a514811a01c8a0004c8ecb480248080016f8c02e8847a08001150800137136a7500ae1cd128003408002699a5fc0804e01e5f4006008000df27d764803c0285fc000c04185c005426ee240056080051b0c788080289f51f0011608011e736857c80de20b7c80018080244d000718802803cdf80018737388001808004c1040c0880122d4a4c002c02b99c001209c96e1000008805808731bf00016880540803a4b01c9b0801e02d3b4008a08011830f5520827c08016750021d881580812641001348838e0800355a178948122083c3800160c5d6c001e02cc100026080203300640c8048cdafa400dc09aec2700000c804a,
  0x1d69d40022731da800060813a3f0000e4806e05c810002a0800f070e68ac80b80801951004284804a0806f530029388028080067949d7788036080055d0c2f9480500800167718b7c802e415ec0009c08013ff001c68802c0d2dd000360805705001fdc82320722a000ba08001af00c59482d801c7a401ce080003d0489e080160280ec002a08001eb01bde080da0fbf0c005802d5dc005c5f7a840012079ae00054112a08001c080081501b900809eb8351c004e0800be900e0088028082169d000408800657abb4004208022f70008e88078852bb8002abe6d04000801f2340054131b24009a08016250140e8803e08025b1001414804023d36c005a330df800e003863803b2080148d014db48204080066500fce4806208597800280ede58000e081e05300041c81660801e2b006540801e08003d70e62bc800c16fc8c0062,
  0x818f6d0002d082300205d0001e080629500b1bc80963be8b802da0800607004efc804a0800463011cc08310c1ad60000c080169304ce788002080986b00728c80101037ac0002080db67000aa0800a02ed4c008a7252c8002c0ec1a000123314cc003008539c3000034801e119420000c0df598008e0800095080023b113c4d001425d984007608016b513378880440805d19010190802e08007c90238a48036080052f011d48803c029df000c2d93bd400120821f3b0002a8807034342800266648ec009a08a198001a082d985000104807208000b508000df08df11001808e9c0004808b25fb000050802209d91403de08007130980108134080041b00a3d88030097888b00002881cc08000e3080014b39b611000e084206500005c800608049df027f38806c080539f000e50802807d400003e18d3dc002a080dd230001108192080033500a39480944c4d9c001e0804a8900b2688056,
  0x26133c002a02f508000808022e500560880a608282e500009c802608006a10079308058080a37300ea608080097ca000402cd1e000e42aae18001808013c3013908806e08b6ac003c080103938ee1480540808293002aa4805273e858001408051cb00032080940800aab656dd8805626e204002808002814a68a4803608014b70735908014080401b000f08803420000076f66c08302080033b004c04828e4e48e0004e06fe74000a45b8b000123a3824005a08001cd08001d3012b8900184082e80036080081511bb54802403716400680fa114005a0800a810191f08042149ddc002806708c00ae080064180280082ea068b4c0030bcc4ac000a080136d00310880207ad56800360800925013afc801805c01400520804e19000a688012080c4cf00069c80620810b95001bd0802a2324fc000a080076d2a2b08804e03e79c00fc080812f004d4c8102,
  0x28254003c08097d300c084802a1343e8000838c468000a0801b37005ebc80b008004cf03664c800a030b40005a0801ab100087c800217658800220829dcd0001148032084db6f0001a0808a073d2c00640348e40150031df400720800025660000803e0c8f24042ad0b15000ea296a54004e0801c190144c080440f20a8000422bb1000263fbadc00160849a3300004880321f072c005e080181300295881be0802e19001664804e2123800006190c7c00060803c5302160880fa0ef49c009c13ead4000e08d8e830000208018080007112dd908034086f4db0000788014026b6000580800ed505b0b0803806dfc000040803749002e08800e0803f0d00a97c8012487fd800040800b8d0d3e90808cdd1ad800b80ea3480384083ae6100006083febd860c004e080394d012308803401e5a0004402b7180046,
  0x8027af04a85880c06fb33801a2a3d70c00321236d0005e08144410012e4801eda2368000e080065b00448c80245cc174007609b16cd0000188182114f7400c45d7fa4010a080cfd10001b88012080062f02b15481a40ea92c014e0800151192f00808c080152905c06880300800a9f06cdb880a0080023904a9e880840800cb50023408048317fd00030080001f08003df0ac4d100380ce060000c080003d062ae880f00dcd4800544fb7400028080661d000630806c08647f500004881640801ea1019a90805208005f334eedc812c0c02c400d408014b701ffe48016080539901488080d201abd40086022c70002a0801a11003df48016080b0b100015080f8080060704c5e082640800a6f0079a8822808096c100c8d8801c0805d05017e5080121697ac002608008bf0031a0803c08003c704eb48803683e2dc00460336f0002a0805147012ce48122022e3800040804a1d0445508036,
  0x8008bd063eac800e08007cd003c70800a080316d0006e48012082603b0004c8801a0a295c00400800c5f0056c4809e0346e8001c0800d8712b2b0801e080db5500026480180431c4005a042ff0001e08003cb2749ec8006081451b0001388068080065389bd48804e081d7bf0001048066080553d0120d08016824ff400180663cc006e0800a1f06323880180800e3b1cd3f8803408002ef01200080083899f0002a03b51c005e589fe0000c139368004e080031d006abc80060805713014ee080c6086ff8f00005480de0800edb0b82d880900800eb95c4eb8824808001f708002090bcd090016d943ac002402880c0378032ed4032a0894ecd00003080180805d3d000fc080440801849003958801e0801d7b003854800c08617400240979ac001608006857a1930800e2a406c0006070a08001208021b300347c802208005d126a4e0801a0d7d14003408020650044ac81a40803d9d0063248032,
  0x91a4ac00060289b8000cbad6f000540801237058a188010080075100d4588054080245f0062a080380608b0001808000c579d48080b2081596b0030cc8002306e08002e44325c001e446880000c08000436a36f88008d366e800a83ed3b8000408000a306660082f60ed2ec013e08015cd002ab883fc0898507000020802420e2b8007c24cae0003209082bf00002c8024051c440030086494000ab1e4c00030080d99f0010e080b6080085100205c80160b81b800600800c257a17c880500800059080014b0fdd19000a0805afb02f2ec8066182e680014587660002a08043b5011b048004080028144976c800e080021d08002e300f599006408000470c5be0801208000610800071031d950096048b7004220a5f4405160801345001d6080160243cc001208001bb00f4b0802a077e2c0006080303700a8f0802a08022a3006e64804a0800095080017f03c8d90010080040f00e538801e,
  0x948a10016e08ef807000064819001a25c01e208038ff0006508132080380b00967c8034080103913df948068084844b00028c801c275cc4006202ae1800660805e1b00073c80640800f6b0d650c80e602bd08006432469000c0082f8a900021080623bafd400120645c80022662d3c00140802e03071c84801808002a50e0444805e0825dcb00081080e408006651c711880b41b9180047c08d645300008882700806f790114f8804608482ef0001bc800808bb13500008c80041704fc001408006f703655480120675f8000c5c28e0010c080055d025098802614689c00040800745016e84800e0aa3380018080336700942880100e59c8000c0429f0005c080010124c0f8801c08044d70003c0812018708000720800d1f0a319482f635b790000c0815cb5000268809601e93400ca0225a804560801a690086048012080429d0016c88062080303b0015f48048,
  0x80085d0124b080ba08020fb01776c81140860f403660c57a800ec0800dff07fd50805a2144a4000c080063d06b4bc82da4f1b50000608103c300033c8014042b84003407abd40026b6be280022af640400ba768210005a0800425984e4c803e080c98f0006e0800a080370701019480500a24cc0012080006138aad8802a0804b7704234c805408069c5001864800608009250141408012080011b07693c805a0800be101da5880241ace60001e08003353548a4811e0823377000e88803019306801ee13f4cc00c676b2e0032e7d702400240800449130254801e080022300d20080300d39e0005007c900007c08010a3056aa8801e06f7bc01740ebbb4004e0bfad800020bd780d000004801829c60c002e08000c70830888074033e50001e04c9dc00640800d8d235b54800e055030008801da6000968f898c00c2,
  0x561b6402160801a0500286880080805395000cf880645e07400002080d51f00092c808a08273890005788028084029700007880480805f3b000b28801a115b64000c4d40f400900802395070de480426a3858004651eb2c003c080007f08003d103ea6d004a4129c0000a08017e907a154800e08006bb02fe10801808002570fa220800a11f52c0032080035b630db8800c08053870003b0802426f13800d6080253d00e8d480c80347e404a47296d4003008036110104b4845a080006d532b30800e0800d2d01352c800408025d9001fec80240800bb91cac34801e2e88280002081a9f900008c800a0c6390000806ade000420f754c0022080092333229880b4221fd0001e0ebe3c00140802e6f000b24801008003b306cd5c801a02a9b8005201a6dc00748c2fcc0018091123f000034803c0dcb64007608001c904c428806c08015971869c080a208018130ff4ec8066,
  0x8003774a177c802208a8e8000c0800757020a308062035864005e0802e85079530803c08020e70036188030080035f02ed88803c0747c000b40800049080007123a16900141e73f0006408005d51802b880080818b3f0003b8802a192314001e08030ef0006b88016081f55b0004bc803e080468b0007608004080dd35001cc8805c080c655006d60806c10bf280066080080f01e85c808208003a100598880f0080017b00a848822e1e7e0c03c60800be1005250807e08000830800125282bad00a2033b10001409da78002a97c5ec0072080050900ac90800606036400362e42d8000406dad000c608033cb000a148002080035f0ee64080061361bc00ae0801b9100701880240fe7100084080221b017228805e0800047051a5c803808021af008bc480120800d3f05f818805e8bc32c007e08000ad4413008020a0ab40002857d9b0008c0800cb90500c8805208052450066cc81b0148f2c04c8,
  0x29f8c005e1fb0d8001a2526a40054655c7c009cca3c3c003a4d2d10007e0501fc002c1e716c02be0818c65000440800a08044830023c48030029fdc00a848a6d40096080002b08001a50618f100a808001cd415800811a080004303a3a483c20805ca7000658801216b304002208000e5080010d02c9a10054265008003e08d3a3500001480340800cc70b4d2c805a20f0a000022b5cf4001c089002300006c80120800065080013903bc41008c080076d86d0f8801e08026ef000e9c801e080148d000af0800a084487900003c8048080c30700255c800652dd00003e0d0e94001608010f3003b28805c01a06000220abd48300000c8002723c8802280628d8012c114850067c154a8800064bb88c000ca5cbac000802ce4c005a080050315d7f0807c5542380006081ac9900161480140800dfd0299bc801e0802f510272488034080003b08000a71bb701004a,
  0xde7180552080565d00173c82880800409059d4c801c080013926370c801e0800a9f40aa60802a09442b900000c80320804b0d018ba88046080152905f00480322ccdf8004e0802ea50010548148043fa400aa41cf380004c64f50003025fcb0000e084003100045480100385a4001408010a5001b448022080044f7793e880b40800b6f0b0dc0801e0f4584004a0804a8903b350805e08006170216b4827e45891800cc0802b3d0085a0813c0800c89058ea880720837d630006e48044a5119c002e08009a3ac6560802409f9d800ea074a9c01c45bcd2c030403987c00120edf300002080b9630060bc800c0802501007a3c802e080032900c738803e0beea400160801ead002d3080260800053221c74802e0801a6b001368800e6e5bbc00880800469012d7481880800fa70053d4818608000e5121d80816c100001d0800065350a79006e080024b04714c802e0855ced0000f08002b113b4000c,
  0x80049d3c46b0801e08039cd0293dc804208001df0ebcb0802008008cb07e770839c1d2948006cadc6200058080007f09c4508012080022300c27c800c080015d0b87f48026a02b18000408001af5b5960803c026c8800600800049065628802a081d11d0000b48030080a0390001ec801e7aa40801400432e8038a087e83f0000448028080164f00372c803209fbaf9000010800401f038005408000e904ed80803c37f308006e01a59c001c10d484005c0800f2508e6c481542ddd1c000c4c60a4002605cef0004c0806da50002e8803608001cf080024b008e15006e08000b505de5081ec08037c90083788046071acc000e7a7430001008004cd1657508018348480000c08015cd01006880080623f8010803537800dc0801615063210801a041dbc003c080727100b7a4800a080240b0660f08006080826f006d14801808026ad001884801a080079d0024a08012080110b028454805a,
  0xea724000435f58c001a04d8580048090d58000408004c1006e7080ae0697a400980971bc006457510c00500800eef007db480400800265043f748078080cdf1003abc803c08024d901ee0480140800dab0938ec809608122c900056080d0af94400098c0901000040800fd903b4d885a0080082158b708800208019fd0b674c801608005ad0040f8801a0800641004fdc802408050ed011944800427410400141048b4004208002b3074d6880d80312b8004008001b70800257031ba9017c0269c0001808021a100f6d08004050ad80012084a1890002948002080184300c9a080a808001e7008c5080a009c9f00020072eb00052468ef400920230c800400800053050d788038478ad8000a3898d4005c0801ef70009d48366378ec002d608006d3bc990c80c00805bd500a03c800a0801393035e808020080058f071a4080100855f4900006080020dc2440016,
  0x1e2f70002c08035c3001ca8810609aaac00543e7714000e080f19300038881383c5698000a04bc54002c0803bb904c8d480241eb9fc0094086ff4900005481b80255a402040800e5d017cfc821615b13801140b0750000408000351061b88084034200000e08073df002b4c8004080258100132c807851bf64003c229b0c009c080120d01abec80660800a8172fc908014a68e4800720803fcd004a448064079224005408000bf026b5c801e040368008619a65c002a420b48001c1d66a00002080229f05dc4c80123188380016080405d0009e480140800cb30b9d1480f408010f303a17c801ed5df80005479dc58003c273660008c3e3b48002e0600fc01820804409001d1881f00801b7302ec98805c08012532a00708118080430f0017a082dc032dd8002630733c002a0801c3d00321880280913cbf000018804a,
  0x800a630176dc8056080019901580885c8085b5850001988036080010f4aa84c800e0804f07000770809c07919800180829a710007288010080006d08002570475390054080000d1a0e20801e08004d500360c804413651400d058e53400d803bd3c00360247e00018080296f00621080020db514002801a73c001208003a93076f88008057aa8003a7a4714000e0302d8004802aab8000451d980000609611fd00000c803c08001d341eb24801a08003d71bb1388030340ad8007e71022400246c7834005a0800a49007670816c080452b01165882c608cb46500001c800a0fab48045c01dc4000980801837000d30800608003a100fc4c805a02c810000401de08002408009491a2b00807408133010000e88036084f78d0000f4801e08631cf000170801e32fd04002412cc2c002e082fc9b0000f0800c08091f30020b8807e0804f7b02e674802405de640072,
  0x8004551865b8800c05901000140800dcd0755a880042dea00005608056ad0066bc803a021f60015e0277dc00c0d087fc005e0807a27001578808a083d3c0156084be5300004880e680161c006408020110080c4800e061fb8002a080981500187480481b7c6400461ae3f8007a1e811c0018080109d0b40a4802e78088800e0ad93d801a8081f2f50013688296049b04001c08032ed014f4c803008750d10000b480200800d1f01577c803408013df029a0c804e08000e508003470574b101024f1b2c033e0800a67239dd080a2080032b01cc248010082f95f0001bc807805a8dc002408005db00a5cc80440b93a4001e077050004808003a9007a0080060800dc700823c80ac7d9a3c00389519f4001e0801091001010806a0800c41035c3480ba1ed4580054080060d02d90080ec083851b00011880dc834ff000140804273001388801219976c0028,
  0x6916802e808236e10001c88062080850d00f854802e479a48002008013df00fa288018080dcbd000368806c0800c77051f8080460813c870000cc804808003293c330c80060801d390371b8804a0805deb0028e48076b418480002080485500b12c81f003582c02be1d1558003c023100001a08010c9002f24800cb1f364001e09a8f800ea080b2c700c284840e080313900f878801008001f3080025904a32900ce08003b905579c80f6020c60000a2b578c0036084e87d000060802c100009d142f18805e0800aed0014c480427f3bd8002a2f342400200a3dbc002a320de0002e08002f5105c84802a080017b01eed0803804b940003608040910169ac801c081e7510000b480ae0800241065c4080c652d9f400780801ec5015ad48014080b08d001bd48238080015b2aee8c801808021dd107c7c801208307df0000a8802008141110000b88042081672f00094c80180dfaec0010a52a6c04fe,
  0x5109c00620803dcf0057e88006827a04005408490bd0002cc801c0801a17020724808001e7fc001651e730003c082e00f00007880de409a1c00562e3a3000520be10400180b87c400120800905006be8802008013490bc8888024021c5000220807c1900366c801ad4ad7800520801c270028ec804e08006a30280c880c00800617030768818808305270008d883c655cdb401260801b9d00a070801c0330a800a2c6edfc002c08050530002fc808e0300c0017a5e4574007e08038d5013e30806811d700004608002f993864c800e0b8048003c08013370521608058080029501d3d0800c4bdb7800080817b9900246880640e8bc0003c08681f7000078833e29ea1400e80804847028224800203ff5800040890ab10000308032080503501586c800ad9f728002a05d534004a080564d01e8b08028080de410008408092080044f02a9a48172,
  0x771bb4000c4ce28400c408067c1000924809e08a634f000080803c323398008808025b10006d8815c0800be90fa740841a0806ef90078e481d450c2ec005c09089bf00004c8016025980002c0802a8b000a48802a083dafb0003d4809a080008b745f208060066c6000682834b00024028c580004080013900d440801a080052f0c344c800408085f901088480ce089e1800123c883400160800fd10046c880444cc970002401ba4800280800dc9092988802c08026ef0009e080100806871000900803208052930377cc801e098660007e083e2eb00026c80a802a95c002474b19c00043a9104003608129470000d88048869718008c082fa11000a10807e0800abd168b2c80e408017d5001e04809608003a100e8c0807267b07c0246080006b07c5d0803c02510804ba761184000602401800300813f99000a68806e08002a50077b4804808006fbd5ebfc8040,
  0x81a77d001cb882dc08027550044c080a008000f10304808014147d78007276d594001c08900400d208016d3005d788038080a22f002d5880603398a8001e0802d1d000944810003e81400300802e850007d4803831825c000a0800f25466f38817a0597b400120800061056a90802a08001eb28fcd480260800e75001bd0802a01c43c003a0fcdc8000e0800d7944abbc805e08039bf007470802c16f438003a08003f5232d6481940810aa50006d4803608020330022f0800608011810023bc805e0804be90109f8800c1ecf30001e080049d00567c80ae0800d0308104887880801e07001e6880e20800b5d016e3c8032080b7cb000520802e4ae9ec0006080018d04dc88800c02a720000208b6fc00246a54b4003c081854d00017c801e1d4020001608023c9006d448044583f7c003017f54c00523b1f78009841b618000a08006fb09138c801e0801357004bd880e6,
  0x8664330000ac801608007e18fe398805408001f30530d080066d5084001a338bf00018080556f000c2080d20805b9700121c80760800509002eb080560800d8d0275e4800408007575b9a34812e08009350ad6c0805405bbc800e8080006708002590648490036080363b000a5c8030080138b022b54803c082c1bb00063c804250ca00003805d650009c0800f170713188066d651c40184071c6400906a47b404a40800b47005f7c80480843d2100006c800809c854000a080122b051b88804408032f30028a0805a061864001e08a74010000508012104204000c24dc54001c0804ce700935481260804b1f0003f0803005c2b002ac0436f8000802757800780801445001468804c080326b03f5a0800c08080a5001ba88072080042511a1a480800807ce500223c803c13a4dc00c008208c90000c480360801df90366808028080244305a03081460806415000f34801e08003596817b8801c02acf001dc,
  0x8017d5001e5480560827cb50000c88174480000288c298c010080e4f50007e0802aad387400026edd58000c68d050001208065930185e480ca08140830009a8805408005a714c1f08002031d440072080080f002b8880580800b03008658844037926800f0080125302a5a88256080419302abc4807e01d310003c08025cf02cb688036157134001e0801bc5001c5080480800fb30030c0800c081c6db001bd880120dfe6c001217c9a0004a0e09bc001c08015c103a8cc80188cb77c000e01aa9800a208028130112c48048081449500169c8042273f1000720c73cc014a10ed28008a15375402b053ef14003e9597280022080134f006d2c802c0800d552ff37480240805c770013fc800a3588f000120a5eac002401a79c01281fa72c025c611e740038082fd5b00088c816608e0e0011609a3e8b0000148046080cb59000d988002,
  0x6b357401c8181d7c01f202ebf0009205d95c0018080003b08002a505f92d00421bf538002a38c944000a0800d014dffd0805095623000340f7ea8000801e2a8003007bb98002e0800b7b013e248008080b5ed0003148076066e40019402eda802b80800c770d3a1880a00800d873323b88018094f9d1000018808637acb4012408035e70137048140080094d010b4480160815aa50001088078080718300445881220722e4002e14f4780042082e5fd00005480140800eb701f00c800a080082302512880440a02e000480801c090149f08042080051701401480a806c914001608072550002d080840800bcf187f38801408010a5008560846008006df0052e0800c080480100fdc8808c0800ce336b330802e0800923b7dc5c80840801549008c7c802031f8f4003c08003050179ec81ea22f140002408000f1038658800e080031331b184801c08010af000d74801a0800191010970802e,
  0x6ba7e000027cfc7c001202d908000c080012507ce2080f4080038b02deb882c00801475001768811a0801b7309752c802a01db3000c40803cc705af18803c08016f9002c7080323f4f4c00100803ffd002dcc801a080059305886880040810a7b0010b080080e59a000c65139d400340845c350000e48006080085992e0e0800c080663b000348804a080009702fd5c8294080fbe3000d94822e5236f0001601ee340062080170900a6c0801c0801697000e88801e0c1494005008058a9007864803408118c900051c804e080060dd823b8801e08073c90003fc807a080fb4d0003f88070087a00500010880ae080d0bd003a2c80020807169006fb88070ba5a48005a748bcc015c0800445080051b00c15d005a080e8ed000168801e527a9c005c043604008edd63b800ae080394d001314811c088f2a300005c802a43f540001e080055d0224ec801c74121c000c2fb0740054080357b00447c81a4,
  0xe8808001e0801c8d002554802ea2fd8000500800ae7002f20802e030c24002608000a308000e909a209000c0ac1600256082929900048c80bc75259c005210546800020802a97001c2480046b65a4003203b488000a080576d000d14800e08005090800971003009003c050cc0002e080008b080010106dc75004208001bb083820807201eeac000203a4f8005235970c01d408019cf044fac80840bd3240192928800000e080b32d001c64817e4597c800bc4c9c7000880b0fa0015c10d1d801740800b650033c0821c080285d0037f8802c0801693000d908006080215b00fc7c801808068570018f4801e08000df080020901c419002a10ce1c00ae347ba80022202dc400962e5378002c0a5ec0001c0801ca3056bf8804a0dc13c0022068850027602a09c016e08ab74900001880869acfe40070080055700b78480268b07300028,
  0x2059800ba12a88400120802d3b09a5c08024080e2af00058880b00864379000178804e2972240012b76268005208010fd00348c807a080a5a3005d4080040800b1b002e38800caee16000b601d47402ec5df9e4012609edf0002613862c00a8080025704ea84803c0800d2d0028b4802a025ce800e8080009d08000c554c199010e081576d00069c802c0800aa988a804802a33c9d000460802e2d004fec81020801fbb012d80805c080124702e29880342bea200050080268100224080300808a8500032080e816bd5001ce651e4c000e083456d0001e8804c080a3fd00354082ca3a6f14003636a2c0006e08014211f9cc48010383a54004a617030001cd121580014218d100036572ec40018080049d17ebec800c089a9030000dc8078080e37d0001048054024e9c006008070c300256c835a0800233088330806608002c50593bc80be0800e6b0021488098,
  0x800a63046788803e01e71c03465d330000ae097676700000c800250d46000b408041e701aea8800a080008b08000d34757950074081afcf0012d4801e08019c7001900807808000e30800137016671004625b0fc000208000a7080016701f481001202920c005a0801051121cb880165c883c013e08000ef5d840080500521200016080017f00a05c80261038f8004808003c706801880e41cccd00036436c04006c0804cfd03b42c808408024b500b4d4802402ba5c00280826581000384800c0805615024d2c8020785c24003008013570ed2b4806601a308005e08496eb00006c805c08000df01dc54807c049bfc0260080285b0994fc8292080062b448338800e0495740040080019101b4448056085af0003c080229100149880240877665000050800408005bf013008808608006ad0235348024080018d0e9fbc80100cac7403ce3c2bb80018086f7800b8080201b0cc1988038080101f0013288028,
  0x7eedc001e033f9000728613240042080043f04b618804e25e7ec007a23e538015c1744c00034080310901b46880a4080050b32167081664d660400d247ce200032080970f0001c481020801d3f000d48800cc7ece000ee08025b100300c814c16b89c0232081c08b0001f8807201fecc00421756e0001a08003c7080059f008e9500780812f970002448022080035b00aea881143d3bf000080805eb7007fc0800627117400580313a40026087690f00002880360302bc007e08003370a3930809663dbac0048081f3fd0002248010184c2c01ce8a2e3802a82de308000c06c470008e0897f010000e4800e0809c7f000368801690c05400181b4ddc000e7cc6400064266b0800e01e7f78002408f1500078080040f04c880801609f3e4001e080310300c0a8801802a2e8010208016eb01194c816e,
  0x818f950001248094080055700dc2c8030080727100605480860800e9b3a8320801008066470029408062085b06f00004c802a085ccd50000c880700806f9d000a388026b5f7fc00720801e0b0dd78880e208004a93328a4839c6b7a2c010403ec6c0006216bc8004008062dd00100880500813d570001d8801208041f902773c80100b3f6400841359fc0014080006111ce84803070aaac00f008fcd400ca080101f20a12080120ae4bc000e0805f330033a080a002466000148e9e68000c0809a7500112080040800af1004788809608003d70c935480240804de1008de4818e08678e9000088851a08319cd00005480d4082b2a90008d4806408006a13d54148048af7964001a0803acd0345a08010035c4000780800053080014b7fb511000e1184b40070080082300227480d4080070903a724802483d9dc0018252b5c004c26facc001e1abb60000e08001f30800293022805000a0809f950003308102,
  0x80395b000450811408001751c6d58802c08011270294d08036080b89300458c801e08020c50019a8800a34266c015083685c00120d4c700042080022d00bdfc803e09173000400800a6f0042f08030bec65000241c9338001a081f2710002cc804008010c9069d2c800c0815a69000e4c80bc080521900061c80900801aa700393480108c4f3c01220775a00006080169300686c80102eea14003e0800cf100a7988160080155f0011b880141bc89000060803d43002e54802808001eb00ab54804e0803d6f01657880780800665004fc88002d4141c00d2100000dacd00080d0080d873000ea0811a12c21c02e4080fca7002c248030da14dc0070100002913536c80721032c001b80810345003f508036099fc400229dfe600002081f943000b8c80940800b3f8bb75c800604c7b800380c444800400ff978001e0811c9b003eac801a08001f70da018801e0800be90112dc812c,
  0x221ac000e74841800520800ae7024d1480b0080006d0373fc8004080545f0067a48024080014b6b1624803e05cc680276080024100e26c8076080008b032fa081f2080094375792c83c608043b50315f080080324e0000a3c27e4002a01f368001a05ab2c004e0fefc8004080f9e8001e07674c000c5a0a74006ca795140012080002b061008800e08014e70041bc80720813915001d4881da0800e7d004ff4801c08025cf005064804a081fe850005d88040080023b12b0e880aa0803c0d001394800a04d610004a069b4400120566080018661808001c08002090cf75080a8080189d0882c0806808758810000b080a808d2d03000020804e03eecc047285c3e000aaca7dd400841c6ccc0028192c240012080954b0003f08042be128c000e204c10008408015c1000f2880162ce9a4003c0802d1f01aed4801e9eede802dc,
  0x32240001208002830131748046080006d08002f9092671012e28f7ec00242f2ccc00541d1b14001202c320020414f1c80072acb29c0154080411100345c80060802a9d03ac80800682bbdc001a4b334000e45f7778019e2926e400120801279077948801c0377a0000601a1240042d8ecd000265b1344016c0292ec006e02da30006c0816cf30002a8808e0857f29000234820007699c001c12240c000c09414430000248042080d1ff002aa8800c071fd0006222d6d400040825eb5000144807808127b70007ec814a0813507001560840a080448f00043c80780802cff05eb7c80046e7eac0050557ec4003025f2c40004083f5bd0000848092080065b085d18806408005ad005be0803e0823867000a7c8082081e743000120807a08006fb015fec80420981823000028800a0802fdd016044804a0801ea1014a8081300800f6b082fe0801e,
  0x80022d02c6d8802e080759701a3648014bcfec4005406202c010e080010704cfa0817463d0e80262080006708002230aa2ed001a08006fd010540801c0c4308030217c50c0108039c1c0028080080f0e7bac801a03e770004008d8d000240817ca1001938800e174b2400100800fb30916bc8068080546d000734804608022090ac5f08026070a44000ad9a8500030a68a50001e0801a2300ddc48066080a4800bc0c217000180800e2701d120802a080025f1a8d2480fa08026dd08e2188416080259d01c87c80222ae62800d202f04c00cc083a9af00015c815608001513130808090087ed2100006080a410e808006610dd1c000a08002e30defa88002080051b01dda480ba2368c0000c01f798003408007e10153c080060800d01007af480b40fe52c00320801999001588809c15b650002401b5a8001607cd4c001a08005ad3927088024,
  0x80e8a9000214802e77536800020841fc00821397a000a208011e70374dc80480800f17017dfc8012029448004202421c00964dfe0800360aefe400120ec6580014083d4b3000140804808072770085f0800c0bd208002408048130009b0804808064f90061c0815c7f95b8003a0304a40006191148000635d9b4001808001b10a4e748042080015b034878801e0800af3001a0480a211cf58000817342800223656ac0164080357d001edc8070a43ab4008416905c05f00803a63000b848012080605f0022c08016b6bfec0012082e04b000150803e68ad3c006a3c0960005a028014002a08066b501093880421c20e4006ed8b3a80084080114500217080120808e15001a14801601f860005c030aa8003008002cf1fba58806cdaeb50002a0803ec9000a648028080043f08fc6480f00800137118dac8002,
  0x31afb8003c08002b30068a0806e080b3e100628c803008007270b1f4480840aea5400100800f0b16563c80e008005a7009274802a08000e3515a88800408610730001208018080135d02e2f0801408004630a19988052080024118168c8006212b6800024ca8f4001208017bf0156d08054430ce8003a5f66dc0008028244007208000c7064060838e2252dc04ac022894001808042530067e4803a0247f8003808017090065d880ca08021f1014154800815260c00701574940014035354001c152c7c00020802a010052d0804ecceddc005e08010b10078a880980800c1105b8f8800a2a7d34000e0d90e800046c2490000c441ac8000e39397c0028055efc005408188c5000ef4805c5b59ec015c06fa4c00280378e40056080c2770001588010080035f20ae288176080668b0008a486c6083bfa700004080160810d270001d48008,
  0xcc5500014e04f554002008012af0ce98c80e4128b3c000404334400060800bcb30e53880062fdfe4009e080009707e500802408092cb0049188064cd0950000c067cc8002c49eb8000640818cb90001f8807e08004c70c042c806e080130d1d4b60810c0800be9002178803e06d6dc05d0845f7400220800773c70c98804402daa000720f64fc0010037f14006c08007d31da48c80b402d024004808009c713effc80f80812a73000344800638c210001289c924002e0802a7303d530805c042f6800220800cb506e82c80304a82fc00965164c80056080359b000524805e53832000082d7a300064080bb2d0019c8800e094c62100003480300801ab102dc8c802a4ec1d800fa135654001865e6bc0174332c640066080c71b0019e0801e06960c0012080139d0477c0806837a5d001d2080b10700030c82fa,
  0xda279c0034080010d2940b48044080289f028d9c801e09cbc0004208005174f88fc8040080187f009f54802c08000ad41cb3c8154080085101671c803e04c4c00036088005100001c8048214a6c0046933ca8007808012730027d880260803f3d00d664807008046d5004c2c801251c3a8002a10000ef08073c8002135f20008e0e95bc011c02ebf402ca0800c5b0067a8802a080614006a0800577030ed0801e080d9f7001be4806c23b3bc017c0800dff1f4e9481260800e5700bb8880e402b93000280803ea1040ce0804807d4f0011402e098008c94c6100028080354100048080189261900026080068501e2bc80a208002c53ec54080301e15e00040081d81f00162080380811a7300019080163371ac00b4020afc003c080020b00dc44800c080042707d5bc80240943a4001ecc79c80048901ba8004808011c30eba888260080b2f9000bd88174,
  0x801d9500410880040223e000320a55a4001602a81000240e19d800e40803ebd00e94080d40803b8900048880b2080567500212480980816033001f7c804e081dc1b0018c880340eda8000b416a5f802c6081f693001504802a0800175061d18807808010f1004528803a20367c00082a1e14000a0803b9f00147080140800905006b3880ac0800ddb3943b080500800c0b0086b080640801fe7073cf8805c0800be90218f0808205bddc01e00800935001aac81e827757c01e4080cc1d00087c80308ca84c001408007c902be74803425ccd4000e0818e03002578800608042910534ec804049f6a400321d6ae800360817e450000a48082080177b013de8800c080089b004d70800e08128a10016dc80545c3f4400060808b130075e0803c4e0ed8002408008bd002b60806a01bef400f063f81c00ea0800d8b03eda883f6080092faf02fc82f005ca1c001e08091f3000f508012,
  0x800fd32a8400800e2fb09c00240851ba10000ec809609e63b900001080cc01f3a80006080042db67d548010aaf6ac002c054ff40036080098f2d0448804c08002332397f0805cb8611800dc5191e0001e0481d4043a05153000340800139019ff8803c08013df04f4d080320801867003e74807c08000fb12be4480060c8238000e080019123524c801e080103f42e6b0803c1a4c98001e080cfb50013648066080a939000550823808008c30020a08050081c5dd000100802245981c00081bb534009a020c28009e0234dc013607c53001a6080006b0800083103445002e068718004804ab38009e0800b0300f62c804e080006d065840826e080001f086de480120803119000fc080360800b2d16613481888c7f2c003c09a32400280803cc7011b2c80265c3a10003c01ac18001c08000a30800469037c81003608391c10001748212949af0004623288400fe,
  0xbc7dc01d40800373009494800640c1f000760205a400564ee0d800360b744c00340800ffd027f54801e080233509bd18808004712800280c8478007e0540fc000c090984000c0800823002154805c0219c400a008007bb1414d480c808012c100fe84804c08136fd0007448008083d7d50005cc808e139020000e107fb4000a025dd0004420dad801360358d4001208018c700232880187409880012080310903f8c48012080022d65856084f851453002280e7ba00038097bd0003c0801517001b588018a223380006080033d07984c808e5de0a00078037e9000141223f8004eca876c0126098f3d7000020802e02a6fc00780800b7b0d5354804a08005810a88c0803c3e77a800640800bcf3be5008090080050b003f60807a08040db0503fc803c30639400180802593054724800407acac001e,
  0x8017a5003920806408206470002888042cab5c4000c080565f01818c8054080040f056eec80180a3dc400f201b580000408078e50157688044080b39b000f10808a080055704a344800c0808a19004a8485e203ec0000c0213b8001f208572db00014c800409d7ac00304d531400681a412400220880833000060800c080020b09de18801e080085d112e0c805408055b10308348060080007108000890be53d001208005930096c0800c2b162800360a74fc00081bae34010c08103f9003084800e0392a8003c3e6800002408001d300fc5880180800c07002ed880901cc6280046080015b061c44806608003714d22908036081819d0001d4801e0800fb5001ae8806c08058bd002730803c08000ad07e9d8802a5d570c0090080ddbf0003e4806825322c00ee783e58003008da4d70000488074027df0000608002099f815c8052b5410000240800067b81088808669f13c0594,
  0x805c470007208092080103d029a1c80100df59c0006a45fb00026b4563c00400800e570018cc8032042320009655e1cc00e2080017f080020900c331002c9c1258034e0800dfd003b3c804202b49801a25e32fc003808012230027d4803482d214003e0adc6000a28c0e5400ba08003130141b880161c383c0060374244003e080085f104f008058082e2c7000090821c080079f039768802a489aa4004888986c002612fb3800041ee9a00072080aef50005c480cc080b6ed0071948014080952d000a548028086b8b500009c8038080044f006e2c814a080030508003cb008be9002e1b5c7c03200801e9500088c81c808a1b5100006480480bb2aa70000048078023d2c00280a3c5c00b001f7a4025008000297b8004803608012fd17bf80800e080346d019aec80180f89ec002e0ccb58005608068ed023344808808f91c003608007d30684f08008,
  0x81efc01f208000fb04358880e8080062fb4ceb880360800cf1005bd4801825afac00200809fe50008d4802806606c0018081b3430019d480a808000d3010efc800611cca0000e8d6374000c080075507430c809c14c134000408042d3000624803612dbc000243878e8003c619c80000e0802bf900052c828208003370064a08034080899b0002b880080800e9501fb08805a0845440076080022d104dd88072080843b00d074800c08015970012cc80740804285010f7c809008702cd00002c80460800125080015b00cbb900922fdd3405ac0eafbc000c0211fc002e0800059534648800c080005308000c705be9100144f46480070151278005015e18800100714a8006219edb40004084a0990000848012b3fad8022a060fdc001e080ddcf002ae88028080026b512ce88024082390f0000f0809e3f394c0136021dc8002408009890aa2e0801a0801b310038cc8106,
  0x801d99003f84800208044510010608042080077904b5a4802a0815133000118800a081754900021c804e2e8f48005439285002b8d4e98002be2a6c3c00260802ed3009dd880042b6050007a0345a4000608c6e29000050802a0802a4f00b07480160803e0500135080080422e0001c0435a8006e0800a6f76c21c813e1db7b0016c08025bd000738806208000fb08004a901ad4d008a2d14e0019008003fd95ea40808c65dd1800f40819bb90015c0802a025c5c001e080060d0074d08038080840003c03798800cc38f7b0003c0f6b98002e08004555b836c801252525800480801297205f088014025d0000a2080cf5f007b8c801e403e8000b208000c108000e5206a0d029c01ca140052196a4000080780b00028020220002c0801dc5006268801008048f701cd58806e0802c2f0927bc8054080016f06c61c8222080028d5b12a0812608d06400e4,
  0x80c19700047480a47ea99c009066fe6c001604db20019e080b647000f0c800e0800529315a4880460800de50025a4802cb4383c00762846280032080009534d17c801c281a0c005615e0b0001208002f92e272480064bf68000900828de1000a608034080526d013fc880080f18f8000a0802f27048414802608000c5205fa8802ab9b21400f60807e5500da7883400b155801b006b7a8010e3a9d7c006e0800f4303137080480801085091a20804209036790000148022080002f080003558dc59004408007e1001ff0802a08013ed0dc8c48060080094d0af06481242e715400f20803b030007708010080000566ff3080440aa09800062fa76c00823b5db80018080125f009618807e0207840014325f1c00ae0804e4f00251880ae081f76900019c800a08028bb001b1880c00bf2f8007808573c700004883320801445000b84803c0804e67007744813c08007c300a11c8048,
  0x800cb9005310800c08000c50351d8802a080375d0058ec805a0800097080010d081271002608146510015f4802a0801093001eb0800a316554003c1fb78c001a080591700c7f080360802209000b14808a0804b250225b0801e08009a9001b44803004343c002a27c7c000520800815061c1480661f28d001140a93f8005005dc2804bc08003d10057508060021d7002d09d8b300114080041b1102b88090082d09d000068802e53d5ac000e02aa10002e29d3fc001a0809841000fa080280d40d000120afe6c00369a35000008080653f008750800410002570111a8800608795ad00003c8054080d62d000bac804e047e68008008028d901448880280817789000348800c0800095056670800c08008db610e788042864da4006c033b6400f0154374042021d0d4007e039120005c1669d800d036b2f800c0080006d08004fd0469c9003e0b1244004c,
  0x800f2562e1cc801c0800287080035500e13d001224a818001a0801f4b0009448060081f7cb000884825808021b50d3cfc824c080b9f900016c80460cf4b00066dbfe34002c058bbc02880807b710006bc802e080f79f0066608060080033714f5e0803202e7bc000608001510228d0805a687d9c00160856db30000308060080228700e190805a085f3dd00006c800208230f90002f88048070d180028050148000c78b460006c10cc08002a08011a700cccc801a080002908000b50fe601004619233c006c02184c000c081bf8b0005dc805c080228500109c801c08006fd00fc6c80140804a2300588480de0829ef300011080100b75d0000c0843457000168800c3dd76000061e6bf400c8601eec01b44c1a240090080cb3500075c8234072474043a08000fb01ec20804008072e30059a0815008018eb0080408036080150b002ed480740f4304000608011274575e08012080019101213c8046,
  0xa964f4026c0883ebb0000c481181f3c140096c674a000120800101080021d049315001a7ae618006a0800c0b0156cc8356084367300054881ea89e2cc0050952844003608133630013e8800c094f9000baad0b4c00289bac6c001210d478000e08082430030bc8010087919300009c80320801c4b1e21c880040801bc50015c08002082a09500065c80420800e6b18f128808201b6fc000c12c534007a08001f7078298809c08349c9000050836008012370ba010824a080120d1e71ac801e0801a6b15dce080020802605034f54801c04778400020801ba7003c20806a085d8350001748048080082333741c80306d902c005008033eb0023fc80220803a27003dc8823c24448000760800c9d42e2a480627eb030002a08000e554abac80888a2c4c00504555fc004008068630002c4801e0806367025b90803e16b69400100a6be400305dd32c029a08068450003608026,
  0x169fc8001e080085916e0b480d8080718300075c8060080033508004c7005d3d0006042360007a080175d00272c80a608005170077a0802c0813ab7000478851c332ed0018a0800071023e8c80a40c2064300000480a2080078b01b2b0801c0839ab1000048801a1af7c400420818b93000140800401a718001a0800aed47818c8004080fdb700033c8006080e6ef00663080540b94a800301ae4e800aa3ceaf401b00ff8ec0040074db4001808007f7022914802a056eb0028a0712f401f0080a8e500021c831a02c9c8006c080022d01787080460d404c001408013bb0d9294802a08038dd000518800415726000180803bad002eb08012080541900f6cc804e080227313edb0802c61e998001e080c9050002fc8064080269f0090fc80b008002cf06772c800c429cbc004ed4854000ea260014007008d9a6500006c8024092a5400da0800e21003670804008000ad0800137220b9100de,
  0x89beeb00006c8024080136d3a872c80ba01a5680294080153700e97081bc9dd568032a080004f1ef6848018080025f1427f4802c080b65f000484803008004cd00616c806c3d5394005e0800c9111617880e408012c10d3a40808cccf44800040803c890022e0801403da48005414ce7000ac08000830bd498800208135890005bc801e0fc218000c230360002e9603840078202a4c00020807e7100049080c6301cf4004e89bd980046083ebc0006023a90004e0800b5102eecc80aa0801d3500142083f00800029080008b087141041a8950940066085b63d000040806a0804e37000b34802403273c001808054df0009e480180872ebf00006c8030080008b019e9c8030080acf100789c80140800049075f4c804208004bd068fa8802e0800493007fbc8032080041b132658801e16dec4004022b3e400260290f0006abb4a24002c08065390089d4801c07227c002a,
  0x8007c3065bbc802008014bd3022f4800c0804ecd00ed3480060800503022f60801e9360340028344e8c0252080763f000570826a08008ad07d96481aa080031d01d65880840801a230016808020063a40001e0800cfb024124801ccea504006e50ff5000ae0ad464006c0800337014204807e068540001ea4afac00224f98c0003c0800a7f046188800608001af0f6fb4801a0833d81000368801808026d5039ae8805a080c1ff005a4c803c08e4d4004601b360003814b390003a0769d401d40803b81001a7c829c08000673ec624809a08000530f7b1882d80800823028f288066080b01b00014c807662cdc00002080b7ef0004348016d9e0f001080fe700007e8bff14001434e0bc0022963bb8009c080049300cd20806ed6b4e4004e143f6800420349ac00060800623005df88040080300100a0f88014080020b050210805a082655b00010c8064,
  0x803cc701f770803c028488001808001c9024a38809e0f683c0118080045d0133d482d809748c01f207790800401ea1e8003e1ac08c0004080040700e214804a3e68d0004822700001aa021d54010e0805d4f000910809424f708008602d5bc0042b4798800228585340024080029515bc04804808008291221cc80360800959001e3080609fb910003c0813dbf000438802608021a1006514800608007e1002a40809a0853a190002648108080994700017480c82128dc001608000c70342c0801a0798c4001e080385f01d65080b8104520003c08140210038588126095e14002457485400061c0bd801201540f8010a193f4c01fe02e70801720800c950980f48108080017b00afbc809008070ed015c2480060488b8001408019b100a31080b808000ad08000ef02eec100960802da90015e4800836680c002a8d56b00076,
  0x8099850003a480060803929000628808808133d900034882060800125080019101774502680801fa50561cc82345cbcbc0014ad189c00103cf81c004a0809feb000fb880244f00d0005808002ef85d820804250f87400060809a0f00051080261513e4001208026590a76208036046984016e08012df001dd88052216744019a03848000480805ca70088d0805a10719400e2107868003608059170019d480080426f4000a080019900a30880960805a770250148084080050900cce4833801b11c000c08100030030ac800c080013d04147c80fa084861d00036080c81ab070002a9f508400d00803ebd000c848024030c0c004208002b3092df0803c082091b0003a880c2080061720ec9480062f022800046a4ac000f2091483900001480fc0888dd500013c8016080417b0137e88056080e8db00071c802a18149800e21427dc004a080e9830012e0804e08003130a72c480fa,
  0x833ca300018c8014aa2c04001812d85c00043d9c8c00202c827c001237615000a0172650005c080518f0003f880b80800e9b00a5d880240801c2b0f342080ce17f0fc001207c3a000467470b40090080052713794c801e0800ffb00f828804e1d13fc00205d19dc00a80701d400164e10e000560801517088904804008a9fc700005481520b6d50001208025cd00e974807c08086d10004d480500800ef900349c806c58bd94010c021e4c00480ba84c00d401f2c404f80800abd006adc801c081053d000d748042053a0000141ae8b800180801a2f00134880126627a4013008034ff003ec480060822945000168802a0304ec0008080064100265c8028080028d70632c80180800653047a9c802630785801ba0801511005a2480da0802c2f01afc0800602381c0070647cc400185b191c0042083d5fb0001e08026,
  0x861901000058803a5b20e4001e042318003208013af266d4c807e08193a5000268803c080f535004a0080480803e11001130807004b9300030080e369000c30804430cda80024080015d022a20801808000e3022a50801e0806845003184805e15622800d408d6d9f000070842a081520500074482d83b999c001605c760003c08000670800089cdc879000216c424001608028db0304c8800e0800683007414804008059ff0008948014097eac0012080002908007550b2f7100480802d890010c0800cbc8858000a08018df012b34807e080006508002bd051889000e081be150002748030042184003a08000c10641b880987b8168000a0d5324002a08000b5a64f70800808010af00158080280830ebf00009080f00800e27010bf0802a10000970cf74480080514cc00308c5b7c00360804f19000520814406f35800f608003970085548646080024102292080020820add0003748094080006d077c04804e08001a308001b7059c890042,
  0x800509a103b8856c096e60003408016f92cfd7880140800407d432f080840801693045c38814809b41800b039af48000602c4ec005e08012b52cab10803c695928001e81cef4002a0800f7f436cc8803e037bac001c23715c0030080c99d0036fc80364ee56800380801237001df88054067e10002a08091c100e24c802208029e9022c98803c20022000320803571000a4c80160800161080090500b311008ab3c55c01ec080028108002e3007d6501a6020a280060080040f0087f8812c080024111d7c08088242e50001408014b72593588042111a3400a20819de10004c0824617a5bc00d8080562300076c80340800259029ae4803c0245ac001e080055d093d68801a0447940040020ebc000204099000400801d2119daf0803c3a95780084699510002a0801cf90f851480420812125001218827c0805f6500a9e080f60803c29001c5c8138080020b008334803e,
  0x8041bf04335c802a297fc00120c7fe000054080098500199881140355b0007e84a584001208006110074d080620804fa50027ec803008a137b000074806a01dfb800440801f1b001ed08024080065303b468806a08125d10043ec806e29d278007608015bb0032f48014083dabf0002d4801208001e708001f30901a10030080052900340080ea2e4dc402883939ec01da997b5801d40808f450002c0804208014b12f2c1c8186a7bb70000c080fae70003e880342ce77000800805003000f5080340300d8004801c938001e09c7ec0006026430004e08010e72ae6ac801808002ef0272ac8006081580f000198801a080020b080035f007ccd002e08aa980068080303708d2d880e4080b11d0004d0801c080011508d4c8801e1eba54001e080003b11e2c0801e445854000c12803400482ff52c01ac0801c19004ab48010080129700c6b4802409de0c0006260f70000c,
  0x80472300d96080480b42b0003a0802737009054819808211190000b480fe080045d11a770804008003a108003c7006cf100360807d630015b481ce08008efd5781881b603c5c400420c7ff8000202998c000c7fba7c00760805d31003390802c1326e8003034e11800060802ea302c48c8078aec1240010068334008a5523d800bc030d90017454eac80006080041902a1c4800a0801597000c78805008027b9099aa880ca1cad5400960803dc100f9d882b4082a487000740839608046a9046c1c800c080083f001b5c803a022998002a08007d3ad2be480020803d0301b6d0801871f080002e080085301731c801802a89400140800b2d2153d4803c08010bb001894800a08016af029940800c0a9308002a0800593363bf4802a922380005608005650c493c800a0801c2d0c42c0807802ba7000182cc6a0004208030bf0008ac8260496da400408ae3c40024,
  0x74bf7401a00c77e401ea081386b00126080540803aa503e628806e4ab4e4002a08022bd0b3498819063a218004e08010390080f4800c083a2f100012c80da08004c103c1008054080900d0018688024126d9000365b4c24000608065ff014978805e080009d08000ef213bf50002040258001807d1f8000408000950eb6208060080028d08006410095a1000672f77401b221f550009a080118300f2048372083354700004882de0f6b5c0070088ce7b0000b4802c080357d00f164803c8d63f400f608001a500cd00803a0800b151d5b0c80a408085e1005434803cbb909c0028080027705ea9480080203140036080003b045e00804c0803ee1007788800ec91784001e18ddb000a60801fe1004614801408015370d1fec803a07de98008408016000780801f4908a570800c0802b69000e28802045179800360e3dbc009c080804700092c81ae08001a5022f68829008004bd038ab8800c,
  0x81a561000f6c808a0800d8d005448800c0aa6700018707be000240800eb100ac988006080048b00ec0480ae11ba10001a0801f9100085c805808008bf0601ec802a08008cb005898803e12393400280800f0711244c81220800b2d041b88804c208590000e0614b400dcbf0eec00020800b890fb8788042080002f0606bc801c53709c001e01fc8000320858f2d0000a4809009607407ea0807c8b00058880023084dc00281b3924000e083f121000538803c08008dd01474080100e7ea00036080442903191480122f8290002a08021c1002d24801a08052db00d5988096080958f00193c8040986364003208001852f42d880a60801ec50425f480482873f4002a0800bb90890888018045228002c08033eb0007c0803008004a300f46080280800265009e70803c08002a1006a68804427b030000a080040930b70c80380806faf008bac810c06b64c00c81b76340178,
  0xae23c8001e08002f500863c80243dc444003a117a50005009a7cbf00001080220843aff00006c80080800fb500409c82020800a99001e188006080460303f8f4802c085048f0000c4802808740c3000024804a0800409003b50804649aa3c001acf4b7000042258e80050080103d001d1885688f3a480002080089b0035b480041fc4f4016e38901000380801a050b7f2080040800a7fdc69388006080131912ef9480e40800047098d9c800e071708004c08004a90080d080140803f5f0004788036083e240046080061700df5080600801edd143f10800e080023b030f74809c2bdd5c028c0800d1f002ae48050d072e4002a08000d3011650807608015b500201c800c08a899d00006c805008018710324d4804208116510000f880361a17340172139f08040406b710001e1cfa5c008408007bb0402148042b98648002a01dbdc000c0800bdd1bedbc802e0859afd0002408042,
  0x801d3f006554801e24d240000cb841e800240801f990072e0800a05bdac002a080041b01b468806c1f0920000202c4ac0070068784003c166c2c00080800f7f0020bc800a08003290800577004921007a44369c00340800abd002334809e080669b000aa8827629db7400e816170c012201e638022208004fd07687c819e08008e10968a8801004bf78003c08038e30078f080500828e71000410801808014d500eae0801c77c68800080909f9300002880045409f00008bcccc000c0529940000407b648002a0802ce10313bc800c1e4a04003245f458004c08009850116108024080014b0bce6880928e1b4c000a678090007830c5a000d20d61dc023c1cd5b400c418eb2c042608025bd003570812622fd34004a08028db00dcd0802408003df934328801e083ce4d000164802e0801e490cd5f0807a080169f008fb4802a,
  0x80044f080060d0055f9001402fb90000c1930e8005a080275300a85c802a0962f000a80800313197120803c490778000408005db005520809cce0fb8001208001250cf564811408002770164dc801a01c2c8001805b498005a080030165ca1c805e080010f0cee38802c48dd3002a60802b550060a4801216688001500806d0d01412082884c849001d408000491482c8803408000e9080025f0b01c10008080881b005e1080d0080187700819080020809e40018080238f0261f480dc080235902372480063af638001e098454008a2bafb8007e08005997b57548012082c1c7000138801e0814cdd0002dc80060800199021120806608001bb61f1ac803c073d34030008b56c0032894d780006115ba4007e79bfd000040806965018ac880320ae1e400ee0dbf78016a295fdc043c08007c300dd3480600801b5900087c80604d2e0c0020154f9c0030,
  0x80064701080c806c080bc41000354801a0297100006cf141400120801b590055c080fc084f0eb000038802e03078c003608001a302130082100c522001040812c2f002908802a08e113700007480120800b1100b1e0801c0811e4b002148808c0802f57000730823a08000837f835c824408028bd004614808c0800f310068ec80948c7fb400ea0818f73000c00801e0a7fc4004e039af8000e05efcc0006045100001604986c00989ad63c00400800d3d007854800e1c1878010602db6400e608083d700407081c00802135154ef0801a0804b0d0016fc804279e718002e08008f900909c806c02c124002c0801a0301418c802408018430016048022048ba002ea0eb6e4011e080468d000990824c080d4dd005688809c08028bb011100807e5110ec001808003ad025ee4805678cd880012080594d000a6c802a0802897002ab080103b5dd0001808107630007e08054,
  0x2739c004201cb7800200802eeb000758802808061090037c880680b338a1000008808801a478000c080021d8368b08098080c32500026081200801c7300dbe082e208019cf048d3c8276083b0b700041080160f33fc001e0d9c68000816cda80016062a9c00300800029068ed4804e0943b000361c491c006008002c500984c804a314f300010174450001e08009ad01c1f480321059d0001e03c8bc00723904f0011a08072710006148010080031d48b034811cc80414001c08c22c002466917400180800815002514802a01c0e000300891e2f0000c0802008002a1026f80805eb8457401c40cbe6c0190280000308000b3a3cf15005c3b3edc01de105108004a0808e9100c31c81480807cdb00fe6482288007fc000e07c4d80018084b72d00027880fabed70c00300800dd300927c8048080577d015f9c80500211b40034,
  0x80a32b001a4080c2a76f7400d823f30c007608008710022e08398101e3000280801b4f002d60805a08072f500081c8032080443f001628801608003f504ec3c804a045c080064162f0000780804a7d002f10807408001d30800335010019001e872774005e0802bbd00237080180813f490018008018cb58f0001a08097cd0085e48016080065b003390803037ac10005a080073700c4bc801457e944000a7befa0000c0801b4702a82880021da76c035a080033d07c6f08174080c30100713884441de7e000242b40f800520801b6501b4ec802a081a6c90011a0802c080631d025f888070084198000c26b3b000aa0811e150005ec801e01bec0006a8c691c000c0800f4717889c802a05f8800012332f34002a080009d02c598800c0fe610001e0287f4002408005bf18d74c8062089ee4b00006880a20803cf7005d3480a00801acf00300c804808092ad0007d4803c,
  0x770ce400460f3d80005408003f5021d98802a0801273002cdc8012358e60005a075654001a4e8bd8006a0800f7f076ddc800808000b5066c7c807e080b795000688801808015f7005bd8803c50f1b000760800833d1cacc800c08002d73485ac80e629eba000785a2ff0003a0800ae700936c8030080090701527c8084080a4d500030c80121c731000540334f8006c08021d7011670802c029198017a0989fc01fe0803437000db880be02bbb400980822b89000db4807608019a90024f0809c01ec7800540424b0002a653d0c001e0800d8d00b6a0803008008e90a8f00800608001510a5f9c804809fe340018080024120b65c801a1800005ccce00801c028ba8000608004930e463c805a2c15e8004e0a6dbed00000c813e08031990438f0809e08005ab022a2c804608ec1010000488020070eb8004e0f0c5c002803507c00b40a3cbc002a,
  0x8001b1049da08086083fbc001208011a136b0f0808e04733400320846eb90000d0802ebb640400600800683021144800e080074b01cf88808e08016d3001374801206c6a8006e593cbc000c0800ef904e0d4800a05d390006609674dd00000c804808109b7000bdc80140800371006cf480f6080159b00190081b01f9c60000a080664101725c8014081f8c7000e1480ee080003b08001eb2037a903a41198c0020e08000b302886c80ea08016e501b0908038cd81a000420219040024834e74000a2a990000120803bb700947480144fcc1c00040970d6b00000c80209f024400820261480008071cf800c414601000c0080222b000690822e1931dc0074aa243c002808008ad0b2c44800e0800fa302362080d808000593f94d0800a0547bc0012066a6800440803263014690801809140000120cc03404a40801475004a2481b6080006108001a5080769010e,
  0xec8e001a6d47f340102081c6750001f0802a197b240022080067f004368801a0800259134fa480040800c95370494802a0800469064ed88018080022d014a1880a80c63a8010a05416c000a0803d730013808020033f400048a4e09000100800f5314733081048c16c800b80800713294108803c01c560028a8a6064014285bc4803ce2debfc0036294d00001e0817aeb000344801069ecc4000e17a448000c02bc30000a08354730000548038409034005208000e32fb998800808007ed016aa8800a0213cc0032872440004e080011502b33c800c080e80100015480e808211c000808009a9007814800c08024f5006524803a0800251080028d02ce210002080428300065c801208003d7a062988070085deef000198806ccf684000300800b29007fe0802a08017b90749dc807822c734027608030c70260708180154bf003200f1b1001a8,
  0x800223018ebc8106023e3800124d0cf40006055638006c0800f4d0067e0800c08f41800c20800a99001f24802837bbdc00ea085daa9000060827203dc2401e4aa3b44019a0806c5f004640803008004b10800737003f2100640d144801f8089154d00004880081091f80016080058f38373c809008005ad64590c800e0800b93003370803427f258002626905400424e7d3800360803a13006ab48034080a3f10014ac803808042890147948048080031300f304801c03dfa40032087b4c7000028804e080205f002b1c800c08009f500b5f480400800d0f557f048068442a0c002e08027ef00baa885f408012b3002ac08092080cdf700142c809c08016e525097c801e08171df000578800a08004c718e46c80020801b9d001a50800c9855c80010080d483000618808045138800040e6a90003e0805e310011b4805a081a7ad00076080e20800a7b047d9c8002ac81d8002430373000b8,
  0x80e675002430800e01a21c00942b5ffc00140800c0700141483fa0801d71134cd08014385678006008013190038988468080a6c1008608800a075c3c000c16a6dc0032083f90b0000588058080006d02761880da080006d08000c50d7f150144080c64f004b2c802e4525e0000c0800d21017178801208002d700c3b4803023df24007e3be9c8005a1e723c004a09027ab0000408034024978000c08002c501a9408012310e84001808031270017f480620285f8003a4fdb5c008a1000035080004709daa101a4066408004a04f8ec003a1905f001580804f67008260809c08002f9006dd8804e44bd14001012e1cc022402899403f0080152b01a6bc801e08004a3005ca880040800685050f40800624e7e4000e0801b4f01dea8803c27d6a00042081095700175c8052080fd51000978804e0d7154000831486c00c424207c001408000c708003a10796850054,
  0x7c3850007c036018003001a0880074042f70003c0440680034080061794e990803c0e54e80026330e6c00340801f0d0007bc80a20860dbd000120805008006b9002680803a02286c002608025ab00be408040082d9f70000c080200a9400007234f58c0004189f6c004e08028810a228880a809eb9b100001880500807d45000328811201cdac011612b2b803f60805b490004cc8276747be001449feb7800520800b9956a66c802a6211e000080269300028081dbf30007808014077f3800280800125092a1880b62626dc003008010730631dc800408024290277ec803008122710002c4802421918c002c02a14c003a08008e1004ec0802a080092f16023c800608020650e12a08054c4ff98002408001d300c630801e0800b3f003edc8060518e440006b2b94800180eb2d80042085462f00003c80020210100010,
  0x11c2dc00068e210000460800329a22934803e08005771393e8804801f408000a0800d2d00ae3c801877721c0068a60dd4002e0808af50003d880240b9a300038080847700604080180837f130006b0804030f5d000360895bd9000114800c8b503c00b407b92400d2670b00030808042430003708054029c68004212e8640028080193110b4a483a2080a87d006630813e60cbac019208146c5000ff08020080064102bab0801e07352c000c08005270080bc801808184150003a4802208041bf0025c8801a2a0fdc0022080009507d67080081f090000360806a4b00145c803c08000ad0bcb0c808a08137e7000ea8802828834800480800c250098e8806c6093f0002a0804031049a94802c080e8a500159481a8b47e24004408004cd01070c803016bdfc005a0817d4d0001e880240803c01001a50823e04f2b400981a2da403a20800277080036d0084810168,
  0x8ceb510000488014089e100018098e00003021796000c62300fc0304061b0c000c1778f4000c081b005000bc4818c080503f0005dc8138080023909fe0482d608009a901324880a4080056500c320800c0803161010bc8801e66838c0036080f9250003e080460c195c0006080095901e8b880140ac2a0001039e7c000120416c40060080047f003e04806e0800083056200802431f858010e13d7c4003a550f68001a08033b9018be480cc085765900007c8024022e4c0010d277c401b808009c700b464855257d8a0001c0804207036df8801ec66ccc00540800c5f0333b48078080050b0170f48060080067904c554804e0896ccd000018800c0813c1b0005a08078040bf000029cb00c00161c1dc00030080474b014220804208027b90039b4800c080029327200480686e6f6c004c4719cc001208001fd05ef088036190f2c0020,
  0x800443153b088172080033d004674801e01f3980038080abfb000208804e0805a5b0120a4800a0485b800320800b2309c1848016080011b4b44e88030087bae10001388048080147514bd88805401be1001bc0859ced0002e8807a080658d00ab0480fa080006b08000ef034ad1036808017e10009a080de02ee5c0094083348500066c803050841c00080800397092494800a035e98002001ab58000a0cc72c0062074d20002aa1a2840004080175d00305480380800e870af21c801208000c508001eb058db10024909dd8001803dac8004808017f305ae38805e4d4bc40104027d0c01a8167bec016208175f9000150819808007cdce23e0839808001f701da10800c080352d0005d8802e08024f500545480c805ee8c00181766cc00103e31fc003636201000ec04446800240291b0002216242c000208018fd008ae88012080024172ecfc8010545f040036,
  0x802a2f05f2308022080f6790005c480060800493126240801e6ae4ec003008037a30019d4806e69d6a80034051ae0012c08215d1000078800805a6e8000c08015d70d62e0803a1d50d40092051c880030786b48002417ffe0001e09f154000c080d8fb0041b4805a0803dcf02c9988078080b4c100458882d409cd800140080004708002ab03eb01001c931ba800145217e000dc081f501000f188066080038f0193bc81206b1594002453bbe40272082c48b0002f080580801afb000c0080140802d4d01a5488024080013901c1f08042c8caf40082022608000e18421c00220801fb50060d8806e08044c9012a648096b5412000d00800025080024121de0103501788e0001001ddc0003821f2f0000c081159d000bf88010080007f08002bd04ea09003e5bb38c00cc080038b143f9c80300816e410003148016080037708003fd011c29005440983000c215cbe4002a,
  0x9aedc0028131ae4001e080b7f50001b080240801ac90077888014080006108000e5201e8100f4099746500001880242242500122230dac014e03dcb0002c0331e80018083aa810003f8800a3477e4003c0800a97b767748038080013908001cf012d6d00040802a010005948002407f20003a0801c3d006e048150068a0c002a08003df281a188014080022d00aeb0800408005db0f6378801a080089b01f66c80c6080099b00d468812c03a81003c62d7654012a08ee3000026a4e7c0082081c7fb000138802c22f550004c49756800ae08004fd007b9c816ac698c801080802359004a4880100800059080023b0f29b90002080009501dc9c802e0a9098000c5d9a800044081d1590004b880c0080259d012c2880ac0816ef1000360833e07a41c01d2080006104f50080064da054015e087831f0001a88028080006d0800185084c49008a08009552ee534800c08001af407cc48032182a980024,
  0x3936d4006001ea3c001608002f504ad60800808ee4470000508012627d940010369234000e0801ae3013d9080486829a0000c08006a3033cf880483f3b48009a0612fc001a0800377012650803c098528013c0e8620001210000a704f2e480500aab8400d207c9b800160804b4900030c8186100001f0db600803608084230014ac801e08023290163f8801a082819900008c80fc088d30700001c82d001b9d401920883280054100c40002a081598f00053c80121ccd7800a608003d109c09c801e150240006008047b1000f0080180801945000bd08018080a349003d2080200800151030f20801c081a7050008888014570e00007801c5b000100800655034dd0805408011632bfa2880187cf548003006c8b80026080022d043264801e0803c4f00f670800a0223d4003e08001cf083fe080c608210f100037480fa080743f0098a08246080003d08000fb0c885d020c,
  0x10d94c000608045f50009908006096ae0300000c8096259698002601fdb401540800665018d5c848814302c026a4000002080009da6fb09408408005db0e7aa88024119ff000100210900036080057712fa8c804808002f92576dc80540356f4008c086451300022c801008013ed1cabec80261b7d68000c462ad00016080a5c50064d4802408004a30102e4803c0bd93c002477c90400560308900018080080f001fc0800a0803b81029ea4808a08020ef0036a880085dfef8003c0392b0006420b36800720812f4f0002c4806008004bd1130648036131d180036082a1e700078c804208009eb0282488054080003b0649e0803e08004cf018664804e02c8180034080ebed00096080a21ec74400c62c079001443a9c9800320801fe1015b5c81080800313005b9c807008016ed28bfcc809608016e50389288140080024b080031d008b89021a01ff14030c2a21e40038,
  0x8006a100556480180b72e4004e080028d008dc880340a8300019a08048e500421c823402b7bc008e0802b5503c34882d20804b8500131c80101493f4000c08068ff000ce480189900b40008076d0c0012080032bca541880721a8e8c00ba08009a301211080040803071001ed8801816405800564fbd3c00ae0800d790029f08018082f0470001c0801e08002770c0a0c803a07e450008a08027e3004c148018121f8c001a08033a30043e8806a14a93c00f00a020c05d8080052f04eb9c802202e290003208100e100011c803615c0e000bab604c4014e03d65000680803cdf0023c080460e8614002408070cf00618c80068ab5200012080187d13e0e4803e1628c000304722e0004608003e5096864803c7bffb4003820d25c002a0cc448000c0801aff00a10080fa080007f080023901f8b5002401dfac003208020890fbba08022,
  0x4eeb38001a0801093022984800a08010f3170520800c080118d0067f880320c919c0016081f66d0000a8801a080735b000334801e2212a8003a0800cb30011ac807e53a9d8000e4df2840034080141b0af6a4806208669070001d0807008063d90002d0800c080a001004758803008024c5004e48815c28908002b846ddf0001e080267b000f54804a08037a901ed4080700360600012084f04300015c800660fa50050a2950740026080105110265080063a6304003408000df0c8eec806e0802e970089808054b33458000608025e100706c80480800b7b039c94803a0801dc510dbc88008080856d001688802a073d5c00120ebac000703d31a0003608f05a1000024806e0520b800b20551ac010a080045563ab208034063a380026081e205000c2c80364c9a8000120804ed1000d84805e03e8200074085bd450002a880fa0800f2500812480c046074c0008,
  0x80075500ca1480380a0eac006490f1d400363fa0380006081d78900072c802c080015d00acac8012c1bf10003417cc880008083dc550004d8803c0911e0004608008c3012f0c801208062e900999080020800407008e1c807c7244ac0080082804009c0801cf31a059c80b8080010700d86c81820800bcf004018801e43237c005e057c300008080266f0006408016083841f0002f480620807669000230805e0818707000e048054556bfc007a080063d004d0880040800c113aeb108012080e40100453c809e080099b0214d0807016b870001e08000b30821ac8012080634f026d90802a080756b003d1480240800265080042d00c12d00020800abd004790800a0801a4d1286948096080003b15c5708048080090528ec60803eb8b074022e1d1748043e63d9c4018608069c50026008004244e78008401adf0003c623f880006080132d06999c80780800a850582b4808c01c5d4005e,
  0x1082f000300800097189670803a08000f1080018d05b0a5000e0b3f00004c0802383006d38802a080002f0dc23c802a080023904d04080326ecd1c006c080085f016fdc801c0808e0101386c814c0859e3d000224812c08013d90130f4816eb1e480070c08004b10044b88002d32dac002e03829800320800259006a04802826d2ac003608002a510b618804a0219dc0016080a82b000258800c082b2a9000090801208007f70384b4800e0800a2147f4108036af4d7c00041112c40032080c8e70037488016097ba6b00002480560b16200102080004303bbfc80100339e400180208a4000608010934f6ec08036080d279002514800c295a04002c081415500032c80901d5094001608005d1002e68808603dcc4034208006f7004a9880340804879007260812e6fd084053e080f67f005778806c080d8a1006930800803caa0000c94a488000a02375400121c6a10002a,
  0x335b8007a98f56400167d39e80024080020955d9d080620823c5700040c805e08001254f0e30806c080bfdd000ca8800c0800581018ea08354080040f006b28827e0810df50014fc816007449c009c0802a55000834802a08009c70346b080600800dd5136950808c080440b003f688016574a7c0044080ded100020c80be09c03a5000018800298356400120800a9301f0c0800c112ee8003a0b4bdc00382848b400366ad428000c08033790008c0801c080022d91a62880207af788002a0833cc70000bc80e23c4f500014d219480082080025f011c34805045de64002a08003710e5b50800405626801041ceb8000040803457006d9880680826f810001d8817a027c7c0658080022300c9fc8162080028d01e2408018087381d00003080062855f4006608791fb0000788018a973b800380801f490258288012080101f00bbb48010082e60f00060c800623b6f8002c,
  0x4d4624007808ab5a70000cc803c0b1dd40042083d7b9000078801402ec70000408017631099f880320801d87005534800ac2d51000060800989001dc4800208002090778a08084082ecb50000588018080586d0006e88016080044f00fe4c80720800a970051488042083c73900003c8072080363b000bd0806c05086800560800a4901fdbc801008064f700039c806e080064101d1708010d37610002a35a114006008002dd0468b4807e08001e700768080ae3b636400a4080076d0096d4801006306c000c700b0c003c080172700e1b4808608021fb006560812c513878030c082545f0010308186462764004c08005d5009984803008872b100006c808c1353c4001e080980b00023880be6cafa4000eae1fc0000607e76c00700802e1f002184802a08001df01b180801e18fad4002a08034a5020910801808002411f5e40800e0476840030080062f057e2c803c0809f23000514800a,
  0x8010a3002c8c8004081b7c1001b5480562d00d0004c081ec07000618802c428bc0001008266d1000d20800e080015d01c24c802e0800d3d00205880e602b034002201c7b8001a080028d1fb31480340207e40056022e100064051e88006617820c001e080018533cc00801867b570004a7b620c001808939f500005c801c88a25c016a18b80000c66d011404b008050d500251c805a02ab20001c0803ca7000d68800671a6cc00501a180c00462804d000140803bd7022918802405de80001805dd30004608029f30433d4801808003fb0046a4801a080092f011420803a0815ea70000e4804852383c000eddd1c000181613b000ee69594c003c080b0150004ec8048080008308000c129c8ed013e1ed2f0005a025c74008403db0c014c5f557c02ca0ee298004c080029302a5108452080014b0beb7c8004,
  0x87c87d000030801808031ff0055e0800824c9d00058080001f0932a080c2080cf4d000be481aa2df388009a080266900921c8024178d9400320803f3b00b278802a08003f1007b34803403e40c00a208025cd08e3988008028378013e0806fcb01e62c8472857fb802361050740024080085dad634480180802069030db4800a04d4c000080806745001930806a0801ea100d43480481000bdd002274801e0b793000660801f4b02b80c806e08024190009e88016048a1400740802c59001aa4800a0820b970003c080087afa50000408114c500010880840d84e0002429a108006602316c006c0801e1300288c8032081d50f000730802a0c71aeb00000480a8080098f050f14801611fb8000b008149050001608018080070900461080c4893fb800860398a403821261c800de08011d702ed3481f40806c55016bbc801641dfa8018c078a50002a0827adb0005c4805c,
  0x89ee6f0000d880300938b8000c0807c730005408014083c82d000248804c08073f3000780801272f3cc000e08094090005c0804203a7e400ae08184e700202080b208030910060cc80aa0808fe100d13881b601f754044808021c7018a44803008111d3000534800208026d50006f8801e08003a104145c8028080aba70053f48008080ec5d006a6480f009448db00001c80060fe0c000700802fdd044ca0803e080020b08803480106cd95c00ba080c59b00477080180801381043c208060080041b00a260801a0801273000e248078507044002a0250180024080150b0063e080e80cb610003015b6d000720e1f9c0096080011b5af7e080c07ffb6004f2080144d00201c8134080766f0098fc8054085ad8b0000ec802a080529d000e7880300fa138000a08001fd03374480382ac994000415657c001408034ff00b26c802a080c691000f10801e020ac4001008020c307047c803e01e12800c4,
  0x801a6b001810803a080334705294480c00801915000bf4803e387820004c2d7ea80020111188006408000d31be7c0800811c690007e0859c870001c4801810640c00780808e8d006104801ece3078064c080018d4338c08086c662d400046982a4002a035c280086026974000403801c002008290990001cc802808077b900030c803c08064c90074f480180809931000fe4801a6e46c8001c080008915a020802c06e45800c041e7380010080003d080008b117ee900686343580046775fbc006cb00244007e080a8e50010c8806008014b7003918801a08041f300058c8012080230b03aba080903dcf4000160801aa7000a2c80420285f000321dcaa4001634d8800006080009d020694836274d0d000360800c890a813480360800fa1003e688046080654b00c5ac80a8080130d00146481d63bd67001060808ce9008f1c81fa082de05000830804c,
  0x82409700125c853a05a69801c2080698300022c803408008dd065a54801e08052c700348080020558ec007001c89c0032080095f0019b88010046758000cd0d10000120ce34c000210c8c800282486e800060812e270017c480180800d87002c34805008019cf0108ac8082085398007e163b84000e08051a301f0f0803a08051170007bc805a08003e5003f48803c806790008a090bf4008439006c002c112ffc0210031dec01920cb108002408013f3103510801c3794b8003c0800d5550db408018080380b0017d0808c0801d630a9438800c0e716003fa08fa13900005480027601f8002e086a6b100003c805c08006d300499c800c06a834003608043570005908010082aea7000ab081ac08443b900017880460802635062424800608004c10423c081b00800371a239608008028f900046b0592c006005bfbc000808002ef007cac8012,
  0x887e68007e364df400a208000e9258eb8800c080552700108080440800fe90cd59880580209b8002a2a32dc001e080a35500268880381a78d8004201b37c009a08000df0369f0807208056f30234b480389675d400481b65d4008271059800a41487e003640801d23000be8806c080564b0030c0840e080139311c0dc800e080ad450008f88034080164f00ab60804a4982bc002208001070139f880300801445018768803204d5e4000a08000ad0b7390800e08d65c007201b590004008015370e9970801208234cd000b04804e08228b900039080500807aa1001210806008085e1004a30800608003fd35d0a4801e0816b0d001a68801c5e95f000020c574c003008663e3000034802a080309500bf18800a080092b0039e4806e0807a5700057880ae0354340042080c6590002a8833c080014b223a90800c08006853860f8803a2aa764003208001af08001c100a6a10040084de510000608062,
  0x8000650800623027de1005a2fc724018c0800599506e7480aa097ac000100814f4d001260801408e1731000068801c08001e755ca4080ecbc71780034080001f11d780806e44744c011801e12c001e080170f0137b88030c574c80164328a9003ca080a9430002348090080015b08001cf038a85001a079688006c0800e710049108058080033db346608044088e087000058801e08d3df50000348084085a0c007808009a3005a8c80280a9704000e0adf7800360c3ecc00d610d9a000566373cc003cc9cbfc0022088910b000138801a065ee4000a080d89100033080fc08009e3019b1880b6080079f0d706c8012081ff010001188054080353b013e808088080026b009150807208020110c0aec80248c805c0084081c7c900015c804409bbcc038e080011b0800347039559020c0800833007280809c0838e030001b8804813d60800240f7c30000a02cebc0018080012505a984802a,
  0x90644b000010802423cd88000a990294000e080403f003758800a0801cb7056cc48032087f78f00004081ce082d17500028c814408063b3008b6c8040080478301230c80ba81c34801d01094080280520d880024080062f0027c080060976740044085c743000134804608009fd0031e0800c0801a3f001368803601d3dc006819fea4009c586edc00340800b29047784809008002330800257018ec5003805d8a4001c842f04000e0482f8006447c4000008080074b0692308028080008b1199a0801408001675c3708805a313364006c44f6d402ee08063c500f8f083d8024820003a080a3a5008f34802a080bf3900460880620802b4b054d1c800a023dc0002a02343c0012167538002a08071e10038948042100009d02b9b080189ee8c000080bd8300076081e33500009c8002080002f080003509cf41001c0801b41005358802a05d9e40026b668d80004,
  0x27bdc002a08004b16592208138092557b00003080a818ada000f2072a34001808024cd00d7ec800c08028d9000f8c801e08072670002f880120819283000664800a0800119019b0080240805a7f0007388116ab6704001e080032b094490803a02ae7c00360800d3f24e8b08072080024b2287448036032b2000c60800089d0f3a4811608004eb004168802208648670001bc807408032e90062a4806a08002ef492eb882701225380324080003b052d408098030e90005401d9d800be961a4c001407938400463406c800d418d3f0001e83c58400187a985400780eddc4000610a518002a0800dc7026b94802e0ef328001a0805f650009a480241cd6e40028052d6400f2080085f04bb38810612864c00140807967001a8480640a2aa40050080771b00151c800a08093b500022880ce08013f9017b9c8016081de51000150804408007e1009628800c,
  0x8153a7002b14827208015250291708060073cd00052085a7e70000cc80060800d8b0035a080360cd02c002a8b7a60004e083323300048c80020800025cb800080120800b8d001a3c800c0819675000e8c802e052968000e08e09f50000448030080ccd1000254803a080045d01d8f88008653b58005a0f4c1c002408002dd0800313023a1d00a0043914015805eff40682080010f0fbef88006080109340d184806e080016f495250801c50b78800060801d4b006f9c8042084d5af00025880320805f2700251c80460802db50028c8803e07ca8c00d20384b8004c08007550db8a0807201fc8c00120800463008ef8801408002f501ecd0801c0951a8005408039e5020cd0802009373000300392300076161a0c004442ab7c00722149e8008a080092308960c80640800b57001af480540800407006c6c81ca08000952c14008336083eaf5000184818002b484002e0800d2b08c4a88042,
  0x1811cc024c0800455030ac481ea0800265080026b00dad101141a671800420800509c02fc4801e0800047065ec88002081b9fb00014c80340802ccf01f494801a1f4618000a080359900b0f480c8081a7e500170c82aa080017f2938508150081d4ad0015308018080037100a5c08020064d000018080a1c5008210803c08026f50da0088006ba93ec00240836d430000648004080017b0b10cc804a08006fd00cba880540ccdc000a8082c8c700023081a40800035080020908b1c9009a080253d0348fc83fc02322c0008456f04000a1b41b8002058dd98005a08826b700005c802478ee34000a407a18000e0800373080040f01166d00100810a8f0016bc804e092256300003080480996600044080d981000a188016bd46ec006c0807e9b00561c80200800ffd0137cc8406080b57900106880125c339400181bddc400120cee500068144700004e4a7b9c003408004271005e480388873a402ec,
  0x1897b400402e5f0c001403d384001208002f5034de08034080694f001cc8810e97983c01042547bc01c60801c7300109880744353e002560803f65025d348110317a8c0022dac61000020db344006c08029bf0028fc8036080191b009488804212721400160801e950007f8800e08007c3001fc480240800dab11533c805808086f5011f34805c09f3bc00223241680032080341b05a39480041000065061cd4c07e08009f72323e080e608044f90004ac83285207f4015c260fac00620806887005048808e080401b02853c800c0805135001b3c801408b120f0000a48034616eb4001801a82c001a02072000c60801a2d0008cc82d0082fc7100007480880802fab0029ac802031a11400b808071f5002694801802f03400860288b800120920cc00040a97dc0056066ee0002233d32c005a080161b012b58802c082030002a,
  0x81155500294c8030080b05100125480f20804b85018be08060080025101252080fc0802dd30431d880a601b00c00200810b5f00080c80d6080eae5001a70825e08038e10066e4812c080092f01b42c8032640208001e0803b8103d874802808bca4004a080abf10064d8800408094e7009b1080d4080059906bdc8801228901c006ac22b90001a08250b10000648004080156501571480261717e8003c08393bf000290800c080032903da0880b408008e9004450809a086b903000204807208006411b8a488062080024b080034702074d002a06100000c43014880006090dd4012c08000b526cb7480264dc9d80244464f4001340b4c58031e08008c30226f4800c07a2240046080534b003b88800830dc78000a08420ad000204802a081c391001680800804e3b0007c01ae38003002b81800963accbc0012022ab8002c133130000c080a907001738804608000ef11f19c8290,
  0x80df2b007bac801ca664ac002c17ade40046081124f000150806c0f07f8000e02a95c0004cd68fc001894d48400d22fe920003c08971800020f50cc0024c4b65c0046080586d022a108054081db6f000a088030d464d8002a0e3244004e5111b8005608001c90095448060040ea400120804505000a48801e04ad2c023a85fe280120039b4801da3083cc01263c8de800d851891803240802ab900266080a60800ce504869c8006080704f0025088036074484001808002dd00e604800e08065a1000850804c0800617006ca8800c01a220002a0801349109494801e2866500006105114002a08000e97f84b0809e12bd5c00a608542801d43ee740003008018c701e1e0801e080229d02466c807a08002930651b0801262d874002a1ed44800640800be10049b0800201e7040064,
  0x7863000140800af33e17d8802e0f17c400360800e6b02e6e08006085bbcd0000cc80320800859d019f0805408010f302ea98805202ab34014a1f8ab001920800cc7003c84800202684800061f2ee4000408000fb0143dc800608004a3008ef8800e080198102ab3c8082080153d00a788800e10169c018c0800df3001da4813008005930041ac839e57d4f800361cdf44001008001f706cd7480541adb040066080bd9500a938811c4d0aa00030624680007808028bd0044f080160b29a4000e36b1f8005a080f373000aac8090ad07d4007802410c00c408001fd0396548006080020b23d690807e0a2954001e08006490f83b880541d235000a8060b4000020802e390020b480580800283006084805c080ecc9000c2c80ae02b6b801421287fc03a405419c002e081c9f9000570806e12368c001e0800a1f0fcdd88268080023900805880ce,
  0x800a67b42c9c80529db438000808002a1006838802801b0a800bc08f5f00036080013900e32c802a0eae90001e081f9b1000194801208010a5002590800c08021c7000878800a2d54cc006e048c080040275d48006008424d30003a880620802051010dbc800a080a5dd0042f08066080016700c99c817c0804e5f0341e481d21db488010e241314050402c964004a08006d3008ff080480800b5d002080800a08005271357a480681a17e40006b815f0004008ab11f00003080180804d6b02442080b40800bcf1910588002080083f4d9eb4800c030fec00461ab2900074085e069000148803c08060650002b0800a08058ff00ad7c805c0b41f4003a0f5fd0018808587830000a080900800649059900802e0865fc300012c80140800ce507402c801e5d7b4001d44989e8050408019b10043108082080499702b9748006080006d0283808048034e90002a40a8ec0006,
  0x80d4e3000da880408bc968005608cccc00120cd7680024032bd00048080032944002080220802627003144809e080008308001850538a1015a080020904224c805a08011a50023e881040817b850000b0827608002f5008c8482c823850c000ea529d8001c082077d00012080300800509100e008018080130d1cff5080680810729000100800c080014b011a08803c09e2f000c008007c901b6108190092b84f000030800c0f1a8800120801609011424800808004eb1895fc800408119a50004a480920800607998ab8801c080313900246080420aaff4001a0b2b3800400e87b80014adbcc0000608004cf0cb2648102074570008e080006108000c5d5341500c20800829034ab08088177f00001e0801b911f5b9484ce080dab30008e8817c08000c505087080480809c7f0001a0808e0806bff00240c81f20835657000120802a0a60e7500000c801405303c001e08030ef0005a880300803c01063cf8803c08002bd07d8108012,
  0x802f0b0015808240304d0001fe080d9eb0022c4808a080346d000890804808000431c886080ac0f3af8000c0884100030080074502c850803266e4ac006608e9a000be96599400300500f4005a08001c1013b9080201ca95000b80802d710a52a080a2080009702592c8084080093504164c803c085b6c000c09b6ecf00000c8024020db4003c03d73400548177040024080380b00099c805c2cecf4001c40dae4005a310830001808005290384c080300800e9b0814e08048080175d12b7f080440802e01001ad880820800101013dac805002b52c029e13db380006080988100e6c4800e433ac0001c02b0980032dd52d4001c3b634c0006081209500012080e408008ad1674d883c60800acf09224481140444b4001a0800f43307e10800410171801260c219c009c08000e308001fd05facd00320804855000c40801e080aa4700aebc801e,
  0x16044c003c02f4fc000e0217b8002a0c7e7400100803bc3015c0c803208005db1a324080be0849be500003c801e08020ab024a688116080159b0024ec80106dfbe4022a955568007008012fd084af88020080021d572908807e0800d010319dc804208af12f000038805e08045ad00a8e480180800aab052014800603fc900132029dfc03121ba4b8002c0c13d000060800cf72491048034080010f0aeb34800808001eb38d16480fc030e3c000a080084109ac20803c2b9938010e4a77bc00800808c39000514825608000b3080049d027ea1013801db50000c0830c490007388056080021d01c49c80900816a9f000b9c802a08065a501cd3880240805c7d019910804805fa20001e080145939b43480061ec358000408009d9015e7080840800b15006168801208019db0060fc802608004fd277a6880160213e400200801fa50684a4801e2f8b50000a080009d08002650236c5014408040310005f4810a,
  0x1bb14008402a4dc0040869184001a76e700011e47e88400e0080207700eda4804c156abc00140e3c9c005ed8d33800e42b8b4001a6080bb6900103c805e676b18013a0814441001924805a08006d90f995080480800a571d260080b8393ed000c805650001f008d14fd00006080300800c5b9a11c08006080de61000b348006030b5800500803a1f001258806468a6c0001ad777c40078080146b0124e48054080cb650001248028084533700006c80080806b3900113c80520c4d70006c082839f0006788044080037703a3908096080009d3b1c9480340b0754013803c11402b81b293400a802598c00a244c8980002080055d48940c8006393d58000c0800511006fe0800a08005cb01296c806830eb040054080065500313481e00802b5500387480720b485000d20802543066ca480840801c130010b481480800de5004b9c8024,
  0x80038b58f440807808008cb110730800e09e9540064080189d0016ec80620800da371c078801608b576f000054802005fb6c002808001014df0c4806e08295d3000770801e08009fd7292248010048ef400020eadf00034112a58003c080016701e3f080543c2ef8002407dd60004a0800fb503c5cc802a0801981000b18802a094a3c00ee62ca7800867c20dc005804887c00020324b802a608001df3307e480d829a524040c080160f000c84808a049fe0004408016550cb408800408050930069908018194ca000026c62cc0036c7b29000e23884ac00180800527009144806c08136c90001d4800c245724002c01d2ac002219af10008c08040b70009c88100080033d90886881a41a40900050083f5000cc0abb38004e08019a90340e4802222f4b8000808020c311436880669fd18c0028081dc510000cc81e8,
  0x33313800b0188ba8006c080570b000310801c06d4e8003c0800223037e6080442c4988005208001910dfd7c801e080018d00fbb8802c080132d01eee0800a087d5930000fc803608000f1080028300ff61003c080047f78577880200800757002be881a80230e8002cb7f2800246080c7fd00035c80a0520d64001e0800dfd001d88846475dbb000ee08033d308493c804e2d589800980800c310012c880340826657000060805408001cf0800313047aa90042080e4c70010ec8054122d3c00380815079000784807209f5bbd000008805a042de400545b6c84000608026830ec330803c083e321000098808408023c900d9d08076080241912c81c80180806661000e1c802608046130005c880227f449c008a34cd7005060809e8f00031c81cc3eace4000208160f7000b68801609e3dc005c799f0400a808006df205dec800a0800bcf001b6080080807895009650800c02d268004e08002e70095ec80ee,
  0x81985900243c80140bf5ebd00000480420205f000f49b8128000208052bb0006ac800a08020fb0006f08014c4d9f800280802cb70a6128810a0810d890003d480d208008531f72008244297f4800e6080071f3fada4801201db1800c40804b65039600809c08001af817f68803208000975c5b3481ce0801237009928810e10584402080875ed700006c800c080af570044048026080467b001358801008194e90000a8804257363c0054080629f0003cc803209084800280800a8130c978801a01ffc4003a0801b5918cff080080860505000280801c080083f1c43e8804a4d0d74002a032ea0006408040eb00d8a8806c08352130000c0801ac17194009c14090c003a080023308002950085e10362386924018a08000ad080010f159a39001208001750301ec806208017e900d3608022083928900015c81c4080011906f484802e13ef48008c0803ec301a0e080fc22280800e20a7107b00000c80e608139690005a88028,
  0x80a52b0003b88058022d88001a08016e10267f48016080e80f0007f8807208000bf080014b272db50038024c5c065204e0600014080c029000928801621870c000c0a3995900000c801405383400100800595012564807408003710d4dbc800a075c9000080619a000121c5d7c0004080026500ec94804a1d79e000220800025709e248020021d84000a0960d8005a0616bc006e08000ad3ce618807e08000478d8d94802a08b34b500003880120800955061ef480cc081181f000cdc812008000b3080025f01b615002e0800e3b38c0d080143f3cc800e806c048000808015f7001d9881740803ba700352080d60742a402a208026c300a5b080dc0394c80048080026b010ba882fc080063d19e170805e167ea4000c12393c004e08021f500228080606447c0004e080094900aa04800801e60400042133fc00c23b7f58007e080025950d80c80226480180036,
  0x9b187f00001880320821d49000074803c17fccc000a8b4838015c0800dd5003750806e0800ae70e43a480120dc610009008007d321f790801258505c001c08002830f150c801408076df01892c8024080079d043cac811e0c811800200800eb92318f8801e08004e1006f1c8010068bbc00d808002cf0165cc805a080028101b888802c08002d702155080100802ec1003690805442e32800fc08002870069f0803c08013452abb388050056f6800e803cf4805f617aecc003408002b330ac148030080125f0bbbb4802a0ca260000e8c85bc0010222d74003e0841d8003008020e3049a98804608030950059c48090080e68100156c802c080050300da14800a08156fb000150802006df10000c708c68002e05ed6401c402185400dc041154000e0804d330005208042080b32d0001f480040a3203900000c80cc85008c00ce126020001e080848300db44801e,
  0x810e1f0003c8803604385c027608002830708b080040dc8a800300800185009c18812e08007c90231348288bb975c00722a5c68001c080fbc5000720800608487c000c0ca29c002a123498000611964c0024080df55006e34801e08ed023000048802408015d707d55080140805347001018803a0800d8b0fa0d4800e08003730c20488064080078b70533080245bf4b8004a0e804c003008004491c537c832804dd2400482c63ac00bc468064004c41bc2c00189c168c003c08012470013a4801a0802a65075898800a0834dad0002c480120da1f000b6075df4005808121b70003b48026b8ecc80030080406d0005a8809a08004b1018564803ecd87180058080c0d7000378803c08023030c98708084081c44500067880120806b7500060c8218080085d018ea4839a1c9620007a12c4f4001e200ef00016142fec00bc0426dc000a,
  0x800647226e9c8002080207d014c4880300241a8000c06e300017a01a0cc013e0800ec300cc5080dc0803e230019f8801e8b11fc001e0800293028da0803e1dd544000a08001af01ae50806e082c4ad00008c800c96e35c0016068cd0002408007091f56a880e6080509300c4f480a0080f3d10012848020162214000a080030508003e500b0e9001a080fe2700131c800a0d86c0006e08008690037c481363d39f8017608032d1000a7c81ea137c5803a80800cfb0390d880141cc9c00022081930f00216c802a0ad1180014c2c780001e0872fd100005c802847553c00140c6c2c0006080035513f2408012080074b0144a48034080004909e28c80020b61d0004ec75934016041109c00ba5131200002137c5c004e5168c000340806dc1003b88804e0800cb30028a48416083559f000070803008003290067d0804c0feb08000c0800a9f213180802c,
  0xcea1500032080a5d90066f4801006863400140808cdd0004ac803c06ac240064080022d06743482065907980060080276d002a8880ba06bbf4001201a260002e08001cf0092ac80020309800064a4e81800180801087035c5880120802e2d04a54480ce07bf68002a1b3c1c00ee0e248804a608287470009bc80060800101043dc08022080094902fa24800c080154908c244802a3c3450003e0811d65000c8c800a08000b333c6008012db4314006655cd10035ca9f8e8001008002dd2e76888066081ef8b0018fc80021fcf28001235e94c007e08018f50572988042080012503350c803c080759101a83c80300c4dcc0034159c9c005608003c70b7458802a080954b0061ac80960800959cfc6b880ca4dc634006c080077949ecfc844c026254001c0802bcd0008ac8036080794b001e90808a08000ef5cbbe48002d3db88002801b49801e6,
  0x14a7380020060d1800240800ffd00316080040800bb766fb888018080d565004c08801404094000f6107e24001e0a4ff8900000880c608010af0819dc800c0803805023a4c8090022c24000c083e70d0003d480300853cd500004480044e213c001e080012507d9b880980800bc3011248810c08007db20d45084b2080277f0043c4800ad18f3800240800655a1031080442b2f88012c0801867001cf080365ef9b4002a09a3900108080157f0e896080340800a6f0750a8803c08000c70800337027601002addd6e4004208047a5000b88802408000174eaaa0c01a0d5584020a04c198006a080044300a704800c0a00140008082e69100007480340aa7e40002058b70002a0cbfc7f000004801049e51c002a080100f0a55b880780800d1f01ff3880c65170d400e49c612c04b206d9c000340800b230e14c880b408003a107a0708024080cd630003188024082a4850007e08018,
  0x80016708003f103c3010096080156b1dfb44801e026cb8002a5d558c001a056db000188402200040080037100cd208042080a6f1009f6c82a208001b101068881963dc8fc012295303801720cb004004e028128008ab81dfc0032080021d0136f0808a6d85fc011404495c0088087682900012c807808017b300f564803208055b1000410802a026044001608002390164d0802408093430003488036020ed4000e08021dd0a1b40800409d79c5000018808a03672c005008017330fe7a480580ca64400840843c8700003c8014080084137e2a481b0080510d000d6c8166037668049a0805f7b002efc802204020000480233100012080045d979b8480020251f800120803fbf02b48c80060804aed01e92880288ab1180006a9209c005a1ce25800300800ec3000f4880440262a0000c080004f052dd8801cbfabd00186080082100f4ec81ce,
  0x80e2c1000120825e08b4ac00080800e4b005a3480dc0c20ac004a080281b003b78801c08000350b5ef0804a2846e4002e15d920000e926aa4002408002ab00cf1c805208004fd006fa880a252eb34000e0d95c800188483f8000c1610b0005401c6a8001070e5e8008c080098f0d31f0803c08043eb000e18801e37e824000a0865e9d0001c8801a04ad1c001c08005ab63c44480020811989002558800a080a3a900873c80808ce24c003c08487cf00005c807008003d701593c835008028750d8c4480a208157e5000488804e08014330114d4802ed9cb90000808046390191c080280800aa90342f080c808030fb064ca0804c080074f036708812e0ead940186050d2001b03b3c00001e10ac9c000c2e028c0058082dc4f00063c801e0807dfb005f40801e4214c4006e37de78007808006fb0056a8804c0bc3a000601011600030,
  0x8003df03c02c81b0020d6400d013fddc04380825baf0000e4801a08066070009e8801216ddc400c408077710002648006020c700008080058f01648080060812eed0000ec802a0801877029ae080409d51e000141b6518003a0801df9023e8c80a80a8ad4000e0802a890006c8800a0824f8900006c801208001b718b3a08056081e58d001384801e08025cf0889d8815a028614006204750005527232b4028e08005d10406c0800c080077900480880581692780002081385f000ba4800c0803d430075dc807803094c004608001bb0899a0802a0806a67008364801e08023f3001cb0807208002873bf9f4801e0800527056850800286063c003417bc8c000c03d77c008a057b8800060804b3100654c804208000a709169880380800f4f2716188040086047b0002888008080dd53000ce880124a7fa4000a0800c5b60f9f082241512680046080582b0007a482700803a270321b482be,
  0x8f1cff000068802e08063eb001a1c805001a7bc00a0087e56900009c80080806c1900d904801c0800f0d002ea4805408001c10411b48128080443b0078dc80fa1f8fd800daa74f8c008803504c0050080a699001354817808005cb90798c8002080a32b001f30802e13935c00560fac78015032aa7800ee080006b115c2c8060080bb6d00054c802c3b03cc005e0800d03001998800602265c001405267c000c0800f6700c5e482462455c0000a0243cc003e08002e708003a101721100280fb8e001860801e3d0030b482b20834b5b00021080063f906c000208000470327a0806008072fd0021e08010080011501458082c0080011b8b0000804008005cf73428080206032c0001c02b8d8000230f964016c6be77c0002080bd5f0005c880760b292c009c081f07f0000fc801808022850632dc807408002f50a4e04802e08000c7080038f093031007a080247d06f724807008002dd041d9c8068,
  0x86d6ac006608001f71aa3508048644a2000640800c0b0216a880507a30980058081fae300154880300800565078528810e080012504b5dc80142031a4000408006a10078248096081a5000ea10dea4012629589002be080543700acd4815e6162080088097f6800020f668c0010080c88d00089480362617c8005c593780003008009d9068e608060080004303b1e0800636af5400b4080046300495480360a7980009a0802cb7004e9c80500826b49000c04804e08000a708001370d9df101860810d27001f04804e08001855ffa88800408007510ddb20806e20c804002e080f5c90002b880420800ce303dbfc8054080038b00599480720e5d88014a1114d40014080af99008c8482e244cb1800403c4548002408000e5080043f013471006808011a12dd000815408018ad02e5a8806208a9dc500005c801608033cb000468801808003a1320e9881080814059000648803008ae6790000788008,
  0x8000f1080011b1aeb05001c081ca510000e480f008022db007c1481c2039a50003e57be940094130a9402dc934be40216080023915d7588032775cac0036084aa8b000128803403f930000e08000ef0797448018065a7400341b63cc00080801763006ecc801e030a100040081569100063080aa080f7ff0031dc8046080027769cb10810a0808c3b0129dc802404f42c001208038350013908058089d00001449e4b800164e3bc4001402888c033a081ad3100033080d20efea40084a63bb400020800709324f20804c174678002a080dabd00146480500802b9700be64801e080463d018a88800a08009d91b3b0480900314f4008601e63802dc0801bf7007b20823208001390290dc80080820ec300010480d211cd08002808001cd05b9c8800e0801231055c3c803ca5f31c0046452b980014080283d0059f0800a05ea1c00382bf4440078,
  0x33bb680060080026941c2c881c4087b75d000050804e30049c001008002ab0800329024475002c0800a9313753c806a0f5aa8014a051894009214c990055872f9a00004062418004e084f80b000294806804042c001e96ed700090244e70000a8c3ea4000c028adc001208002bd0525c080360800481023fc480300ac7c4003e08b1ec3000098801e0416ec005a0801c990aa5488010973c9800a2080016f5a1cd4802a0958b0008408009ef0020b8818e045e6c00a2063a28006a083047f00083481ca0a2b00014230f69c0152080fad9001a4880e80800a316c0f4881864eda7c006e083934d000320802a08003c702dbfc8028080f87b0000fc803c17c69400023f7100004e08004cd0d469c800c08263f30000ac804039d29c0050083817900029c80820801ad50053b880f20807af90010cc809a4de5f000780803c0d048d20801a,
  0x800f4d0fdf0c80160800dcd0194d0804e81b15400362c13a8007e080127d040f74808c045a9c002a4d4880003c3bbfb800100800119086b38844408003290067208078081a2310000f08108051120009008002dd21294080141000191043e08800c261b00003008001c902bc6080960802ce3073a0c8078080156b00605c80221781400020080020b00bc008012080028108005ad00c6bd002a3d23c8002e080694f00891c813a0800107103c4881d20800a215510048018ca7fac00ae0802b310014e8801a4d6f3c00360801723008018850208004432506d4800c08004b172eb14800808006230024f480160800eb9087390807e0809cf10015b4800e080183b0010a8800c08088510002e0807e9ff2cc000a08013ff0dde50802c08000a701da6880100806c050167888032090bd8d00001480160b4f180024080aa8300150080060803191006dd480440807255000d9c808a08006c5bf9ac8800c086174d0001c08060062f800004,
  0x803775002b5880580800c5f00e8f880500804ce7009f88801e0813753003d548076084b10001808077cf000a80803008091450001e080c008223e7000360811602696c007c0800bfb00186c82ee0353a0026c08009711eccb880b80802a2f026478800e080e19700706480280cce7c00122876e8000e1186ac007c0804b250035f480b00803aa90012a4806c080046300b3d4809445f45c0032080055714ee70805a0801e6d002fe4804e2238e0002a080006508001cd03b2f5008a02fee800fc246bc000120803cdf01b02c804008014e700342c802a0819895000c78809c080020904eed08048080096b09af80800608005bf002f0480140801b5900dcc4802e080033708003fd0066f1009005421003d448dcb80226078864020c1531cc001c84ab84000c79c6140048a2e184004e4d5668003e08032f909370480240801951005c6c802a0800e09006430803a0824b390003fc80022265e8004e,
  0x13dc280096767274001248f0a800800800a812f89a880cc0801aa700377081a2bcf37c0012081a9030015a8803c0e9f1000b408029110027488020080151f00188880ac3aa8b00030081673f0000f080080806ebd001f60805e0801b9d098a84802608000c70a7558802a27a07c0016023808002408047ed003cf0804e08001c1047de4800c080031d007ecc803208009ef015d8881bc0812c53000c40829e0a5dedf00000c80140800329148364800a03ab18001a837a0c00220800b89001470809c484338000c080003b0c1e0080b0359ea00016080d6c7002bd48032080250106c25080340801f0d0882a880420800ed5092274805c0800a4969c8b482dc0806c7d00022481ec0d1584002209ae18002008199550005c880283bcb08003e08096d3001bec80520800107080041901108900b40800595b3a18080600800e7100b7c0802a08005291139ac80420b64a8003807de4800423cc0bc0066,
  0x2836bc001eb14c50003208010a3007a2c8018b39f240006080aa350094f080400813429001f50807208673c9000024800877504c00c004cfdc007008012410028bc83f2075bc801f0a9783802e20aee4c00a408005d5010fdc80120803c110029688028dda2e8002608012290040dc800c08003a9028ba4800c052c7c00820802e390240d8801402e970007601d1b40012080014b5ca3c0807e42678c001a0800b8d00c2b0800a08001eb080048b01fb6d0078080201b008034800c080115f00cffc805c0800b5d02e714804004779c001407cf3c033a08004cd0130208080080013d00eea08048082384500007081a408057a9001a78801e0805527004714800a1532e800060800853080d54801e111750006c2fd498004a23861c0016080038b0055f88006080050337dcdc802a08010390673f88014166d3000f65f47fc037e080095501b0988010080266f0012a88018,
  0x8000d3013794806205cc98000c0ab380003a5e39ec006008a7ce30000248038080003508001990962fd00100805b2b004b3c80680511dc00b8080024b0163a4805608006170049108006080204d0a114480343987840044032e4c003a0800713008a6080960814c6f0007d4801ab2ae00038a08019ab01a0a4809008031f70004e481fe083a3570000b0820208005c90424bc8020549df400120a5ff8005e19b51c000c08005db0029ac80260800e710018e8804808002bd0d4608801c1d6e80002a08004eb08e1f4802408023530035348012dc0bc0000208002f5013d6c80040828ac500014480180f31a400245570dc000608000356902d080448153d80190080c6cd00046881fa08047bf0039d480d6080062b0410b88104080037334876081c60cb8d4004e080007f05782880aa08014b1001c84804602a468000850e078000c0c8a50000401b2e8001208020e70184bc800c,
  0x80035b08003ad01e2cd002808484c000208069290018b0803c080a279000de88058080006d07408882d60806a07008b4480b07ee2e4053e42438000bc0a21e8000a084c8c700012c800c0814d71000354803208026c300441880060563d400a0080068302e5fc804a5edac8001208029230a283c800c01b70c00160813a03000270809e0857bf90000c4801c082e3ed0001a48026413fb0001601cc8c0018a6c01400361228f800a2c150840194029f0c003011b30c001c1876bc004807aab4001a6e0260007008001011c3e008684040e78003e5e85e40034cbcf7c00060800871421cc8800608001c90081fc80720645d8000224406400040802221000f548050080052f01858c804e2c5af0006c0800337004df8802a080020b080026501c36d000a08007c900d830800808066eb001b8080540a7541d0000088012082528b00047c80a0b4510c000c,
  0x2ebba000501d224000ae08080650138c481aa0dfbd000c4393d9801d0082063b00068882089ce0880038028f28002a18e64400821071900044081242d0006688118080079f002058807208000a3064c5c80062bdec800202e42e800460804d0500212480060801e07004e9081140802af1000c18801e0801ec70031bc803808559c100035c810c080060d17a54c8032080010d0112c0806647f0cc0016100001d144138808c0831edf0001f0801e080229f001da4804210f19000ea0820b9700013c821c240904036612f6f8009c080944f002ba08016080d1770003fc808c3769dc0016080871f0012f0808a080a0b500b004800c080373f00069c8272338b60008e01f7ac0002080150b051640804e08715ff0000dc801c0800a67029b5c803c174e4c0002662a10009402dc78001408002a500d1e08034080dff1000bb8802a0800f0b485394806602bd58004a,
  0x8022ed00c94880441bc38000a22adcb4019608004cd11d6f08092bd4d0c004208000e90800377025419000a085580500003c80120c76b0003619e5dc008008001193f9f94803482e9cc00200805aef0002848030036c8c005217dc1801640325f00054257908004007c2a8002a08060e9003174802a080769f002880806c080017f0800305017fe90192080220f00156c83e4bd384c0006d367d000362e6bcc004a046510001608025ab002afc804442475c0006080085f010ab0800c05c69800180801d9f0080c88030080014b7d0a68803a0804c0d0164f4806619ced8026a084991300003c815803881c0030350dd4000c08010910c5dac807215f788000c0800f0b0160d080223984e400780a690b100000c80184c893c00840ea72c00308f7444000e02de08003008014e30be078803c0801e0b0e7770806c0a5c435000008804c,
  0x804549004e00805008017a5001960835a03220400c6080202d02792080d008013490ae180805a08021fb02fff480a20800757057738800e081d0ff0000f4807608009c700cd80801e080004708001670385d500081d91c4003c41b39c0016080042d5bcdd0805cb103b800a82b99a8001208066b900409c802a3551f0003a08114b9003d2c803608016eb0231f08032173114005808046c7037b8480f0082db6500006c81c808002330718ec81760801f0106ac408006053a7c00700802e7900e57482ca08240ad001140814a0803a5b01e3b4810e08008dd707cd0802c0e0798008e1000049416d24802026701c000c080085901d7348054080092500304c802808029bf003f548002080933b0004d88012090e9c000c0800acf00c274800a20b278005a8d417c005a069c3001622238fc002c08d0340088085dbef000054808ab6aa50011009a91d900001082b83e83c00180b159c0001c,
  0x82b35d00027c80c8d6e8e40216080120d006e488024079f30055edc99b40006498e4800166a60bc006e08004c101b8008058632b50001e046b8400fc6a38e4005a53ed28001e0800a850430bc806e02a670002a05efac00240800a61002f54801e08001b108003cb01b209000408011390097b0801e0812469000d8c802a080387d00072080244668d8000c3cd080000803241000040811f050004c880180298f8007208009a310925480f208000df050cb0801e08061ff00bb8481c60801b4f0008b8825e08002dd06c54c82c4053c9400802695e4002808000c5210ad4808c0641a40012080ae4d002098805208aa46d00003c80e40a0b78f00000c811a08000a708000e903eaa900480803c17006b2880660839a1f000084800801f06c000608046450004c0809c02e3b800060800be9002d8c801c080fd510022bc803ea5971800720800e590020a480b408001f301725480be,
  0x2c00a000180bc4f00050080554f00043081e4080340f000f488134080191b000fa0809004b10000b20800371005ebc8062a1ed48004e08004ff0242448064080041900abb48024080110504065c800e0800841002930809a0ba18c00bc096caef000014802808043e101539c803ca599fc008008664ed00010c802408029e908b4148006081d1cb000398807609540a300000c84700801b9118cea482d45c53bc002c0aba0c00060991d67000010801608003f5008afc80360804e5f000fa8801e080067900633c800e828c8000cc080099b1bb49880c4025fe0007e0800d0f012c54802409810c0020b94f340132145538007c4681800002527c84001c0802add0049ec812e0800241014228802e080050905f0dc800cd0431c001a080007f08000ad026741000408004cf00cc18801208044bd000744805c088d3c000619e6b00028080028d02250080660802b5502f724800c0802a6b05eadc8024,
  0x80032900be88801c08009a9b2296080140801f0d002918802204fc8c000608001c90d2e8880bc18379000ca080043f0078b4805c0800bc30146fc80460800f9559f6e882b2230d3c016eb7196800020801777002224802ac5c0c000061a568400dc065c940194080215f022b7c801c086ab950000b4805408014210189cc820457114c00b608005111be800800a08202ff00060c802008000c705fe848018080007133030480040801d8904f8fc80443d348400720830b21000068801e48917c00b408003c7080044500847d00580811ed90024fc80e4085dc3d00003c836608016e50c6a20821205b75c00120636f8000c0382c00064080074b0e0f88803e9f42c4003007e2fc008e0c240000022302dc000a080094f008c88801408004690037408024085fab5000028809a083219b00053482d008002f90ecdb480620819787000fe080160833025000204809c3a1b8c007a08199610000b88034,
  0x6b29400302ab444000408000ef080035b0260c500360803d3f003be8808606796400d0083a07b0000b4820ca69c0c0046044f5800600802f4d001068802008005db74424881020820d25000974813e1dbb280004080033b0a51b0809608ba04006208041cb004f60800a11e464001e0676b0000817dc40004008138b3000840809289432c007e0807b71000260825c0802f8109502880a408173a7000ce0807610296c00200813d4700014c81780ec484002a080179b000c3080ae080330700162c803208027af011c3080760809a4f00a67480480235d4010a054a60032a080a1c50019dc802a0803f8b001e38806408003f112be50803c08019db11cf28807e089e1400020800059080008303225900a8355648012408076b50001e080b6080114704dffc802a0472a001c8080121d040b5081e4080031d00b448806e021184000484c6fc00360898ccf000018801e08004fd003d748032,
  0x8021e900b9e080662b53d4009a4909e000420825181000534801808081af00eff4805a0802a730007c8801e080155f006954803eb361400054080480101a3a8800608002e3164cfc82da246a08030208000c133895c80ae073928020e682c5c004401d4f40046558ac8001a047bcc0162080872b00697080220a37ac003e0200f000102359b000180474c00012080033d3569f48038080079d11fbb480fa080078d0027a88006080009d027b04801a292e58002a2d13dc003c080092b03f8d4800aabcd08006208009d90021ac801c080123715cc2482540803a2b00a7ec81c8080007f08002810234750414080402500376c8022080016f00acc8806e080010108b684803ca3304c00040bdbf400260800d2d001270801c08027530034688006080513500374480ae21a1d00036081e22300009c80260816f930001b88046080051702c0c48048679ca4001e080006d642ae08032,
  0x8035c300183c801a09908d10000208024031df800727a634400828d66300056082e433000064806402360400b6080068300769084cc097338001e08000e543ac4c804e080067900a3e080063d869c006275fdd000160835bc0038080032b01ea3c80041b6b1c002c5a5a74000408023290b77748008080095f09793c80580c46740014080b65f00014c8028080204d0794c4802a0407400116080169f00129482ee081cf3d0004a883720a5c1c0004bb1c040026080055d010600801c0806a8d000528801208da22700005480061629d8003008022bd0024a88008084cf9100020880b2030f9c0048128004022e080092b09088880180800fad1a02088008083b73d0000c880a808002410380088022080011b080015b01a545000801e6f4003408009a905a69c802002a4c4006c49e9bc0058293f4c005c085dfad000214804c08002091a1a5c803c401124000e,
  0x8023630649cc807610060800300303d8007a0801b7f069f8c801c08006df008a3c807eae567000361d42ac002a080010d07c290806808009d90f0e8080220800a970019bc8050584b640010080016701487480060800d2b05a0f0801884c6c00038283bb0006c03a088004c0800a57020e2080f008007610be980802403d51800120800b1500603c80960eed58000e080c7630053e48006080263b0550c0800c0813c010011a8807608021b500108c820c08046d300136480b40858f550000c4811e08007d312a800803c08020ff092e3880b603979c0072255298000408a0805000030812208001b101be9c81a83af3bc009e08002e70056e0819008ebc0006626c274000603e8f8002c03ed70001e08000b3a9eeec80343a215c001e080555b0007b0802c39d148003408ccd000840802bfd0034688134080186714870081f6080158f018c0c800208005ad013a50805e,
  0x8000b514fe88806625f034001c0808e7300a62c855e08003f50368b8802408003d1cea7208050080746b002440803a050f7c0056080552b014da0801c3ba4c80032080cfb3000284801ea12c88001c080007f05ca30802c1dc6680024a49c50005408021b3027f98806a080051103429c82700801877004494800e080c6cb0023388048086b3ef000028801e0811aaf0012d480180366f4000602f8f0005a080217d000d84802208009a90038e8801408068ff023ab08040068af000d4810d58003094721800460ccad40002080e2fd002f08801c08008dd1e9900801a2e50ec00d8041bcc00640e642400980ccc5c004c0801307003fb480240514ec00140230a40090080025f0093c481b0080170901c1ec80ca08013d9003798802a080b30300707480aa08018ad128320805a08024dd009c9484c80a2eec001008001b11ce4bc806c2120f400240800a63003dbc802c,
  0x800c77003dd4800806fb6c00dc08004cf00ac44809008007c30048fc804437763c0154080438d00050480201d246c0072080149f00d5d080280804c0f028b60821608003d71c614c811001bdf4019e0800e8f1b04588438029708001e023fd4000c1b45f4007c67563c000608240650000f0800c081dc4b0000d880080800ab5001bf8801c93de9000020800bc3007f948004026d3c0060080021d08002ab022f75003c080fb7d000bf480180801ef700078c8038026cb400a808073c10049648028080109100624c800603a1a000380802c590018b0811a08058b50004cc80be08003010800407011101006c08054370080e8800816a578001008007ed008a18814a64ed8c038a0474f0004a08001b700af5480041b36b4002408001253cc384801406055c00240294dc005a4447d8003a08003df2bcfbc800c0ea9fc00360800fe9002eb0800e080085f0080ec801e08070f9007bc88048,
  0x36c5c0065a08001c1db4a2480600afbf4002208c74bd0000188018080132d02e4e8801a080160f00142480b408fac1900004480303e7734002808008530102e4805a08212e9000678800608008f900249c800e4534f0000608119ad003c4c801608002a502f9b8808008006df4225a8800c080034702bca080de080074500dcf480120802d4d001180801c6e27b800480805957001428806694cfbc0042097f380048080023b649f3880784d2d5800ae080099bb7939c815208806cb00006884604857780146214fc4002e0ebec000180800935c1e6f08146dc255400760801b3b07f18880066bafb4002a24b9b80086084c1ff00005c802e08000d305a4b080960802195027a74819a0800e4b0afe10802a01ff3c006c22d7ec000c086d531000044800630256000540804513002d8880160315840006080017f6eb2c0802a,
]

theorem S0 : RSFrame.seg 52999599000000 52999599999716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110414114114414404500104514414014555554555555554515450415514515551545545555111555514514415114511114515514554514555555455514555544555455555555515555555555555555555555555555555555555555555555555555515555515555555554554555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999598991808 0x0 D0 7543 = true := by decide +kernel

theorem F : RSFrame.finOK 52999599000000 52999600000000 52999599999716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110414114114414404500104514414014555554555555554515450415514515551545545555111555514514415114511114515514554514555555455514555544555455555555515555555555555555555555555555555555555555555555555555515555515555555554554555555555555555555555554555555515555555555555555555555555555555555555555555555555555555555555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999599 * 1000000 ≤ n → n < 52999600 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999599000000 52999598991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999599 <= b) (hhi : b < 52999600) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999599 52999600 RSData.cov b hb hlo hhi
