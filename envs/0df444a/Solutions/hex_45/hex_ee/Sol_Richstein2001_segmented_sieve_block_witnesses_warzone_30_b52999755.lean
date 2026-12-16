-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999755
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:49:37.664523+00:00
-- url     : https://prove2.me/submissions/2cb94e3d-98d6-40be-9fb7-dfceb16cca85

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999755. Every even n in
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
  0x35401c000451195c00122c4d0800802b6c1800120e24d400040803991009b1c803008033fd00099c804e0735900032080b5df00269c802808019150009fc802a0f6c48010e08011ef014d8480269747e00022080084119c0d4804e080080f0279c08296db1594009c08093e50005ec836604dd1001180439200018095c70000c08001192381b8809c0488a0002c0721d8010caf07100042033bc4007208031270020e88008080065302f648803c1fd380000425a1a8001a1f313c0054155434001e0800c9100f86080404ef1e000360819cb100011480120453300078080005308000956fafe1000808005e71aafd080480803dbb002440803c0380680040080023908002c50169c900cc08003e500bc10802008df8b9000050803a08128dd0003e48006080017f135c308012080ec21001e848066080a829001380808c08059f5000ba8806a080019970ab5c960e,
  0x80333503f61880ba6d78d4025e0b245800440800251080035500d491003631e3d40028035f7c0008270d1c00347b2c4c0042560d4800d4080000d4334b0841208019990085bc8212080038b04da388016080060731dc7c804ad5ea3800046142800012d24524004a5d71d80022080d3930001448074080074f02fd5c803c1307e4003c0829ef3000194802401a9b400164a7e5800ce08002ab006a84808e08003b9013380804e080152b3241a48038c27c94000402712c001808008c300287480240804a7d00356480f608014210013088068078dd8027c080d4690061c0827c3c827802460800d3d0264dc800616d4d000d8205a000010080abd70001e0803008001c9023b80800c0c69a800b4080001d080004fa0c801000e0804e9b00b92c800438f574005a639eb80018047d78002a206844004e08009e3135618807a08287a70004ac80d8,
  0x80003b08001510c5c650018083d7f90000fc800246f52800166964ec007a5dce1800d234d8e4023e0f559802f4080004f080005354f8a10044026a580024109790000408080e70069d8802609cc53d000014803c0800089080015b02993d000c047c8c018426aad4015888d10400425e5830005a08029d5015374805208079d5000378801e0804d51028734806c29142c0036086148010803e4780036197ed4008499ef6400b006b8b400720786d00010080002f08000a3124711006e3861d40012080062f03cb308018080015b0137008024080061f0079e8804c045d200162079614010a08004bd0096e8846008ee21d000018802683981c00300804a0f005b7c804808183070010e4803c31e26c0012405a10000a080020b0d07dc803207adc8005209f74400243be6d4001445c494006608262a9000988804e0807b770014e4800a,
  0x442a98010c08038e30012c080e408012c11be8c8800245be9c021a045b400042b74e6c000608002230c639080081595200006450cbc00721322b0002e082f2a500018c80140dba34007609324000020800305034444804c2b07dc000808000e32514ec807834b0640036080f1930027e8804e08010c900968c808408001fd080048100cbbd0016080169f0010088018080002b1021c8c0420336cc009c080110501dfc484fa08004c1029738822e0800c91035cd4808805559c00240923dc0074b32054002a58463800480822bf7000368804e08cb4d900001c8010080009708001b7025dad0024b649240024084eb6300021c8026aecbf0000a098435500000c8024037b9c00240fb43c004e517d7000ce15df94001008011a5241044802a20712000600831f2b000120802008016f90d88608082080263f0e94e4814408011c541db1c810a35f4800022,
  0x8006fd005fb080840819a0b001978803c029270001e278a940078409bec00121085c000c008009a30157c0809a5a8dfc0018080029308003e5018e1d0098080045534e004801c6ec574001408327e30004ac8016103920004e0633b4003c27aa1c001e1e7fb000020976a7f000014801603c8a0007e08063c10006e4803c0935d0f00000c80024081e803d8783058016255138402b808002930084ec802e080001f08000950df549003c0bd330003208003972acde481c208000ad0346e8801c01ca100006080067f0cabcc803608291f10000d88014027af000060827299000484801c5fb104006c60cad4000c082da9300020480240802a65000ef480423cda10002c0809bdd0056f8802e081d6b700125480b008009351204e4803019889c0106080025708002c50080710032080c10300026c8082080037300a0c880487f5d68020609ea3403ca0d6e480020,
  0x8005ab0932b081602af330038a116d3c0018022af4005c2d049400540800e7501e4cc8004075cb4003208014a1046c00800a1a2ca4005a53b398003e08608b3000034801e0800dff13748081140800eef0186288012080166900874c8042080007f441eb0802e08004a932e0ec80182215ec022a1f21d00010080061106c8d08012080181d0078548014108ab4003a025cb00002080189d000f2c80a2060208000a081c13500009c80240801cb70116ac800e08017f3223f7080300803bb9000a7080060848d670002a4801608000c508001c107eb5900805b649800cc72c5000006082310100013c800c0801885018e0c803408304790005c480620801d210007d0809a07557c004e08017cb05bb60821201b494038e080033d00b8e080080800359080040901621100520808df5002dcc8008080ada1000424803a0a7778000e08428c50001dc801c036a74014c6d987400b2081110b0008e88044,
  0x31da000381b9b300078254540004e388d3c004008000f108001fd06317500300b2d7c00540800449802d04803c27729c004440dc5400344c227c00420593d00014479348001e5a34e40034080582b000bdc805a0800b9305b6b0802608007db16711480b80802e25007fa4818005771401bc02981404400727f401900809cbb000744800e0801499064240802208000d3016dc4801a2b15a8001808003ad120d2880400800a63063f488014080074500293080340802c69023dd880261e728c0006080a3310015b0800c0802f29007058803c0890ac10000a080900800d03003380803c0514e8003c080623b009e90804c08007ed06673880ae4953fc001803969c00d2445e48002a5f0d84005a5841c000020804c1b004e6481140804d5900fac48028102dec000c08002391d685c81981bcabc00600801efd00ab6c8126080534b00f2108110,
  0x808a4f0001a4801208024cd007b9080ce01c6ac008a0b4ce0006a6203ac000c1b4374001e08b4e8000c080002f235fe08008bb5a30003a2f90640002a1c81800480ac7253000008802a0800a9f14788480460b9ef8004408001f70984a08012080438b0349cc805e0800101235200805401aa480344080139d002ef08036080432700050c8054084289b0001b4802a080013716a608827a080b8cd0082ec811a080008b08000c719104101ec0c12a8006208012292f71b4802a12ac10003a01f6bc00a225c098000c0800335023e80803c07ab680074041d200058080622100279080143db56800340810ed90023a0806201e22400660832def000050803c08408a70001b88012080bdd1005bac80ba01cc4000d688acc4035c08043f100469c828e09d24001a2080ac8b00830480020805437018d88803408009a9bb59308050080653900553080060aed6c0022,
  0x80431f004530801a08001c11426fc80780e4944000402133c0030083b9350001d480440802e2d001a54800a08002510fd458804a022b3400d80332fc028e06315801a40803161039fa0832408010b10058d88054036ad00010099270004208003051f254c80060801d35033cc0806c0b653800a29a20540012080276d0b2380801e25c9bc002002fd6400184f6b34002e08011a7012d68800c08078590002a080420894483000024805425d45400060c13c8002008038c50011a8808208011d12d5d84802a08018670296708078080051b01602080023044240040080631d00098480360804fff000b70800c0802c39000be8800608a3cc000208408f50003c8801e080028708005d5008ac5002e1ac97000f008019c703d53080381239e0026820cf1000aa364ad4011a080155f23c098820e08016bd05e04481e611b26000240801ba7001d8880aa01c2640028,
  0x80d283002bec800c08000c108000c504e715000e0800f0d2db91880183bdcc8004c2952300032745fc4000a02eb1800321bb54c002e0804325002e688336080048b004e6c81b6080014b017e8081943d811800a68544cc0176272b60003a476b440020d91d44001809f214006608018d9077ab0808e0a9cec00620800bb9005d7080c0087df0008e0826beb0000cc8038325f64008e08003a10459d88008080043f45017880040800617080eb08012044cf40006033ba0000c0800ed10968e880a438f0c001180910f6f00003081342bcfd8013c07e15004ec1d5ff8013208000d308001b125e8950006068718000e08002510648748040209b5c000e08004cd00a2708006080058101045c80700255e4001415f2d4003a080028d008208802c01f870002a09f02c002e080067f004920806258a98400d80805f570021c480be,
  0x800259034b3880041f6860003e08287400c41b2c7c0036087cc2b000030809c08008cb139818803c080069d002580859a08aeb3b0000248096b0682000da675c04001608004554d2bc0800e0807f870066ec80184a87e4000a10ba2000126c02dc006c05e014001ac6b9b0007208000ad04de9480060650c0007e0800355a1a2fc80be08000890333d8803249ac14003004ffac000c286bbc0046080018d0da52080481bb6d00050316df00064080002b080065b079cc902040800af148a020846a028634009a080c0bb006b2880381cde48004c0cdcb000ec0801c8d002b4880ac080001f08000476025e1006c365da800c2082a8b30005cc8042080075115a7c08004081eb23001458801208770a500009c80440812323001cac802aa08268003a080b4dd0015cc80140806c55003124802a080135d003358804208005f301426480360246b800420800f7f002c148064,
  0x11ffe40048080079d0770cc8064079aac008a0800f07004fb08134081d9dd000148824007d13800dc40a0d00050077d700012146b5400123d0b0800180627b800400934e51000018803e080047f1fe2bc8016193e9000260807d3900049c8022080aceb005b208060384d20003c0800c07008688810e080026508003fb00693d015e080025704d8f0844e3ce82c001208013430053708026080007106f28c800a080001d0a06b0801403d778003405f46000548be76801b8621a48006408003e54602008032529684009c080279d00080c80900227b400a831b48400520800f7f3fbc708024127668006e080052900be3c8048082ef4002e5865c000321b8534007e01b3e0001c04e4680026098b3400820800d8700304880120803a87001ddc80fe0850da30000e880b40a2c7000d008004c7007e90800c610db80038,
  0x81bd9d00084c8002331b980048080c3b50073b880e402f440010603ec6402a68f22a8003208000891199b4805a0809ce300893080183c03a0005e080016100afbc802404269c00960802ff5008a90804a20eb7c00221a0118002012206800180654f8007c070470002008003130251b080e20312cc030e08003d13668b081de0803daf0007bc8002c6b9900006c5ba1400180f368c002808cd3eb00002480b40802a01085eb4801208009a30ad68880081cd85800065852d400940800883dae584803814438c00960274b8038a08017ff0040e48012094ee0002e0836c05000054800609975a500001880689de4b80010080006704a8688060080099b0029b8805c6a73b0005808000713bcd6080901e1b0000d2080006d022adc80500810b79000d54805e01d400035601b43c000a0802c2f0026408044044908001e,
  0x5e4898003808046d5010b0880120800fa700254c802a080010708001c909641100360826fb30000d480ba0fac3000120803ec303ec0c803608083ff000800802a08002e301300c803a02bab80062084bb65000064800408006d3071b8c80f60800223043f808014080321709440880180893e5d00006880540800e1d0164808028080580d02a390800e6e3a4c0070bac384004408008410ce29480589f162c03c208018d1000db880ee08051cb0005dc82460802f8100a0b08006083a3c100014480022ebd0000180f31d000100800137036150807a0468f402e001a9f4013208002cf019548800e812eac00481352a400220a19e8000e0801b83008eac805a08be5470000988006080687100022c801202835800c609fac9b000014800c080092348f374803008000c708000df02a29d001c215ea4004a7190d80016080404504386c80060800c5b5df2a0807a091fb0300004483940a61f400aa080036d0800709006191000a,
  0x802a6b00a24480c00803c890013b4806a0781c8004208046df00054c80120800295492300805a0800ddb25c6bc808ab4c738006608001c93109bc80f008004ff00561c80d4080d0130018a480220e83e000026e63240022080039700e6e880080811d4d0001e8800c1af990004002a450001a3206bc00fa0831d6f0001f88240080002507a9b88032036e84003a080045522e3f0802c0801813006d2880880c8cb8005c06d01000540801f99001b68802408009770768e0832e01cdac006001db1400788267ac006c02070c021e08047fb005000801208096a7000724801005ac84002601f250004224cd34002a095c853000028803408010f306d710801408020b90047a8801e047b04007604b5a000d2080014b08001910e38150012080a855000948803e083c06700017c809a06181800e00264380036080136d000bb48226c867f000961835f40336,
  0x35934025a081a70500014080460402cc00360800107017f28801e0332c4005a0800c6d0058688180080d397000fa880489b0118006209312cf00003480343bbc4400800800a3100383c80e80805d6d01944c809613cfe0002a59334c001401d9140066081bb9f00008880420801981001b9480220800805a212908008088db090000808078165470002408036bb000f88814e07e5dc0098081dc1b00065c852c08000bf01b71482308010440034080001f1df5ec8048080275f02ab1c802008862850000d48006020a8000121857ec000c08008dd003b9c80de080be5b002678800c0803a6d0152f0800a15d494003c1dd30c0050058024000a0800acf0023d080420801625005eec803c0849ab9000294801208025010010b081640807aed018db8804608168c5000f0c804408967af00009480100800ad9089e5c8002201a70007c281ad8017c08001f7080044901fe2102d6062584003c,
  0x43b3c001a080008b08000953b1e39003408013910a75e0814c080755f014ff880a00c5ad801c804af8800183cc7f8000814ccf80006081ec73000314804608317ed00012080f208011a500256c80ca0807f790015d88056081798300112c81ae08002770a7a6081a01debe0006a081cc4900120c806c4adb0400200cf4cc0058080040937fc5c800243d14000a208054a900032c80127ef51800724cc07c005877c73c00a20800b6f001980804408017f30127e880fa080002f08001851dcbed02580804be9002244814a08004cd00d2c0803c02e1280008220178007833bff800222e09a400aa080184d0bc690803c0800233177f5880b808026050221e881b80806c8f0080c8808414cf300058041220000e0800dd5007e8c801c0801021002c4c80360800c9d1e12608092080052f2ab62481d40542d40006052988006c052810004e08000a30c466c8036080abc5001118809a,
  0x800827005024802a080155f0019f0801212e474009c08066b50003ec8058036a44021c080029500c7d480e408002570a04c4800808016db18859c80be01a6e8005008017c90042c880343800003bcb6508012265d64009808a75eb00008c8046080166900483081ce02283c006c08032f9001fa480020800b890073d880304f8e680048c6722800123976b4006408006530048e480200800dab007edc801208e5f8001808023c9039268801205aa1c001243a08000a208239c5000724808a06f60800120807489003b54825008a3c850000b481bc0a4d00700000c800e809e70006a080092b06978c8014080732100a40c807608008270030a880140801e010199c0805a048524015602faa00258081ee95000d9080d00800089080015b0b0cd1003c75583800420800dd310dc348002426fd0005e8df4440056654cf8001e0806df701516c803c0800a850078148028080136d074bbc8054,
  0x47ad64002e0800a9302f400803e0828fcf000adc809a080030533ac508030358ad000060801d7d00b5d48018db213c00302441f4000e0aa4e800960f8c9c003643bda000886077d000d84e6f60006e045c2c021a0806b7500039080320800685003fc4800a0814011000af881dc08070f900d42083d80810bd7000850816c08001c1080060d00cc1900aa080038f007c54801c03a6ec00360800119080015b077ee1001a080013907b0d48072082e123000b98802e0800bf521c3fc801808003cb01f704803c1b71f40006addb5800320e3a1c00a2058a50001c08000d32b39c8802a0821c4002a080011bce15108072080002f2df44480841a64cc00960800f0b0387488018083cd0f0004c880141c09000010080088312c960804a080325d001f84804c08115ff001d4c809e08082450020488070c1720800c208012df0050fc80f40801393002064832cb9657c008208000b308000b52dc2110026,
  0x800119056f2880320c5a5c00281c82c400020979f0003c08098e30002f8804608001cf1e6d74807a08127df0002d8802e1d823c0006080002f08001513260d100247eb418004412cd400046080060d0072e4814c08000c105891c803c08075f500148c801e08a0805000028803a08007137da18c805a080003511fac0808408064c7012048807208003f500438c83987ccc3c00640893f230000248024080030102349c80ae08001d300e868808004d938002408019ab13f130800c0801181002c388040083059b0000d880124bfc8400620e46b00208080016100c120814016f8a0008e2df8c400324ba4200094b74d28000e0800f6b05c27c803a08000290800043c62e6900240806b8700efa080420801a0500ac5c805408108a70058a4803c0800ce501074c803c3aef840002080003d85cb40807208105f10002d4817aab01e8016e0d6f0c00fc0208dc01f639d878002a0d8a4400bc,
  0x1fe6d8009246ad7400fa0514200018080095f0800989001a11000608007cd02124c804a0802f8301b010802820000073f270080061bb484006208123e9003ef0801208232a500053c80a01a331c00480697a4007e080022dd26fc08158a28f3000ac03a3f801f4080006b08001df0daad1018602b2ac028e03e03801c8080035fc14668803a864a74000c0801cf30030e4801809459c00208dea8c001c0836595000054801a099ca9b000010807e0800a31005884809a0800b1b02d600801a081607f000cbc804608079910003c080120805135000594801808016c302b4dc80920801c81002398800a0806917001ca4801e0891d8004202b91400ce0aa70801a81a566804f403196000067283a400040276fc001a18c7a8005457b8f0033455cf680006080045d014034801e0802acd000a80804a3c46240088080c8ed00564c801e0800cfb0262e0803c,
  0x9813d4000a080072700792080d804c3b000cc08008f9002268804e080883d0041f480060815ccd000210800e37181c00fc2ac2fc009a083b97b000228813a19f57c03c041c1f4000a085860000c798198001250b4ac00481853f400440801b47004bec800c082063b000bd480360800de507c2088004080030500d8c0809608007eb05ba6480980800f170016fc803a0800fa1003870803026a930004412bdb801240800089152340802a0801faf02c16c809e087ebf900005080945380080002097507b000014802808000e50be9ec804a144f20005a363aac00460800f0d304fe0806808009c7091e5080e2087c54f0000248050238634003a080606b01a958832c09a1133000020800a080095900264c81701cb8fc01b608000a303e80081b608006d3005c848018080027701ebfc804c08f010300006c801e080082700b3d08014021a7800040f042000f63ab2dc001e,
  0xd5f030003205decc009a081131700067880845bba500198080006b1155008096080189b0db32480d20808d370001b080620804f4903be84800a08000b502d168806e10f84c00f405eecc01a00342ec00c608fdd29000038801e049b8c000c09ca54000a079c20000808041bf006b508016025e54002a812af000da08006bb911c8481265b3a50028e08001e7d77afc82221381f00010080046302b890801403ba8800641492e0000208ef1ad00001c801011b91400900804193005a0c804208008a5545e08800c23e380001808022f700099080a8080183703ff008170080229f0a3ca081f8080973300c01080280812211000120802c08d30800040800ae7001c808096080306708d90c8060081230d00015c800e0800829170b488060b79a7800220806c59000bc4807e2cd0d800600800199016ae8804a4b62140034c23094007208000610b70a88032,
  0x80e6c5000270807805de4000080800b1b00eab0801808007cf0b168080642585b8004e08a6fc0002035968005812ab48005033444803667271840066268d3000462434a4001ec2a9d800420245f4001808007db0ecc94804a08095e90028608016080074b2423f4802c08dd94000408003cb00690c804a08008270a2a00805808002230af9b0802a0a596c00740800bcf0022e4817208001016520b08188082090f0000a080040800617011d48804201e1a400ae08002ef03c1f880060800d0f053a0c81e20805fb30078e88046080a26b00017480060801d21029df0801808ae06700006080b607451c01c802948c02560b7d08000c08000a3017ca080183d1970001e02796c004a080065b0dc1608054080432700843880820808edb001b84805a0800805004680801208005a700317480020800649abce48800c02dc4000428e905400280810f7300279c804e,
  0x40aef00060080a22f0048b080940e743800440802b7b01216080220a52c40008080074b01d11c802a94dde8003008027d10005f8802e05088c003e0afb400082ac722c00ae32aba0001276476c00240803b8100492c80181dd20400780809eb30001ec808c14d154025808080ad0016cc8060b3f19400961f6960001e546fa4006608098cf006b08800408382eb000390804e080189d05bbb48026080158f01bb9881c008005150161888014083f271000080800c30162800c6819de4020e50214001682a525000d808000971fdc40802a0a89b4002a081d3dd00022880085fcf98000a0802a83003e7c803c53fed40038052694003420edc40026231808005a215704001e0806b0f004a488156080358100e074847e2745c000020abb0c000c0800dab00200c8006041a28001208081bb0002748022,
  0x8002830096f0801412ddd8000a0366b4015e32efd8037e0800c252389b4802e08054b300d020802c04b0e80094080022308003b302f16100c00803fd30047a080a808058ff01a3d08020080004703ef9080040810d2700013880480800a6322c7e880de1dc2ec0026052fd00084084386d000088801c0800c832f62508020034e1000300814a29001450801608016250839ac804e0804ac30007088126080025708006d900d1dd00620407f8000a080034700f5c480b4927eac00060900be3000030802408043c7044e688092080a80b00017c80520800185354ea080c801fe10001210d54c00166d3500002409de631000018801a080a98700025c801c08000e319515c803e2e483001300803a1f00063081643cbb2805a447d1e0002a08dbcfd00003c8098049274001c22b30c002a0800ceb62aab0801e01ee64005c93e984000a080070900cb58809e08001150d8a34802e0f30300050,
  0x68ef4004e0800305c74b8880160800dd500467480380818589000194803c0800185080037701bd9d00220800a97583e60802601c37c002a0801d5d00f700814808214550002d083ea08029e90010ec83c808001b10085fc80460808eff003480802c95cd5800040801dc5038520802008023ef0523a080182ff1d00030722410001e3fe0540006080346d01c148801601e7440048080023b00a9bc80660f0a80002603b684002408960d90000d480340805ca70024cc80201f8dc400c4080a02100bd3c80d432af8c00040807735002dcc80542115b400a208003cbd9c560804a08164ad000b44801c080002510000a3188e8d0308d0f6cc003c0804a23000944839c0c272fd000004815a0807d53000720802015f9a0000a08001af96f5dc8068082e1ff000a7c802408004250042a480a22f3dd0001c0825b05001068802608003b3cf59b4804608055ed00102080240800a8b001c0880540a491000060808fe100d73480ba,
  0x8043f900669081c20b1bc4003808081b300f94c807082ec84004e080000b080005343ad01000e098306d00001c80122492c0000c7c395800360536b400280805d4701de2c801e8035b0001e08000a30514ec801a0476c0007e08003a9098f448036d3bb080054226a9000820f58bc006ec6b810003c080e995000148801e0801a4d22f8dc800a08178070000d8803808015b5000ae8807e0803b5f021d7c802a8fe568000a08000e308005cb028705005c080015b00cbbc8022080008b0dc3c8803c05274001863b18dc00fc0800115bb0314847c02500c00180df84c003c08016750037e4801289ce48000c09638fd0000208010080006506dd408056080cf3b000c048060080137b003c8c8034082402f0012b4800c0ebe540014026a04006a4db45800de0800c1103bd84803c3fbea400600807b3b000fcc800e08011e7001328801e0810d1100016c802a0f11380012,
  0x806dc30158208018082a353000350803c07844800340a4190002608007510074148006454508001608000b501476c80360e022000080800115099ef0809603449c003008398e70003348082042cc00102087322500017480f0a3d5bc00860d8610003c03956803180e2f880030080c37f000128805208053db001404802c76aa1c002e11457000300802813002070802a7967dc00683dde1c01b0128e3c021408009070ce40c814607655801007a650800128d690c000608032ad005b088018080038f10c0c8801a01bd0c004c356b2c009e080004906edb0801013d3d00056075304006c19afa4006497eabc017013243c0048082ca6d00010c805208d87000860c6467100000480ac080005908004b103503500121dc718002a0c123c005c81e7c4001008116db001a94807a080e2ff006ec8852c,
  0x8013c300ed58800a0801933006144806c0800b7b2c60c4805c080ae8b00701c803a03c84000180665700012080013d41fc9480480800d690136ec802a044f880056080295d00607c800a08006cd017c28800c0257d0006e32485400120801ba7001a908028080326f00f9608084080247d080448800808000970827f8801e080cdf700049c807c08031910080f480144fafb4002e08002690ba090801823f3a000604079a0000c0801ec102c3e88048033df80024080160f282d50800808004fd0484a08034189e5800900800515206e988042080004708f91c800808001a51367fc802e42f9d8001e9484bc001e1e8e50001a08005090077ec81680801e4f00b5cc822e08034d3003df080340819501000ac8807802dbb80080144ec80040068a48002621de8c002245bbc80078d462380042098094015c08024bb0015fc84101ff2dc00160815faf0004b08008,
  0x261fb400f297196801ec092c8f5000040808e8a0e04003608040f900619880901a1d080042bce89c0056036cf8001208002830558dc8048083d67f0005ec80180d2f2c00a6080003d0e8308808a080033b00711c805cc2648c006c05d704004e75447801060804b43002ebc8336081b487002100802c64b2d8002a0cb6ec00fa035ca000a28ff5bc00d2b901d800121cd52c0066450af8000801b9b800ae080ae8f00cdfc80060800f0b21043082da01a004000e01dbc0001201d4f400420813eef0010e8818c080640300c38080720807d7700fcd4807c0ba51c008a080277308a39080c655b0e4002c08337db0005ec83fc08031450031e480600800ab5094a248022080021d069c90800c026e38001808000ef018fa8800c7507b00036080157d000f2480960832869000048807e01f3ec00120291d80020,
  0x84eac003c11f94c00740723bc005208002e3080030100fc6100020802813007ebc801e080935500836080180800ef90119f08016080904100369c800208ee45f00004080522f253c0042080009d08002570314e901e8906e680174082044d0000a0816c080122900fd688032b90b1c005a0801a03000d10801208045410036348442086c6df0000a880d408010390111a08040175ce00042080014b01e96c803003c32400020815dbd0006c8803a0800ce303360c8008c3364c002201e5d00026050174004808005cb1e34b4802e0802b3300d818803e5411b4000a080524500be08806608009e3d05c9c80265199d001480ebc80003c080062b3607688104080003512c500807004d1600008081c53b0005f082ca08048970016b4822e08059db005720801008000f1080018d020401000608007611330d4807e9316380018636c48003608047e10035dc8042123168001408002e30f40708012080187f00ddbc8088,
  0xc27768007839dd2800620a255c008808be58f0000248018087a3ef00008480020f2d70001c258d6800421aa2f4002a02bf20001e8ccea400cc0f6fb400620800685405848802a5681e4000a0ff420006008000f10268e0819806f2d002162802b4043e8df5580144039c0000020cb86b9000004805e630e400014080421f001e88805208006b908008bd0021850002080101f00ab508030080055d002e908072080cd970004948022b096e8000e0800e0900124c8064081d1fb00009c8038097804000408007cd03e3c4802a01ea08000e15338c00480a2814002a08007bb0040e881f0056a4802ee08001670103d48002081a5790001188036080159b01b374800408100b10004a4804a0800907095ef0809608012370035e4807008000a3215d9c80780475ec00f60800305bfce0880bc08075a1000e30807e080f8270048ac80ea08000d306afc0802e,
  0x807853008e8480040800371a061dc802a08027ef004fb0808cab0ba80084082cc3500011081c818080000061f8b5c012c0838305000074801008049e100a794801e75f6c000081334300010080290300081080360804b6d006bf48020080062b00391c803a08002654509908054080450502710880420801aad000f548036080a1c3000dc880420f10bc005405c7fc004e08010af004470807a140a04002e08003fd02b2c0814a0800191016df482e408004810a9234807203be000076080071302ef2c80320800ceb019af0801e080a5a300d5d480580f0edc0060080002f07710c801a085873f000230801cb5db0800186af2a800200ec048001c0804d33001e308098080020900704082ac250fe800fc108fb000a008005930aee70802a5b2b7c00800800137029be480b4080062f12c76c823a08017410131008076041b8c00060216a800680a8f865000008807810f5980010,
  0x65298002a09c65400300800829004e0c801401e0dc0054a0b55c00ee026b98002002e9180004cf6ff000022d9e5c001209de19f00000880282b4778004a08005fb02f69c800a0223500038031d200042080264b045584803a0c52c800b408000f1d3b84080d208006cd09e88c816e080132d1d154080743a4098003c08150f100116080120806f9b0131fc805a09e4980016a38e1c000e03a9c000c4080161b0c6bb880080801a7b1160f8807812e58800060c31c4004206def80148080100f00580880ba0a2f11700000c801441476c00960c16d0002a080025f9c4154801c0808cc50001ec802c0811851004ab48042080075104e838816e08000c701ca7482620882d8002408004491d88008066080010139801c807a17e0c000120802b8d001564804e080006d037780803008032d1012fe080405dc660004403d5680306,
  0x80060d4900f880866a592c001608003f1038130808a086373d0000cc803c0533dc004ac49c1000e81c38c0002c4654a8000a490b540020088129300008c8004080d28b00018c80540e16b4005c080026b080028d02be1d001208240010006f881f80806c55018a58823a0808963003734836c080069d00289c813008005cf007374809c4e1bfc008408008e9009e34802a0357a8007808062d500028880020800d55202604802e1c66c8002051c4d8000a02beb40024080eb0900045c800c0804b77000ce4806e2dba68001e24cebc001c06e97c00600801a23011d2480c621916800201c61a8004216bf34001e022bc8000a0801d4100ac44821e0c82d800fc0e75f0015002d5f0000408038330050b88012080768500258c811408000bf04d2bc800e08006d902cae0800c04dc480078080655f012c68805808bff4b00001880f60847b610004a48372,
  0x8047cb00f62482180812ca10000dc83b8080008b64ab1480b40815349000414801408009ef030374801e0804807001580802e295cbc000c08009a935f7b480020d4998008ac7bb2c002a080032908d26080ac08059ff0006d880260347e4002a080402b0160d880280800fef0111d8801406f05000d2080b647000a6c801c0b54340030609654001e08003ad009948802008959470000b8800c0c0560001204ec04000a43e2280030a6d44800182ee5b8002485cd7000cc06514800bc0301c0001608001bb080023b09f1bd0014222c1c00f6167600018a22a49c001a049fe805700800515010058800a01ee0400300803d7b00cfe48014080013921523c8046527010001e0801229017a0c800808007d347206c80420d9d6000185dfcb0000a323a6c002c08003590126f4801c99edb4003001b7bc003e0806b5700041081e4,
  0x97f74c00782afffc001a080972b004228804c053e50012003d5f001fa0803f9100089c802210225800440801a2f08b6f0808408024a1014378804836b67800760800b8d5d021c8032080955d00996880300800089080051703464900300265580010200000b31bd688006059cf4001808000e5080017505bd6500540818041002064805a080269f00ef7080d8081421900018080d808001e701fef08062846ecc005e92ddb000f20801337001d5c84d2080a8a900b7d88128080c57500081880120801cb703cb9c800601ac08002a645d34003c21f7dc000a0800e5702e6f8801402f6c0000c0806b0500ef18805a7de66c004e08001cd1000188004161670001e0e6214000e080908b002908804c080026b00e82080f008010691a2b008012056214008403fbf40006043008001e081b031000a8c801e17fd900104083bfd700011881ae08f64c0122263a68005e,
  0x800bb70e6be880ac093c60001e080109352353c80140800377319a8480040230c4003c080187f00093c801a05d598003a0a0c1400020801d870009b08036597664009a08566f50001b080421198d4003005877c00240333540020aac9cc009627030800280800883101d788084083f46f00024080c00800a390063c081ee085ea8f00004c815a080037300f570800606cbc4007a148c30002e2993c400d807d40c014008071e1013abc81bc31cb7c00d6084c925000180803208000a308000b5032d4500284e1e9c0026080622101d38080481e377001381cfa80007c0802d490009a8815e3ce17400240800d8d383c5c801008016ed152f34800e08003010071c8803a07cd4c001201f770008a3aa6dc00360870cff000150818e9f1c1c00de7c0dc8004e08005c9009f74815401cee400ea08005276ce4c080ba2e75d400c0,
  0x800509003aec8026080077900282880486c5ac8001693072c004476328c00781f058c0118081387f00036c800c2c06f4001a08024df0007a880340803c6b00084080080800fd10feab08096d0befc002a080118304c510804808001bb16b86082f403f95803e203851400c802f41401f208000a7048a008060c3ed4000045a29580032080277f000a3480160800df30202f88024080050b00e6a080306d8000005043a1a000040b25a800240814ae9003990802428bca8000e3aecf400702c43540018085614004e08304430009008048080049359be308036080010d08002a50c5a3d00323125200046080e717001a1c800c15e3ac004a08292e5000098805a08009230ea10c80c604f64804380801723010bc880c001ade800ae0b21d400100800293d79dcc803ca7fd84001208001072d306080840800fd900448880600489180350,
  0x8927b90000d8801a70f354002808199f30002dc801a0f991000600815797001310801c080014b2ba5c88006080eb610011f480f608007bb1e2b20803e629bc4001c08001610e59d48036071a0000080803be3015530801e59cbcc002408008717525fc81c603d6e0065635588c00be0800035080006b1a07a90054080010d08002830623d100cc0809b1d00a2d8800208000df47d35c8028611454000608002ef1a254880020b946f900000480160800359014cb880263cc50c0006a5d3d0000c080062f005ac8803034f8380070044a4801020894bcb0000cc80200218cc006c081a2c9000574805a36f028009660f0dc00520736680098080480b017ab8801c080136d1358d0802c021238039c54c3e0029e08018770146ac809c080b8c7003144802c080d1570058b480d608052c9001368806e1bbc7400941af16c001e8636e80012080d9b5000b1c801a0800fa70348708076,
  0x80055117ce48800604c5dc004624abf001040800d2d01a468804604b54c000e08027af000e80800a08006fd067b54803e09b8503000010801c4ffff80078039b580138080084100682880080d067800060800a1f01076c8078082149100007c80660800bfb01f1808064080357d01a4788050bf1c8800460800ab509aefc81b0080044f1784ac80e6060ce0032a08007bb0d2314801cd91e44004408017a505383c809a0ce598018c080a2d7009900806e01f6dc003408208010000b480320fb42800180808675000298805e0c069c003203813800160800053080056504a5750002275dc8001e0e78e4000607d390003407087800b440ca40000208009f50332a4802e082e20d000120808c080083302c28880340820a4d0001e080b60811cf900059c85b008085d5000d8c80361895280032080838f0003f4801c080440900cc9c800e33cb90006008285d30007308034,
  0x801079004748800608119e100169c801e832a30002e42cad4002a080013900dec080088011f0001e0e38dc00b402e3c400fc022e8c01de08224210008e880da08000172af98c823e08012af00bbc8801402368001ec08016690013e881b6080276d0f12f4812003875c001c0800bcf02cacc803614ee18000814e808001617b17c00ba083a6a9000048802a0800c6d30a494802a080d6c7000600800c98ef38001e06bd0c000e24a2d000183342a0004eaa9a7400d00803c17000b64807a08029830c28d08324080263f0e5e58800a08349eb00033c801a4241e0006c08057af0003c8802a08000e308000fb01ff05000ad1aba0003e080078b17428480282b9ee4001e0914fa700001880480ba4080198130d880422080496302bb4c803a080016f96e220800c4ca5680030081acad0002e88074080095f55da808046080008b08006d901d27500083ec57c010e,
  0x802ce30097e480940d692c021e391148006408032990734408162080e8790002648050080060d46f33c805208000f10a0c0880841049700042023f4c00060b1a200044d04758008a0f9d1c000c0837e3b0001ac81749b449c008a08a95000a808343bb0000a082160800191080024b011bc500cc01dbac00284ecb4c00240bc2d400068c15b8003c112ec0000c080540d027e88803c0226b000440877c7b0000c8807c0800eb900fab0806252ce4c0106080149f06db608332448dbc000c0802065047e8480820846c91000120800e0800ddb0cfde4802a080385f01b0d08022080011b00edcc809e02d6b00030070490005a080fc950008d4801e0800b9b00a1e08004080c3670003d880240800035080004f0906f101581fb1a003a0055b600012080004303672c80480a48a40042bbc518005a0214140042082328d00015080bc64aa980060,
  0x80001f0cffc0805c0803f6700110881ce3f3dac006a080026b0a933880064185e4004e0800083026df0c02401d598012e7f07ec012620d380000a0800ffd00c39c80126f2e38001e08079b70029dc801e080008b1a27d08030080009d3d6710800e0800c91156b54804208000a7018470801602b89c005a090030002645455c02768b2c980250080268f0252188020591d28006a08000ef018f2480503f8554002208016a904a3a0801406e878004e0260cc004c449dfc0180080046321b094822208001a500948080b40ffc78000208014cb1bad148030080912700e44c801e03636800f00800305023dc880040803df3000cf080300af05000800834af50000d080060800c6121158c80240800d0f6c8dc4808e245c4002f4083f0eb0005e88090036a68000c0617a0001a080110b00bedc806c08051a300133480cc080979300e884800c193de4003c,
  0x8029bf02ad388048080017508001df0159d900140830e2700008080580cf450003c0806629020da8802061d6480028084e01f000048805601ca0c003a0800e71003a38805c08000c5035750806608056170009d4815a08000e36b5fb0807a0551a4006c137f7400700820eb50000b4806e080011b16bc28804e8a9eec002a08003df1755e8801608325610003cc810a0819063001048810608017951dc5a480860802e3f025fa080b209b02e900000c800c033a140038779da4004e0ddbd801ea1c8abc02fa08035810004b080185152e00006245cac00120800d8d003690800208006a1020ef4801c0800f4d06b34c80140943dc00100800481066804802608001a503046080a225f004012a0813b0b0004988038731968001e08000a3080013301ec35010808174f7000214810e09c393f000010843e9d6e8c00160831cc30000788050080068509260880165fdc54004e052620001e08000530e1a8c8012,
  0xdd0c5400de0817acd0000a0809a0b310c006e0ccfd0001e625c94001e0800071220438827c141fe001900801639025bc0801e08007e100ea24804e26aaf80002173144005208003f119644080243e78b8000e037a5c00be08855170000608020250d600058080bd9d000cf0804e080003b091b54806c29360400fe0800199bc1b80835a05a8fc0082021f48006c0800a6712c39080240816c0f002b38803804922800046e29b0000e0800a57273f4c8042087374d0000b08040338670006e08024f5027824800a077d6000600805449000ae0803008000b30864008002080016f01342c807e0809c2300190080be080008b04e44480d40800295017d64815014a97c00ea9dfad80076080267b0080ac8036080002b0800065076dd1003608000ef080010102e975000620215800140801a4d0011b0803a0dd9f4008c086ac190001848372080013d00c10080c408097d90048a882a0,
  0x34578000802789800c601aa04005e02451001040804ea10036f8806a0239c40014080100f00116c805e08008592aabf0802c05b558046e871244002a08019990604b88120080413b011f48803a08014d500a9ec800208000e50800515011091003a03834c009808007097a783c80061000025080002f11780100160801dc50104dc80c00842b51000084800605ee780018080062304408880480ffa68003c0801ff30008d0822e3e2224003c09227af00002480629edfb800780b7ae8003647b00c015408050e30172d48116086a0bb00003882ec080005907bed08018c9b4c0006c0b6ad800120800517004c2c807a28b250005227620400183a9a4c003c08009ef298d34805c0801afb0070948034104d6c0020042844006acc6c300068048700001808d7bb70000708034029bf8005c153d70028608030ef0056c480ded501380026,
  0x4bed000c87908a00042080024b0068cc802e0804b85001a408096080006b08000ef206afd00ea0555c001220804adb00043480180c101c0022262e1800261946140012c12ef800180800d3f84c05880105633e80024080142100eb8080084ab070000a080040f029fac801a5576780048d254380064080134f03a1108012b65eb4001a080c697000178800a0836f8500024c80360801c3300e748816e100008906bba480429e473800901ea03800600802aeb0700f880360806a7b010e6c80300800a8507860c801e0800a9f003ab085b2080003b17271c803608051f50008a080380800655012430803033cdd00072081dc9b000cec802a081b5c3000088801e024c8c0054080085f00a18c802a894860005a0259f400e8075fb400740cababf0000048022080ba170032d08012080bf33008b7480024bb5d80058187ab8005a08016f917d054802034cb34008e,
  0x80157d001b6c803208000bf08001a50c80510096b935fc00122ecd6000ac0802c3901f9c880cc07d9d0001408039b30013a88042440ee4005208000c701926080980824b3900097081540800527027d388006080006d080069d02916d003e080169f032200801e0800bc30089ec802a0801bef002d1080103ade500050035b10008e081374b000984810e081792d0002e880fc73098002c408004632aa548831e20000059f75cc8002a1e3b8002a2cc4340004080aa5700026480500b735c001883dcc40006995c80001e08017e90e7a6c803605199800660b587c0100080044501ed5c802a0c9258003c080010108005950194410050080143b0099e0803c32009800121dc9b4002803ad04006224d4500028080072720352080020832cef00058c801c3224dc008c4a767c0054080260500177486781b2104000608002419dd3a880580803a790014e880201633d80004,
  0x30de80022080128f00816c80020812bad003b60801681d95c004203c9900068080a27d003ce080580d2870005008001bb017390855c080298f000c18801e95f42400426001380038080040700600880040505200014ac6798004c0800bcf0061e080080800b15071470803c0802b3f004ef88178c82ab8023636952c00ea0685480070074b0800300f4a28001808007f7004c08803c8670c0001208034190042548002085efeb0000e880480802bf3054ff88006023e4c005e08015d71dd540801a0801b9d003b9c80220802cff0033a880500f7858003c0822085000590839c8446280088082e3a500022880aa0801241004ba4802808d0b89000024801e080118d0012a880381e67e8012c08000fb0800373047541001c167b3803240803e630066c0800208128ff000734801008041f3001284804e080056501b900804808002e727c81080a408b6d800223a27d40048,
  0xcc72c000803e1ec003c2fae4400f012a27c004213c538003c077270001c01a3e8005a0398f400144e34ac00463cac5000a8080011503714080720834f5500009c801801b02400180800e9b0802448006080b1f50007b08036080080500ca74805a0807d030003308096030e4c001aad3a5000ca0803e87002e2c80903e679c004208016130019c8810e04313400205b43b402dc939dfc0094080c6eb0002ac817c0800cbb0e04ec8058080094d52eedc801e0800b11017598801808149a70000d8801a0804fd90148ac803a0800cb9371c4080180800095080016f04afd100120800b8900146480360800c07007e0080ce5a094c0012023fc00070080010f021a2080906399c000380816dbd00037080de08051a10198448082080105105b65080300801d230a9fb0808008002b3374990802e491dfc014a08e2c0003808013f3003c5080465745cc000e,
  0x1eae400188d1cb4002a0802a89007ce880460800e872abc048006083c1ff0002d08012a177bc0048060cfc00200800a9f001fe48024086116900025c80240800aab0082548076080004f080028102f5e100780801231411ff0801a23686c0040080c6b300018c802008004cf0b85bc801c0813e9b00024c806614a858003617be3c00180da184005a0800125189be8838ad7000404a608000f10800175098669002e0a9a04000e0812efb0008f0801810ea60001c08000830f7f08801e08415c006c080259f03d1648104080cca30006c480340801537008bec80360801ddb01b7088030af35d800240820bbd000150801a02c474007e2bdae0001e08003fb021aac801c762d74001e080645d0006308002080015100d084806401acac000e03c53800360ba13c00c40563dc0008ab7a14006633ba98002e08367550000b4808c68afec02fa081e137000e9083be,
  0x80002f07e1f8801802a438005a7ff9bc003c088fec300009c803c0465fc00241000175032ab4802608151c3000380805a9233fc00280800bfb003564801e72b040000cc60d680086081947d00014c8022080008308000ad02d5e9402437ef900008039380001c08011151febb88014080031d080060d0055a10054747f380064080ac63000150804243bd2c008019dfe403720808a7700219881c60800acf09309c82ae08005f30037a080c0080121f2b4ba08010031a40000e080006108002bd0525c500425247a000160345e4001208565c90000308002080230900dda4802202854800b03642c8005208005fbd5b9f4801404009400ac080029500f60c80080702bc00c008002f90393ec8010081000f004efc800208003134aa910801c080125300520880fe0cae7400044dd0fc00601050240284084ef3700004481ae0800c310216308488da65a000245bc3480036,
  0xd9aa2801900800d2b0f51a880980805281000a28824622120c004c0b0de400ec0800dcd1070a4809c06958c003c091d4ed000014800408000c50bbadc8080080013967eacc80820801273008670802a08002e7080074b00669d0024080017b14751c80784769f4000e08004e1925768804c080015100de30805a080486d000384800808027b90086b48016193020000e0426f4010c080094f1ea37481680801945000d4483fe0800fd1009d6082ce0622a4004e0800133031038806208110f500200c800a08051230006f0807a0800a63004024801608168df000150808002e450001c08005f30475988020082aa2d00020880120d6b4c0010207b7c000e0800ac1122038808e08001f346d28c809008003cb01b354801e08000590800443082b61004a08007d30609f4801608003f14efa208002086732d000184800c08007eb031bf4800a0838039000150802c080266f00b138801eb6df1c01e61000061034330834e67b4fc023a328e8001cc,
  0x835087000104802206652800681234b8002e0800049080021d1c39a5039e034580006c080380b000868801008002570127f8804a12c8bc000a080014b010e608020a87960000a07b8f400c0a7127c00923231e800520800043080013d0635c5000c3beb6c001e0a37d00030084f3330002d080c208262c10000948060080613900076c80d60806caf0052208164080118d3d5ba881ea080044f01ff2c80082633e400160800049072a38c00c08295b7000390805c080bbed001318807c080003d1de800835c080582d000e0881743102e0001c1df388014c080017b00c710801c080033d06bbf8802c66f700001e3876dc0088595ddc0014606c8c00342d65f4000e08004fd631948802e08000e908c15480320814d370001188064080006d605b80813e0830c401da0b5a10001208001df41f3ac80e0085fc29000134800a0801d3f00a188803201d69c003608001330bea988078,
  0x2f275000a808005cb1130e0804e0801df518586c805808111eb004b2483e0081b9c5000d348046080d343000258801408f7a000540add46b000008800a0808aa30008dc80060acc38014a080016119691480440801fd300a32480400803b590024fc802a08030b90004f880186df428004a3e44cc000c4d6eac0088059844002c598b2c007e39447801ce9124b4023209ff7d50000188014707f000010496ce0003202dd34005e08a5400012c541ec004408054910123a48018874ebc016c08003fb0054fc80686940f4000608411670001f0808e080320900d6ec81e20af570000c0233a8007c0803cf70018c0803676095c0012033810000c78766800560aec4c00a0080010d080056500e88d00200801d7500808480520c86e8004e100003d6e3d5480500809b5100062c809a9ee33800c60800d8b003744834a4453480006,
  0xc0fc54028e08280e70002a080ec3b9cf800300808d01000cc8802a5ac514001008019ab2395ec800808000e308000ef0507ad004619a1d800180800653005c2880025ca2840036a00298001e08163c90008148016672a500018037b6000123af6a4001408160f7001f4c801208010e72b543080120807b9b00140c8066616c00003a0801d211133048164080355100073c810c0808bf7004bfc823c0801da70b55dc813601c5d803005149f8001424f820002e0e1a5c002c05958400a610000f15f0b20801e0800bcb00330c80b67ebb48007009218bb000018805608c733d00004480160542400020030400000a0abafab00000c801a1bc158010e0803f3704e58c803604c550002a2805a4001c08000430c5d548012080522700168080440800d8b0d8bd8800c0801433001360807608002dd00fa2c824802b7840064080e68d002a0c80a8085d7c000e,
  0x39e3c00f0080035508653482100282dc00a608002ab080042d0080a1002c197cc8001c10fd100050080beb500019080a208022a30100e480ca0800b3f97cc08805abdbd6c000e08059d1000e68801816f2f800b236fbdc0066080170f002bf880300800ce5535818805a13086c0084080521302c78480c60800347029b8083320807a930006ec80400494dc004e0800017ac4400800e08277d9000d3c8030083a1350001b480a0039264003e228cc801e40826d2f00060080680a579000240f7d18000c464650004049119000ea080ef9f000a2c801408008231a0dd4807c0aadbcb00000c800822e4e400161253a00024080078d04e768800c023dc00044080032b4168788004058d7000022a1a6c008a0801d7d011608803008009350d32e880540619300012299cb4017e8e1d3001020a96d1700000c83f0080001f08007450a008d00cc0ef634003c,
  0x235e8001c080045d004ec080c00800d1318a8c08030080056500c8a082061cb284000c4a2004008e01d16000fc03af6800900801069000eb8802408000fb0318c08026033dfc0030087bc7100006480cc08041150083bc80f608044fb00ccb0803431600800aa0528f4001c08005d10c6ffc8008080a3e50041fc81300b73b400263c37a0001603fd5c000208a8d870000b080300800c9d0ccad080b2080002b080006d06813d007a090c38028808004c70288988004685f2000c2044cd4002e080026b0f7380806c2c3bf801e6bbd694032c26e5bc00d66a8d98002c0801c1914a58080240a3a8c900000880040800b23002bb0804a0815f7f001d2c80820202f800140800ac102255080820810dff0001148026ba3920000a0abc840032080a837001a68805e0802185015ffc803608004a905c88080900802d490bca6080263091340208083058f0007bc802c,
  0x61d33403f608000e91ab470800e080040900920c800c13cfcc0054080644300ec84800475561c003c57ef1c0006095d0030000188008080c8110005d8802a080214f01f3cc810c020f3401b00803b9b00138c8032084f0fd0000588006080a63d000334801808312ad000194804c1e73140002272bf000280eeec00008080340100131081380803b390007408070080004f0e3be0805408010b1256fc8802028fc58001c08000df10cbc08018080023b019a70802017b570009609b96c011202f28000b00803bf5000560821c08009eb00353880d20800b6504401481b608064f700033880640807a57002010801e0804adb00d8e4805a0800751375a2080240802a2f009cd88050869df8008808012fd01189880ba080124700ce0480ea0801597077520819408127b7002ac8801e1bc12400040815fd90003b480801f1d8c006657273800120802173001234805e0499c8006001fc980188,
  0x773b8002a34772400120801afb0a83c080301199a0001808036cd007ef0804a01b6c4002e0801741000fc08014080006708000f105150900ba080025f0c9c5c817a0802f51088c90815a562d9403fc01b1a4006e1069a80010079248002c0d19b000240806cf5017b888036096484005408016cf003064800417bdc4004e0883b000666b47bc00260801c451d0768800a054bdc0068080010105c2e481660e9238003c0818da500153080840830a4f0007688026080046306715c8028cbe62c002603ea8000220800d810a0ac4800ec86ba000780e9a100006082326d0000f4804e028b5800840802803001d80805a9886dc004e445130004e08001510527ec8034062184004e7a5cb0005c05d2180096021454003007c394000408009f50694bc8014080144d004e8c80f608038d505195080300800419003e5082aa,
  0x80064d30ade0801e450ed4003c08009eb00cc4c805412aed400360822ab70009e880249e46b0005a6117d400284bad7c0018194dfc00a23e6a48005c0806ebf00ca60800c7dc66800180805beb0094588034080050b080074f004dd1004ad98a7c005e080317f04fda08330080001f08e5008044b05ac8000c08b49af000020800a05e47c001405d1fc003608abe1700006881f65c57c40012080004908000c50af459005a080cd1500014480321164b000d245c14c004208000ef01581881502b8c98000c0800871475ed080160809c4d00066c800e080020b2ce8c88084080051101ca20803a0243cc0048d3791c00660710d0002608015d70078648034116d6c02062cc77003a001b630004808003ad17e800806c04252800980d0d18003c08005150048808046087ec7700012c80200b2a9c007808051f70009bc803c1724d4000a,
  0x8001c9080036d0427f900a20800097069dd48026080202d00e88880340800191a1b5308050080080f3a8590803c08000e3033478801e0826585000064807813603c00d267e7d8006c0a0edc300001081180a7ca001fa08263030000a4800a0805383000dc880d82ca1c8002056ba98003a03a0d4005408005e70026dc800e080d32b000490802a45a0c4001c0804e350006fc803e081bf3d0009888036080686b0140d4802e08286510001e080c80354d000180800047037c6080c47663f800840f4b9002300831b470001d0805206834c00500805f5d00f8248004100002b82f89c808c02431400840bf11c014205574001140803bad06ab18803e08046cf006e14805a080668900485882324887cc01ec01d43c004a2a1a3800640800773043110800c1cfcc8000e403ba4004c621114005408051d30028d4802c0b92c69000004802408007bb002be481ae08051c101a3a081a0,
  0x37e7c007e08006a3011ae0825e080156b00430480460803469001b1880080806d93001378803a0803a3106723c801810f1c40038822e2c0030a1de140010081360700033c8024080008309845480c0083c13900015c802a88147800c808050710046a8816c08006cd0808b084565516f4002a08002b375e6d0801e0fbd9c00145299b4001e0315b000043392b8008c01f6700060080036d0163f08016685404009c0802345003d7480020a4678001e0800151080023301ce4500b461f3dc00342bb35400306decb4007a02fd88018c080132d3e7c1080dc0800943747888808668b53401240804087029b8c8026028d6800dc0802e1f0159c081b615a4640062080015d0130f0804608003df02e14c800205758000360fe824004675afc800509672c8005880e4e8014602b4ec01301bda7c000c08046250220a48036,
  0x4777000a20bc77c007811c8c400a0080038f010884801a080091d05c858800408035d5088020807ecc5bec007a0804a570007d083ac0800a8b0053e883a4065d5000fc0801dd7005c38800608086410015f480123584a8005210001d341a1a4803c0e847c002a0800c41007158801a08024df0348bc80469c6e880042021bdc005a73c7400060081d755000780800e2d2aec004201d56000121dde24002e0805e49026ee0803008041f302130080242a15d8003606855c00ec08037f7008744803608011fb002798805808004e108007f70047b9006c225480000e08003d70046fc80300f99ac0096080a9870001b880586a5a080176080565d0002ec80701d69dc001a0800a9700d9a8809a080095502fd84801ed60368001e08096a90004a48062025c4801ae080777100039c818e4c7d400034080143b002d18801a6736b400f4081bab100042c8050,
  0x800a130255b4805a095f481000018807a05a5b4003c15fa0401f802d764003a17371800503b3a3801a4080092508eca080101c1ac0000e05227c000c08000e306e87c804c08000fb2ba4e480262369f80016080022d100914801e080068308e44080480815bb9000150801208116dd0029f480a8080f5030020dc801a0c88580090050fd8000a0819cd30003e48056081ec4f0007e8805e080014b87fd14802c04042c00dc2146bc03260a2d30045c0800a3100252880280801c9901924880140807835009c2080240808b5d009c6880340237f00006093f8bf00000c80240a94f4007208010f10020e8800c0802e0d006720808c0802cad022da8800a080085d0a8174802004262c0010080006b06ae54800601ad780030081e797000198806c3c89d0008408887f500004880060818049000354806e08052c30017e0800c0800151012ef88004317580000669ce040032,
  0x8cf41f000030808a0801ec5000744802c08090fd00758c801869ceb40004084a4af0003248030392e5c00121e44b80018744d3800200811e3d004078800a290f1c0014129b8c004e01c6c0001c0800185715278803e158314000a0d5528003e08021b5025dec801c0a119c00080db66400660804ecd01631880fa56733c06920800d03009a90817812a7a0005c5e9028001208bb14005a084175b0003708040080b40d0001508096080097701b4ec80180a50540032080025100e4d0802a08000d3080013712ea95003005732c0018085ce930001ac800a080107300c5288006080ac450046a4801a01b5d800040800427d4c6d080328f932400343311ac00c0094a18500000c806c080848300b694800c0832c510000fc800201ff10000a12ce1c006804dc1400be19683000c80803ec900076082321244f400e00837c4b0000d48298,
  0x80134511dd788022082060300057c8036080984100028880425320bc000e325798001c0ffc30001e084c0210001a480149220340016080035f00ccc0804808016c30420f0801809930000de080059980d50485a2075e0002b2080113910344480763b961000180804e0b000480801a0800959637fcc802a0801093001148803008060730004d8801c08002930fdc2080660800065053d5480a2087a8810000308030080004905235080120373a4000c082152100038480120806cb3000990800208005ad004eac8016080015102fd60804408233830010b880225d80c400720281700060080285b017010801839bc400032035434007c081e9250000e4802a08036070010508026c850cc0012a7a9e0003008004c1002ec080a008001c9036f0080f2573f8c000c33f2ec014a0801021007750875a08010a300384c801e242b80004e2328cc001403aa74000c140cd4003a,
  0x85b07b00003c808a080492b0065d080146fb4280010090fb4f000048801408076f10008808040080c385005d0080f62b461c008a080003d08000ad080401009c093978006e08001c125a27c81ae0801615000ed0805c060518000c7a0ec0060c081ba2500084880be4b62ac001213093800c20b6c3c008a080004308004a903bbf1003412a428000808037c9000b6880340800f7f0102908030080244d099930802636164c00240857c370002ec80100597cc005a0806b75000258803e02f914001e08003971028b0801602ec2c000621bbc80054275850005608005cb06e29480f0046bf4001e0801391001ec8803408005cf1db200810eabf08405000801e170007f4804e453d28000a080052f00ede480f80252940090080b45b000524811a0242b0007806410001e65aff64000402e35c004208000d30661988014080281b030e808012080042772232c8042,
  0x2d8ea0000a080507100b58c8066080468b002580804401b21800602cfc3800640ad0d001d0080016f08001c901aa5100ae17770401c01296fc0048144fcc001208005d5003fc0801496d2c80012080392500c4fc8006b24fd8001c080323503477080926b70bc00a617634001b80bae30019608009eb2c2af4803c0895b7f00003c808a08001cf05eba881a60a2c0e7000014804006fc9c010808059e9020e448162098178008c04462000c60800ef9083fa4802805634c0096add978000201e5bc001e1e9848003a13cd4c000c24ca44005c722fbc00e408015c50a85cc801002b5b400360d2a80008008071d1001b8080ea08261670001fc80f616ae40030c080b2150051b881ecc30f1000a80800425008480800a0d9e54002a020478001250292c000c362fdc0020080654b0007f4804c,
  0x802903000c60802c080006d07ffb880de03595c000402fb74007e08013bb011fb8804208000350704f4804a94ed70009608004ff01415c823868f19c00140800ac10a438c801e08018d1033370808e2301b4002cc7d8e4001e0800c950154c080161c938c002a2283c0006ca17b880002080085f01bb9c807803e5cc01f2a1a950050a0800c2500d0ac800a075648000c0d0fb000060d170c002408002b3080033b01fb0d000855aedc001e0803d7500c5f0801608002830e724c80060857745000078804401c2700022080217d002c94803031ffec00f0830d9c00fe08008f9015e30813ca9f218000208019cf0917ec808208004eb032850809610b534000c0978840026031360001c08002390067988062032b1c02a408abdf7000054816208042890013c8802a1c4454006e301588000408006cd18cc60809e168fbc0042,
  0x801d69000ae080660805ed9002eec808a0800dcd01224080800a6cc0002a080cf0b00086c809696b84001200800d7941c80082bc080c1450008e8813402bba00060080254b03aa60802e02045400304e91ec005a080013308003cb055b31005c021e080030754fa8013c48d9e001da0f6aec004a08048a1032068806c080002908001c1143fc1005e03faec002408006f165e44c80544e2f4c0092080458f017c50802209ef7c002c157b44002a0800d3d1f3d80803a03495c010e030c3000a241148c002a08000e9017e98807e0800c113c3114800e04264000ba13390c01601e198c000808196f30018d4806408000b5054e0480f201de7000660b492c0048097634006a080024b0800259032fa102ba045f64022c08000b3035dfc807e1115e8000e080d1d50012ec800a0b17c8000e20fee4001e0fe7100082080094fa8cc248096,
  0x80010718c258803c085a10004210000674cba4480800250f40010080f18d00039c801a0979a47000028803c8d0a40001c46b858003c0800a810a4af0800c0801da7039918806c5b54e0009c0800c9500319881081e2a1800d20801ad700207c8018080164527ac8c800608001b70925388020080021d007f58805a08b35bd0000148004080f44500066c8008080d577001ccc80840c0424007202138003e8440730000201a6440052dc2888001e0941d6900000c80560d06a0000435641800144f3570000a0806bef0002dc800672f1b000f207592c0054080020b008dbc8024083f3c1000064806c274c240100080003d624e1c80ce08006fbb860788270081a19b00050880060606940016024ff000200807735002330802808233230004e080240b0dd8002a0800a853b81c48024080037701ccd48006087150000608003c72aab84802a08001190427b08078,
  0x296ed0002a0801e2f00107c805801be3400201eaa1400700800ec305ced481740ec79c02e208001e7013260823a02d08403540aac52f00000c80180803a51000ccc801412c674000c06f0a4002808004c1006b94805c082aaaf00041c801e0907387000010801e0800c73001634800c080122b088ec480100802bf300189c81080805c2f0092c480060804a8f005a0080080265f0002a086614000c080564d02cbcc80420802ae30b39008024025a38003c080696b01abc080061ea294001e0800373005fc8801c0800fa3007740817cd4f668017e0c5ea40062148ad80006080e17f0060d480060800083054970801c08007cf004188802002163800540974425000010800608006c5005cbc808a0810601002e3081260809023006cc482380803b5f007a94806e08004cf3ead788120080391d0016b880a289cd94007606d758003e8cf5dc00700800a5704f35c806e0800d1f0152308034,
  0x8114a70015d880142bb610005808019ab0116408156b78f34004208003a1082b90800c08003d700f22880fccb4600045008094090016e08014129d5800060800067080038b06352d001219b5f80030080016f00f7a8804e11b54400dc08004a904308c825a035b6000120431140004081d7cb0009cc802a080b4b50073e0806c080011561f3f8802008064f1006f38805408146c500026080183a1390002a080306700119c805e0800c730283e080140801c3d000bd8800a2a426c003601b3a800bc08002f5154000800c0818941000658803a0800133d386b481a6080289700456883ac01af70001a080224b14897c81060800c9105271081bc0800335009918800e08001910e7ecc8018854054002442529c009a10aaf0001e970cec0032080114507f6908012027574010808000df0387ec802e11a4e000360800059080008902909500540806e4501e2ac800e7daf10000a08004a30050048056,
  0x801795109940807808039b3032ed080340805cbf02887880900819b3d00046880360800f31002844800c0e399400b008044bd00402480ead06930000a0801f67013d048042180000dc83778802a084952300015c803c080970f008964800c08000a303d2cc803c62ccac005a0815c8b001c688102059f6400780dd3ac010a11342000421b5d1c01660800dab04359080de080522702516481520800049080038b0cee9100700380700030080933d00273080200b737000d6080329f0041f480de0800c8903ec888002080074b82877c801002c7e4008cca120c00348b007400080800bdd41a91c82ac0802135006a1c813e08182cf0008c0801e82eca40096231a18001608005d100b064803008073f3000d5c803e044230013e0ea70400a0080370703d7ac808411654401822ea45800540804fbb026c20801c082060f000168805c080cf370005b080126867440040a5ee44005a,
  0x2bec800e20818d5b000d74807e08100fd00145880540800493178080800c0232f8003e4de31c00b208003c701a748801206d1040002938aa000227b7af4001e080655300126080360a2ce4004807bc3c002a080008901b510801201b1d40054b8d1cc010408003a9059384802208005d1012f788150208218002608031c3055864807608005513faf20803208b48400a808000df1ca46480460803e57002220801a08002e7080058f00662d00e402036c000a1ef51000c80803b9f01f9408016186d8c00140801ec5000f1c802e0800b57004bf082de080a5290015ac83e4080074f216434803c7dc51c0034040fd4003e080051b1d51908040081a5a5000150800c0801d350c2268801408002bd0800355009971004e08007510071bc8016080c0650006188054080013d7f3e0080120806371000c9c80845514e400fe08c63dd00005880240800b5d002810803008021f503adb080460800fa1017c048032,
  0x25428004e049f7400124369f8006c08001330147c080381ba0f0003a096cb40012080010f0e19d880140543d0005401b2f8000a77c274003008089fb00138c8030d5c474001e080028d08003f50064c9005a08c8c7500003c80020802b990009a080968d6a04036c027c4401e60805e2100085080a802c30003d20800af160109480549dd3a4001208edf73000010801c47b5a8000c08005c9a338c0801e0817153000a5c807401cf2400160b5b30001e080034704077c802a1a4060001208000f1018f9c80300491dc0006130a700030081e8b9000f30801208008050f97a480a808018eb06702c804a0b0e935000008822e08008dd0033a48012033148005e05063400120809ef5008ef8800c041e5000080339a000160807a9300404480241b12fc003c083acf300008480188b2ad4001412781c00163fc8d00044,
  0x801003178fd4800e5a2408001e113ccc000c08009a3004f3c800a08009ad0035d0801e0868a400320806a69001070845c077d08001c08002a507b240802408007c30059e8804a080033d004a8c8016080022d0db498800c080021d00c4208024080132d00ed7880fc08018c102e4a080844f65a8038a0800cf711175c80b008045ad00047c80123b21c000880801a4d0f435080020801d7d04def48004080068531845c80260a1f48006a07e0b4003c0811f2d00098480200901015000014801e080008304d530800408008e9385368800808006f701658880280807663008bf880f8080a5e9000208809a158b2c00060800ed10043f8807a0eacec0034082a3fd000414804e0800dd302bb0080080252b0002a0803fbf000934817a06ace8010e63a9ac02640804e5f009464836c080039710d3b4814a08001397d9ab8802894d628002a03a854002c08008db001a5c801008319a500021c801e01e0000054,
  0x85f78900004480c60801139065ea0804008021fb0028208014080c39d0074a88036217e7c00ba042638004208002ab008e94804e081a70d000158805408003a134f810802a380c9c00bec9ee800102080266500737480d4243c8c00b8133104006608019a9002c88814c01b2000154180e8801a608c37a500005c836a0800061080055103ddb9000608001afac3efc801a081c339000a28801e08b67610000148034103a64002607bea800400800043058a588018026ec80002070454001210ad7000060802cdb00988c801e0803b1b00e5e880b2080064933a1f48012080006503a3e08084373f08021e719b6c0330082bd87000514800c08196f700025480280801e2f004e9c80021be5f00024099ef8007c080028d0844b0801801cce000a208006b90029048018075bdc000e080030542a7f080240815cb50000f880280cc798001a0800c8300350c80520801c99000ae08006,
  0x800a67062b4c819c0801f39132654812808006ad0154cc818a080151f0e6bc88132019e84006008036ad00419480cc080003b08004c105c035004208006b9002ec880140830b210001a0804605f46c001408041770207ac804608002590062a08014474da8005437ea3000100801f4b01fa70809208001f705a2e4802a198dd8008a07b12400dc05c1fc0174055ecc02dc02c0f4000e13b43000780800481b66500800c0c70d80004080028106dfe080387dacd00018080fbc5002b4080180800683004370800608265990006dc8054134a7c000608004cf0315708018082ef03000560803c081b331000b388006203eac002e080023306b940811609a5dc0282080003b080006750ad710070080729b000390802008010910064d080300803e1d015190806a093901500000c80de359d00008a0800d0307428c800c07568400020802e03008bf0801c081bd93000ca8805c1527e00058080037723ea108002,
  0x8056f30002b88032080be5d00019c800608011fb00278880040800985028890801208000a7078f24805c080133737b3d48010563664000c0355a400aa0800871003a7880fc080380b03e8d0803602d70c00426f3dc002a60800347012bd480a608089ff00b4a8802408088f30008a0801a0816ed90001548016080149f03d38080b001db60002e080010108187c8024080005908004d50312550054080abb900cb64802c080217d0ba7c4817e212280017c35b94802e8020318002437429000220801115001f8c80602059a4004e08005bf0bba1080200800241028910802808004bd0189c0804a18b2c4000a080155f008e68802608012c10fc15480160805d6d009120800639f9cc005c080259701570480465c8a70005c080028d424bf881f218f76c019611cb98001a7d032c001008004a33bf8bc80300801279004ecc801a0bf020001c080a6c9002388801e2a02640024080213501065c8020,
  0x22128001400d070000160802803000c548056080015100fd8880ba080024104462c8150080220f09abdc819c08057070011348038080a6ab003f04801008244f70000848030050bec004e1194f0008a08005570d590c819a030e780348098ba800600805d950035688022b3e464005660e51800060800a81003f5c80540367e40004097c1f100000c80ba080007f055698c036047a84003605cac000200890611000080804208013bb24da74803c0805197001694802208001f70606c0802408013ed00aed880302d7ab80048081ce19000348800c080566b014010806008004c70800727004c5101f404acf80034647b2007620802405011e2c805408001cd080067900fbc5001219797000060804e3d014ae4800680a948000e09713c00542b8124005a08032c904cb4080944d15e8002a530f1c001e0800bcb05947880085070080018c698980004080006708001a3075241009c,
  0x8151c0006859968000804f148000c041780005a080024105f564807608005150121e08038cce270008a8e729c0066020a7000060437ec001c18e274012cbf92a4008c08d8aed00007482f2080050b0c1e188050083b0cb000098803c080025703df60805a0802c35002b1c80760c51c0003c0800119420018827e08001b102194c806408050b700060c8036080a469009e5880203d4038003008014e70d53f8804c0800ae7006a20811a08001330800337025045011a0802c170b323880da08cad15000014802208018eb06c900800808057610008b08006804d240018089c7850000ec80280e357400bc080191b00eca481380949ac7000034831c0845e7d000234800e0817d8008408038a702ef60801c0800a1f230e6880b608a959d00002c800a0a53a8006c46f77000f8087d1850000a0805a0802d1d04fb6480c0087044001c080076d039bac801e080008902cad880124e0fb4002a,
  0x80052910823480420801163097e18809003139800b0080036d12e678820408009ef00290085c4080010f08001df0f23c9006c8303e000400800577013f20806c06d5d80026056f8400160801471173130803c710a48001408340bd000050806c01c3580010081fff70000a8801a0801de100a834801e080898100eb2880040802ddf003e4080b406d9f800080800cb300a97880b28325840018080025f00d884801208005f3030db0804408017c900179880341edaa000420803eb90272ac802008001851a3024809a135b58003005bc38009208048b900c2d4804c3d4c7c005a080052f123f48800e08534b300010c803408006c5003c3c800c02e0440254081d9ff0001248070080055d027ccc826606ef38021c0801d95002f90807e0957829000014801608002cf0086b880203b22f800b8080570100031880020800a7f318bfc803425bec4000c08005990027b48030048cb400bab19d8001e6,
  0x6ace9c00b0080b5df00a9248076080021d10f4888162080070901acdc80440b19a4005808007ed002d84801a4e1918006c0800397094f60802e0800b15424cec806608125e7002e688032b1704c000408011f539fe3480360800025080011563f1e1003e08008f900314c80a205986000c00800cc700692081b60800c5f29105c81d2039510001808002e3034560803c0840a230000d880842c8ce002f6084644d000094801208345001660743ac005c39e1440040080d78300033c80120a5eb8007802b878003e249b14007219b2d80024080092b0061708028046680008008000c102308080780935900016080112701c08c80121b3fc0000228f34c00240801835004114800a0800335167e20801208001250569ac80fe0806415001940801c2bedc800c0979f6800b0956ae8001805b0580078632c1800300803b8103bfd88004d98a20008a,
  0xb97d0003a08018fd008b2c8006080004705df9080680863600160080c75700096083b6180001754d594801208005037d33b0800445e6e800380522b800280801393294a98803c080007105f85080a20803f8b04f0ec80c671ab40002408034d3024ee880a808008ef01f5d88008080003d05ac58801e02a314001608003cb29ec5081680705600192080015b11ed94801a080025f12aa488018080169703785880d208022030015c4809012b65c001815ed740060082d9a900046c801e17d36802dc08039230162b081da0800e8f18b9fc80243fae9400480802e0100259c802e01b228001e08011a14181f480600800565080694802c080022d01e8e480404c87140008023654001c0811b21001cec802401de1400b41a48040392d0ad0800184e40d800be0800f590097bc803e072490001089a210005447779800180805435001968804a06343c01d8,
  0x801d350228bc82aa08024fb015528803c080026908005a7010891000c08005cf350a78803670d1fc006e0808c8900f85081000807ef70067b080268b839400ba03ecf00054080214100b0f880ee083683b0001a480ae02bdd002d6080f6cb0018248048084b7750000e48044023f3c0018cf6efc001808117370034b480100800a850037d4801a08001f7050848802a5ba7c4004829e57400902163dc006a0a446000386b9db000760801e6d06a3a483ba08f8407000030803e02d7cc000408906610000fc801a1cd918002804f0f800380801073006bf880220800b511e0b4c802c08127c900061480486f4dfc0046080007f08000c74a286100a40800c6106c7b880ee0b0f9403800803e0500097c801601dd30002c800bb80004081afcf001170803816a480001e081da61001024805e047bc800020800bdd0066bc80400810ff70025a4802c26b25c005208001af014e38808c,
  0xaa676800420526e40060cd2db4001c0801e07014a6c802a0807ced006c4880800808cc5003568802ec12cfc010808005f3129b9481da081d2d90004f8800817bfd80072152b64003c1ae37c007e08167b30000a0801208013190013b48018019f9c001c47b56c008074adcc00364e7498000c08a2b0001e0247cc00040abbc400200863a85000104801e0800f532bf7f080046e7e28024008006a3034d2880320927a0300001480161d1d68002603fa84001808006a10555d484540803cbf00579c814c08006d328ca74803a0800427080076d0040c9000208008e11767ac808a6111500010080046300ae908098034b20005808046c902001080b0080c4cf000970802440a5d800481603b8001208005099f41ec8022353d3000180800083080043f01ff21000e645874002a214d300022080116f0fe82c800c1df574007808021fb0015cc8014,
  0x1c4ac002c08077f90002d4802802964c000208000670bd1a080400800829002a608030081210f000900805c0804c21003578801c0ace30000808000ef064a00800402a258002408019b1007710809808052ff00f0808340080001f9c4e00808a034af4001a06d6e800160800fa75b4d8480c80980005000014802a199b08000608019990019ac80a20802fa5053b888004061dd000e01c6f9000045f5968000203f6f40060080ce47000bcc80400801c81001adc80080803161000f4c802408001e7014cd48070080b3e30001a48020080020b080024b03a185024a080112700112882480800c950012b88048080a175000658807e0800fd9065f548022095306100001880120800611031f448084080096b002c7c80e49c8514002408008bf4e2c048002120fe8007808000d3080026b07bc29018a0443640144080877f00c5dc8038647504010c080119b01461c8002080152b099280801c1a5128001e0800a310019d4810a,
  0x80013900bbe0802c024ad8000c439b70002808002a1009ae0804415e40800580800283038298802c375fb0018611762c02b80801e95014dd4801603ad5800f208006ad1c32bc82520800071080031303c76100160800b570094d481a6645bc8007614330400300806227000324809088362c004291c7e8000e24f1f4003c192074005208000b5080064d036c010012c286bc00120d2078008653d814001cc5508c000c08017e904839c801a059f380030081110b0005d8807c0802b270011108026c26e9c00760800035080008907fbd9002419b03000f00768f00024210408000c08aa89900009080062151cc00180818365001f8c803008105bb00029480122cbe90007a106cc401264ee390000408032c902af78834a96a924000a029d60002c0805d65000728805e34ec2400360241e000240801565000b588006,
  0x800829044dcc808008067510006648180ca07bc004c0804a8f024abc800c080011b0ded1480e4080bb69004ee480140802a4f04787c802a080016100c0f8806408003b36bf0d0811a080e7d7000a2c800286aef800420738d401c631cea80164080277301888082ce0254dc00200805f6500067c8016a9c2180014083989f000130804208001af04ace4800608091bb0043c080285b19100006080008908000e9042aa5003008009e30031d482f013ba3c0054080594d008a8c8010080031d0966cc80021221f80010bd619800380800647560828816608000970760bc8020080012504e9dc8028221a6c00444c4f7400520800d212f5ec0805a1c928400da6ee0e8001c080058101086083de0800c8924ed84803201b58000220a4d0c003c062acc001e0982b2500001880b0080057700507880120806be100919c8040084d86300018c804806762c008c96a5ec00240800ae517abec803a,
  0x8051f5000334802808004430ae3e480200802ba300343c8042030e38001608cc24100003c801405dfd401f802436402da0be62001b808005cf00559082c2080078b00486c800c5eb77400140800a9300232c802e8a4890011a08003770457a4800c08071ad00cd448012080010703f2a0801e08156d7000474800202ebe0006408048070078a88026144fec000c508d3c004c0844bc30002ac801808061c900048c8056044b4000880a8e700014081b865000da88108080166d01919881b4810b70012008000b505bf50822408014bd005578803c080028d0c15708028080007f080015b070bc100d40800805003ce88082092d3c009cc12264001e081489f0007e0809608004ff018654802c060e24002abe80f800c40800115087b4081040b385800d640632c002c0807a5f0031dc80a077549400c2080a2d7003fd081506757100064c25c9800142ae42000ca,
  0xad9440070a721f400200805179001a74800a09156000680fbed000100802f05003db080aa087dc5100010c801c08003a90567cc829c080026500e61483f4080158f000b648168080025f0164c4800c6f09e4005479db5c0018155394000c29b1c400da0800a85ca4a988010080061100964880380804be9002a388012bd5d5c002467cc9c0066031b50007208016cf01760c801e5f9ff000280807897002700801401f2c800781a2e88004c0dd3100014080014b0275d8807212a684001e0279f80042078a64002a080118100169080d00800e271c8810804a05cfcc03660802eeb01d1b082c20860c2300003c81b008002c5017ae48008090ed3d000014803a1e5b98007808013f903b2f8802a0800b230025bc8048080016f00fe348060080042d2ea814808c01c1a4001e08099fb0024a0801e020804002208002392f1960805620e24c0084,
  0x6d35400120800a8109d0a8805a0713540018080544100bd44805808027b30b574c804201e720000202029c002a05ebb800100802a97004518802c080292106b8d080422d9784000a080002b328ff8801408005cb0373308016084e1c100012c80540803c4f00177c80500800565139694812608f7bbf000010802e16c0a4013e080033b056da8818224046c02a0217a14017a0800071080028d03758100ea01f984004c0803fad00bfac803808002b300e26c800a080193301bc9080320800e2701a894802808085e100f96c8014058dd400462365f8006c08017bf00c510804e0a7a6c0048b49774001208000a7080017b2de10100f8086fcaf00013080c011017001ea1d4354020008300770003c4812a203b68001208003372de52c80420805b97004d408050080658f01c5e0805801b0f001ac080063d0076e88022044d6c004a08000fbce624080ae080f4c300173c80a00b8a640008,
  0x88dc38002e080303b08f5a4800e14c9000094351b28011a1df4e4002a0803c6b0013508410080019900bed0807c3c00d80020021598000a0487ec00840800a7b0027cc80622b26b800280805f4701114880a2080a057001c2c80b0086a18d0000ac805a0800af1099a9080d2080da5f005aec83720800ae764cd7880220800a3d6ab5ac801808045e3000984800c531eac000e08382ab0005c0801e637c4c004c080159705d804804a046fd800a80803fd3022208803c0801b9d14d050801c6a0338008408564bf000030805a2724fc03fc085aa9f00006c81d4082043d0000b4800c190ddc000608001cd080025900c9a9002a3226d400300801b410bbcbc801e01cc0800023ce6b400280800a758ede74803e57d408004c0805ed900c0008002080023351e474806c0800c0701ef7c80063773a80010034ff800680c45f8015444f280031447e478001e,
  0x87eeed00006c809e0364d0024636350c011e0804ea1001518820608335e10001b481e0086a940298b8d21400060800eb70413408020096c80007c0801b251ff578801a080005908001d339d2bd001206fbb0000c0884f730001188022097b01300000c80180ef8a4002008030d1002954803098cb9c004c08033ad001d7c8006080011900ea60808404ee88001e030384000c155c1c000e165ef8001007ec18001a20bd2c001208049ab0454d0819208009a9001edc81a402795c02080fb0f40152081dd590000b0805e097ea8d00002480260896480040080006d3800e880da08000ad05ea1481d208013192a4a10804204628400301454ac006c080aaef007c74801208023ad038eb08032084b26f00032c800c17758c0036118fa80010551fb800361e89ac002403d11c00c20802b13001bb08028100001d1e3000803c08009f5001e488008,
  0x32cf8001608003d707398c8066087120016e0800a991cd3c482a208001d300bf008060080983b002440828208015111233ac809470551c009e085dcad00003880100801073291e8880320c564bd000004802e481908003c0e6280003008007730269a0800ec916cc0006080a279000218800a37ad2400240815e9f000204806c42509400ba0b41b000180835077000060800808000ad2235d08030080398301381080420b371400820802ec10007c8804a080713300088c8046302dd805f60875745000034836c0800a9f00ae74803a08000df01b870801ac857cc00060826b7500055080180802ecd044ce0800a080004905154c80aa08004432f6648803a08037f300ccb4801e038cb8002608ccbbd00008c803a100001fc1f7e8800e9a32d4000a0800d2100dc9880240820a5b000450803e08006d900510480722207f0008a38695c00520bc4180042081354d00111c800e426c080046,
  0x344f0003408006bb00769880a4025180001208152b70034ac80580801855000b7c809007259400f808000e50b410c801008005770181bc8078abbd9c002a0c8d480080083680900005880e2303da4006e080204d00fbd8804eaa18fc024a080016f08003fd00adb90048026d18000c08033a300d2c0801e08033eb0081cc8024068094001a0800a610472a8803c9507d000100800a6300e1f0803e0801c8b02a2b482d005087c03d0d5f894000c0803aa901863c800e0818e1d0005808004098b38003c08075b900030080020801a03003d04806605279000420bf264001608001cf058980800c08ad5c1000018806208008dd02a56c800c08002091fe7b480300800e57006824807c08004e10a0d7c804416a46400a0677de400320a6a08004608009ef0882ccc01a0801ab1002ba88004080020b07a640823c0800ddb79f508802e359a6c002604846000480822a05000f50803c,
  0x8004430057d8801ab59984001e08005931759e8803a080bc41001a34802a0801241047ee08360080049d0046e0801a0bf71c5000004801ea4a610005a080486d025e14803c0d33ac000408007eb00212480200857b4b00017c800c0800cb9002b54800a081f30003c080065b1ec7c880420e673c00560824d3100018880180803121000aa880060854ead00022c801008001f302b05c800894a0cc0048080539f00b1bc805208047a500d96880c808002f900ae98808e50ac0c00680802be700203c801e124510021408042050128b8806e0800101088fcc821c0eae84032e08012df03313880ce0802047000ab4800c0e617400101382ac003608001b7101b38804208000a30369b4801e080028702b7e8803c0800167124140800c103d58000e547754000409f66c005608022630028b8801c2ee0600008199790001808003050375e0804c080052f21eb98813e210d7401461527400108,
  0x6ed30c003c08004c11147ec803e3d0a38002e019e2400020265a80118090c78000608096d10013d4801e34a43000680804fb7000e8080c0080089f2b4900801008000e901f4a08008080325d02eb70806a6d5d5c01820807f5b000cf8819e060584043e08029a7027ec082885614f0001808009ad0310008052056e5c002c0805d4701f73c80105f96f4002408001331382c4803c0800905057e04802682adb8001608006c5bbe6e48002315ea800520800d8b06be1480300809e4700048c803c88f134007a0f18b80004069e70003c2ce1e800a21be70c00da08000ef03de408108080346d0016f080700552f0000601e7bc0086169a7800cc080337300b3e0800406b208003c0814a17000420801a266a9400be0e58f0001e04c44c061e080ada1004c9880320d97bc000408074a700108c800e0804bb5000710804c,
  0x870e650001ec802ccbb15c00468e9cf80054082a24b0001808078080030108003f1020bb100440800683bc4a5881660997d0d00000c83d4080152900d99c8016080092f009a38800e19a344009008633e500002c80100e35d400900801e17003114807202116800060807105006264801a4f82f8008808001d300a2a8803c08021b501b6c0801208001bb08005bf0096e5009608004b1005250800c021d68001e08c385d00003c805008126530000dc806608012531c1a50804e080b27b0005b4807208040f901d9308010080763301905080664e9a2c004e02bcc8002a07818c001407dedc003a087606900016880500800c11163e88804808009f70022e880b20800c732cd42c8620080017b2730dc824a633c30004e0a1c4bd00000c80200f00a4009c39a724000c0806139019bec8070593ff4012608001f387a908801801c6f80008161e5800480805585001a38802a01ac9c00180b8b440004,
  0x971f4006e26668000700801613002b20833208002a5211a3c8106045510015e0800a13049cb480a80802d6104b8ec808e0b1eb80026175424002e01aa60000e08010a5000fac800c05ae240096083e00010c08f1343000018800e01bd1c005208d46d100004880500fe348000408010a300c48080240800d552ad038802c01de600052081089d00012c811a08004ff00613880c008046b102f0e8805408022bd001aa0811a080013918c8c4800207b008002a08077ad00055484244e94bc016ed6e750000203d124000c37c12c00420802231002530800a1b88d400140800fa300d3cc807203e2d0004c7078080014080010f08002650203f1000c337da8001e30c3ec003c080076100821c8100093357700000c8068471e9c00104a420400720800de5011610801a0803533000f948042080fc95005518816e2a8f140054087354900004c8064,
  0x19b6f800188cd0c8007222edc400341a93ac002c381434013c08012b5000fb480d404832c0178516bc40114080092f0e886c80620617f801425eb78c001a138b2000d2160a4401f608569810001b080ba1e72e400ae08277210002408012113ab4000e0801c8d0078808040080f653002100804a0800dbd06efec800a08000c1080033d042eb9005008ea48000c0800c0b62ee20801c020fb8007a3fbf1400ae080077300e828800c08094a5009b00818608003ad080051500588502f20803635009c30801808005d50094e0804a0813e0d000e8c80fa028ae80048081f6250008888062088d29b00001c80880a8d5c00320802c410241908042024d3401c608024dd001980820a20259c00180320ac0006080016701d010801208ce6ff000024808c080105103b914801840d6bc000c08002bd0262f4807208000d303051880820f89640056170218005e,
  0x38068012c080a20001e0806e1700ff64804808000f1078214801008026530244bc805a03924001800800829323040800208016250699d4803601efd00016080221b11f2ec804a1a645000c40244c8000221fae40094080152902b41c81a6080007f7d58d0850a1352ec001c0800029220ca4800e080118d024c388018080069d046be8813c5b4e800014080c911001e98801e0811b2d000634801c453b1c004e08081310008e880260bfe9400726cd6e8000c082504f0008008010080103f00d7a080a80810c81000210809c081fa5d000408807e0801b4f0021fc800e08162a90022408022cb8764007e080040925b90080bc0801997000c88828605d024016a0800e272fa3c880760896b5f00006c81fe080c2890009c0808c083d70f000058824a0834dad00078c80120d0650003e08dd8400300813b8f001bec810c4bea9c000c08013bb0019d480022a262000183f22900084,
  0x800f0d002100808a08000e9080063d01683d005a1f3128002c09c2e0004e080017f2a8fa4800c8367040042023668001c08002690324f08050066250001e299684001e3a4b1800a0250cf800982f03c80564638da0009a07d124001a08000e901c6d8800a0b106c000e045398007e0804c7f000b2c80cc08012b9002924812a080076d037560814a127f74001a255f98000a037cec002008048e50293ec8036080a3e1000968801e0800355005c54801c08551f5000084801a080bef9000310803c08006499f9628800a0802f6f000f6c803c035e7400866c3b60004662edc40056080058100ccf88100080010d08001f701f66905b81890a8003e140e24000c0b666c0048080c0ef000d4c802808009430ade8c80120e93a0002a0403ec0008080038b166c1c80060803b11000670807e0c4714003662dfe80010080d1b10019088038,
  0x80a0db00281c811e080014b04afb880b4080009d8dff6080fc0343c8012070c6f801ce0c5094002c0829f110003c48010da2bcc004a089d40007c080045d01f81880180800337084d68808c3eaa0000240658e800180802f270043e88042023354003c080085f001f8480180806c5901819c801c0f272400441398bc0066080007f1303308090080651101abf0801008001cf017f7080e00805ba3002410810008001eb09c9f083c0ce8fb000260802c0f001e4c808408004a3005c44801291b908000a080166f00b8d4801a08007130025908018830aa00028080038f0256b080385093e00004080010d101c58804a08c83a10000948006743048003c08001fd083380807008009ad0862e0808633c8e402e008000f108154c802a0800acf0733808014080ce7b005218801e204d3400b4770234009c1018e4000408006df04d1248098086f2ef000134814e0802ddf0170b88054,
  0x80276b035894800401b5c40020180000708000673147dd003a0848cbb0000d8804a080061100cb74803080733400360ce7b8003c080010702dbf0805e0c8634006686da08006c080043f007470816808004bd34d5e0810a76d86c009008005c92b5b5c80acad6cf40014080543b000d84805e08004eb190350801837a9400066dd1f6c000206e53000fc9e5798009c080f925000dc0801c0a6458065008009770382a88180080bc990078588022080187d000f54803013b5dc002a08026c304dcd0801208009ef00a1048030081681300017480660adca0000c080010d080079f017029002608032cf00242c8016080118d0092108198080013303fa20805c025f7800a008017e1000af880084c655800180785f8001c081012d005d9080324d35c40006080d951000580801e0809805000194802a0800e2f06b21080a8080a1ed0021a0811e08001af04fdf481fa034c10000c2e5178014a,
  0x80654b0003a8801e3d9b6c001a9ef04800640800101080013d1b9cc10018133a70006001b7b0001208003dfda2af4806001a514008a69fdf8000c080032900e7c0805a0804d9b00069c830008085a3003cfc84d4036b9400ba0b9d30003204961c00100803923008f34814c107d6400120608b0000c08029c30005f8804c0226800006ce26bc001a0800259888c4080963781c4001874620c0054083203b0004ac800c080d6bd00053c80520804159008b80801208003d109656480120800115073db8805a16d1fc00c2a88c000006085781d00002c802a08000b34002e080780da57002583c0a0003e8042f90004e6e97fc003c0c5dcc00480800551015e648002084e0c1000088802a0313cc0042061df0001881aa800010080028300c4e0809882559000780800509010b4080581e00f00090080478903a53080e6,
  0x80496300043c80062a449800640802519052470809c080004304e438801e45233400180910ecd000054803608243f5000300800c08037f3020a4880380801625009bc88058080089f023508802c075cd004ce33c5bc05b0084cc55000054802c089c44002808038d501250480380800b57049b64800651355000120849cf90001648016081895500090080542ba5680002043b34000413314c001408003df008dec801e01e23800101c3158003c0e2ef0000e26dcc40076080bb2d000138800874e52800ac0802c93006ba080660829e21000414801409434c00c4080048b0a995c83a40800043080010d11f00d02e008011270037a481460b2850002e13b03c0062081abe500043081320800883051934806ca38e9c006c1b46940018080035918778c803c9f655c00061634d8001e0802abb05468c800a97b198001802ffb8007408017cb0287808004,
  0x2754fc0078080016769fc6c8020d30e040078080548f00aafc800ccebafc005e18612001dc081da0d000088827008004fd014dc883ae0800e09652304800403b544003cca8a2c00089c9fc40010080009708000e332253d00360811bc30001b0805a126fcc003e08003f5cdf12080120800f95002c84805a9b48980012080222501507c80640533040012082529b00109880600804969005b38801808cb44f000018805008005994cb188800a0807b170002dc800c080b0fb0001a4803c18dcec00080800af3012adc801e118738004208b3b93000034802e01e25800de080c9cb000bdc807e080021d1c46a083082c063000f00801073004870823a0800c5b001dfc813cc41d3c0002080230900b9c0803008000350564a080167da3e4008c0800e3b50722c801608010c1004d10802408001b72ca498802694373c005e136860002ad0de7400420800b5d828c78803207f36400c0,
  0x8000c107b9f0804408e91490000288030036d78008e0800b0301c05c80c00d6fa4018cda92a400140800eb11f681c86be4d6af0002c02ca68004c96a980002ca6f1c8000c08005ab006950806407a328000e0b9714001008000a308000d301b2c5001e89ab70000807dd40000608196ed00094481142a4b1c001e029b3000120807a27013cb4803608005bf1a2b40803c04b8c801960800b1500af74802408049e7000984808a08002bd0d9140803c4be20806740811461002b6080b806de30005c5c5328003624247400300802a550007648060db202400280340a4000c0809557001af480500800a75c4ff7c804e0c0758001e0800e870032cc801808008db18a544803a08000490a02a8806c080155f04b75080a20803b3900ab54804403502400101922f400082457940030105f7c0046080019101c45880960abc0c00b4,
  0x80096b00c048801e0880bc00480800b47801d44807808023dd0058d4805c080222100081480ac03d9bc00ae080385f02c67083423f828c03f0080cf89000f3c80501686a4001284acb8001605a7bc002608008bf0065f0807208150f10002cc8046080b62900042080de1b7224008c0c359c0036080118d092960804008001c17ca4608014080089f0dcda8804808003ad00711880180a0c8800060ade04001e0800d130050b0800689a4f4004820c764001008064ab00039c80144e2ee4000a0800565004d28802c28b9e004ba0807fcf002f64802a3411a8035608008bd18341c806608032f30015e0800a10000c506cf0c809e08003d1080065b0042110018080e68f0003a0801c08016e5013d58804a08084050004b4802831a4b4003c5061fc0044080078b03da3c802e5e0398007a080055101942480a00843c4900003c80200800fb300dc34800608133010003288052059844002a,
  0x80cee70001ac812008001cf04faa480ba2a81e800be0a2a14005408038a700a56c806208001610e182081660807c37001314803208039cd070db08028080c9eb001020803c08000bf015c78c0180a19e800420818a3f00033c80060801877004ae880720800c412a6954800e080099b167e288052081116d0001d4801e08002e30098e88006080260b0416f48050068ca403ae08001bb036e0080c4129fd80006080001f0aad54801e0314d001ca08081c7004f7c80f608fcca300001082d605146c005e777318000c080011b1709d0802009db10000c08023f3000d28802e0859b8d0000b4800c18a044001a081833d0000b0807e0857f250000bc802202b4700050350b900034080051110240880180f89e800389f2d880016969714004408195850000dc808208003ad0046508054a096f8002408008f5019e608018080106900b49080360804ee900057c800208000ad751700805206d9440042,
  0x79fe80060082e5a30000988006663eec000c0c3bb5700000480100d598400360800175016cf880600767e800b405bb900054113298004803f348008016ea4800160831cd5000144803c080033742d80c804a025f60001e0800191ab2dac8042a827e0008a7f6784006008001bb34397c819e08fb30004e67c244007c717324001408148c300095c804c0b258400020804f81003f688334170d3000440482d803d230be1c00b45b3a84000608001cf080025100c4310024ae44f800d6150564001e080013701008080120800829006b0480780800b291ced44803e32ea900064071b0800540800a49022f808056080181d001ef48004080bb090001ec803618fc6000120801583003ad48036080010701f4708054082571b000558803e080013d034184800a0801d71006108833e02a40400b80802bf9002c1c8116080048100388080a2,
  0x800b8d4a9cb48054023e5400964dead801c60812c49000114823008015c100266c808208023510156d8803e93515c00520208980030052d28002c08001f73062b0805405d89800ca049f5c001e08006113b97788036ba3174002c2ad59400849f32ec004e08004e11d645081cc12871801880801843007cd880c026867800281ff548009c055d40007405aa4803a008004431e45a88062d5cab4002208001011481d080060297fc00a8083686b000114803e455e480048290d0800160293dc001277212800262fc4ac003408045550006fc803008026dd01101c807a09f9d7100001080469f81e400440803dcf00079480ae44e7e00036081140b00052481561e75f8001608008f5107b5c8020c71b3c001e0800dfd7539a080547c4168007ca77f00019893a530023a02763c02ba,
  0x8007d3002844800608000679dba208018080008335631080ae0803749006ffc810410000975db51c80540807159012cac80ee0800df31b56e8812c08001a34805d0815c3975180002080025f006d9c80b4080060d192814806c08002b30bd7c48082082e0ed0003308054080018d00dba8802a080e9330011ac801a080189b13ad8080580381f0015e967244014e040b1800480801d09020cb88014080141b036340800608032d1006acc8018080051717f374800a0323d0002c088aad30000b8809a08039e5009d5c8084080672700674480060800be119c5308078080110b2923e080860808981000c34810e0802c0f04a4c882e20cbfa51000004823227f990003808014710038e0803008001670edf40801808010af08a0d080106e78d00006080068302afb4806c0304a40146081b9910004008046080118101362c80c00a4a9c00123f76b000181851600044030278000a080001f08000b520934d002a080047f00e070805a2f1f3c0008,
  0x35b4c003a2a1e6000360800665574e5480420813f6100015080140800557a91998803408000974b81608066080364d00e2d480383134bc002824e9f400960666a80162dde07400b0081a4a7000bbc809c08b181500001c80540f55cc00520ca800003607a6c40054080050b2ee75c805680ce40001205a044001608062a5000b708056753a64000ca699fc00469ca2600020080d03d004fa080540801633001618804898357800580814dc7001f98805a08003132989bc8078c2790c0042716430006008048130127508036080006b08000c10d5cfd03020801709019d60804c625ae8007a2e981c0010080319904bf548002683210001e0a3ad4004008000b3080062f01ed2d00380801cf90047a4810c086109d00006c804a08020c3004e58809408027c1034170803e080263b00b44c810e08009ef94046881c0080c3710008e8802c08008717a140081da02fcbc0010,
  0xb9ec38009c0801945004b30825a1ff2d40078cb1e8400a0634b24001815e13c0032771b48000a081870700009c80081dc5940070ca2b7c00e60e89d8021c0800d0101b97080300800443008b70802e08001a50c243c80540b9b14001e076470000624ddac000608055670037f8802c0801fe70009e080ca08002cf113a3c806c08001cf08ac6c80420807bef012330800808167d7000220810c1190b80264080083306048082000e398000c608002331ce964802e080016f011da8801e080431f000f24800202e74800960803707001c34801608008f9002400802608013d92becec809406b6640050212bdc022214a788017a50780c003a080006b0b70c08032080afcf000f64803408031030025d4800c55842c002c048e24000447d96c000c1994c4007804cc8c00322fff90013e0800eb7085634830409fb9401dc,
  0x8005bf0954b480320805f57000d9080b80801645001020804a0cb940d000004804e0800d0f020ad08046080127d0ced24808a0800a99004e90801e08005570efe148092387050002e08094c3000564803c081b2a500189c801e08018f501d6a0803608000710800223022add01b2080069d144370803615af4c009c029954008208018b901075883d479304001440393b80156080671f0027bc809c080049304306c8058080986b000d8c800608082b50019088006023b2c00323c3b3800040801529025920801808004c10ec610805408000e3b41218807808010934abae88048494dd8008a080016f080035f02069501340810b5f003f34800a0800a85043788806e09100f900001480400800be103d9a4801408009430af8f4805808016330048b48062babe4000d00801cb7003720803e080062f1fed34812c083aadb00062c821608016db0023e080460983ac008c0819ecb0001dc802808005d1009e4c80240802a13012ffc802608013570e1548800a0338dc00ae,
  0x3cf548000a080027724e55c801a4562f00006200fcc001208008bf0497e0802a08003556a7be4801843fd6c00540807e670002cc803c08018df02575c81920336c800820422c4005608001b70800469015569003c080008902017080e807e120006208048cd00062c80409d72140038080507100323c8016126cc0001e087bba70000fc80d8d2ffe4002a0800329014a00805c1470b8002e7e605400e008001512b6ad480060243e000242cb088006a02475c002c080067f025f24842c055afc00100a094ef00000c83c208539000542d70d800d00800617006468800c080cedd002730801209c89a900000c806c08001915280b48086080022d11a8688022080ef4d000264800608008e92cd04880360801f490044dc800c494f1c001208204e9000090803208013810a6574801e0800bcf0295f08010c23d30006cc201480030c4a658006c08003370e65808006,
  0x80040f22956884560800a6302d7dc81e033c52c01fe080026b080032900afd1011a080513500d19c808408014cb000fc4800a01cec00030080820701086080140802da90013d8800a07254c004802ccac003c46c5b400120832f77000708804808001af080022d009559008c0800137010670801e15f39400349d1e2c001255dbc8000208cf9d3000044803a3f88500002b80d74001c4db08c002402e88400180811539003d448026063830004e0e66b400100f8874004208011470082508048080079d004440801e0839b630002dc808a08000610800199099cf10018080625f004bc080508691e001a802c4f000900800287009c30822e4151f402b211e9500306084a0db0000e480064584180030044bc8000e082f8d300028c80060809d5500cfb0804278605c002808012df01203c808a080239501af8880260803e0900044c803c080088300382c8018080195b142114804e,
  0xbcdbdc005601c0a000180b4010002a1efb5400120803901008018800a080044501b21c800c080793f00623480122fe6980020080b3f90009388040080134914d168809606591c004e0ad220002a08008e14d00ac804e68fe5000207b72b000b4420778002208003050077ac8024080266f01655480140813d93001d5c8042cb6c9001380a60a0007608041110410648152083f62500007082fa080017b0549d480ee02e200027208103c30010c4801c0846ff3000084801e078d08001403dd8000100806d0f000c6080aa0236e4002acb8fb80004080ebb1002250800608052db003da480fe08200ef000a5880060803325003c6480f003f14c000a0818f11000618802a49ae74001208012fd0667b080ae0803599000b94801208035c305f310802608020fb08dcac801e08008a561bfe8805e0804c01002ab4807408000c7136dd4802809aac4002c2ac17c0072,
  0x2c314001008001f3080045d01c5cd015e0805975001a7880a00801dc5000a3880a8371f88012088e708008a080050318a554819a8e4bf0002e08001fd05b1ac8008080015108001bb00c995004208e51030000208048080012501c9d080d0080132d0149d0803e0800e2f00427c800c01af0c00826c79f800840800b89006ed08042080035948acec800808004a3034b2c800603041000060e608c00e4081718500173c84d80800a9700341482ee0800cbb005970800636e25c0074082b66300008c80040801dd7000c848024081531d001b6c8012080d6ed0004c8802c100007f03eab080340813747000498800e073624008e2449b000aa0da87c002264fc68001208001f7008394806e08012970022a8803008007e13123888018080cfef0034488012080f22700343c80480f20b400180cdf2c70000048016c68fb8011c0801b65018800809c0804639001bf8870008110d70003a880020881fc50000448054d64c5c0028,
  0x8023f9000918801e0800133080019901a2a5003011cf940024bc91b4001408001e7014bb4800608058970007a0809409f9873000018801a03ac0c003c0815aed00158c802e0801ab9001fb08032082583100022c800602a080001e8c619400ca085481d000030805c125b5800461771ec008a06f738002a06d20c0042080003d08001a3052081002c0d5aa8007209103ed00002c8072080a44d00626080840815ac30018e8811e01a2d40050309364009a1cef1803b4080394d0011a08200080739f000d60804e0800283772ce48006080039700f5188034080099b1cf110800243a164000c08002c50121f4805494218400041b7fd4001e0a8528002417e980001402837800827165a400840803835030f0c80c61f614000d41ed3b8032808030670098b8802a080025908c334805c110d5c003c0801655098924801e04a318001e100009d02cec48024,
  0x85c9c50000b8802a196ff4001e08099310003e880760cb2a4007201a7d800c008022db000a3880900800455005f888042260ae4001e08041e7000678808044e9a800c40819bb500009080f20801b7f0012348546080052900c44081b6080352d056f3c8042020270006408007615433488030049e780048080358f015df8804e0802543005a24804ece766000720800c2f011ab4809c080013301ae8c802c08001cd591644801c047cf40008acbaac003009166c0036374fc8000c02f8c0008808e7100036075b7c002c081df4500031c800408364b50000cc80382cf44c003608082cf0006c8802808092f3002ad880060febbc00020bc048001c080332f0014708090033e10031e0a7d3c0726080150504b34880260800f0b007cdc80180800e5704140480100306b4000e08c51a9000070801e080fe75000a6c803a4727a000500eefc00004,
  0x8b6b2b0000688010080289f0421988002080134500d91c803c2cbf3c001c021a8c000e08259c90004b8801c080094916c920801808008f9008f108090152a300084080720700052884e2804cc4002a08453bb000070800a082b021000b648014080913300241c8058040bb4003e03e578008a0800fef0132f480043229d40036080c203001c80800c08002330082c8806c080012500c570805408979d5000018802a08027550618cc806e0800827012d788046080532300060c80da136cb800100825c430005e882e4080375d002b308078080eb09000260800a08589eb0001bc8042081d52100055881fa08172e70003d482027bacb0007816e7e00134043fb80052081461500386480b0081bfd3000154802208001cd04521080540838d490001c8800c08004eb05271080e0080007108000c51f09710006136b0400120800cb3009640800603b51c00400800137080024b01ead500960800481019428800e08001c904b63480b244cb680008,
  0x8004d5003018814608008690046e4806401e14403d2082179f0003608038080254f0006708024199fb80030185bd8006ab18d5400d45b3f9c003c09bcb83000014802833edfc002c12c3c400780b14e40004292b0c010a0800f4f06ce2080720805623000374800a08031c3002688805c2bd9500066080618b00aa44801ed7c8a80066083dec100007c800a080146b0281e880622d505400163bb18800060c2c7c002c4f1d1400a001c7340186080017501393880240b7a20000e02437c0030080429d0041ec802a080329f00079080600801ec5000b908082080050b006fcc8122d77788013e0982fc0006080169300c1408102080b495001d2c805808000472792dc801e18e7f0003c4db9f8000e0801145003844827008008c3803dac800a0801b0511c7d8805c0804067000730800a33e424001e08132cd0003c0802a08001750253d48032,
  0x1dca70003402758800446fb200003c089f22d0000388028175c38003c16a340003601b75c014098842c034e086078100023881440801139001cd0804c09e7d8f00001880480dd47800207a2aa800160823b2d00066c804e08002e700fa80806008002414740c0803e080090509ef5c804806ea44000608159130000f88016080016f1ff4dc8012144dc8002a080f68900128480120800935008d60808414b518003c080b6870005a0804e098339d00000c805c081be5300067c8120836f0c013208006bb10dfc88022a83c2400480806e9f007224800e472d7800280225180024ad0520004a0fb1ac003619502000c408018c70d18988024080023906ecd080660801b470163ec802a080366b0008d080120800059080006b1ba5fd00c00802d4d00bf64810208015c12942b88012080e8a500495c823a1817d00002034a2400300800b5107c90c800a08071050129a88030,
  0xed78000f61b52d400381dcbfc0040081069f00015c80aa08023bf000d9080101be070003208046d504d12c80460a13400032765454001e08000c503de20834238dc64002808004190b6d848200174b5c003008196402f2085387f0002288012080032b2023bc808408005770094ec803c42c0b40014115ffc003c0b303c00d81a6104002e07b0a80012080baa100093c80320f8db0000c080dc27000458804c08000fb2a5d00809604502401b2aabab0011e5c880c006211ad7000060bdcac0006082aef30004d8804e08028f700df94807009b6f4019a0802a73000b6881920806c9b00379480c618620801a80809cf1000228802408653710001e0800805d97000360257a4004602b398002a0450fc00b4080127d0010d4800e25f48000340fe7180048073c9802ba0800c0700a67c8012,
  0x80d55f000448820e044cdc00028b64a8006404d6100050077930000a08001bb091b6c8020080a31f00055c803c086bed500007480100800d8d010a7c804408212d50001ac80701398cc0032081b8bf0000c8801c0b24a0000c080169f00c0a88008080031d0cdfa8804608000610a70ac803e08004450813d0801601c6a400240214d400a2080026b013c68800c60a560008a10359c002c1e9b5c00e20800ffd0b44b0805a2b776c008c0801c270014b480e85a876c005a080a7b9000a20803e080465d0006ec8202080008b080038b02cca10362085dde70001e481200efa440124080157d09e7cc805608004eb4835c8802881db48000808028310017c8800c08000294dd730805808005db0039c0801e080f137002b2c801e0805bf302a1c8800208002e71e23b4801802b39c010c080004f08003d1093c55002608f6b0000408000710fff18801e082b8550001d4806c08391d300041480ce0813e65000698807c,
  0x5cf1000b6080044367818480ee0800ef900ab48803808003f10041d880fa04caac024e08024dd0a4de8802808000a7018cd8803e080013d01f66c807208002bd0a9af8803008001f71866c880160800c89004e24801a022b280070bad0f8041c0800f5301508081480aac1000140d01c80010033228002a1a22b40012081f85f00045080021d194c005a0800377137158801c080051555674080060411b400d2080004905295080740800095021b38800c1467d0001e08007bb059a0480de16e898013c0802a9d00366081e808085d3000430825212463c004e057cb000760a378c900000c803e080003508005a70a8f99000a4efad4004a080079d005300800a08031a902091c800e1fcc3000820c92dc00780800283023b5c809078834c0048080585b000414801208000670655f880c8064658000a080e5930001148170080085d08ab2480540ad114033c080cdf100089c8246,
  0x80f01f0003fc801408027c102e784806608000d3017a38801008620b9000048803808028ed071d288090270578004008009ef04f338802608072d901354c801e01ae000078196810008208076db00030c8234080118100de24827cc3d41c01863881a001b0080006141f7c080442712580018a184f8004008009895bdce88002080177b00530c801808de9f50000448004028f7400200ca51c004e080274d0035f0800c25d1b800b808c38800ea14da4400ba0802abb001aa0812801ad10004e0800827004cacc00621ea9800b45de8c000c40800139080017b06d219003208008a500a47481a208011c30010b0831a08022bd002eac8052037ea800360880c150000248024310bfc0012a74060009e0800049080066503fdcd0016081ce47001bd8805cc4844000960815a1f003364807847f21c003a08003770048f0803e21f914007e0fa34800160801f4b160a04801e,
  0x80007f08000b51546e100120807e6100113480182db93400c008021b3078954804e954330003008002c5d89ff0806c15c3a8007e08002d729ea9480320800097ddf4f8806c02de00004201b374000408069c1001ee480300800685013344800c080094d003abc800627f750003642c51c001ad16b70002e080c75700026480ba0800c910025808030080070900a9e0804808000435eb0f08014080040f0f61a880664d61ac000a1b0a3800144881200010020040002408001b19d56d880540e8b30005408021c704bdc88012058ee4001e0a381800ea0803d750034d4823417085c046a080120d00486882401f3468006c081222f0003e080584c8150001808004c11e0900807e0725c4000802e27400340809ce9000384800842ae2c000608016b50794308004335c2800380847af10000f8801c0e6f40002a08059b3009f5480246fb904003c,
  0x81553f0003b8801c08099c7000690803c0800e5902aa0880c00b7df8006e022b04000c07d5fc003c08f537100001c80f0080102504b944802e08000ef010ef08030080009508c9d0800c4b07f800185a4758005008011f50016b88046080321704050c80a4917984003c08004ff8a6784800a06a3680066080026508003c700657d004a1288b8006c091ea2100001080c61b556c011245e040033c7c3a880282083c01d0000e4816e5de9b80080080016f13d3f8802a080138716a7ec80160802cff008718806602df540042cfdcf800840800cb900c690800808001a52546808012088477300001c80667601b0000c054d78003c79940000340800a210068e880f601d40c000801e52c0048080e48f000104800a0f55c800c66a925400ce08012fd02641080180943407000020812c08172e50000f883901884b803ba080187f0021448060069794000a,
  0x35d0640010080058f126d74801a046978004c080017f0111c080780800761003570802c600058006c080142f001a208010080061139b400804808000252852d0806808002f5690260804608001a30943ec801208000ad01d91080145722d80034080211303ea60806008007ed0e4660802a08002693a3cbc80140203e400460803eef001818802408007f7003ff080140867580108bcbf7800ca08012d100c4d482ae08120e9000488817e0cc24c004213624800740823bc10007c08010032fa001e813ccd0013c0801511002ad880a80aae080032247634003a0800751014eb080020807f39009a0c80664378a00130080096b37620080aa191f0c000633dd20003c05fcc8000a3b463c0006080138b03e058809e5b927c003408332bd00012c80aaa563b000480803491007b8082680c7cb0019a08008050123d48406080300d048e108018080089b01ddc0808c,
  0x80406703424880c6080153d01190480ae144660006c08005d10dafb8801208000f10218f4803608ab7e70000188090093ad5500001880c20c85cc0174225df402860800b5d0706208018080064114ecb0800e080d5490004e4802a0801d5d1a0a40800a0805bc9007ecc800e551ab000a6130b3c00322422a000360802a010b5ec4815434617c027c3a562400540800fbb04533c801408020ef009fa4801c08009710021e4808a644ad800140f1a900040086d35b00003080bc197bd80010d530a800920804bbf000f44800619f61800160ab66cf00000c803c0800679013f44802a08000610b55f080e062eaf0000c080ed110015b880360813427000374807e01b170005e17735400e059cb4c029a0800f95004de0857c0807807001d08802408000fb013ca0803a0800071080015b0dc11d000c34c4c400386988540030090d40500002c805e1a4dc8003c081276d0006308032,
  0x8024290016c88104b3bcc00058028290015e0521a404749aaf1400460817549000c60800608007cf0098f4801e05d7f8001a08018c716230480be133ea800080810097000328801c8ba2e0007208006fb00321c800e09da200006021394003608e0780022080c8930018cc801a080004f0800071b6d431008e45fe340104080023902fe0482440800727c34d948066080299b01e9a880240801345002370806e08092c30001b48040934074001208024dd000a50801e080017b68766c80cc078c3c015807af8c009616cb4000c408032c900bcb881a008000c506cbd8802a0800737063a5480600800f4302d044809608018d90010d8802e03dd640038349e8c005e080006708000f1123211000608030e505c88c803008002e754e45480140806ca101755480180614840154067bb40050080357d0843a480ee1a0838006e080014b0c6f3480280800c9d0085d480020bb1d80028,
  0x3f532400420807a0f0042b8803408025cf021600824208001f3080051500bdc5037e0800b23001480802202a17400360800655004770817c14c5d800a0080018d08004810246790008de08c8003001ce98000603b2fc0078081a747000404801257261800342b1460005403c3780002080599f00044c8048080023900716c800cd8c98c00220800f95029f88809c556fb000080801d3901da40802a13a0cc000a03af38003285478c01ae080001d7a93e8805612cc1c0292080c93d002f28818c080026b05f490825e0802735001cd4801e561a08002c20bbe00022035844001808022b701d70c80020803eb9009608804e0930b2900002c802408004491b14248054080089b010d44804e6be7c0002804bc3000140801fff00228880181f21b80058116cb80014110ec0003408043cf008c888096a1d15c0026080ede50006a0810c0e36e80180,
  0x81131d0001c884f808000c509f0788012028c14000c08003a90dacac805408010730012e4801a2f449000601a7250000c080055d002a288094482b5001ac38ca58000a023634002402940c001e177420001a086ceab0000dc8034088582f000054802608051a701e0c8801ca81bc00090080696b0007e0807a5c6c9c00a81c49e4003ad14c78000208010f31bacfc808408756130000f481724a18b801080778c8005060bd9801900800e270c982881940800517b93e0081fc08044c9001ba8804a080160731f61c807c03507c002a0800493059808800808d86800f4c3c150002603b07400700825f930000fc8044080083f190ec480ee1727a000320800305008384806a081827100184880380838fdd00011880480805215007258804608000b502520c80e408016e51028f4802a18b34000da08194c30002bc8022080100f54bce8800e1959ac0060,
  0x7e5ec8003cd09da0003c062c28005c08f25090000108016080265302c64c80120824055000360809e0612c4000a0d1f10001ed944b4001e02659800260a9dec003c01c4b40036117e18006a0fa4040006c92fb8005a03945c00440803b5300216480820806e8901b7688104085e8250001c0811404050806780807183000b9880e2080416b000ce4801208009d90042c0800601bda4002423a4740020080109d003284803002056c001208001f35492088016080b1190001a480180802309003edc802408001b752e39c8014080042d0080d480484afc0c002a070d08001c08000fb11de40802417bb48005c07c240001e05288c001e08048a1000398801e08510eb00024480a008309a90000b4804a08022bd0036c8806a11b94401c40801a6900200c800a62df48001e09c96c0006091380000c44ce380048,
  0x80041b782524805446b0ac0048080457701efdc80480cc44c005a10ca90002e079b3c00aa08844cd0001008136080146b0037a48330080015d015d2c82ea082fa0000c020318001c7ff350000e0408a4000608024d9073e88801608012790029c48048080022d7aac84804208000973ae0a88066080be2700a70480300800b1126a174803e081b9dd000100800c023a9800220808b930117fc802a080002f080003d0e4391002c081662b000308820e3cb0f4005c0800af3332fec802e9bc2080006035604004e080006704ad6080260388c401f20805a0100031081ec0800709005fc8842c08034810004c080040800853002688801e7b86ac00060800517017970802c080026b053828806a19d6ac000e080b32700018880a608001af2fa0fc803608002ab18e8b080080a7da0002208008690042e4810e11e200007e081d813000834803e0800551041d28800a29f01c00486a0a4c0006,
  0xa4e8240198a28f4c020402454c001a1bb090004209fee45000014803a36e2f8003c0375c00072080617900036c80380661e4002408032e900086c8076af5d08002006b608003a080047fd61d548048080010108002dd02d0e500c807cff4018a069ab0002a08629bd00003c8054080067900243c801a0803c4301dba08076080009708001074ddf9d012e0a6a18000a080a00d001be4800c08102790002c4801408003350ae5e480a08ed1b4007a22b0100042081316f0038a48028413214000ec6602000120801349003a6c8034081cec700024c80441c7fd4028c0881f6d0000cc805a08009fd041e80801a080159100530c802a086abd10000588430292f380006cce91c005c08029e3000614806a03ff00003c0803b9f0077b880de080e2f30004ec808456c754003202f320002e04aebc003208002ef0112a08046d72be4001a0801d41001c60805a,
  0x56f7ac0102080514702a45880d808001c112cd18801c08001f300b1f08044080527301e48880b80814c9b0023e8801808036070036488048080002f45ca68803e0803b2100c85481d8232d1c014006a084002e08000ef678bd0802602bf64000a0800a6701d55080140527a800164b32dc004a0806859000508801c0800095181770807e033d2c001e080057708005a7003e890060037158000e31d56400220804b59007a28807e1b1ddc003608b866f000030805008004e10182508358080165505b02080de0874df70001a480de0801f9d07cf688032080df73000734802808001df39da348002081c11d0001108006271e7400784a4a0c004e08068630003b8800c59c900005847ac3001220801f97002fb4806608000c703ebc08360214e80002e053dcc0012080071f06fc00800c0875b8300016880480800ce554ba48803c080194504c1a0803808004430041b0800aa0aea400200811dc0040,
  0x3e4a3400280800af3029e44802008001192e552c80c0084c9a300011c803025cd4400fa2f4540000c080006d080008b023629005a08e0140006072f480038080033514772880100800eb700d90880443bedb0004008017f5004e908050080019106f19080c651de34011a076d30026257837c01b6080033b01e3c0800e0803dcf00063480cc1fd80400220243a800026cce2c003a0340b000e608034ff0041fc832a024d70003c06c4b8004c080098501e660803208015b521bd04800a0800241006cd8801e0a91f4001e08003b976587080200800e8f30f9d08022080006508000c1057a2d0018027534004a0801f4b00d5f88046183324002401bc6c02a808003d702354c802419801c006008002ef2ff95480844a39fc0006033788002e08234e300048c806e08081c7003fb08028c5fca000240803853000438801e08007eb047bbc807208001b701fde8848e,
  0x2ce9c800c006727800143870200082cbe1ac00320b64b8000a080011b08008a5010825002a08002a501e99080020834bfd0000a480420faca8001e080010d08002dd04a9d50034030f6c00200cda54003a0a0590003808038e300724080280827793000150800c087e85d0001688012081982b0004a480ba080363700204080320800c0b03b464811809ab0c016e08c190022e02ae1c00c2080f47f00049082a60820dc50009c4800c08007270c4e9481600803df30009548050b87344005408013eb013fb4800603e2280012210e14000a0978c0007a1aa1b40004080c6b300071480180c1e0c007803624c00420801085000de0802002f260000a068ed40020087c1a7000094806a0800fe903de1880ea08100b5001d3480aa341d10010608003f15516dc808c08018a700092c8112080715101d65882900800da30024c8807208078a1019e14805208004e1090420827e,
  0x4fcb6c004820e26c0032a26a8800c0080a9eb0002c8815c029f00003a080227f0bb0bc80260800647013540800a080002b2e7814802a080259d01bfa880860706cc001c5285340014d14fec001021210c0018c90bc400a803404401fe08005fb05bb308576ba33b400745caa54006c0800d8500262c800c06be4c000603ac00004008011fb002280801e01a064002c01ddec005e080e3c9000330800818466000f408057c50005b88030080065300277880d8080029308002bd032839000e11eb0400069392000040456a8000da0841b0d00058c801e080a69100041080300da4b000100801bd7066c90806208011ef002894800608620b3000040800cb78c480030080146f009ef880041452c000382ad270006008110e3001150808abec5c4008403eda4006c0807853013ad480e208015171aa07881c40803ed704d9908364,
  0x800a1f02f860800408116ad000408829408000a32709f082dc0299e8001e08034190055d4803802204c006608052090023c080ac080017b08001d30136f900060815bb9000a8c801e080353300aaa08020080dd0f000520801c08011a50d8d3880260806fb50005cc8006080004f08002391e293100180803e410014e0800c080064101fa68803056e048002a14a424009a08000e3080014b214561001850dd500078080732b00048080f208000290800061dc312501f60803b4500ac50806603cfcc006208baf430000208048d8e9500018080004708002691c6121000a08041ab0190bc800208156c7000488808405e6c00070080061105dba0801409083800240221f000300200f005500800d2b0012f0801a44e99400c6092d50001c0860bd7000078800e1eb1f40004080013d080051701ac950054080de19000dec80a20802f750af218802c0e0cf000a03055b0000610157400ae0803659076b18802a0803aeb014fdc803c23ab7c0078,
  0x80f0cb005a8480600210e400140ba68eb000004805e0800977a84548811c080bb91000bf0822e080033d1a81148138080014b00d9cc810208011470b5180801208000bf0244e4800408007370220a4800c08075f5003324804e080008bc2c520801e5729dc0080065c0c0052080011508001fd0e64c10084080038b085d888024080042d02a2108002080208915bd1c803c080005302f2348016444d38009001cb180146082f0450005d4827a520cf80014080035f014b008036084c54300032c80060b3109d0000088034080045500a3208020080244d00a5e0801608345b30000fc804210e69001680d4ee0017630155c02080300e401bc2caf6c00ae0335700008080183b001180800a08013570022ec80200801d53007ccc8066050420004208017bf030c64800a080032b08003c7006e29000223d97400101db4f400722d7d4000da02b174004e08dfcdf000010807208030550032bc805a08022f70ad378809c,
  0x8000671cc4c4843a08020e70253608024642fe800460808ab300a20c801429a50c00167f0a58002a134904006e082d4d500017880067f789c00463cba3000720325a4000854d8dc01b00e444c0114d3347400044c8a44000208027e3006808800401caa0003c0805d05000b58801a081cdc300118c80220804c99000510801e080178d0031d480060814a2b0005588018080bb5b000888800c041be000aa080009dd2166c801e08465d100005080a2167c8c03dc0801181004704826008001750b16dc80160800c770541c88068177c98002e080f1af001f2c800e52d920000acd2ce400148a0ca400c417738402f60627b00010caa790000808003adacc3c080520800c5b01fefc80540806191000e9480020801ee3000af080360800293794e0c807c080002f08000d30578f5000614a900007808043eb001d70801e0281ac003236e4700022,
  0x801f9d01f29c80180816a330003b4800c080d1410001a4806808001bb08001f70180a500180824ec9000a6c800a0802ba30095e88068b0efa800060447f40018020f24004c31ac34007208044ab026e20809c0804be3004c98805c0801edd021430803c08000951b31b8800c02ba60002a0847d17000074808a082124d000158801e080653f00428c8052817098007207ca1c0146659b2801a208003b900488482ae08a96cf000038809008004cf02379882940e044000fc080030134b66880220a86b40024976ca4003208000b362910880101424b80020080591b0003088042616634003404275c004e080003d080009d99f3f1005ad0cb9c003e0800bcb01c34080280f4650000c0800269016458802a04dfdc001408001f3080038f0194a50024081a77d00008c801c3e82fc000c31626c001e0806faf000348802a080006502451c80487a9814003c04019401e808556610001248184,
  0x3a99d800c008004551178a8802a0707b4001208024410124d0804e0804fff000644800a0800047055ec0c07808048a102cdf08038084d7550000e0804c887a4800860805b670039dc803a081b72d000108802423dd8000420ae65403140800e5d008aec803c08000ad02bcc48006080010d080034707915100546d8868004e04b3ac001808597670002a4802e100000b6e89808170080412101f6a082a0080026b00afa080be0800c5f338cf4802c08062c004c0811ba50010a4806e080df330002f88028080c7a50001688044080058f020ec0800a0817e8b0007a48018bf748c004e080c98f007620809008002cf00e34080aa09f7e4010265ca580028080011508002870a819900203c8e280004020610003216d13400f0d6c80400ca0803c5b01d268830612e22c007425c54c00de9efb580064080013d1d5e00800c08000496abe2880720afbb401e60970a0b00001881d42e32300066,
  0x73518003801a4c80022090054008c08165f7002614804c081d27b000e4c806208018490a2fa080520801c2709ad94802c846f8c0042b3272000a0080007f04182080e4080133703c1088416080099b00b2f480400808c81008e1480420c3fd80006028adc006e05cf800018080051508008ad003c71005808002651d9fa0800c0c4638001a0803437001bbc805a1d452000405a5ca0024c0800a630b5e48805c01b4d000b408020470ee38880600805045017098803002ad480090486bf800a01ab75800c00ae91800c6140f7c001e6e6fa00026ae2c8400360f48b80030080963d0080c881180800d3f1acf588038,
]

theorem S0 : RSFrame.seg 52999755000000 52999755997480 0x410400000110504114000115515001554415155510104544100154511545550404145140545114455144515555544515155555145114551555511545515551114145555554555155555155555555545555545555555155555445154555155555555555155555555545514555555555554555515555515554155555555555555515555555555515155555555555554555555145545155155555555555554115555545555555555555455515555155555555555554555555555555555515555555555555555555544555555550555554555555555555545555554555555555555155555555555555555555555555555555554555555555545154555554555555555555555555555515555555555545555555555555555514555555555555555555555555555555555545555555555555555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999754991808 0x0 D0 7534 = true := by decide +kernel

theorem F : RSFrame.finOK 52999755000000 52999756000000 52999755997480 0x410400000110504114000115515001554415155510104544100154511545550404145140545114455144515555544515155555145114551555511545515551114145555554555155555155555555545555545555555155555445154555155555555555155555555545514555555555554555515555515554155555555555555515555555555515155555555555554555555145545155155555555555554115555545555555555555455515555155555555555554555555555555555515555555555555555555544555555550555554555555555555545555554555555555555155555555555555555555555555555555554555555555545154555554555555555555555555555515555555555545555555555555555514555555555555555555555555555555555545555555555555555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999755 * 1000000 ≤ n → n < 52999756 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999755000000 52999754991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999755 <= b) (hhi : b < 52999756) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999755 52999756 RSData.cov b hb hlo hhi
