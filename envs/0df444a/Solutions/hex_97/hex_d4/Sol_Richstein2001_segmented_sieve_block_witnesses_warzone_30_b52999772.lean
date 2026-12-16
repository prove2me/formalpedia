-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999772
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:53:34.206338+00:00
-- url     : https://prove2.me/submissions/9ef0e1f4-88d5-4ccf-832f-be0e681e2536

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999772. Every even n in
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
  0x82d81700015481b008e5a40010080ed3d00228c80240583ec001e3c35100044021e48003a080179b001b6c80200802e19006fc4803006e6cc00480800d210018d4800a080011b08004d500d651000206c6f400464470c0007e023a3c000c09a391d00000c803e08008f905773080100a5690002c080066526a088802208012cd0015e48036080b8c70050588002080061f00b12c833a08002d711a5d083fc0cc588003c08000c7562f20830286f704001202e6b80010080421f00f738800e24170c0046351ff0005424b86800140800f2902d760801e0808d0d0009bc80640ed12c002608006530432b0801c0800dab057f48809c08016af030ba0808a08000c1016b248008304bac00040801ca501d3c480140844951000034801c08015d707d64c80200dd6140094062604005a082a8800440800239009970802a0818bad0023cc800a08910f10000a8804408022e5000a009604,
  0x800fbb0163c8803c080048b04f920801e080011906bb5c8018080235300b21480120805a3b011a9080c008068ff010470808c021b68003c0845d61000040803608114eb00293c802a6bbc00003a214a7c0126083c25900024086fc08003cb1d5a88804e080335f001f7481bc1dcdfc001a027d00002a080268100977c805a08005a7011c38801608003fd19926c8050258a0c001e080121d264af080060805f65000b9c800c08016c30021d4801815574c00724fe0f800660837b550001f480220800a1300bfe8804a080022d0800409012dfd0052025e900030d524300048080002f4ed680801203b43c003e08004250037a08012080131902c75c8070084025b00003c80507835d400a80812eed000c34802a718a18000c31ce800058080049d004290812e083cf2f000274838403bb0c003408708b5000024807e6f13c80036080862100872480240812cdf00102c80080b15b40276508d7800a2,
  0x818883000ed0806214972c000a080d17d00061880200801583002d68807e044594000a1b3138001a08b112d0000c4817a08004cd1a9240804c0ff978003c79407000740845377000038821a080e3d100081c804401a57c00220800e5900c76881200803623000a68800c07ec3000c2080157f108f448082080161900355880140a1440001808281890000d080300804e8500979080ee08005770260c4800c45c48c0086080009d0a16b0802208841850000248128080919d0048d48012080078b0b08a88066c1ba9400a60801cb700096080ae024e7c001e8fe7b80080bdc7b803f42dc2a0028408000bf6ab5c8800a080003d08ca9c804a08004cf01a4108006d86704002424b3d400221f9d580024080142101b5708024061878001e080035f0411cc802631e500004c080f6070005b880362653ec00482a6da40080080589702dcac809c08007b5013904802e,
  0x185370001a0800161087514802808265eb00012c805a3f8388005c081af170004a0804c0389e8000e139b44006a0800b03012528807808039cd02743880de240cfc00020ae48db000008801208005f3005744801e669ce8004e02746c002801af94001e080006518daa0803e08000a30b8c7c808e0807759008bc884f20801cb50016748162080006b08000ad0598210050201b0000060841c0500013c80240da9cc00babb023800300c1bb8000c080007f1ab1c080540801aff0008f8809c080e4d3003b60800ca48a480060080033b01a1e8807c04f77000a21dc3ac0044270f7c006408041bd00e6c480300803d21002a6c800808001eb045ebc8024205844001c0814425000cb48008aec25c007004df6400c0080066500b5d480f00e4b64025808044ad0061a480b03a7014015614f480012a0823e57000384811608002510512008018082287f00007080a0,
  0x8087170035e880021a5e5c005839330c006c080010108001cf0ccfb5021608001bb0114f0800c08012b5005928800e08dd7dd0000748036762bf0003cd35188004212eaf40004080269f06cb64801e0800313080061100ab31001a0741f400e227f3780060080163925b8b8800c080059300756080080806ebd0179308108080024b1457c0801808018eb000cb0817e822bac01c2080210d07233082ba080bcb700562480360800fbb005d5080243060e800d615621c0002393b780060080033508005510095d9003a080085d049c2c80204feee400520ac3200030066e40000e080312106705480c40800de70278948020610c3400ac080094f0ff0fc803008017cb00861c8026088ba9f00002880f40e62b0017c25350800dc084d3cb0000c0826037030000420f518c0028080438d052c8c80142947fc00040808f1d00171c80ce02c4e001601a5c2000e6080eac70001f48022,
  0x800a9f023c4c802408019ed0916bc803c0801625007a3480921d50400006b1718c001208004ff1277b0800608026c3012f04803a68c250000c0807aa5002e0880723ce58c0042121350005ac1e1ec000e082ec6f0007c080ac02e7e80284080033d018fa082bc08004550caf6880f80acbf61000008800a0833dff00057c800c0b66dc0080cf0efc001608145f300036080180bacf000c80266e000242e205801e0372bd8002464d890003a4cbdd400aa64c2280004080c9e3001d40808c57210800a808004819133b880540806dcd000290800a080364f0018cc80540801cc90042848002a4abf000460e7e64002a0b0f7000783697e00140080188f0267e08492037504003a081f745000f7880260800abd1aa244802e4384e0000e13a9a4001606c13800541027b0004208039af004704801208be7800c0,
  0x931ff0001c08002a1227358802626d0a40018052d5c003c4aafac0022080007108002410863a100200803161008a20805a08001eb00d4e480300800cfb0016b480161e1c200020854d20002408084410003c88054081563d0000d08046b8b35400aa052b500148080005908000f1036601000808016c3000fd08768080044f0cf8e08072148154007c080178d0bcc0480aa322ed000340939a80060176448003c04eb10003208240010003348036087ceb5000080805808005cb08008f90030910048080881b0015c080501485a00004021738000e05c4c40034080019907f95c8014338a7c001e118630002e0800293198a5c8020080018d0521ec800a194a0000243e923800688a12f8001618420c00860809a25007730812603da8c0046080109d00982880240812e7700201083fe03d70c035a0dc12000186f715000166531cc0030,
  0x800b5702b9f880c00805e57015c1880260800905032c448028080013305c2ec80620805215006a888022036fe4012c080161300c0fc804408010bb076afc80120801d53002e6080420803acd00646c816c080aabf00132c807a0b9b9000c04e57b005aa02a50400020807835002938801c03b7c0000c08a4c8004e072444004e18b190002a2fe7940080080f3c1004574803c8d9d84000c0802353047dac802e07e0300060043dd0002c08024f5013468807e080074008208006d9037f98801807372800980800f2924a838805e02ff7c01c20629e8001208013bb090fb48008080002f453404801c08b83c00020801b411585d880184e2188000608015bb003124806c64504400840803841000b5480ca0d741804ce08a166f0000248014714b9c00c608000bf076688807c080107b03f63080560b8a2400be0598080012080060d0cb184801a,
  0x41b740020080d513000214805a0801381008f6080300800101080011901c301001201a0a4000488c164002421375c005408026ef00d83c8050125f2c005a11da1000280b8140000608034af03cd5c8008080009d0200a4804c0801241016a64805a0905aff000048802c0801e71001880800c02a238009a76cbe400440800d0f00172c80120801727180a88801e08893170000dc8012080283d0005988036080008b08001f3032055008eb52360004a0802501001924802e0800083030510c09611afb4010a0800e95006130803a02aa74003227ee1800a09a35d800c802b62801627300e4015a08a1ad7000030803208071fb01045c8084097c3b9000014803c0937921000014804e2d44f0031032673000060800e350034a4800e0bd51800940800053063420808c0800f43093508813608007274d01fc803c0bb0bc0012080011b00ef4080420801a0300351c8014895b0400a6,
  0x8230c04b03c26fc002208000491c5918801a0803afd01de84800a082b8dd0002d0809e2394dc000a0800943001aa080729bb80c004808116b3001164803064e7bc001464e16c00943478bc008631e3100012080721701b3c482c208023c50bd138800204d74c010c08008e19bcf34802a080011b243588800c08019970075c080200f0880002809ee50001408005fb0135e8800608012290deddc8046104cd000080800dff0108e0807c64861801140fda4002fa037bcc029c0645ac004848cfec004e01ce880052080025f393e4c80ae0b9a18001a08002a50d780c81480ece44012c08042910012cc802c08000a34a4844803008009430018ec800408050d501ca4c800e159e50006a0251f40044080479900fdc480344dd2ac006e0802abb000650802e0800e3b0770c480669989e800980845599000238824a08099cd001f2c8408,
  0xcbe80003e42bc8c001208097490029e0805a7ac984001608002ab011a008014083b581000128800c080d721001240800a08004d50033e480420800065080011902b369008a0876d390000548068080013906c9748060080283f00a3948006080b70d0015c88024430a300198080015b20150080fc090d2eb0000288384c0ee000048c1e950005808002ef0477c0800c0800257428b98804203441c003e06a568000a08010a504ebc4800e085bbbf0002c880580802db30177d8803c0800d3f085530803008101f5003ed080e08a6cb0011e0bf2d400fe027db800768a590400e40848dab0000b482064ece980010164f8800380893f29000028800c754cd0000ab3a08400b64bef500108080026b06d700800a08056b102361c80ea16a59801f40801b730083508178080166f0f75c080020801f850234748064080028d07b8f4800e096ad8001c08004c7217020800201b31c0060,
  0x8004c103d208801c0800cbb20c97080361da8f40162083674900006080600801cc9007b6080448821a8000ca8064000421449d400c00d4024010c05fa3c02300801dc502d424813e0802e2501df48801008e921f000048802408005cb1804208012025f5c00680b15a400160800371014ac08038080d933000230800a0806e950003fc80260811b63003d70820408035bf0043e8820228c164002a08013af025530801408002dd3331788034082277d000c0080780f549000da08011f517d1e48016337fb0001aa82ddc0084080b9b7009614801808000fb071f6c80460899ec30000188012080025f009a2c801208036ad0004b080860454f4010c01c6bc0002090cf802fe06d68c00de0e3a9000120935cb900003c802604eee000a6042aec009e278b880136032d3c017c60b20c004608a77e90000d8811440e30000900800167032ca08030,
  0xebe3c006c0800cf7003a5c80020691c00150080082729b220800a447a440024105c540024080554f0003fc8020153d84000a155028001e080259700f1d4809e08005c905e97080ee082464100008480ce3c6ff801a20810e8900060c810488a924004e08001f70122f0814e1a082c00607c7b4400783e306400de02bab800a8136de8000c080005908000656f8d61000208129d9001424806a080048b035c2880620802ac501dec4803408002771707b48008064d9c0048085b2910001548018080315d01f17482d6025c6000580808dc500e0708098080001d5f0000805a08b18c020204c69800e6080551b000d4c8028080210d03f9fc802401a52c00140800dc7001edc805412a27400ae080014b14eaa8825c0c7200000608000b30581ac805a0800815001ec08054048e58002008018c7003ad880280896880054544da0000c0800a6310f4288020,
  0x80c9df0029f480aa08000e91a851080547c851800120c0ebc00ba1dfe10001808029f300a220801208005cb044b24802a080645d0054988012569884003a080060d0299d080200802ff900091080a808006ad3b404081a825cad0000601a544003e080018502c4e880a008004a30b03888002287bc4027608004c704ec6880f608001df03c72481ce2db1d0021008003f500a9d0803401b0a8002a08000e908001a502fb2d00ba01b720001a03d294000a9a39c8007e05fc9401220805ea5020dc8800408bc6e1000030804e9c02c4006c2578bc001e0849b350001e0801e0800683147774801806ffe40038105824003008035810008cc800a035af00048082663b000b40800e05b65400b87dfbec00860800cc700210880b208002a53af2b4810e168bb801c404aa20010208034130006a4808208000c708001251f6a590152080197908d79c80660806ca10004d88106,
  0x80e8e1000714803608002390ac9c880320801fe700b63c80161585980044c19c90004e01f70c001c0803ff10059348054019fd4005008089450005cc80064599e80006080287500065c80cc08007730feef480520804d8d03de0080aa0808837007a448372080d981001088815c0807d6300041081ec0886ba30000588012080139301032480300d3eec00040814ecf00258c812c080d2e900075c80080296e4000a0801ad70a0050800808001f70101208016080021d01b3b48014111c8c001c08024f70095348002047270003a5b572c010a080188500a1388018a5e918010008001510f5658811c08243af00106080100800d0324d980801211430c00120800139080022d0416b900140246d00018080040700ede0804008010250028208018852f30023a080521500f78c82be08005fb01cbc0815c0c27a800e408000c102bd40806c08002930133388002420554003a0800f3101e630805c080bc830007a8800a,
  0x800a6317e954801c031404003608000ad08002ef0506a10008080007108000d303c9b100040826d8900097880a40803857004f00809c1221380090a9331800644b58e0064210377c02ac47454c004e01abc8006e0824629000c2c801e82ced000160800fb300b2748060080766900a9ec8050080015100fadc800c084b55d0000bc802a33da0800188f7cb8000408bd01d0000608078081e7510001b0806e24074c004808004fd0069948012051e6000100800185954a8080320801517009ea480242318840018023a5c002a081bcef001db0800a0800e6b0b2e6c800e08079f70003e0804e93e53c0016086f3250000a880ec0800cf1012e80801e0562ac00d2180000708001072ed06103847d9d08003006bdf8026408023c50beaf080d0247a100078080055109c420800e9ee67c003a080285101f95080c60b060400a253fe800054773b68002c08252b90000808046,
  0x73beb401360800fd3078a50800e08005ab047c24808a080ec5d000560801608016f9000c3c80681f3e4c006008004a90e1484803c0805f77001f0c80067838e0002208036e30007ec8060087b5ef0000b4800e0800241323e00800a08017230015b4801408005cb2880f480104ba2e400ae080031d037c68802408000431e3c008068081d417001bb0800408006078adb788024080653f000360808c0828d65000068802e0228e40012037c3800540823a31000c60803e080163d0327ec808208096d100d9e0826c2e2c5805042ad04000100805fb3005ee0801e0802ba909b7cc800608015830270d8800808005f318e788800613618c000a08006bb20caa88006031ca401080801039001f7480620801a11001ad8804e01c69c0016080327700840080063efa84009608024170c68e88002c08104002808014210156e480300544a4003e0807d0300da4880eed5b8d4000c0801e4f0097a4803c103efc0014,
  0x80018d02551880260800f29000f5c80a20375b80022080c289001c44800e0800061b45738802808005117d98c8c024080664d0002408090080076d0022e0804204863c00860304f0025007b81000262d169c002e08035b701bf188002aa37140082038f4000180802eb7006690801a0971c6700001480ee08001c9137a00801899d11000e408008f5904728813e0832cc300093c80c843b4b401360831a3b00009080560988b2700001c803c55ad64001008027af02d21c826c09dbac00c60800ce30f32f880b40800bcf00688080180b4e50022684474c001247ee60001408016cf03cfc880700801c4f008178805c080254f02dfe080300801159033940802e03432c00c0080357d01caac806c15888c007e0800355283fb08042080038f1de94480140a670c0018080046928516480360805d190028d8800403dbc0006c080325d000708806608051c1026f4c8602049598010e,
  0x2c568c006862f02400c60270e800a2080064d893164804e080018da3e3988034080024b08004b100f301001801d1900060080be75000390802619306c002808709d5000024810208207fd0000f0806c0801bd701438882720800a499d3a5c803c11194c027498a5ac00c6080006d061008817a080546100116480180773340020080281f00e08c802e0800e8f025e188032080114500454c8052080b1b3000c00802a02415c002c0801ecb0034dc800608001df044fc8806a08005cb00f654807808003a9024dec800808001850209d4805211b890001408009050b3d588052069edc00aa08008db0112308048071860002e080a9df0010a48032137c2001b008000c703b20086ba2040740036136ae000480800cf720f71080048cc478002608023ef004e148016051a50004e032b8c007a080046328c18080a002ab40001a0802e3904ce14800a0423d8000c08670e1000060800c,
  0x4dd18800780fb128046608014cb249f548032081b65f000158802e0800eb90010d4805608005571dfdd081a4080062b0dbf88801e080035900f2bc800c95836c004808119ed000464803025486c0058080015d082014808c0fd8040144086cf1300004480f608022030d4dc8801e0803e410030ac800a032898001e08062db00f21c801e0800035283200806e01f61c003ad62b100038080147509044080283b325000240803fbf0582788008080e1ef000508804c58ef0000062f4144004a0800095019ba0802e080035500693c806608000f10e89f880840801609001410803803ebc0009a10c284010e0803d1902901082c008028c10067f0847403a718002e080011b080017b00f06d00060800959007da0805486569800780868b3300004880061ac21400660805197000ab0800208060f500781c80060800c771f8e20800a08151c30031ec802a09439800420800af100600c802c080cd67004d0c801c,
  0x34f440126080118105e200800608006bb04e26480a408026c9016f3485f409e5540018080051b02561c80249d764400464b87c0000c617da8000c080254300321080200a45d0003c08001bb2bc228802808000c51ae4e88024080069d010a40800e093e27b00002c801208003a1b12200812408b822f000018808008098dd001e68807608003350323ac80300804f9100075c80cc036da4009e98feb8027ab8ba5c00720800fd10051c08074254468002e08003a110bb34809e080dd890001c080040802a13001578804201f50c0048100003b169e3c80080ce801b00000480f048674c004008000fb2b7ebc805c08022730051ec801e0801cb7038d4084000315c0001803b250008408007ed0031f8803c62af9000120809d5b000ccc80440b935c001e0800f170995488064201a20008608001d3007ba4800408004b100bd54800e08028df001730803004fe70000a1f971c0002,
  0x1ed36c001e07eb780088049cc800800806e450020d880fa01d18402c008038990054448148d10cf401e808012b9017d348004171c6c0062c78968005e08724bd00002480422205d800365da6a4006e03fcd00004d7b698001a087e55d00002c8046479fe800aa0c01dc013e0803b03013c2880340802e39001d7080ec1a8bc80004b634f0001e01b09c00180803d79008e5c800608bdaf3000048802cdb8540012c3374d801e40800053038760826c160618011e0a3914005408052090004a4805c04c26400f6080025f972ac0804e198b5c001002b01400062a5418002608001eb009e248028108534000c9c7d7c001408121cd003afc8018080006d02995480462f0e200036080052f007bcc803602bba801520802fd108aee4801c08037df00b6f4802c08004a900365c806c3ef0440118,
  0x808ba30006fc852e200358001a9dbf5c00040802d4904be648006080049d32cd00808608071ef00533c81a4080022d080029305de0d000442ba2400684b22dc001e0805efd003f58801e08016c312949c801c080008b132e64800e03222800180800c2f4a7f28800602c7dc00102289cc007a02d4480006080adcb002ffc8028080321500b484810a078aa8009a052914003e023fc8001202bf64001808042cb052c0c801608028bd00b778803008006bb0060a880120d389c00bc03fe1401bc99cc8c024c1c6b64007808014e70641a48034080903b000e04800c086178900027c802608014a1002ed080bad12264000a038a4800ae080909500339c8026080007102ed6080160800185011c1c801208000b5207ab0808a078234000e06ece000d2bd1eac02c2082fc5d0006a8800c080e575002ee0803608008230021cc8036080993b001038801a08033a1006a648078,
  0x80d0a300067c802207963800620932a390000348024080d103000a6c800a9ed5e8006e080535d00098c800643c8a0006a08002d712816c802c0801b4f0020b4802e08000df12bda88044090237f0000108220080759700093080260856bbd000064801e08004fd0031888016080ad810002c481f4080082101edcc803a08036310198c0808c080078b059b28802a0235e4001608bf7b900004880300812ae700127882c408033eb025440820c30f44800460810f030001d480622a4d78001c0800083167a6080360802359057fcc806c080137b057c6c80124ea548014408004251c69b08042084259b0001a4806803ba94005408c59ed000034802a08056ff002620802a650434003433d62c0152080011b080038b052d81004808005650fa330803c0801d1b000aa88004150690002a30ddc4000e03b800003c080582b02af68804e080443b04ed6480284b0a5c00bc08f0ce3000014803a08003fb011eb080c26a49a400c4,
  0xc82d400260800da3028f00858c752e980002197264000c998d14002e080e9950002d0803c080aee9001e7880081d057800340800b116b4180802a08017b3003c0c806208000e902127880b8080253d0037388050061e38004008005c904f908803c08000611100a080aa08003350201a48070203c1c01ee1e49f0001201d7d400287986cc0062033c980030a54f18000408004fd03c2108014027cf80016080083f2927c4805441e7dc001e16b79800b408003731e2eb0812808184c900044080040f6258005001e4a8001e0430ac00362d0950006c080650b02258880120792dc005e09563710000188092081f98b000a0480a00a95d2700000c823a13e06000200800449003b60805808001d30721b0802a69c33c002608455350002b0804c572c88019e0adcac04d041a97400344d58840030080060d08007610029f50014,
  0x6f831c004e08002e3052ea8801e53d3fc00960800679164e8081d6080254f000c7c81b40cd47c001204a598009cc75450013a08057d10006dc8084080d24700298c80a601cea8000c1e0bd0005aaf5234030eaccb20003c080db8500117880940801c5517a5408038af2610002e081ee570000e48008044fe40028080018d29a33c80128e80f0003c2c46d8001e080273500102c806e080094dc17aa086060809bb7006394800c0800907005774800601abd0004e08388cf00005c808865af2400060a2558000c0840a3500006080a20806fbb0006b4803608133bd0010b0802a01b1d40026080f637000650804685491c00a411bfe40064087bce900009c801a08041cb007840803c2a3b98002e18ec94005408016bd0021b4803e080f2690022d880a259a36402d008e1c2500002c80c60802ba3003f98801c080099b00192080ae02250c003c,
  0x801ad707d598809221715c00f61948a8048003c9b8000a091494001408049b5007a74802e080069d0066f08032b1913c005e0a773000480800c7731fe008090080135d0235e080ba083e57500054c801a08005271068c8801608004c70e00ac808401e5c40050085bcc10002848072054c8000b87a24100026080353300c56c808208059f3005dc0803611dad4003608003d708a19880ec080191501c5d080fa022bcc018c56a054030c08007c309720c823a0800119dda5b8804e0800751016944800208015cd000c58803a01f77c001a08eb71500001080120815161000ff48078053bf401140b6b1c00ae0800aab0167c8800a08009051c611c80025f018000185d4ed000423e3624003608005cb004ee080460802653004aac805a192d20002008000bf03782080280800067080013323b1d1001e0800e170b00f4803e08023e3000f58808406df70001e08030d701379c8088,
  0x80cc1d00080c8034080618700080480320800259080071f00bda1000608073e700043c802e0801b6b001a88809e0801df90010ac800a081195f0042a881700b28b807800801da70018388012ceb1a4000a4d76300048080001108001a52d1e010030c4f92000380812f35002b30802e08000ef08002ef011cc5005a0a0aa0002a08074e100087c805c03a41400c64f0348002e134544002c080215f00694c806447463c000605d00000061eda6400061a9a780012080d48d0008dc802c080737f01841c800c3d69e4003a0bac6000ec080630d00a05883d60807381000d5c8242083d27900056880347c443000364635b4001803c7d40020021cdc0126792f5800281f4aa801982f95f800200800427080045d00bac9000a5b9b6c002694f25800340216c0009e08000b5080010f019a85004e3c8c78000a08000e900f7bc807a0663e000c00802ce300ee608004,
  0x80003b2db83880200d83e8006008ce5800d20801c3d0054d48162080275300f970823a476bc403ac080325d0050f48024a3ae5c001e04bcc000fc08006bb34f2d8819208013eb003fcc804e185bc8000808006f1003ff880480801c4b00a5288036080dee3000454801e0a42c0000a08008bf009b7c802608007ed05dfe080340802e370019688018324b8800363017c4000808c1343000014807c082be430001d480500844c3500031c809a080011b90a680803e08002cfc49654835433fa0c02ce08001b100e4c08066118ac4000801ab940022023220002ca123d8002a080611300053c800c80cb1c00340801aab21a374818e082a6a10000e880a808004a3005a2881360800a850160bc800e057b800058082072f000570806008003ad08004cd00b431000e23dfa4001c0819cc90009248018a64934001a08002950276c8801e77513c005850fd6c001e03e8b00002,
  0x5bee7403b8080020b01218c80ec0804ac5000e3c8006080096b015c28801cd2e550002408003cb185208802a1ae53c004e894258001a1103740006080059316b3b880160d09ec00206abe5c007e0800a9f24ec30800a117ccc005402aa5c0008080062ba5f01c801c0802ae300387c800204b928001671f00400421434a8000e080b2c700065c80940808e25005bec86740801d09000d6c800a7574b8003c0821db7000840806208023f90043ac8030081889500150480540805c4d002e84804e0800083080042d01c3590088080c83f0001f8813208063c501389c80800afccc00585ea22c000208021f513eb30804208004a3155084801e0807e910006b080520e775c000c32325c00fc469b6c0042083387b00007880320611fc00180c1aec003c203c9c009ccf87bc0016080025108003df007ea900300800cc7252fd8802a07cee4002407b654002a,
  0x80050303bccc802a080010d015fa080e8080035f0245d081202e70d0006e0800841006ddc8114080017509dff483ea08019790014c8817a082ed05000134805e151d580024065d0000360c645c002451bc9400680803b45022ce4801c1fbbac0012626be0001408123d3000158802a4ebe3400044f84bc007260a6c800a4090bb0003c08001df0168888042080109d074e6c8010080187100143482f428cb0c0018080c4570029dc804e577b600062259694004e08000a70755c08064080cbb300166880203eab9800300801edd0017188150081018900275881aa0d29ec00cc25b34c00c40800b47114edc80201ca33c003c04637c00700807b5f00fdec8036081e33b0000c0801a0f758c000a6be368003005b668000601f83c000280d928001608029f30af3ec8032153b480042080013920978c82800802db5001bb4832c,
  0x5d720002c0800be9006a58803a32f154023abd92a000a408008bf0030888130080e6b700013886143abaf0001808002bd067be0805408021dd00cf988048027bf800121a2b2c002e1ef408000608000e9022284800e080aa71008f008010080274d001920805a09d71c000e0801c81002090800a0800b570e1f6c802a081399f0025f880440249200010164700000609d5e4002c0815bed000214801e0822ca500076080820c4fbc0026080468102c4b0802e0cecc400421de1d000e00800e59003550857c080017f3a731880ca0809ef900dbb4804458d3440066080067f01d3b080463351240012080049d00d1a0809c0800c911a5758801830bd7801200fe0880030080962f000408800c080004305d8408012081ae99001074804808209dd0007bc809808010bb000fc480840c27ec00420a86b0004e080ab0700499c80600873bb50001c480583c83640008,
  0x82e2730003ac802a401d6800e25ed5a401bc0a014c00bc080089b0ea77c802808005290800641004d1d01b02e577404c405b94c002e080795d0054308018080430f0007e0808a08007db669324806e0c1cf000120800d0f01594c80100e6e44000e08003370395f0801e08089ef00641c804c119ba40012080e97b005dd880200802795002ed881020800e21001cf480060809103006f288010080015100cdf88006081f1110012fc800e08018fd0009808088080041b32091081e80801105004d60805206c534019a3b319802140801ef70098a0807408053ff004c88827ca2934001cc080018d0f8838803c2ce47000440765c8001007af880050082affb000658802a080223100071c80546b6704000a0800d4f0023e880120800c9d0171cc8044080008b080042d08d7ad001e080038f062930800402fda8007e08f6b2300003c812c08027c50023dc801e5ef9980008080457d03a3e88084080254300e9c080d0,
  0x8001f3016c3880a49fe9200010b9a000003c0800c25044958804e0b166c002a040f38002608013070495c48018409d6c008802e614010e0802acd004890801a0827f3b0002848004205e84002a080003b0691e08050227cc0001c0819ce5002178800c03dd10002015ead0001c04747800180810e7f000108804a0b4acc005208032cf021390804a05b90c00100815557003354802a0800d0f002268801a068d8c007eb299d8006a7428cc004e08028510af0f880c008002a10129a8821c080059f335e5080080691a0062e156d1401022fb4400020080024121b380806c7028680004080019905f520800c08026b30083588032095d7c001c02397c00240813091000594802c129fec007e01ac30006082685000b4906548001012928800020800d0100514c80100806a370135848050080028709c23c800c,
  0x2b75b40046080078b086268812e0803d9d00073480e4080083302c204814214c25000844d908800140800b8902d440804c08062d50029b8800e0770140270dd12cc00465f41e000360abf52b00000c8006080004f08002f9030be90032bd244400183c428c003408006cd01ccd480240800161080017b0d54450216310ed801c202841c002c486d34001808411c100020c802807e1140032080585500033880940801ad500fc30813808045ef000360806008045c700afe0837e049224004407a3b40012085e355000038800c08001070c3fa0801c080083300e1d880a20813625000384801401f9640004034cd4001a08000130dac00800cab6fc8006a02c3f4004a920f80001c08001332486288008c8b558004260e9a4008a08000df080025f02e421019804597002ca49875400900e1f1c01fe08003a104b740800608eeced000034803abd84c0006c,
  0xd8a380096080007102aa2c804a08000bf0ae488802a01d57c006a08000430800047cbf70101d006ea2002566dbffc0002080266f00c250804e0205dc00700801bd1011844801208031d50014d0801e569a0c0128552c0400a03afe2400740dde5402760801e89014630804608078830003b48024080051b390684804401ccc4016e080660701da98801e08018c100524c800656df10000c09bdd71000008804202a484000408113dd0001d4801201baf800180495d8003c080080f482580818013368001080822b4d00057080d8085b4b10000c0809008008298aee208002041fbc00d2b750f800180d19f80028081495f0024d88024649c500026080e8eb0018648066191698001c080061f011520804801d0d000bc0803b5f0176188006108e7400160e8da000621d0bcc000c4ef0d40004906f6c019a080025700d8388132,
  0x8011e70a2b70802002ce90004616db5c006c0800d81009984802c029804002e080108505458880bc0518e00010080684b01410081ee2c9b64028c08007eb05dda48066080100f000fc08048080002f0800443059c110024080025701d71880a808006fd00e5f8802408198d30005d080500801d710100d0801e08014a10718ac80fa080002b1944008026080277f0eda04800a11c8e0001a024b8c019e08f9b09000010802a1d260c007e080723b00c9e0801e08000590310c4803006740c00063b1bc8004ccc4020007202163c004208005db0a7d788080084c6802fa53b09c0034080018d75ce9480240800a970b433c80ec15390400060800eef003c5080de0809167011054808804f4f4002a08009f5001d1080480804bf70015008042066f3c0006023610002608e55b3000044802e08001bb00a5d8800c0800a6363e610804a0801a890010b48010080031d080044f007f450012846b580078,
  0x8007550090d0803408c298000e02feb404785657040032022c48004603171c0002085092300006880122d87bc003c080a7c900023c80100801163030744807408c6ec002808000bf024474800e08011ab003d78800c0800923050c8080c6080a81d00c1b4801e073868000a06348c001ace2690001208001990800481023055002e19d910005c080024b010838808208003b9c8ec2c80260800f6b19c2e8801e4831dc002a080025f30441880040800f0d02103083d28d7254014a0804b0b000a0884c21b5274006608001af4209a88044080020b015f40800c08004a90045b8807e0895c400105ce76400060800071080007f086101003e02b9c400240803afd0192a4800a0804751008538803808022db0017688012c23ccc002401f904007e080187f005ad08060080048b0093d080a86cf9400064087df810000d8817c08003b31710808082080d867007734823c083e3d1000244800a,
  0xd731c001e08005153ac2f0806008bb80d00003080720805e27008bbc8032080040741d7488010080092f0f8988803c08006fb00cdb080d29e781c000e024430004c080022d02de288014b5b130002408f6697000028805808268610000a880360ac418500000c8078080026901a724800608003cb08004250167d10068090ca00078094ab33000010801e03f47c000a08003b9016fe080480430b0002408030d10711d8803c08010c900159081c40800eed05a8c88010080fe1d000108802402f8e001260801eef00c2648048090055500003c802cd2197c004608000670b69a0800e0801c7300f164805208003e516e360827608000a37dc6ac817a13e6c000386297700064342228003c080bd71000390800e14d38c000c080263f0009c4806630433000e83b34c0007208f814005c080013702dcbc80120800b9b004d00804c08184310000d8800e0575d4000c08084af0001cc811a08077e90002008078,
  0xc7740005008000c108003cb05d3e100de08012411a5dfc8316080043f005388804808024b50d52b8800e95800c00060800a9f002500801005ffa000484fa19000c8134b400070a630e0003816af30001c08000e9196fc8801a19892c0006c9ba58000408003d1025290805a08000bf0544bc8038080de4d00259480400811aa100024c800e08003ad3ece908034056748005408031a903ada0831a080554f0038848052b4cfa8005a02907c00fe0815ed1002458817a0bcce40292273a80019a286cac00cc081bd3f00013c801e243328003a2b2c3c0050080077934bc04800a032fd0000c1660c800180820dd1000498800608081190016d4804a08001250dd18880ba1c4ce4004c4c7e4400b40801d7102c394815e0802615007a088276d8d4d400340fa2cc00120d32c0001e0800f31006c0c800c11da2c00481590cc0018,
  0x26a3001f40804f250382a8819203349c04a4056fd4004801f334001c82f4640062125ed0002808002f50079e08068082b1cf0008f0801239fc7c0028080014b080033d029215000608018fd002190802a080099b0e5704801e84b340003003546000cc080b6b300058880263af2dc00780800be9738c14805e080143b02f9d080f6068b1400aec6ead800f61cbaec032c156bbc0028080135d006bdc805a55b8400030037aa00048d68870000206ba8c00640803f6502757c80a408002570558bc80ba080010f025c7880d60805e2d00081c81560818b530000f081262601fc001408cb9400362be5b0006627946c00340807033006984801208003df0d83d880080801e07021a588006870904004e0805ae5001880800608021c100f2cc809a22dc40001218c48c004e60348000480800dff1a289080b6080152b005ef481a2,
  0x8081df0003b0801608020470188c4808a0fb490003008012bf0ae150803607c6a4001289e3e00030b78f40005a080011b0c4a7c808608028310298008028080155f002e5080da0803c530044ec8088791844016e0986100116042f1c01b608004b10da9f88124335cd000080810f3f0006e080760801e01003c84800e115f18002e07cb0c001a48b4e8041808a1d53000018801218b514000808015490151348004080142f00291c801424d77400420a5a7000be0854de50000548018078d74004e0b88a8000809c4d80022040a340006020e38000e884c9c000a4e99d80062048b84005408aaa6700002c8100080022330708c802c08d31400040800565155f648024080c5db002f34800e080169301aaf880d8224948006a080751f00119480e00894d39000034800419bbc400020b76380046080076105948480de,
  0x8082c700155480260800fa70048e080720805ed9003794806a0800e87001ff8800e080527301036c803008000a72293f4803608300370004c0804e081d4790000bc804e08c2a170000288016028c5c007808026b3002cf4801e2e6fb000c80800641004ca0803409437a9000018805408002a1129e10801e0800853003894800610e798000e0800fb303764c80480a01cc001608013271ba05080140af4df700000880e40801b4700410080d2080c6130004c4807c0822e8300078c878e0869a8000a100008312696c80060828c9f0005b88014080184d0a0300804008003130064808002080048100fbcc8016080011b891990808a080055d06a5cc801e08036b903b100800c08083cb0006d88038c17af80060115708001008012310c5508802a080009702202c805a0801163012e70805c080080f0107a8801e685f1c009c080a4c5002fe4814a0800b1101d8d0803c5c0cd8003acab384001818dd1c001a080078d0162808004ae8e080014,
  0x800e8700a474801808005cb00e414804c0803ae1001fa4802a08002a1043818800208022630038b4808850409c00120800e1d0351f080360800bdd1f749c806e0269d8001c259950002c020ab803ee081b4fd0000b4806c08efe4b000024802a08250730000f080089b17000022826bfc001e08002ef00738080445fbc4800300822d8d0002988060080059f41795880f602128c00a0022e8402c008474250000d4810008000431b5d3c800e03aeb0009c08023ef015068800c0802113002ec0805acac41400460b4d80000c172e7800126f158400c01e79d4005402750400200811179001c34809a08055f30006d8800e0543a40106100000d19a28082843f93380076061d4c004e080033d006f9080900803ec900a0b080140824ecf0000f8800408001af03456080020800503008e1c80041000013751074803806d2040016285b58000c13ffe0065a,
  0x805219007f9c801e0800d2b03cbc880d0956358012c082f1cb000240846a081cf0f0015948012080065301eb68804e034f24005401a63c003008001cd080045d02a56d000a0800c6164e3308020757c7000581ec120005a27ae840156187bc0002608000bf119f2c8070083f7a30002f4811a0801d53021c60802c08008ef3f9dd88046080a3d5000bac805a5a9318003e0813dcf000f14806603df00006008beb6b000040801e156e0c000a0801b730b1750803c3b98f800e60f6c04005a08006f700ffe885140333900050081bb5d0001108010080010100fab0801a080b98d009f4c801213a45800363ed0a4001c0815c190001a4802a773640003e01e9a40012080b0bf0014e0806409bfe800300896ef3000078801e05a654005c0c3cd4003c04489c0214083d3b700006c81a00712b400043e6004004208000e3056bf88036080013303ab848074,
  0x75620001208966cd0000a48016080017f6c7f50802a0809b9f004dac801e08039230057008038043d90005408004090061b880604f8a28006a08000c7086cdc80080809199011a5c80ee08006b91502e8803e080c8110001e480d0083825d00021c802622e8000018141410021408028bb072e8881ca158b940082080085d00bf1080380802ba301b5e0800a0955a9100000c800608230f9001380800808004c105e03080124af63c004ec83bd000ca962094002a0806bbf00e6e88020536228002e0805387001af48032024dd80084080031d006c40833634c87c0222104410003001a2f000a608051e300816c8012080560b015fc0801457279801d80208f800fe02633c00100a1053f00000c800e080474b0003b08004026088006c080135d110850801208005c9005d548066072060001e0803d9d0007bc803c0800b514a9214803c0803ff10224ac803207f21000ae,
  0x26c1000322214bc00121f167800780808e1f0005f8802aa2ba04006008001a362ebd480ac08002a51b4f5c802608020a112aca08004060eb800440803841000bb0808403c6f8004208020e3089fbc80760800301027c7880240804ecd012f3080b402e1b8018601fa340350d4942c008a08001f302cee8804808007c9002578804808008e9001e08805408d4b5b000020804608022e5008f4c81f408019ed000f4c802a021cc8001c0c522000023777c4000a0808cc50037c8802cb9e0d0002e0807fcd008034806e0800eb90079b880b20802a9705c82c807208006cd2cba1080c04c8ed0005608000c10226b48066afb05800c608030fd0027c4800a080016f4df508802005bfe8000c080007f080023b04c881001c08033a3002598802608063ef00411480905246d40006080480b004d308340080220f000750800c0800295080032b01e3a900ce08078070128cc823808065fb01e3b48192080011b05bab88014,
  0x556b0003808008cb0053c0802808000c72890b0804a349e4c000a080033b00652880380800abd10ad3880540800a39003b308022a88a6c00200800185012d7c804e01ae10045c0802fe7002618807e080ce990054ec80401cdd3c0008065b040016080c829003ae08038080016108001df0e83f1000408035bd0085688054c29580002a0801c81002cc4801808011a50278ac8012080020908003df007db9001208001cd065d248036dd65c8002408001a304bf00800c15b748011608034d304a4ac80b2080246b003ac8806e0800da301a90c801602b2f000683adf80010c08009a30118f88060080353b0193f8817406cfc0008a409c5c000e0803037001750804808017950fb60083940828a39000528820c02b54000245b20e800162dfffc000808000953b54fc8066625c10003a1a331c002a03613801329dbe64002a08128bf0000f08036080015104cc2c80560802987003d188004,
  0x8037f1000758800a0817d470000b4802c0800b89012f14817a1a15c80420cda1c80126080618b01750480520c42780006080015d080029302216500305601cc003c1b44f4000c08089f500021c800c01b87c0038082f5eb0005548016080055d0182b8803c08004c1238e3080021887ac0046080006716f20080440800445024928816808006ad0269a8808e09740470000248030080006708000719cab6d0032080083f00d868806408000076270008138c92e50006c033e280014080023b024310804008003290dd3d0801442110800400823d71000498803808002a502c64880c6080215b00252480640a4b3bf00000c81d6080038b14a008806a619d1c001808008150c1f8c8132080038f2806b0832a1bc48c00060800ddb01c3b0800e17e1a400de05a2f800187d9d2800ee0a8ca4100000c801208000250800199071e0900081028a800640806b39000570802023c53000a80b804000240831880064,
  0x806a7b00ec4c802a080006708001670324d9002a08002f9205b3c800206a1c000941187b8008082c23801b001ec3804e008003b3004088800a038acc0012080015d05cdc0803c08034810006a881881147e800300803a790190b8800a0801d391197e4803e04823800400f5ad8006e082301b0000bc801c28392c001a0800277299f808046080041b02c78480360806e9f000498801e080025902b11c801208024dd0418988008843998003408026cb010ef08072020004000e08010c9009b30801611448c0008080174110b78480108ad08c0108080007f08003f10b3d5503b6080189b24ad488138064c58001e08006830cd21c81f601ac4000200802c9f00100080040800a970c0c18801808019fd16e0788096181b24001a08002d701581880183c798800065f9a2c00400801f49007ac4804e370050003608196b10003e4809c08018c7002ae4801411d24401fc0801085157a648002,
  0x8004cf62b938801405c90000308eb160000a0800503843dd480080801bc5000efc80340802eb10034bc805a5a05a00212080ee090047a48106080021d6474f084e20800841080092b0022e5004608001390643e08020080340102632080ea08023b1000bb48052123a6800200341680042080b21f00b7f4801608002398946a8802a5244cc000c1e579c007e21291000c20802ba9040514803a09d3ff50000188014080374500e39080123b2cfc00a09f86ac0012bba3e8001e03881400688e371402e60800f950018308026080246b0131ec8042ae9b800010085cda700006080124542cc00b4080074501173c827202f6f000f40801fa50059288230080020b00744881500877d55000088800c41e3d0001c0804e5f0005e8800208014bd02623c80780800e0900ca1c803a13b1b0000608036ad021594804e0804c2d005868803008007ed037578807a193b9401a20546f00012,
  0x800eef0012cc803ea4f6c0001004f92000e002186000220b2efc00a408052c3000f2c805808691eb0000b4805a08001d30138308032c3d28c001c1a58e400745933fc00ae080037100c370800a0801bd700fd8c80786fd22403260269c0005886c0d0049a08090250001cc800a081857b000618807202181c004e0800a1f20bab8800cade2f0001e021a14001e080028174bf988018084a680086043ed400c608047dd0012708004052098000608003f1b7636c800e08007d3da2f4080040800aed0022f880060800e5d131b8c80ae080023b0bf1f08032081666d00038c80287a95d4000e0829731000080803a0803bb701bef480304ae194005c08044090089bc800c02a17c001c156f6c003c08006ad051b94810808359dd000174803808da4910000148094080188500f234801abdf5f000100800a578f7870805008370f3000410800c080b54b0002688028,
  0x871b7500004881dc080363b001e4082a4080006d0514c8803c080283d00078080960b430c0008cd944400a206a90000460d398c005408043c7031464802c46d65c00162b00980044080009d026ec0800c72b70800c008355df000368802e0874acb000024801e978e100024094a13700001880540811ccf000720823cdbd9b8011808003130bd2b881b013c5480044dc4bf0005a08018550047cc826e0800d5502dd8080060802a6b006774803208073bd012cd080520800aab00198c800285587800a208005171e938c80040800419a76e5c800e0802345001100804c3800003959e48c00e08a31a500007c8024a7269c00100804fa9001884800e2c2588002a08000535f977c809401cecc0032268a48010008032d10151c883ec080060d01d0308250080069d1a2110802a26bb54002603bbf0001c02c4180014bfb5500054083f829000068800c082ba810000b0803a,
  0x804207001634800608001a560f5e0807c080083fb3d07880aa080012500fa348030c08a7c007e019ec8000608006c50857e48024080044515f73480220801517013020802408b22bf000078801208004250098f4801a0349c0008a08004cd2f113c807003ec0401b60801e4918e76080080887c0b000050801e080026503da54803691fdc800728e18e4001685e37800140808ad10075d0807ca48128000608000e3042d74804e080011513c6b0802a0583a4000e01eb6003e81843b003380816ba1001960803608004c701454c804c080033d0e511c804808000a780befc800e0922269000010804207a594001233bbb8001802ac68001c080002b23316080361e975c0006aa03e8001415f04000a008011c346fc8080145525f8003c0805fd500046080de081aff50000d48028080080f013d3480f84ee0bc00120805117002fc0800a098e3b1000024805424f5dc0006,
  0x5076ac00042f8a04001e080015d053880801e082b93700024c804203e1c000c025c44000440800427adacc8826e3a3fec00960802a9d00c6f0801a09f53c003403e7240054028df400260981a650000208024351fc8013003c5580002082f9750005e48186080c5a10002d881840a8420024e3682f40016172b4800060801e3d03a9bc803608000830db8a080060821040032080024b2372b081ce080042d02627c814208138eb000630802408006d3006978802c080074f35eb10802201d25c0024099b54100000c80083f1e14005a084af03000220804e039634001e29a658003a080035503a9d481920e05b0000c08406fd00004880620800b510b656c8076080033b070848805c0800b8d001db0801e080009502cbdc801e0807c8001202dc3400460812afd0003d88284082f65d000080831c08015050141d8801e0801849054e4c8098080052902344c8018,
  0x80ebfd0015d480f63e82b0003a08745f3000024806c18e304012e08011630025e880e40f9ec0016c0849a80180086819500004880de05d534019e09b85000c608088ed005c34809208064c700cac08052080046300891c802608018ad03b6b0811a080277f023f3c80120801c4b0d7be880062d430c001e082e8f7000070814408005cf004f48802e0208a40042080049d0e84b880440800cc7481cc080540809feb00c9e880f0d5a7a8019208001f300b23c80764ab098001408024df000680800a08028bb003dec8060080009d119d3c803808000fb06334c81ae0800eed09ab60806c080575f012d98806c0814099003390803c08081bb002058800e09d19c013c08001f705904c8122080044f33cca080120801a2d00646c81743d57fc0246641d98002e06da0400840801c09043404800e27d4780046dae07401fab0cbd8008404a1400024517bf8001008004091be508810a,
  0x8044bf0017288038085208000c0522b0004605ed94008408153fd001ac48008080c119006874800a0289380084820cb00066081858700237c82ee18af08024008006fd35db58815c0800409010530810808002d700de60c15664d13c0008080c96b0008b4804e7979a8002210c0140036080434f010038800e0f709c000ac30e58005c07f2d0003c4b92c8000a080049d02933480c20800a8118a1e0800409faf8007408005c9004c7080064882f400360800e952aaee880a20e9ffc007c29c10c02d8080062f186fa4800a08001eb081eb885f01587c8000603f4c400160800cf106d560802002e0a0002e0e3e74001408000890509cc80400800da304e51c800c08005d5003894801e08008590c7de8801808e4da3000018801807f90800847fb4e000320258c4002408002f5005c6c8030041d1c000411ee6c0038,
  0x80092501baa480440a89c4001208003cb080061100497100640804813000708802c0800dd501457080401480b000486ec940002a0a49ddf00000c82409a6d4c04e60784e000561e2aa400220800e57015ab08026222af4001608002cf0d747880c8080af5d000b9880c00801b3b0717b880300dc6a8003a1aab94004e08007eb001ea880140800a570053b08016083144500012c80140b85c4005485c214000a08011ab128a008054358b18000e0801093165284802a084f193000188800a080010f014394803218c370007e05431c00464fbac800e007e458004e08029d700110c86dc0942a05000024801a08042190017e08004082194100103880a408001f7008e708034556a88001e12c414001207f578004817e368001208928af0001148012a66530004a0800949009d0c80540b09e40036080011b00cfb8800a080026b080030502efd50062080028d1ad1f080ac,
  0x8006bb002cac8240080043f2bb0cc80ce1126780334080025129c61080720d902c0036026880001e082b4e7000084801a22fbb003820802c2f004ee480da190a78000c7c174000102da3e0002a035d54000e08011c306d21080180802f45006080800a0fddc4000e0800a21007d3080343b7ca8000e07846c00360a8ee00048080032b02b91080d64e1e24014a2a35d00216aba10400322e8e00005808000292c5290836608017b300c2c481f8080e8c0032157010000613615400460800a3129e578803208052c701025c806c426adc005a0800259080025f015699001e08038ff0044cc8082ca92a800360806e7b0009e4801a082d4c7000508801e167fe4000c080013911e4148012055090001643d8d400440803cf700b3e48054080163300dd6c802a085820001e08000ef01217c801c02204400080800e7d005e248040,
  0x60f94001889cb8400102a2c340036080076d008dc0816208004b100b40c80620800823002dc8801808001190106488006080ae9d00033480e403e284012c01d47c00280802cb707f16480960800b47002160803c40c6c8000646a8ec003c60657c003205d40000e204a66400180392040036080157d001260806e080811900ffa482ac31f6cc002e04c89003720800269466cd4800207c3180046dc877400608bd37c006008a9b4002c2be8cc00340802821001cd48020082cac00ca08006492e83d8800e0479d4003608055fd00df008034166848006042b148013a08118ed00014c809c0820699000f8c800c082aba5000124808e08000a3026f588006080336b002db48014090fc4006c08001990952e48046b1c5a0001a78aedc00300307c40076080b303001860801801f2f0005408346eb000588805a,
  0x26538036e2c77ac004e74bbe0001e0800d8d0026cc801e0801a231fb8188070032208000c8c1e10000c0800101014f588026031f0c000a039e8800067271c4006808030cb006bcc8028558c54000203f4b8000a08004a3003b64801808009ef17d69c805a0800b1b0c6210804a08009f50096a4805240a8c80240080023b08002d70242e9028a03d414016c1723bc002c080504500040c80065f2ee8001206e25400760800139066648803608000a703243c813402339c011e080bf3900931881742fe2c000200854d7f00008080064f4c44005e26fa78005c080065500b60080120a3004001008002dd0063fc803c0fa4ac0006462f480044464050004208005ad03075480660800647c616a0810208002f50109fc824433bc6403e093010c000a080005308003b90ab90100361125e4002408a78c004408055b1002eac8024,
  0x80222b000d688020080352d020e288094100003b26df60c00c3490980036994614014c45b1f400ea0801d4b0017f0822e24be940060083092f00019c803c0801f7500226c80100804d9b00108c801e08027730163808096029394047c0bde1400fa08000e33ae2b8806607c11c002603f310000a0bd8c40030080006b12339c804e0800fd30117c0802a08c16a300003c8090708084009e400550000a40206c005094edc4002e080017f00dc80802008000c108a34080b425e0b8003a081d3e70002ac802a0805345002670803206bb84014e062fd00042083d62500003c802a25abf800300800b57001608800208001d300fddc801c01bfe4004a08485150002c8801c080134f000c908008a9de40001e08001f718ba14801208008f51290e080960819dff00151c80880800fe900597c816431def4032803222c00560808c3b00dba080288de790015c,
  0x80991f001b3c8020080016f00a87c80d20b9360006a080332f007404803c04284c02d8060424016c063fe4003801acbc0010068afc0072212ef80014bbc2b000240804135013a68800608005930373fc808408011c30040f4811808049e50003b481340a0861b00001482e60f90300024633018000c1b34b0005408b997b000018807408035d5001180800c02fa38001c08000c70a7df0806808b017300002080b2135bac029c59c734006608000131303d8801c080b2fd004ec080c008025f7005ac0802001ab00000a91029c004e5a6870006e08021b300532c802a263aa00012081dd370003748016d63590004408044ad0512f8800c08007730053f0800a0fcb1c00ec08008db00a42483520800a930bbda080b6058ea40052b5ccb0003603885c002a1443300002095bbdb000034801c0800d1f527754800e11a2780058,
  0x81357d0034b080aa080210d02084c84aa0804205028558800caada700052080017f73a07c8012596a7800144ac3600004080078b013ba8803608049ab000edc80060800d4f009360806808085a50037d08066090c0400ac0800cfb47fde480147482640030c23134002810bef4004808009c7001a4c8032020f60004c085e48001e081027d001b84805603e7a0001808007eb9fcfd0802ed37d8400e05634f4015a02baa0010401ce88005808885cb0000a88294082b4e300024083e608019fd002e54800c081cf5d001d2c801c02a06c00aa080279d00a73080669166c40010080e43b0073a4800e08000970cf9e8802a3d1f240010050b2c002a342c00000608008f900633c801a0ea7c0006408015490010f8800608e31400360800329012a80815e081193f0003f482b2080031d3743e0804c0801c130008e8800808009f5015ea88082080ff5b0004d48018,
  0x8010c100125480720800a990142c8801e09c00c001e080031d00a200801e08547c30000cc80020802b6d099c4080580589500042079c44005c0800a630026d480580802807010a64812c080048b029ab4800608016eb0075c080780925b0001e09129c0024026afc0044c6f1fc006005a454002815de2400a409b624002208000d343a3b8802a0adb14004a080508300074085680805803002af080c0080022d00a950803c0804807002088801a0803d430010cc8012057860000a01ff5c004808000170adf3481d008074e10003ec801295b6d8001ed81394001e0b34400084080009d080024101aca9003c0800137243dc0800608198410000dc801e05f8480028080124101222881ac08023f300db70800a080011901b90c805a0b4c4800360800265013d7c801e106b60008a08001330460148026100006502470080fc081acdd0000c880dc08027af00159080f2080489b0003c4826e,
  0x2e73400545e602c003c100002535f724c092bfd3d0004e026d4c006a03ff000024080033d00511880620800c912a8fa48052080048b08005ad003cf1000c1dbae80062afe8e40064ac3c4402000804ac300999481ec13b4b4003a0800a630022e0801e08d553b0000848042080078d0ec6a0804801dd30004aa4a73c00d008021af0009b480067a649000ba08054e901dc1c8036080074504c29084203abed0001a080153d00125c802a0837e7d000248801202119c00042899ec00380e455c004e032890001e1f24f400360281d8004208045f5009ba4800a080ac93000390800201afcc003608008c30020c08030080ba7f0003a0803a97ae8c01100469cc003a08002810800757005b6900440807b1700a8d080040802239015498800c58d190007208001cd25d93481fa0803263005798843e2f236c00c005dd8400de495ee00022,
  0x2279b8003208036ad005a048028080b6ed00090c800c1cebac001811a4ec003c08080ab011fdc8012082887d0007e080140800751003848804608001f73508ec83b60827abd0005c08106090e353000054800e084315f00050880b8080046302f0888222094f50100000c83208e98d400160802a0100ab1880200e18a8000c01eca000360804fb701ea9c80100800f4300a11c80960971e8000e08085fd0102dc8034960474003c0801d8904cdc4801e1b8730000e44f834001c0b2254000c0a48ca700000c801e08055b101153880320c53dfd0000048030582ddc001c0800925008fac80aa080576d000578812c0800e09029360831802b73002b8100001708000e9296541021c081169f00036880e201a9c400242426c4001e02ea40001e08b86c00020801567032480802e0800af3022b6c800e024d78005a080011b00fa6c807003e5a400180801475151ca4802a08007f7009c90801e,
  0x801aab01c508802a315fec002a4d01500390083447d0004f080400800c610111908660080b0ed0002d0801856370000060893fdd00003c800cc491c4001a794f98000c08098410002308022b911ec006e06cfd0000a0bc33400060a7fd0005008009f5004510800c08000c708002d705bc7900a6894dd40002080009708001eb09d2890018080147500bb8880241d4d90001e080024b0323fc8034080c19700020480120800c897de998800e0800655015d54802e3ef6700008080003d1b2080803608006df546dc4801e09fcca300000880dc080358f0031e0801a08004450800649007515006a08330650003d88014080051b2812d0800608000c10168dc82640800853029adc85825f36c8003a08064ab0005648008080536300400480d608006419fc678801212f00c006cb4258c0006080100f1f0ce0800e9dbc740016080095f01a83880860800cf1013c4c806402af24001a081522d0005f08072080c4d3000c2c809a,
  0x8001b1431c14800a0658b001569a785c003808006ad00eef48024093ad9b000034800a139c98005427c3f0003c080052702a2288084163b9000440800f070d2658807e065cec002e080191b0011d0801808003f1178080801208263b1000fe4804e066e40002a0800a490a9cec802a03e3e800300cde78004208053ef0066b4801e8026f8002008000c5080016f02b9a9001c08041b7002e808636080089b00453c800201b850003639ebdc007e080004f05a93880122fc5ac02aa08004a301aa90802a0800257983c64802018e74c006c2ca94c003a096a5000a2a3e0cc0012080003d779fe8800c0906531000030805608033eb0012448022080011b04cce0803008003d704d580800e0b707c00367a798800840800d7906ce30801209c92c0006086cd03000040801c08000f12c956880080806c830069c88028061b4800260801d350017bc802e08001bb010f8080a4,
  0x871fc0000c19be3800ea1940bc003c9ad464003c21193c00ca5d39f00002082ee61000b0c801002436c00360804cf300d74080061233840068a5811c01cc08000e50800503016dc502000802285039b6c803a0800313220fc8801408063ef000530800c08024d905dda880a808018430082e881c2a23ebc035843a2d400380244ac001e08210670015f8804e08004fd021794801c080010100f6cc8018080018503b9648042adc820001e080385f015cfc800808062d70003a4802e3a9c980050047ac8003c3db9200024080003508002c5061c890004081eadb000e7080501cf27000beb7801c00261105b8004691980c007a0800bb7005c988010082647d00007880f0080143b1722a8802c880f3000fa08002d74f07dc84347ff4540354a33ab40012080786100359880280800a97592ab8802c080011b01bac08004080195b01f188801a42d7fc0060,
  0xc1b89100000482a00d7114001c08021e900075c800637cef00024102fa8005a110c94001e080283f000c78808a04ce84003208225ad000740806a0800a9f0a19f48042647dd800320c404c003a0801499006570809208001d3066ebc8016080022d017340800808154fd0003108042458ad400222f845800600800a632109188014080794b00c3808042350ffc001c0803f4102b1f48042026c40001207875c00240969ed100000c803c0883bc00fc1b4b6c003e02b1c80256080031300495c81520734f8003605d25c00ba876e68000a08212110003cc803623233800204a9f180022080759d0086648056080834100e558802269797400aa1a4e9002500818c350000f081f8083f3b900006080a8dc17f00002042764003c08005ab0031948004c514ec002a0801dc5000ca8808c037fa00078080055778b2708138,
  0x10c6bc001201e348001808076df006df88006312cfc0048080398b00042c800c0804705000d148042312ae000960809e330023dc800e8ff1b8002e08298030001a4802619c81002dc08002cf080031300bf6902e2080202d0059bc80040322ec003e2e86b0002808037a3000a2080140807e9d0052188058080009d03e628805a0e53ec000608003ad00706880240807e7300b340804401d198008a08000472847a482ce08c238010419c900002208000e9080033d01af95001208050530074b8805cbba0e000160800a7b0071f4803024e16c000247d9b000046f613800f20d959400a857ba4c00b8080485900243c801e5c0b6800020801f1b0189ec800408092c5001a1c801e0800bb73acb6080060802ccf005394804e0805d4f006b88802a08102ad000144801a051ef000160cb2ec0084080004908001eb1513a500fe1b554001ce036934005a08008830025d082be,
  0x15ce5000045c36580024061e60005a0800eed0602c4802c4e507400100230940024080091d76fa34800c08019a30f7a34800203d2b00030080038f3685f08016050d24007e08002ef06c138801844e668001e0c44c4000e05f18000fc02c0d800bed8d25402e40802a7309ff74800a08033350006908044080109129e558802801ac280150a0315800142a7cf0001e2ebb240010506e8c001208000efaac310807e061434005a0800269080026b01a461000e0801271002ee480161aecf800f8080098f001fe880d20803b210006d48054080078d0151648006096fc99000010801008001d3053eb0807206015c000208004eb016be8814e09941ef00002482180800bb70014b4800a4a8e1800c60585cc00502189d400d2bbc378001ec7b5cc011a08004a30086d881bc080006b080007f15f8f1010e073ae4001809a18ad00001c807c,
  0x47e4400300824f5300111c8030080741b006abc800e080041900479880780807d630012f8802808005c9065808803801aa38000a0faaf4005c080118d0340e48082080059f9b4fd8811003e9d8009403c78000c00ed90001a00808c170010c0829a08079250014cc80762816a0004208acfcf00002480500810e2b00023c80c0080676f006f2c80469383700008080f47f00022080220841fa10000cc80d460d514001e080062301157880040801afb0037b080660715d4000e04adb8002408002394df30080482c10d0000a080021d00af5c8048081c26d000534801a08060cd012c28802808000e30323e881521fce5c02d403c33c001ac6acb8009c080d0a30002908064080006102bc3880120802e19000aa4803008001cd0bb1348012411f60001408011050067b880dc080092b002040800208011d11e42a4805e08004c7069a808044093a18021c080075501b64082260801a870d30448002,
  0x1ea25400420805b0f005c4080680928ab500001080c00805ca7003f7080221c107c01080af59c01280726c4002403eecc004626ed2800024d8b64002a01ece00054083152f00006880ba0800f7f00322480cc080014b08001b10120a5011a0800a8b001b088064d150b000d2080315d00210c818e4f0a9002340803c85001e6880a6026f7c001e08012fd0039c0809c08015cd004de8814a08039e50007ec8152080051500f2f0801018eeb0000e0800139103d3c800c10cdb4006a0806e81000258802611ecb40034080188500855c800c080085f00801c805a08000533cc3a8801a2fd31c0004080026b018d74803040617c0032080364d02d938801e0a4c54001c2a444c000e48f028004c080029535dd80800e0794d40030080004318437c804603f22803b6062c1401fc9d677c01aa35e5c000144d35480036080c4b70007048004,
  0x80008b08000b3556c21012c0800577c50e688030084d23f0003788014836540000a0807a57015d44803202fdb8002a08f2d67000064801601c57800b62604f4012a68c1d800260800d2d003854803a04ce480002050fb401020801b6b00224080be0801dd703e1b4819208000130800119869521002a08000a303369c80020803cb505e0288090038528005a0768d4002802b314005c080107b00341c802a08006a104d51880420830c6100016c80ac08b5bef00003c80f00801e6d0534e4820c08acc4006a080017b1ab3508032080357101070c804801b95c01920804d270032a880280f6be8005a08025d9001bfc8596080245f091a98801c08003df008790800808005ad2040e0801608cbc8f0000848020431e54001c6d593c003208001070800125068649008803f0a800020800293005654801e13e3b800463568440084086a669000114802408000830cb1e480481803e4004e08002cf015000801e,
  0x8007e10059a0818c8e7e3800e00801db3000b38805e75c234001acd1eb8021408107470013b080140802e19032cf8800a080121d03d464801e0c21780014080adf5002b70802a2f43f4001e0800761bad4008006780bfc0042040d50002e0801139007ddc805008004fd01f34c801c080003d03df4480689c8c44005a0802f7d00ddd88084098b03300001082d4bbff6803ae08001390317f480542bbda400080800f43123724802a55fae0000408016f905137880560e02dc004208000d3080010101a51900300253580018083801b000128800a080133704064480780800de76f942c804208046130005d080fedca81c008a08000e5080017520d14100ac08024a10032588030babb9800140649600016b7b7e4006e1f9dd80030080d945001798801273a86c000c594c640022227868009e08298130001dc803c01d1c4002a08000b502eaf081680801181002ae084c0,
  0x15772c00540800f4f044d74808208052810019e081f8785c1000380802e97004cc0800a9b93c40002082528b000118803608017f3001e448064415c14000e01fe58001068f5c80074073190004034185000560802077003c148028080058f009894800e08abf8f00003880188e98b800060806b9300112480a6080510b00069081100815fd90000b081660803e6505391c83680801cc90440cc833a080026500ee808104080268f0c73b8801608a9c3300003c801402c1dc00168f422800060801aa700521480140d957c0006081600f0014d88006034f94001e0820e610012708046084b52700003c802a080474d0277b080a20800dbd154d4c80686abdcc000c0802e5b0009748048080c1bd0002d4801e080030504bcb880c0080518004e0835d7900019c804608009ef00a3b080d808014e304b840807a0800dc70d152481b608005b32e462082f2084209d0000fc805a08027c100d3c8805abb418400ba,
  0x633e44019e033d4003c0080079d391040802a080098903f1c480285e0344000c080064900473480060800e2119b2b880244a75700012069a7400080a2c1c30000148082080b5ab000bb88002080433303e7ac806004e7ac003408000e30100a480020c0c9800587faaa8000c0800251013c808042081005d0017048066080178d01d5b0802a08003fb005bbc800c14c2a4001208006cd0cbd60808402188800420273e4004e089a86b0000a8800c08020c30880e08030a47c00000208137e700010481ba0b6e3800121bc90c0018080605301707c801201c5900014080017b052e3882ce080003d0b4c6c82b2080051b023f28801808012d1008a78804a080655f0005e48034081df4500155480440b8f3c0006080517900144880180800115033b1880040808c2700ce70800808006494c702081200800e27083420800c080384b01b0588046080265910c32c81021bd7e80048271758000e,
  0x8019490105048016080008308000c50b9f11000c08023270058c88014080075500f13080c60815dd900089c813208011ab0065c080ca054aec0122080026b02136880ae0802d6503932c801e11c2d00030095adb90000108024080560f00b2a880ea01abf400343b712c004e0800bfb003bd080300801d3f023550803c0318a800120adf940018613434002405394c018c4ee51402f40260ac00020bdf28001008079c90007c8809208004bd33af3c80d60801f97000738803c61e870007a06bb34049c08003f100639c800802283400040800b1b00744c8062080c829002b4880040832c4500006080140831ec7000478801c281e80002001b7c0004e0805683019b748076080016121e3288044087aa8900007080660803b230175fc83c008097930024f480460805b670073c8802c330d00000a7a8ca4003c080015d09474c80120824b870001b08024049998005c080124100df7080ea,
  0x80245f0041a080260809b930103ac800a223740005a08010790471cc80060811b21001080800e08001bb0274dc80060802d1f001948801ccb0a600006080263b0084b48024081741d00036c807e107430009eb3406400669d7b280016096c0a5000024803ea09220000608007eb00760c80820800503003b108030080030517817080b408000c1021f78810a07ec0400c4080109d11d0b481e2080cedd000ad8805a5846a4000a080a6ab0004e0808a080006d080059f049c15002a08004d50585a8801e088438300008480242d7584000c0800c5f0015cc80ae0801c3d01e9c082e20800293080040f00b635010a0bcd88000408cf115000060802a082170300057c80ba083f5db00034880180801d7b01be288014080330703ff40804e0808af5008e0c80488b91d40060cd029400047a78ac006e08008ad004630825cc106f8020c3eefa0000a13901400446783ec00281f0194001e080187f0316c8806e,
  0x81d2ff0001b8801e080461301668480780806c6700166c800c8fe03c001040100400420800b29021510801208116f500024c8020084050d0004e481a408048b900497c80b802034c0032081e67100031080640807f61009e588144080026900d6e080d4085e343000058806c0fb5a0001c01b0a8014c0801ef700083081de080336700120c806e10592800ac0806221002be0806008007611c10a0805a069e040050080095f00a7148130b2e8f40006080a7e3000c60802a080d50b00099c800ca8d7c400320804b590003b08046080327b0006fc80322733e0002a081db21000c4c801c080283d0439bc8014080feb3000194804608002090aeae08074437a0800c40f8a30000603e2ec0020080119b001b348064080144d00117c8044080e431006b6c80dc08013af010464803e87f8e0037808013870018b0805a08018b303b36c84860ff710002e95b6ec004a08100c100188080520802c0f00666c801e,
  0x8004450231b0800a0748a4000e08019310072408010d38ea000cc08051110010c88056222e5400340893c7d0000b4802624ae88004202212c004ec42508049c180002576b450801201e4ec000c0810e8b000114804e08012c100d638800296eb6c002e0800fa3001728c00c0e268001ca145ef4015608000530bf54080821640f4000c030abc005a02325000f00804429003b708008080015b079b80801202a3ac0072ae4e6800520800c414375bc803803e51c001c05375400020bba080048080013752f7f880880b986803da0801d3507028c801008007cd03a0d48018389d9c00180eb11c0128080118d000d9c81180bfbec03c00207e4004408046010004f480460800617b7eac08006088cae300002480380801f970cf9ec801208000e901e3e080660800833041ccc800a082ca1300054080140802ff90034888004653490005c,
  0x80275500af94804208030df029a68818006201800f60805b9700049c800c0812bc00b20800c5b9aa100803c0800527004a88802601ab5400820802ee707ca28809c080032b164a0080ae371634000c036114006c16aba40060080336b007b6c80060800025735438802008023ad000658802a082b31b00040c80d2acca500046080b567006fe4804208000719263a08062086cc0d00009480a208076c30002a88022087e0fd0000cc801e06d3c8001e887a6c0018080026b00711c80200803623001acc815436aa4c0212038720052002622000060928b3300000c8024027e1c0008080148d00421c8016048ed0001408337970003c880180800607019aa88004080098f003f90800c0e90b80030640908000653f064001a02dad80082080118103cd2c802601e178002e05d6fc00502359cc00fc085bec0012080425b0008b080a686124c004a,
  0x60b0400381a26c4001cca22dc0056a9bf58000608dec6700001480fa0800653005c58801e7e68dc008a08001cd0e6808800208027a700b32480662f9ea800109a462800542a6360004e36f2f4004e0801951000dc88038148708009a0894d89000054801e080033b0b9478802c08035ef007510801e08015b5007f04802ebb7b98007a08098bf00148c80844a00e400ac081a82b00027c853a08003294cc65082f0080074589fa108024080087121d108800c03bb70003c05ec5800340800cbb003c90804a788f74001e096b2ef0000208016080138b0198fc806e066f58001c0af560002428aa48001e08029bf048b1c8006080019101bb708002068fe4000caadefc00220851f2f0001b080f008007cd00897080846adad8011c4d4c50000a08061e10046bc801a08194e30011f880300804783001a48800c27d3f0007008016e502721083c2,
  0x80313904deb480423dd56000704c9ec000080895fe900005080be0800c830032dc80de08005290572b88020080026909a3888064100004914cc70806204267c00600800bc3001e04801608005a70a9ec0802c03aa68007e0d3054009a0800c61010e18801a08f1740018080b1110003dc80dc080085900390c801e080003d23a2a0806c371238008066852800340353a00132080cab5000c3c801808121b1000b3480c8044524059e080800f0003c081b03bbce00002080cad9001de4807e01f9a000280800ffd54dad0801408002810cbdb8800408004810056a0804a08f83c000c3a087c001ca9d85c000e244b20004ea5db740012082d5f9000b60802e0800e5d0140c480601a133c000c084f8950000fc80f04579a4000808010c90704cc80047e2a54006e02f3a8013c0800101010c20813a222df404c80801df904a6cc826808145b70014948078,
  0x80051151ac0c801c08000ef043584801408882a300002c804820a79c00040838f6b000174804a08001eb00a4f08054080048bda048880282437380006541284000c02810400a808002c5008e2c802010dfec00d00462b4000e16f49800b4080121d28a62085b00801105301140800c08028f7009a38804a25dc5c00460808c7b00952881080802e33000978803c0849e05000300803e08004192a376c8022048b400050030820001802f050003c0de74800d2080102146f394806608004e155fb6880180b40b8005e08050ef02a71480fc080df3300210c802ab3f1900002080564b0002a48010080006107cfec802026858c008808007e101a3ac802a080022d590448801e080099b01b7ec80969623a0001e01d6dc00e00800b2901c24c800a0a1df0009c0814ed50019c880a222c2b401b603dab803500800fbb0e778880883d71a8003642bd540074,
  0x271d000580b1d2000261ee77c00960285c800fa052e5402d039dadc05a00803ec9001be48030082b0c100006c803e648638002a0801e3d0069ac800602f1080010080835700ac68801a090da7f000014803a08004490542d0800e08004cd0101ec803cb7416c005a991648000c08050ed015f50807662247c00421be4c00002044ee4001c5e8a74005a50ff10007403fe38006008006a38e5238800c08000bf017ad0802e080346901038c80d20b5dd0007406c6980036080031d0183ac810862f4ac001e08006fb005090810008001336bea1080180821be10000c080620801c8b0132f480040800851191f34804e08002692743c88140080008b0cf2f8825e0802d430009ac80ea0808b0d0004e881fc080013d080059f00bc7100500800af101513080f041537000041d644800b004017800167ce7bc007a0800dc738b13880820800af308a7448164,
  0x3402c00202c309c005474d2d400a60645600024029bf800080807d39002cc88024080002f64d2c0802277abc4004a080042d01368880300696b800900f176800040825d6f0004e0802c3af80800480803d9701f2f8800a02bb6c00e00800b93264de48072080597500044081c201cc9400100803eff004c5c869c0800925008ebc80500813c5d00044c80122867600046080041b01896c802c080001f080015120bd250046080166d00ccf0802a080092b23de64805008005d50a92bc803a080014b06a99880120800295080045500d41d0030080269b00b4e480060800db7006f48803c330e40003876c7300004080cde5000138805a06c09c000e08009fd0199e8804846ae880040051eb8001e0593040036059640000609e0c400140804f190002ec803a088bd8d0000d8801e080c385001944801e0808f450004e08074989188002202cd840098172ef4005a,
  0xa1284003a0460b0007e08001a3016fa4801a08175db00046080182b483000120804115001da48082082e4b1000108802408073570006008002080269f03df7c80dc0803c11003174809e080062b003838801808e9b09000058801608088eb008064801e01b3900068098fefb00002080e20800be90059948006082d56f0000f080cc080431f00e7a880bc086c22700004084c008000e91be640802a08002650893dc80680c99a4001008e5e4001414a974000a0800851407f40804a01ef7400280801b55000bc480367f44300048b07a20006c08006550028f8805a08278270005f48018080082795fd84801a01c0d000541741a8005808000970220388036080004f03557480063157e00020080144d01be60806a0802fe700069c80f00b706c02360800a67045d408028080003d08000c751e4f1007e082664b000d5c8032080e609003610801e27cd2400be08001eb0430f8802a080697100804c81923da52002a6,
  0x1c4b800aa0801b41001b64801e080723b004798806c080c0d7003d308154080e8bd0025988014082451b0007c0804e15c37c00cc0800053062e548006080006d05758080045dcd3800a8080033b041c28803c080004706b610815e0268fc051c0809da500076c800a0800b3f07e4c8803604db440014080a76b00db04803608002a102b71880340800013080016f2bfd41008410000714999f880241ff4d0005438f688006202d26c000a0803c01051bd0800e080335f0119b480240805fe3005d5c805207f0380060024618000c080051b113eb0803c08005d19526088008085089100008880820d779c009c1010dc00120801093001ea88020081fff3000148806408000f102c52080440407a8002e02e29c00f0080076100411c807abe520800be0297fc0050158074003407e714007e08011fb0014b880cc08001b7080041900a2910290080041b013f7082be02d9c4001608031390018488062,
  0xaceab000aa5e1ecc0370089cac006e35cb60011a080045503b07481020801c4500342880900865e801fc0800cfb1e11d0803e0c919c002e0800151080015d07ef79007e08000711ac31c800e0529a00016045a74008a080fda9000660800c17c6b8000c07b5d00056080233504ce5c807e080026504dab8800a074bd40006080009d08002c50a2eb9001e080033b089cc480300800059033b4c801e09346ed00003080720801dc50dc50c801e080673100153080022e3f9400b40801877003bcc809011b3e401242d9e34020c04053400d608000bf3a396881a6098336b000014807c080097776002c82ca080a2b3000fc080061dfc1c0030080c0130081cc806208001fd00d07080161b855c000613cfc8003806a358001e099d16d00001c8046029820004207524c003e63f4a0000a080e6ad00011480ec0800b4700c9448048080108700850c800c0800277d61f9c80ca,
  0x4d32400100811f59000144809e0801ebb004438803a0800d0f86228480441ee15c02640800c7701938480ca080bc7700090080381f4810006a0ed0840060c87684000c0a5a5c002602483800d6080026b009bac8012080025f08004e10142990006080674500401480726708a800c0509e3800060804e3d0041dc80a26d4bc8002a9fc894000e08044d7049be880243a6810004208000e90a6c34800c2517a4003002edec002808340b500021c80326fdf6002880807c37000a108114082407f0000b8840e2fb4cc015408283df0000e4800810000537d15a48004080061f01fa4c803008014e300b15480660894f91000060801e080094f0057cc80140800c4117b2ac803a0801ce1005c2880300800e2106e9888030081649b00031881100a2c8800dc0809ef5003750800e0b6e8400182c4dfc003c5aaf7c00460800241035e20800629b3d400361bee38003c,
  0xc9a700012080bfa10002fc800608041350003e0800413e1c80024080b5a3000bd08054080016708002a104d8f9009ecefb6c007085e74400080807163000bcc801208008cb97d0688016242ebc006208196ed0001588034101875d0003c080120806371002fc4824e080227305ff8080d6080a309001674811a0804d830188a0838a0694ec00fc0800be1004b24801208001b71ec7b08026080110500cf7c800a084d13700009080380802969008f60801208016bd008bac802e0800b93023e20809808026590019f08012080207700e4c48060895c3c00421e6608002a08008ef3d5a9480340800c076cbcac8062080628d000bc8803005c788006606551c002a05a9b8004008019ab0011b8806e0c92e050000048052080358f00115881ac0804f81014b708054183608028608345f500006c812e0800c91006d6080300a3cc00046080329f0068dc806699aea800080801843005a08802a08042dd01bd3c800c022594009c,
  0x17f5e40150080288100080c80dc27e7b4009e080081505f4c8809a0a79e2300000c819a0815b23000580819c0800cb32fe128831a2e32bc001e080074513bd5880482a12c8003408000b308001910489610020049060002e08000f1080091d010be5001801eeac003c04497c0006baff900084080e1e5000df880240826f210000c080f2548e0400d603bfd0000e0208fc00540804e2b0008bc803009390400b40af49c005e1467a800060849d7b00003c808abd29e80042081b9110001bc802408000430691a4800e08102000d64382c400c008000890bbf44800c648aec000850b25c0030080065316e09480700801279003bc480c21d4d7804f620c964010a6dc3d801300c1d58004a08000fb08006df015cc500360945f8009408000c50800481017ac100200818e29000680805808005cb005730800c535e48001e080006d028ddc808a887fe8002c,
  0x80089f012f4c81020803e050014508234080003d3207c8802e591654006e080074f4a28b080403179d00030073ef00024080014b0197e8800e2e730c000a033468000c0800e950c3ba0805401c428009c080010d08001e7162a81002408111eb002e688012080008303cd8c801e08adf80018d53ee8006e07b25c000a3b6f88000602e80c00482b8c0c002c08003b9108cbc8096661d3801623ac234007c21953400a8080060d18bb2c84080370bc02e20801237001ab8801808dfd8000808007f78198088058157188001e0c34740026080037326be40802406f41800305a9d18014a2887ac00120334a0007008013ed0819008002aed3ac0012080345500059880a6c5085c0072286368009e3a314400663237e00100027de00002a900c4002808093c700396c80260ec6000042,
  0x80066504a40c80802454bc0078088f4c0028080298f00750c801808000ef07866c8050080386f0006bc80341c0a94000602f3a00014080268300e1c8802a08003f1121edc80060800295b8b038803c08002a10563e0802208018b3009edc8084080093546425c805a08035d5030060800804bad00010080575f01611080e00a14d00706470f7c008a08031910097b0801a5d36dc000a8d76c80006239484006e08001f71a73e0800a02d83400140811fd1002b0c80164cbd38008411763000142619f800460803161005634801e0805197003d80800e052fac0064080103d004bcc802c0801381002024802401a3a4000408f2eed00005480b4d8e7240014080448f00130c82e2618820000408000ef036f78803008010b1002d1880666cce34001a08047cb01e93883963dd2b4000602960000280800139014df0801e076bb40012080c3a700a4d0806e,
  0x800a9f03f31c86d816ae0c019e0c908000046714d80084080218500123080180d29c0001808726e50000908012080005908002930601bd00300802d6101e18c80380804f2503aa9c810808012731d5144805e121f5000080801efd15fa40800a080b04b0013ec800206f278001208000490528dc8052dde7a0004808001b10bd5d0801a0800047080006d6300ed0012214bf8000a08025bd07eb7c801e08ecdf7000048804808002510c3618804802f0e8002608da7e3000014801e0bf1800028080003d05ca30800e529c64004607a2980012080051723dccc809e08008e90030e880480351f800580812733003d68803c080113900da70801412a4f8003c0801a93005690803a42072c004208029750b776880a808002e36253c88048080041b0ae4c880eaa7919c00de08005e70c4e78803c0a61d004da04df7c01883423a4001008038a702a42c800e08000ef04eeb0801208009890fe1f48094,
  0x8000d311982c80c6bb02900372055bb4006008159cb000b7c800e89c7b0006c080164500d808800ac581dc0044080a04f00876480220813d47000408809ea1078c00b20803457011b98804a21209c00182be49400c4080250701c1f4800810a8fc000aabbec8005a08078dd00048c807a080012508a680810c0801a110d9c9880980814db500041883e20800a6700bed4806608001eb00ca088020033fc8001208016cf004e348084080059904525c80662c459001501a72f000a059ae700104081af9b0001b8805825dec8005408000c708000fb095df1007a08012530016b48006565c700034397cf8002009c470700000880780af9e800460800ab5002ab4802c0b9e6c0040080275f02ea1c80080800dd301d5c4800a0800977212eb080020c785c0064031284008a0800419018ab0801e08001370160bc802a0801aab017760806e33787400460396a800e6,
  0x800fd92ac7e8816c080067900414081f2080457705193c808002a0c4000a08002513a927880142456e000180800c61051430802408061cd01c978805e222b04006c3d0f2c002a0f15c000084d1a7000660801d89001dcc809c0807db700034480487601ec003a7cea38000208241cf0000dc800a08001f75b97d0802c01b298004eb5f3ac00b208002832073a8805a080398b04d184802a0feeb000080807eb9008de0808233d2cc00140806443005e4c83660800397007eb880fc080314b0031f080c00805323003e90809c0802fc30577888198188368002408024f7036c80802e08004a90fff3c8020084126f00007c8012081bddf000140804614f604001208001af008f10804808042f1000780803c0801f9d009d08800c0801d69042b70800c4c8438001a08138110002bc803408002411095fc80d2c3f6d800420805209002a8481b0080080f4216d4811a23ec8000143d8e08008e,
  0x8cfec00100804f19016704806e08002e71204d880ba080133701457c802e04201800f00803e0f04e04882760ef13c003213503800ae08003f5697b2c818c08000f1080024b0256ad007008013bb1bdf2c801a126af0001e080176300238482b20eec90002208008ef006d14801a041af8005e0418ec003ecd77a0001e080c3e9000c5c8046080024b0a3c68809c0800a218a3720804802d930004e08000c506c264815e1e1a1800300858171000058803408009e30089d0800c080032b092c5880201889f8006a1ab56c006c08171770000cc824808d344003c03e474000c02f4ac004e16103000820a167c004e0818cdf0000f08018d001a0003608004d504230c8006080cdbb0032b880c6080028303cb6483782c10b4012205ead8005408001010800335058d0100101397a00008080028300f7108042073e44004c026994012c080014b010a048062,
  0xc980bb000004804c032424001408017e1029a0482ac16cd3c01a20832a89000048801204ad6c0026084285d000308800c0b293000040817041002d48803c084ae0f0000308024080741b001f6880300f4908008605bdb40010539a9c0036080229f001470804e0800eef0167c4802601e4e800040802f05014f4080b051352000a613a25c002c0841ea300040c80de080002512110080820801edd02f97c800c01efcc0026080b755001478801219c28c001e08031990492e8807c08001c1661bc0829c32f9d801840800035c88800c04a0800ceb04b47c806621e560006408057010024a8808c08004630038c0807c08034e1000dc880362e44b4000c3c09fc004ecd0d580014169780001e01ca8c001008903f100005483f6618018000c08003df080052700a9210014104428002e0800265c7266c80203b32b40010159ffc000e08037a90030a08096,
  0x80220f0055d48026080503f012e90804c0800e95023aa880021c77940028080009707856480300a7754004804d4cc0008279a64000a137610006e8b4b3400460800b9b32224882300803067003ad8827c0801675015df0805a1b43f401a8a32d14003808528f100005c802e080035501da60804a0abba400401a1b4c004208009a3010db8804a0802027001bdc804c080181d012c6c803022641c004e024720000e080026b03e654811208001c9080061100a26101a6080a74d001f548052081b6eb0003308014080a6cf0001e8802a0800515005194802e08019990cad28801e3162e400c62ed7f000020809d270001cc80122f5bb8012693634c00dc0804903017b1484340800313045b44802a08019ed09fad8802202aa140008080156b00217480709da0f40024080868700a71c809e08000a7080017f0475f1006a0ef4cc0006080011930def0800c1f6e4800960801faf006bac805c,
  0x238d94004e0aaa78005a3f4a940054084b71b00009c80ba08029ab011f588044080283d023cc08078080624b0008b080783ebbe00004317e980030080092b06bc8880547575f000ba366384002a02d79800a267806c02760c24a8016208019c70b94e4804808031ff00407480260b0098000cb35ba0002a02d004002a080021d080023300c9e90010080001f0800067072b29400e0804a57010fb480fac02e6800a407be00007e08006530087448190b1d02c0186282318015e06dafc001c0b1d74002408001a303b304802c259e34001eb84c38009c08ab3000789063a000fc0b8cb800b8082f89300019880300802d890118f8803219fe3400fa08019b5016d408008d10a1000c608011a70022b4812c081045300442c800c19fce4003a08000f162fc40808458da18004802821801be080089b8d7d748178,
  0xe8ad800d60408240008080187d06e80c802a361da8007e080007108003710408d500520245b800f051c9a801b65e1a84026418450c033266d040002a0802417002ef480cc3d83ec005e080a88f00aa88803e0801e070cac4c801608012b3159750806c0802029009b28800c080006163360080380812b99000f1080a222ba6400120800a3d00dcd880400d9f6800022e3714003a19a3d0001408023590098488028080017b5a9618803208005fb01fa3c80483ef59c0012983ce000301f70c000120800cf1200fd480549061340076080006508000b30f3e5900c8080009d02609880164ab4f4006c03c30c004a080134f3c1de080f0b48380024c0235a8022e08001c1080065500edbd00d21d38780142080044f080074b0063fd012208001f70800293008ce1003403f168003008015491572188020172478004202e66c0004b6532c00140ea5840058,
  0x8204a1000594809e022d80005a0800293016954814a4e441800480802773001b88800c0802383005a70806458acb8009e8a973c00160236a000300838c33000600801e72f234009c0813729003b64808408000d31c08cc804a0800de5005b1080f608887400cc0801c13001fc4803008004d500cfa4801c09458400481b7fbc0012080032975bca0800e0b734c00040800281d445c480180800b9b002574800602d2400036aab74c00a8080017b009f2480eadd8ad0021c6c5838009c026ac004ce0801d3902ed4c801417456c00840800427046bc48046ab49c80008080011510f1a8805493127000067c90ac0064080062b02f88c80c0080305905eb9c80620800b294b69c880660b5354000608007619e5b408006080179b00205c801204ef50005201cf2c0008080b6db000cec8010080c133000ad4804208000894aee48803c08000250800265100ec1002c,
  0x6eea8402ca0800e593cc388808a080623b00053c805803eb740054080022d3878ac804e08006fd6d1910800805fc6000160800265080028d00ce05000e493b9800d80fb1f8003641240c005e0803001029a008074458ea80028031818000608014b10161ac80de08000f100ed00802a35739c000e0800a811428d0805208122270015cc80a808003cb06429c814425518c0084080050b031fd4801e08039dd0597308006085258b00003c804408a0f400be0805fcf0033c085700833e510001e080720803605003bdc800e7569e0002a08008f5082eec800c08018a700bccc807e0a6882500000880180833bb10008a880700f9f1800a82dcee8001e0800655002664801a4e32c80054b9da000012080015102240c80121d2418000a080017f0968dc804a176f500042245fec02ca08043b5001d9882100800f5905ae3880040f2cd0001202d6fc004e06ff90002a,
  0x4000003670480800e6eac2c003008004c1003014803008000ad08001fd03e4050070080145902211c800609e9eb3000018800c082268b000960803c1bcc18004e082a45d0002f4802008007b515a1bc801c2b4e4400cc08033a300d6a4800608006df00747080ce39dd6c00541827f40004080019908002e3008cf5005c080af430004fc80d6070740017c08000a315b2a8851408020b1003f6082e8a3c9500008dd5f40002825a49000320cb6ec000c046c0c000c08053630091cc80720809a5500d6a88034080006502c790803c0802821000618802c090271f000040802408005b3009d58801c080dd170075c0800c080020b59f358803c024810002c0806c9b00701880280800eb90083e880420800373004efc801e0800053464178803208068e10065a480d60800bb90320b8805014bfa80024080110b000f50800a080445902457c80326d3a08004e0807087000afc80cc08cd8c01866707180076080152506a8248170,
  0xfa1d4007805acd400040801e2500968480080b299400ac080330700195c8060080166900752480ea081f80d00009080fc04c728006c084ec17000120805c24c7a800360802047003a5480540470fc001202bed0001208062830006148006080005914d8008004074178055e08007cd2d3834801410f8f4001e0803ebf0003f880060826add00010c80340511bc0014080095f26c6cc80161eced0001e081ddeb0000848002080139100175080640800d2d0441a880060800ab563f6b4808008006a324d714819211f5a8002a2a283c001c0817f5f00254480620606380004dc36800012080276b0e6064800e0803e630310c08024114b0800640800137039d50803e0202ac012c08006652482fc800608002770666b086e40800f290012f8802842b3e8000c3b80e0001e988a4c004e08eba800740813481001b2080181277f0002e03ebbc002a,
  0x605c080010100001327e77880180810ca90001f88054080098901c230816409e20b900000880cc2bf5d0054c080bc6f0001788004081b49d000210803c1add98004a0260ec0042080a3d5002a2080600800101080012501166100228cc37c00320806e810116388010d6ddd800120803b8106026480c6080007f790428805c0814c1d000bb08016060534003c0601740030400674008403da34005408040a30498848018050b1400a2080033b027378805021a1f8016e0a156b100001481da07128800e40b6ab0000c08069890055e880940305d0002425a4a8002408033470078c0808003b3c0008208000a39401dc8066226b30005008003c7003c1080400801b5504c35082c00bcbd00124a58e68007e0800cb90685ec800c02933400120807d390015908078080062f042360800808010933baa30800a08000c502a62480b6080a6f7000190800a080151700632481ac,
  0x19a538000c3293d00096083bff900021c81620805c29000a808176080a80b00883480901c732c000a0800185102ae08030081169f000f00802608012b9001b6480041e5574004e080259d10419080320934cc00286eb734007a08c4921000058802e0a728cf00000c809808013f933944c807239acb8000a0823fc90001d480061600f8001e08145bd0023dc808c0800265015f2c80840a4a3400fa08011ef003ac880d409bae001a2080028d21df1480d8080116f09222c800c080025f022f74802a0d2a80001208004a92c039480860800bfb7291d0804e08548c006c0da69c011208019ed05ecc8829c08bd3d1000080817e2fe674005401d46c000e081a69f0004c0804c08036d1000558807407aa4000901aa6a000480805077015c7080a20505c4004608026c90008408078080006108000956693310012129fe4000808130e10005e4806429a5c4001a08006a30174e0803c,
  0x80621d000420807e080142110eb04802608026150e2e6880049d3e90000808001910a87008004080048b01ec4880300800359021c48801e081460f001434801e0800a310022208050b53e80006611ec6400d8272554020a11fa7000a208ddcc00b8091c740042076428001224a08c000608004e10063a880861f4d7400e408008530213a481f208006f1199fd0804670005c00cc0800e6b001d7c800876a0fc00a0235f8c000c08060790140f48078026a24000208027ef06c53080d6080164500405c807e384498003001e768009c03b370001a4c4f2c00d008026290395c4830208000a708000e3ba50790006317c8c001608000ef9ff600806208087dd00197c8006063af0006a080109102d6cc808408008e910e3cc80120802b97001ef0803208009a30bf3ec80640804a5d0004748036080038f74d01880a80800b8d03a8a88006080244301a37c802a08003a1004f388030,
  0x80408700043c80d008132d90001a48048081a7590008c483c61b8bf800e0083d9b5000088811808203a10002e8801a1222dc00360f245800d808018c1000c88807008001cf1c1358800808173c9001058802e08002a504b4bc801a08000b50800469030e09001265f38c00360c5e78001015d45801bc080775d000bd0801a0878c910000448024207bd4005a12904000460800f4f0ca80c803808022a3001234801e081efcb00011880180329180064027f90002c08039eb017cd880ac0800b6506ca208054058b480008558008001c0812c53003cf080020ddd1c002e05c8b000027a34c4000a2888b800480e23f8002a0800ffd0072fc840a080e4f500058084620800a3d05a49c805a80bc18004e1f8c8c00701a7e1c00a40801247000f348010103704000c0217d4003089cf4c003008004d50b2d1c802c08079ff009cbc800c96133c00be,
  0x814def000f3081d62aacdc008a87b0b000481e6940004c109848003004ed980036080031d0dacc4801e27e760001e01b2f4002a393b1000180800923153c608002080060700cd3c80460928b0004499e278059a09ebdc004eb2f5e8004608010c1002f9480300801c55015474803608000c505c2e08006080485b0006b4802a080052901a7c0802c08b58a70000b881906b1e88002434170000e408018770a64588024595590001e08022e503c8f4800ed93678002e08059f500996c801a080036d024a188108080d37b000268803a1a0364001208000b5a792208008213890001e0800ddb0018dc8192383ab000461d5e0c011a08331a5000930800c080007f1299488008080071fc8af98800a080075701bb1c800c080015107ad2480921f0658005a87e254005a03d450005e08000d3b34e64803687b5f8003c12fbd0000e,
  0x8041350155108038063ec000ee092251f000024821e420e7800220800da37afe1480080502dc00301d3e0403ae0f47f8012c0801e4f19e2c0801c03301800784b232800780214f800aa080c06500024480d0080116901530c80181000013ac35e4803008036f700470480441e29b4002808023e3018d8c801a604dc800366411640070025cec004a199d48001c080125300eb808024084227d0001088056080030527b5f4804e04a8f0005808053b90099c0809008002c50a09e0845646d454006e5058380012080175d23e144802e0800283030a68802c087abab000040805808003c7012cf081680801c990f6cc080446158f80004080008b08000bf0a5211006e08006cd0d349c81200519dc02580b8fc4000c04be5c003408000952c4abc804a08010790031d080460822c2d0005c48038305ec400a80676fc005808093d7000294802008005ab00c5548142,
  0x8002d700d190802a3fb84c007c0800971053d3c800c18000114113248018cbd3cc0036080821f0033f0800c0800265068268804e031464000608000bf2c1db0803801b62000340802033009b588062115abc009a080271900138080060800515496704802a2e3b6000064e88d4000e080015101bcc8802e0aa3c4002c08006a1098f14809cc3659c00608cebac00940821bc50000848012080004906900080181ec150001e4607f4002404ead400a2083a60f000498809c08011f5001c50811c733678000a0800761142d34849201fce0003808091c9010b108022080102127e70c805c06db7400040801efd00791480180fb6f400060802b990128d0806637457400a40803a5100421c8024a6f144002a080468d002500801212f8cc00180803feb00ebe48022080612d019db8805c6f68f00004083b1d10004988018080a3af0006d8802003d7480004,
  0x27913400ea08000fb0df0d0800abce59c003c082bba700009c801a7242d000220aefb40060040a1c0026026800002e9870b4001a02257000041a3b980020025058005e080006b286614809e08120e9002e70809624ee94002808010b1458afc8002080fe270002f080120bbf24b000004802e024ff000029322f404a8c5034c01c8081fc4f000084803e0800611047590801c080da05000768806e08026dd0ad9b4801e080004905218080540808d0b008e28806c0800d8d2d4100800a17217c004808000c718b4b4801a085d6f5000068807045b11800120ff23400480802965003bc480c21b31f0001808184670003a0801603215400140c308c00340800557008ff4803e0800dbd071eb880a83be648008a0803c1704e9bc801c08aec8500009c802a0801349006e28803e0800dab03888487aa08328800248adea000360b52f40012,
  0x52e31c0046080ecbf0001b0801872c84000200648800042080024b03163c802832c3dc00482fec44005a0cf9d8002406cc600018085a08f000030801e0804513035ba4803808615c002e080049d00b80880500800d01004fe880d20f7d540244ccda4c009c08006bb002cc4803208009491b2380803a45fcb4004a08013ff37802880420801e710063bc801608005810253c8803c0800869bf1b70800e08a95fd00001c8042085980f000050800428c6f800420800679b4873c82ca75a95002b20806e95000e1c80740812275001dec800cc9f10c002e0eabd0003e080cdbb008b24801c02e26c011c080018d0124b480160800a310b590880260811359000314812a080628300bfb880780801279037ed880020805bb1000f44802a1df450006008a174900005080540800bdd3d14f88006080047f0049ac801608016d3034d10803e08004433dc0e4804c0802669000d5c800e036200010e,
  0x44cdc001e08000c75168a080020806647003e2480240802a55031c848072080006716d3b0806408008bf778a88800210990c0006033298005a0420a4007808064490223e4803c0a8f3400300825b5b0000ac80780802089001084801041415c0056080378d048da082fa080813b002b1c80fc770bcc003a08002cf0e2b00804e0882840036a9cde8000ec70c6c007c02a2dc036808355b70003c481b608004b103183880300801dc5005848800c08125030021b0800a92ae94002a08032ed03ccd880540801fbb000720803c10000433178f88002084c2df0000dc800408000a30539f4808608032090005b08010081341d000210803c0b64480006080592102ca24802c08008e1030cd4807608002d70103f880c008006df00823880c20802195000b4481da08fb7001600802ff50011108128b7e62001ba080055119382483200ce92c001c0faa64005408001eb803634801a081698d000398804e,
  0x8060bf02370c802a020c88005cc7a530006008019fd19dad08016083361d00012c800c0803f0d009e04804e0800049080023b031dd1005c0805ca701b448801c0801591001860805a0a23b4001205a01800380804eaf0041f880940801f5117b2f0804e0ed15c024814a2ec03580d587c028408a1cf3000044803608128050000e080100cca8000360200340036081ff19000138801224d1dc000c0800e8f015c24801a01a4b80004080004304851080500800e27002f50807e5541c400365cf618002e0804b430010bc80200807cd5001f0480160800265ac93e08092080cdfd0021dc800ad6a32801f4653540002a04991c0012125d98003c530150003408018df057fa8801210ac1c011008035a10192bc82380800151274d64816e08000b3080010d01b169034e080080f11f88c801e0814dcb00348080360800a99c38814801a0804de1030520803c080023308003fd02492900360808df50033948010,
  0x80015b08005db01a5690026d933c4002e080f257001080801a08077d5000adc82160801bd70018e0829e74e8e40036080018508005cf00cb89003c0800fa304d100805a092c4c007205a85800564f9ae4001e0800d550545808124080399103bda8807808b400700007881260809a7f00cc0c829c0bb28c00600c5ffc00280e36dc000208017770028f0801e080b91d00169480220f66f000367184ac00147e3cc400280800ffd0021cc801e08003d101a730805c080007f08000d30378990034080061100f51080080800445025760802a080046905057c80100808d0101071c806e2a1c7000821f5b34001e084323b000090803203d064002e0801eef075b108018080007f12f5a080743c4ce8001e082c83d00005c836a55801801dc3777d000cc0324f80246080050bd7f884801e080003b0851b08004033e580086082b50d0006ac801008002f90950f48072145c68000e08001c90524bc8010,
  0x5693c8004608256010001748446cda2a0000608043f100078480060a07949000008805a224114007605578800480aef78001e88d8ec00180629340038ac68c4002e01ffe00026d707ec01903376d40086082803d0006e8803a0bf07c001408020c50855d4815413095c00d208101f9005280802a08004d5003dbc81e608005c900d2608168080d939000f3082dc6eea88003c1cfb60001836c750008a041ed400020817c6b00015880125dfe5c003008003b93f15ec80126e74700024063ed8005a0802c7708af4c803c0dd704007208153490009088072080002f120d6c80ba080056502b1c0834e0868c3f00011c800608622db000028809a39a59c001808006855febfc802a080163d00bd60804e0806b5f0035dc80420267c0009e0b4b5c00420800313012f8080180a14700048080e447001dc0803a08178ed0001148012,
  0x803bff00d16480060824e71000f60802c08044ab005ff8802808000b308001a5050a190024120bd0004e08008ad0eea7c80fc0d3bfc008a3b0b3800ec081e21b0001f0834801f1600088080ffc7000210802401beb8000804ea78002ac06cdc000a04f0b0005a2e791c00c203b3680058080097111d9a8808050a6680022d154c4004e548b3800261618cc00121d0ff8004208017f500153480ba17c6e00190080004f08000e5770c41027608002f502538c802caa240c004616b6f0001a080040901421c813e081b67100034080f455fdb8004808005f315832881400354980024080006519d48080580837a6f0001508050b44f70003c0812547000ab880107a94d8006204198c019209b043700001081480801cf302bda0808a194de4003608000a3080017f04e421010e02433c00300b2b8400140881613000074801201e6680030,
  0x6b8e00001a0803ebf0069d4802403f12400360a4cdc300000880186d1038002806049800240df71000305c4330003801a480007e0806ceb00cd3481a808011a51b3a5c83fe022ee8005408061e10005b0801c080bf7b0021788084094990f000030801202139c0050082e247000074802e084a8d900003080423000003c4b5b4c0420814ea50007f88020080c4bb0007b880240801c4b006820800c579dd80076081adc7000324803608000e306bf1080560801025002b948034110a6c00ea1168c8007408002095686a081b0080008901a2008010080043f0ac6e080a403227802b0278058015e08024dd0028dc80a2081b1210003f8800cd4dee0001008000ad4b690080140805e2d02a698821608b16fb00001c800a037c38002686c77400ba0a13f800040802ecd002b508060082df71000330804808011e7003480801e080071f00837c8050080018d08002e70100050012080762d001e80800a,
  0x34350000807384000c408010e7005cb880540801f75000ab0803c08008bd00583880540800b1504cad080080802c4106a2208054078b08000608343490003ac80120802cb30041d882820800293019d8485fad2cdf000180aa0e0001e0801d3f001ebc805808ac51d00006c80020356f0000a3eb6a4002c08033f100524c80280815511000174803608028ed0042488014080009d017560800a083e5c003c080014b047e5c80265afa78005808bd48d000018803618651c00620815155000488800a01d6dc0030083677b000414802a0ee3e000360801bbf07df34805a0801855171a8080060800f53005f648018084ca8d00033c80aa08018a7002fb08046080031d2150f484aa08003a9080049d003e1100b4089ec800a21921d4002008f49e100001c82e608186250007388068092db80006033e54001e08001bb012ec080120800e1d02a6948052080017519e798804e41820c005601ead00118,
  0x80013d0360e08042080010d976b7c8004024e1c00560800359017788800408000e30f3420803c1d5ab801fa4aed1403ba3dff00031008066b9005ee0803e1c3c3c00c60209a80066baa4ec0024080033b0111d48004080023b00bc04801e0800a610b028080120572640026080020b337390804608002d700549c8008080546d00b9ec8010023f4c000608c024d000078801e0803b5f0014648014080038b13982c81487ee4fc001408003a11e181c80480821bc30001cc80d6089c0b50000308024a8a458013a3aef7c01361b778801be8e531401a852d48400ba3b0808009e080018d015bb4800408002f501e51c805c082544001c0806db7008a9c80380805fa101e56c809a06471000487ef420013204412400020800ab5042b488006089853d0000748046080008305ca60806e0800dd31b39a480780800ce300c77c8090080cbd70002cc800c038d0400a6,
  0x80c9af00165c8002080ea43000110800a08009e300291c8012025ed8001a0826a8f000b74801042098400060bbb48006e0997cd700001480401bc7d400a408004cf0038fc82aa0800551002d0080140a7a08001201d644000c08011ef01d61480521cc72800080bc7280040c10a88001e08183cd000e34803869869c00040803c0d00048c8030080004f057a2c8002199270007608024cb0d90a4802a0800fb538e710809e0784ac002808007c3007cbc803e4569f8013e08d6a4049e1f541001bc08018710b5df8809a080058f2e73ac801e01a718007e0afc2c009c0802a9d001e6c808c08036e90444dc80a0762e7c001e0817701001ce0801a1da40c001c20e92c00906516b4002408007610022a480060ab24000446050d8003a08000fb25731c800c0803235034074801a082e11d000218804808003ad006a1880540800ae5177ec08090,
  0x47938c0016039e4000120802ed3007c14800c0809b2f000834802c080970f000b8c8058080103d012e04813208011050014b880ea0800035100344801a080205f06b9b0800c06d678002a10c6340010024924000e08005e76049b8804e0809de700c7248052080006b08002950a951900600800ae50031c880ba08002dd022584821204e4f00010080a2c5002670806808028970078e0806a037b54001401c19c00ae080092509018884a4080089f22e1408024080c4eb0001d8816808014cb005228805e080060700dd1c801e028e300024039498002a0800d3f20af6c8030798ec4002a08045f5015ae0806e0802f410027c480040e247c006202673800940933f0001ea5f4ec002060bb0400123c307000b208001a30162e480680dc3dc002e082dc1f000360809008149e9001d40830e66839c01e6a69f2800c008001f3076808824404a1900008053d400016,
  0x300df40018446234001e0807ebb0007b8801c027b1000300b9eb0001881f000004208112a50002948018080dd0f0002ac803c08042d3030d5c80860800281007df8805e08010e7004fbc810a0808f1d002488804201afbc025261501000106a1d3006660803e410520a4804810bd74001a042c20000a08002c50260ac8068312994001c03585c002408038d501077c801a0516c8002e20fae4006c21da34001405441c004008607c0012489e2800321e70e4003c94adf40072080479900de688028355d28004a08035330014bc8042085bd770000e0805e080092b1617cc8020080045d02515c804808f5f400103807b4007e0817aa300022880240c52b0003c0800b5d01df88805408016e5010170812225189c006004e73c013608125d70001e0804a08007f701ee5480ba0801ddb09ed68821a0802d1f000624835c,
  0x84444000e0801eef004b8080280cc030003e0250cc0042080df2b000370801c020598001808518cf0000d8806608000c508001910425ad000807870c001e04d050000ca62788001e06d64c0024080366d03ac3c800c0872df100004c800c2fd6ec004e1898c8002a10da040088054eac015c910ac4029a08053150031c8805603201400361950e000241666d800ca08482230003cc8008b2078c00cc0f8d9401b610ab90004802c020004e08425d500040c8030080300d023294801c0812f91000114819e04d5b00122080050b038f8c801c0807a590004748018080130d256d648012084dbeb000060801220cb140030080136d001e24802005a01400a008000e904239c81b60802467001bf085660801f6706e9ec8048129fa4005289bbf0004408069e500d46880886a6248005c080035f004e20804e11bdd40048,
  0x95428000a08070570067bc802408004250ac56c8020080102505abec801e08052810052c0802808003a901d9108048080148d0a6920802c0801fa5026758800a08029d703e9ac8018080179f0dbf3c800c08162110002ac806e03fbf0000a1ef7a4007208004811bad8885060800043080032b166e7500e2080082701a74880c00802ba90117a88056080e4cd0026cc8348080122900412c800c5cb1ec00180800883005024807c0800b8d17d27c802c01e3ec001c08008dd138c24801808003f10d63a4800808018c10020748042080009d016e08800c02c4200034044898003c0aca40004e08001f702450480660ef7a8004e030714002a08000670800089b2d1190042084914100036c80660800a61039dc88002080161320b8d48030082a7a90000648198080052900998c800a080016108002ab01d31101b00db6f0014422135802ee0830be900006c836c02ce5c00a208000710800335132331000c0812599000228806216a714003c081b2950014748010,
  0x8000ad02465480180802573000a2c803808f85df00001c80601acad400c6080069d591830800608009f70ecbac8060081574f00085c81021f5880018c080836f000268815408420550000c080bc2131d800662beeb4003c08064ab001c7c807c08000bf194694803c06eb44005a0802aeb01bf608024080aa570005888024080017f3ea0308080080224f023e90805208034d30004ec8072037f0801d02c76b80144080f6790021a08006080060d00289c807012fbc4002ca920dc003c08003fb9e243c800a01bcf000d2137e74009008179e100204c807e080c73900021080180801b050da0a0805408002d7138fd880800801d350c76288366026354018604dc60000a910d340066080043fc4398080b60bfc74003c08004a308007cf0048ed02fe08000c51d8260802608003f105e81480220800c070938d0809209710c00c4080336700069c80781608fc0026080844f0023a8800c404e90003c,
  0x80bea90039c4805208162a3000d20801e08006a300918c808c08004ff877094802a08013190054c8808a01d7f403f6376cd801022cd0f4000c7add3c005e081177100042080200b46e000400469e0008a03507c00125de418004e08003e55a55448018080a7ab00057c805a539538003208002d70432ac801c022e840048029cc40048271b6c003805ec7c02bc0800dc700da3480680800dbd105a4c80060901d350000288070080314303f648802408018c1118ec0801408006a3006508802401ac90003c0800623002ae8800a08006a1002a3c80321905e0009a08021b30075248006080114501512080185ffe500002080327701d72c80480bd9063000004804602559002643003d8002415b1c000ae026e2c002610154800120804e2b00358480fc01ea94001601b4b0005005aad000400803aa9000930802018eed0009a,
  0x87024005a156ea0000c081b9790002e8802608001a30403dc8028080005908001c908bee50012080051100313880140802db3019be080ac08000c70876a8801208002510ae9fc8050048cc4001615adb8001417b7f0001208000650e9f5c801c081ed030006e4802a0819783001a4080480802209008970801e0800029056b8c81740800871003324803065247c006008002c501dd54802a369e5804260803d9d0014ac81a4084bd2b00005482d05c6d9c00080802173049624802a0800377007000801e080083f1095a4803a080b8670040b080260355e400060811a3d004138804208019ed004de4803a08000ad151e0080020800833ba2c3c800a0800e5720b638804449cde000600815b1d0007a0803cd3fc18004e080f425000784804608009434aa9008012087a1050001a4804a08000c505c678802405aa00010c080025912fe28808c0800f250012d080220800e750576b4812e02a5b001720801e2f0018cc804a050ea8005a,
  0x807621001a98809608002650332a480283df584004208007d3014b68801e78542400720800347029aa8814a3fc5040006caf2d800082cc708005202bdf4008c08088610001cc80be08031a900078081e84eea10031c0825a470001f880ae0800053064c5c808408015c500459c8030080b6db00036c802a080028d03732080320801933013b14801208009f7003328802a5f779c0048080952700169c803408002dd016b3c800608006d9019c808008080006509625081084cc120001c0800463054d08802c0305f00100080003b05f37080360800f250b4bdc801a072b50000a655af40018700b2400145eac5c00ba080016f397f1086c6289e2c001c0893d9f000054807a0801625002e5880102e3c6800da0800419d34d648028080e7df0002c48018080066501ad84801a019f100048080001308001251f1a810048080006708002bd05d2b1007008063ef001a10802460ec5800ae080f8c900033c806c,
  0x2e5d0009a080025702220c81aa060fd803260808da700070c80b491ab2400ba2263c000120802a83001fdc8004086e63f0000fc801a2852e00048228c10000c084a4ad0001e8800608032f300155c8042080363102c72880100822c5b000ca8804a0246d4006a080006702ec20c0a808007452b9d7080200808351002170801608005ad002e74804e080023b03fa988090080193111305880960874507000024804a0a2e835000008805e0cacbc0092703a18017e01a00401e8098572500001c86460802309000f3080060801f8501d5ec8048081070b0021b480560a827ff00000880180800ed107d8a8800c08025cd04b6a0801c0cffd80006080040f02c694800e0804a0f00cf408028153930000208066e301687480580800ce50369b48048080064703e6048072080796900a8a8802c080946d00257080247960b8001804743800280811b550006d8800c63e730006e080cbc3000e54806c08146b70010dc802a,
  0x8080e100364480040804645000b94803208000fb1aa2a8801c04ffb0006e02038c00de947f68000a080332f0225fc80300801b4f005e748012080cd3d009180800c08001390216d88068080029509275880060d636c001608007cd01fe6080421b503400c002630403ba08044530005e88038080049d0f629880d0083596f00013880480801337005208805008a04db0000288030080e1f70011c880400800be1292b7882ee08378fd0001d4803e0698b00012080510d000524803a047bf8005c1dcf6000ac080018d080026900e7a9000e0800b1b4060f4800608004eb0084e0802e08000e3022d94802c080570100149c809001cd5c00182b8eec0006065930000c0800925005488803c580000278017cc0222cb04400b48ed91c002c0637ac01260800a7b00323081f610c8e400183ede64000605cb68008008007eb0028e8801e082c3cf000094801c064bcc008a080507701e30080c8,
  0x118998003e6d9174002801b24c0090035ea400720800313007e4881ee0826bc10000d4816608001a504416080200dd3e000480812475000470802401ddf8000a089b63500003c8026080ce8f000cc8804205f9cc0012080ae4d00388080be080006705925c806c715aac02e20d8b880296380c8400121f4c98000405a750002a08048550338dc800e196660000a38c4fc002c08006850069bc803a08001150198c08014400448001c081aa73000120800e6b2cac004c63462c006008002930bd24c80260803e2f0003a0802a8d8d4c00128b6da800700811ddd00199880300bcda8023c0800281019610850a0842ec900010c82765a527000180a9ac0006408013431301e8800c080039708886080260802cdb00658c80fc1fba1c001c082062700093c803c191ae400249b022c00065ece7800360803af30090b4802c,
  0xa1d57c000e0800b150ab970804008003770c1bf0802408007f701ff988048080772d00c648800c7629c0006e08000f108001c10a6e4500d203e0c0007e0822e190012f481a446e92c02d621ebf0012a027c84006c3a3fa4009e08647b9000068800a080230b0c62ac805a0804b130434a0804a026f6c000a07b67800120800d7900e13c805a08008c325b660801e08002230b19cc81024f3920002a08000970ebc44802c13933400363f7eb8002a0802cb707d4c4800408182350000fc801e04197000f8d1bc40014a0801c2702aacc81020a7e1800280800a93221118801e080683b01917c801e08000a70d47608176727cb402ce0800ae502fb388030080058f004d588062080d12f00317c804c080218500299480c208467dd0000f8804673593c003867eab40006081af5300019080d691ef3c0026081293b0001e8800a0807a23000354806008013ff18aadc80660b4ac80030,
  0x531940010082ea9300005480f0081c9ab000234829c0805a9d000e14803a080102b00f6188096068f4c00080c75f070000048016026d9000f2264eec00120809cbf0002088016083b9fb000054805a08009a31bc8288098067e280006080265900080c831e019ed0001637e54c0002b95ee000d0080017b139d40802c19e758002804c1e800260806521004f84814226e548001e0967b15000024804e01e810003e0801d7b000dcc802e0830f8f000258800c184f80001a144e140010080026b266eec80440988340034080027769d1dc8216747ff000de10028400323748d0017a0800773015ca48316080a00d0046b0801a0665cc0010080082901aacc80365facf00014b51398006c9fcc5000248e88f800220812fe90019bc808a1aeb90002c0cf448005808003fd7d8998805cc79010012009162490000108052,
  0x2cf30c000c10000d30a486c801c020c6400020804adb0012208064080031300dbd8802c08000b502ee808004080e101002748804a048e9c000a080091d0f3ab08074094cb80004928f200026032c6c0082254c700302080048b01a14481a20801c270012d880660806a91000564805480bc14007260ba900036037e0c006008001a501f8fc800e080009d045f58800a080120d002d548002081278b001910813c0800611026688805a02ba340332934c00000a080387103b1fc803e080011b0118f0803c080602f01c4088018c76678003c63b930003a0a1f22f00000c8014080648500c44c804208006d347099080420804b6d00e65c800a080808f005b98853c0809f6d001160803a080335b01e3cc80140801ba7002084802a11465000581000191053580807e0802e25077b44803672a1b8002a08024d701a9ac80080803c35002e1c80667787c8000408002a5080040f00afe10050080015b0a4cc0801e,
  0x80001d0994c88090081a7af0003188050081cd1b000308800c080a463001bd080220800295c46e3c805608003730ecae0801e0806f3d011abc802a4dcb700046080329f004f14805008010c9037c3c801e02240800120f8fd400180807e7900401c810e0801bef00b66883660807d590002d4800a080007f61996880380800e2f019c5882ca080872b00158c80128bb9d00016278dfc00442fbbbc002e08072b30002a080360cee44004482d3cc010e05087000a810ba40002e0800955005afc80960807bef001308805a0800c0b0056dc8030214b24006e08b0bf7000068800a66813c00121cad90000e080016713622c80049a1e14006608000a32837a0800201bde400580f6414005a0807c49000ac883600448c8014408001cd1e4b90819a0802905000dcc801608078350031b0805c32c75801140801c2b1dd0b083720c740c001608003fb6cc4e0804e67ee7c0008,
  0x2b77cc006208018d9000920801c07069800360800a810da85c8072083d0c10001088092081e7070001ac800a08125cb000120803808044bd002f308016080014b06d1f480484aef8c0128080044f02a5bc818a0802e850010b0801408251a1001078802408a7a00070077640005c0fd618001eb43b2c027a081c0ab000288819a0813ccd003cf480d608275090000a8805a2184e400f68c90280002080014b08007cf00e72d001c0800c61168144801edd65e0000e080012511a35c803008003fd38f73480940800cbb03bba4805c839744004e080080f333f08804ca701f0003224a78c000a092f437000018807208011c300cda48024081fa47000b94803cbc139c016208008db119bb0821c636378011420f7300032052004006a080121d18f94880088d2f38002a08055b10345bc8066080033701dc7880fc16361001007d39d001fe01bb34010e08518f50000788018,
  0x75e780042022544000c075c4c003a080112d4a074880480e02680026086d8c0018216db400061a3cb0002a0810a7b000424804e08004cf09b72080fa0800301080046301392d01ce080094f13b0f08050157d90000a0802af1000a14803e07c8a0000c0800115023818809616e8b4001e08004ff01d020809c0800065080051b069579009a080005314a51c801e3f88980008783ff800dc06d530021004dc1002dc0660d8003e039d8400a60805453036ab0808608010690010248018bd499c004808021850093448004084cf3900006c806802f70400221f972803961b74ac009e080010f08003550307c1006a2b871400080800f3130357480280801d9500795c80260803daf0026c08036080374501607c8022102c90002c0817ff9000238806008014b7011cc8802a08034910006f4800c098534008a08023c9022a38802a0800a8b7c682c80d2080357b000980826e,
  0xb2cca4005a080089b023cb8806672956400420808d37009588801813f2a80018080d6c3000e28800c080014b0aeba0800284615400b4305d5c003c080078d004bbc80f603919003f40801d7104f218802a63f2c400080801241009c048046069078001809b1549000018804a0802c69007aec8046100001f9b1408802c08000a308001fd0586310082083cec500033c80ec09003bd00001c811a0800065035d40819269d93c008a03dc48014288e24c007a080f9a90001108040080857b0003f0807408004a903b188800a084931f0002f480ae0924cfd00001880060d4cac003208001a300992880360573d4011e05b260012608000976b36c4800613fcf8003808001af01146880360800b230db7b4804c081a6090013748230080025901462c8094080008b08000a30a728d007e08007cd4f51b0809008003a109c0f0814402c47802c408000890d96208002080033501013c800c08145630000c480a61000013776c588020,
  0x800f430026e08010100680004e080020b011cdc8018d645bc008017ac8c00343ae1bc0066080346d004080821008002e30ecbe08480082e771000120808a0808563005034801246c698000806e278000c08001b7014000803c0806ca90004d88028cb806801260802fdd001404800e0800acf003cd080f003c4700010080bb97000c90800808006bb59c0c080060803a2b06a354805208000f10202b080260801b370056e4802a080025f7e7bb0800c60b1b80042080becf00665c8018080a17d003784802a1975900028080003b0f1800809c080124700e71880180d23a8002c0716c00022080793f000264808a779c2800260811a95001f64800609247000780800b89aa0c2083b46388e800c00a6918003c0487c001e608073c9012b74822802756c00c408012bf000e7c801a0801aab01bf38801208015c100219480460408480044085a53b000050806408026530c78a88066,
  0x849f790000a08064ccee08006c0804f87036cc0800c02cbc800123d05e400202e7e6c002208023f9123d808030115920006c08002f50072d882100800815043158814a540aa400140800e3b0078d48018022744002a059918000408003c71cbea080ea0838dbb0002ac8012080002f0b1fa880120226440066080de61000e88807a0803a0300be6c8064080a4f30027cc810408b63ed00002c807005af2400120824589000150803827b5c00034080246700b658802c080422f00da00854008010394c5980800601e29c00180800ac1004cac808e0801f4905359880c002f4d8001a154a74000a08000fb1d382080a2081cd6f0004ec800e080a17500070080280813b3d002910809c0386580054086244f00015080060218f4005c39b75c01f0080cac005c5431fc001c165054006608003710703508014a26c2800161252d400023a8548003c,
  0x6bf5c000a08036e9002cd080181b912000fc080046900859880500801d7d0049e880280800fa1012a98802008005ab01eb08800c79bbe0001cb4ded80044080018503cfa0800c37d28800240800d87263fc080c008018a7116840805408056ff00b678812008031ff000aa880a0080026500cca8805c08b4a67000020804002a1e0000e080856f009034807801a21c063608006414258b881020801b7302ed74805205184000121000043050154802c07ac5c000a4c63b0003619149c00320800527349160806439586800cc0800a8b039c00802008c2c2f00004080280800dff002f1080180b1b40005a8f484c002401f17c000608006cd054a38801819bac80012096074500000c801e080ecc3005148801a01d284006025ca84009c1a68dc01020c2e28007808032cb007258804602a35401d60817e150000b080be1c87ec000e16cdd8006c,
  0x80c365000160805804119000b69ab9440106080332f000a3880a808007e10646f880621a269c0396080265908502880061c8b2c002e08001610add90804a0540a4000a08005815f55a8801208274a50000848024080027702fa3c8060082cc170004a4804a0823c05000928802808024d7005b38801801da48007a080848b0007cc80c408007cf7f146c80e6080007102a3a082be08c593500001c817e0fb4a8003207dd6400400800a6701194c8054080bb61004f5c801201a658000e16e73c00420821e89000398808ad1da9c009c6238dc00046393e400060800a7f008da8803608007f70126fc801408006d30197248042080326f00c2e0809008006a32261008060295340007c094e1801da025194017a080107b0e4de08392185c8401903544d40054043d4c00068a51a800b01d1488001205829400460240a8000c08000e3bdb280800e,
  0x203118001208044ab012edc80386bd9dc002e081d4b90013388062080bd59000494804008005ab00552c8066082d4f90008b880f808002870084b882a097deb80472080279b02274c807a080098900868080ba0997b6f000014809a0800649044538806c02ac000006053cac003e0f89a80054038ed0000408001c9039df880060800ab50b38d4801a08b94800a8080015b0437088034080254b0b1990803608001eb0800511007d1d001e465eb80030089481100004880121d40fc00783be14c000208008230ea07080160853e1b0000fc80620815e590001c0806c08035e700156880f4080042702eb00814a0801763000f24822208003ad04210880120800209036fb4804808000d308001fd0c6a5d008672bbe8012c0d02d0003608007eb08ad4c803c08041bd0038e48036311440015c08004255b9028803c4a74f0000a08001b70a878c802a0835f8006603303c000e08074390005c0805a36f88c0216,
  0x6c87000c857b1a0001c08004634e45788008080039700e1c8804e39d2d4004008009a30043ec803c04101c0024057ce4010e490e60039008020a110644081862fb854020a0cd0e00026080151f00634c80661c730800246edf400028028e90003c08097f7001098805c080d62d000640816009a080002a2638d400240d8b1c00180802077000ef4800810047400960803f79026428802402ad90000608013ff086924803c080254f0390dc8024042f7c004e19e32800f002b6180072080015bafce8c82400eb66c00ded277d8036608873eb000064805e080635f0270c080500807e910018e0800408023b100073880729ae36c004e080629500a488803c21c96000b6080346d057ee480340802b8d00216c805608012b504f7e0803a080332b005ed48050072acc00ae0a12639000010802e0800653547104805a083a807000120800c,
  0x39ff3c000e08023ad011248802209412710000248024080018d01ce8480142daa8400180800727010c4c802e0802d610183488032080eabb002b6480100805527000444811608038d7014f18802408013f30074f08324b97128026208057a10068dc8092080079d00236080640222a8003e08015c5004ed481f23a2e08000408e469d000030801e02af9c004438a6440064080346307b5348090034a040006080ddf5001248800208052090011a480a008012b501af4c80aa08c5743000020804c01ad180014080038b0486e080340800fbb309288800e090dbf9000034803c08023c91304ec801c08019510276e48002085ceeb0000888030186d280070033ee8001e08004bd315abc816808026cb00185482a80806377006814804c06be2c00de089dbb30000a8806e081e9670005ec80f60210d000d60459e401820800287028040800a0801139013224801ab3a1580012060334002a08614d50000808028,
  0x8022390246c8805a21b3ec000c7489ac0004204384004e182358001a719c8c01ec0ac7ec00664d2e800016080024b82a7fc8014080194900196c810c08028bb009084800608000b30f3948802a0800cb3008fac80300803d7b00ab6c802a33bd0000020236140034080001f0da0f480540800259006174802c086301700002c806a080df73000e4080325c0234001004dcf4001a076b38001c0fd05000240801a9300109880080627f8000c080044501ac6081aa08154fd00015484320af8c8015496ab00001418cf38005e0802d49001494802cbd1a5c003c05449400765de3a0001e0dcdac00661b7968006008037030194e8806e0801915000d1c8006a71bf0005e08000e3080015d049315007e08156d70000a8804a20070400223dc0e0002601f50400ea08002bd080b0080180916a13000010817e024f540018,
  0x801d9900670880d208000950637bc806c080007108001fd02ad8d001808008bf328a94800608246bf0000f0802c2e730800220374ac0078072c84032ad02570012c083316f000858801a02185c00580a1de6d00000c80140d5bfc00a608006fd0c39c0802008001f39943008160083683b0000c08264084d15b00040880441b1c30000a08020fb037494803c08003733dec3c810422808c003a241f08002616355c004008000fb080041b02d05500085995fc001872443c001e04f0a001200800aab37aae08012547b4403240dcacc0004080db31000b948024080017502cc6480140da0e40006086cdf100005080460800b6508febc802c08005a72e6fcc84fc15750c008a08003df18a9808048081ae03001ef0802008144c10017b081000800f07116550801804158000240911d73000018805c0800137080024b07328100761bc504002408011450f66fc803608004a308006a1006421001e0834c6d00009c806e,
  0xa04d7b00000c80380800233071e24801608004ff0031b080900804903045b1080240aab680018080133700136880b01b2d5800d2080097102236c8118020ea400445cfbb40136150e70002c2a28d8028808001cd03fbd881080494180018080011b080040703524901380800a750309f8803408009ad4b83d080300301b000441e12c8005208b0ec006c08036cd0004bc802acdca5800b4080025703fcf08018080078bd0b9608006106f440012089cb47000030803c11bc3800e08eb578014a096077d00001c80120890800030082d2ed0007608034080013957b3b8800c08000c708007c301c9e100a2091e840038810d9400460907e00032662114003604ee90000608000c703244c8004080083364d1fc804a08011e70013588034080008b024180801e06a644006c01e3e4000c3af3a4002a08000ef4afd00802a02795400061856a0000c,
  0x5735c400928dfb30003a0835833000084800602145000141c38f8000a03872400e06d30040066080006508000e907da29001e080010d00e95c808a0b016800d208004090169248156486818002811e7e800140801655104230801c080a7d1000978801a0805cd7000e14801031ae5c000c,
]

theorem S0 : RSFrame.seg 52999772000000 52999772998270 0x410400000110500114000114100000414410114510104144140455510145554514155554555514045555510515554515114551145114545155515505155555115141545555555554514154555554155555155550555155555555545555155555555555455515555545554555555545145555555155115544555555555551555555145555555145555145155555554555555154554545155555555155555554545155555545155555155555555555545155515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999771991808 0x0 D0 7613 = true := by decide +kernel

theorem F : RSFrame.finOK 52999772000000 52999773000000 52999772998270 0x410400000110500114000114100000414410114510104144140455510145554514155554555514045555510515554515114551145114545155515505155555115141545555555554514154555554155555155550555155555555545555155555555555455515555545554555555545145555555155115544555555555551555555145555555145555145155555554555555154554545155555555155555554545155555545155555155555555555545155515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999772 * 1000000 ≤ n → n < 52999773 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999772000000 52999771991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999772 <= b) (hhi : b < 52999773) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999772 52999773 RSData.cov b hb hlo hhi
