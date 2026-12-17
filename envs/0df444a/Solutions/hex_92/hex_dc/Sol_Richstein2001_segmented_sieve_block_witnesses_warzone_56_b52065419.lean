-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065419
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:12.201477+00:00
-- url     : https://prove2.me/submissions/473e4750-65ed-4f3f-a0d2-4580ca22bd3f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065419. Every even n in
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
  0x8021b5021aa080360801a4d005d748034080524b00098481e8085017d00010c8154080260f059634801208005bf0d24b0800e08083ff0054dc8004080057711e3448002266f38003a0800b1500aaf4800c6a6134000e0803df302db20804e087367300004c80120823eeb0000a080542260e801fc6ab9000042444f24053c080218500749c80962ae7c8000c0800b290977c0803a049eb4000c100010d03da0480120929311000030800c01c09800080803c430005a8802408016f9012fe08006086e0c00160801f0100a2d8802abb6be4001808003a1ae0294802008016b50725ec805e14c838001e060ce4001e0801da5057ff08038080023b081b00802808005951772d081160807dad008ddc80641df01c00200804613014ec48040036bc4001e080013d00bdc0801e080036d367e6c801e0800de50087a8803c08000890fddd08032080103d03b914801c08008dd001f74803039ae5400c6253d8815e8,
  0x802c87000cd0806c0801ddb0025d8807008123fb00106881d04c47680046080047f317a2480360800397044400807e08497c500005482420803f0b001580808a08173d700017c80480800449027adc801608003b90bd0f080cc08001af080043f008dd900963fecac0140099130900001c806608017b320f260802806699000368832e4003808068ed0002bc80de07cc58000c082aa0700026080b20876553000084809602bd700020744590007cafdf880038037d0800b40800ceb02c20080cc27bc7800d6080169300342c8026080120d0016d080220806c67000bac801e1b741000180803ea1000fc0807e20bfec016409b852b000014812a09a33803f2080061700307c81742326fc001c1163940006081fcd30008288054080016100f99080ba0805d4700033c802403564c00184974e40026041ae8004201e61c009c038ec4007c026c34001e29ee480014,
  0x801aff000b5480a8bb1c5c0006d0e2300010080050902dc308032080041b0037b4803c08000d301a0cc801201b6d000061659ac001c080017b0ff2648020080025f06607480ae0802d1d018d90806008062a50046708060080042d33d010803c080cc89000cf8800c080fb75002920802a09454d700001c8028080023b022284800e08037ab0021e080067c5364000608010c1057d2880ee08008e906012c80961fddc0008603d3ac000c08028f708362c801ecb2ae0004608043cf00c5dc828818cccc039e27def800b4bcb820001603f1ec0086081a245000278804252b91c000c2fecb4003a0c66d8006208183a100010c802a0814c0003a0801b7f03189c8006084591d00024080620814d850004e4804808100c30005fc804c3e6b74003e019d180048080d9f1006358804c5d6e70003e641bcc01360917e8000669c62400a40800f590013948012,
  0x10ddc802740802f05018330800c080096b1ebf88805a0288e400144fed34001602bf5000240800e4b005988801256a7ec001e0804a81001c08806008070ed000a9881be08000e901735480b409601402ac080309501663c80944c874401aa6adcd0001e080fd990003cc800e0801ba7001648806622b3740004080262906aee480840808609002db4800808025cd0bcfcc80787efcc400060800679c4dc508040083773b0003f080060807bd3003fe4804a2f0f50000a0704c40036080eb6100639080388ddc6001b0044840003608003fb60e774800a03654000680801fb5004db080c41b2988001e080009d034a34801408014e33222f4802e080383301105881a4080038f08004e10113a1014408007c901db988504118110000c08001390900d8803208005f300ca1c80400805a8500534c803010fe84000808027af003584807208023330ec080801c0b33280080080051b5fbf18801e,
  0x8002e7befd40803c0801b5900085880260cba640006022bd0003408000c10182b8805c09f911b000010808899dd4000320827037000674801e019b20001008009d901560080260801cb70065d4804c08008517cc80c818603a0b0002419da18001243c50c00500800ceb0026a480483ad384011e080019913eb88800808000f1080010d039309000c6734f000de08006830dffc4803002407c030008001d301f49c827c08009c700546480040800db700834c802a080004308002512e5721005c0ad1a7100000880640801aa70008a0808c05d51800280356e800268897bc00041330740026bf819800a008008c30cc97880322ab0a400825e9ef00096a967f4001e0801d7b041718802ad255ec001a0800d1f05cf80803a080dfc0048080101f001464812e08002dd2a8b6080580802ea5000a5081226441dc017441167c002e08467410000d880500297280018,
  0x8133630025ec80681cb8a4007c3fdf74018808004eb013304803608009891b33d0803c0bf84802da08314650000e4802a0219300018080127900a020803008000130ecac08044080005908000a30be6b9006408004a31945b08104183878001208cc74b000074800c081c23b0008d4801e080a10500073080640800a93001ba8802001fa9800161edbcc00780800cb90379d4800e5618b003c00749b0000a196d6400180821e6f0001bc804e08005f311ed10803e0735a4008e080001f0a1508803808030010012988076080b2bd006e04800e08001c1099f40801c080430f0025f880667dc07c051e01b400000c18b0a800b41fbb8000120ad24c000c0804b130008b4803a080011500fdb0800806f7c0009007d0e000280816e07000150803608003f102d8648024096b0f500000c80327af0380058b36538008c020a700094080589700895880c80800f0b001568807c,
  0x8003fd0e1dfc81749f77cc003a080008b08001d32bf201000e0b7ae4001e0808bdb00a3d880dc5026b0001e08297e50000cc804adafea002b6080315d07878c8012080b5010013b080f80800bfb00ade0804608004a30059f48174080044f02277c8200030d4c00060804531000c208006081b7c100146c8006080067900e1c8800a08051970004748012b5fb900108080001f0c7d40800c080748d0004f880b0080008b0212c880a8958cb8006627289c01300ef03400600801231001644800e081047b000c10803a09a1f400920800f25503fa880f6046d1403a083e23c00ce073ab001aa0bec8400127b1738001008020ef01c5a8802aaf5d5c008074030c00420802a9d000a60813c08383930006188014093580003a08000a3033c248024080178d0a662c80d808255f10000b480860802a8900c608802e0a0f8c0050080006590f04c8022080022d01eb28805408001af0166e08006,
  0x9403f500001c807e0216a0002a0805999026b9c803401b66c00200800a8107c64c802e08702c70000788044035f80008e0800c891bacec80540800d870c34d48036048ab0001808000e908004b10319e1008a01ded400500803d1900076c81024748180004460020009e08002ef0163b4800aa3f4d0001e08002770508d4801e03a54800080800065032df8805408004c707762085da0802719000ec480120801381003e288006036edc0024080a6c90002948014080095508618c800a08001c100886880182326380012369234001208000e5066300803237b4640034080040f005994807408001610f70f4803402466c005408042dd0012b4801a0801459003fe8802a8bdf9c0046080037118d1588014021d00003a159a14002a0196c80020026938005418881000e20821505000b34816408b7fd3000014803005128c00240bbe84d0000048046095a30001a,
  0x81546d000b08805a69fed400dea85458004836081800340802f09006120823a16644c0038080128f30f1c4801608010fd00579080080bc480007c0803ae106070880180800e1d04d898801a08d0ac0042827260000c0800c890048e8808408b0a9100008080602894c00052080009d02c5bc800608043930046b080b409db48f00001881a07c84e800960800f0b3e0444818a09664801f8082b6b1000198800c081b20f00072080c8080083f9422f0800606b83c0082080031d0205808008080018d09895080de080042707475c80821ca4300078080274d001a40806808001610195d0801802adc000b429d328011a181a8c00fa080398b00069080720805a67000954801e42beb000320f9f2c003603614000486ebf90002a6e99b4008a131d98014808006f10080b880d4080033d1a36508070080378d0315f0824e02440c00fa18f7200122,
  0xa204000545025b8000c0801241092680802204d874002c0800a1f00f7c4800c08008db2887b480400806f83000f848068080041900969482fe08a1800032019a44001c0800517003b6480140801afb000c048082142cf8007e0804a6b01f404808407998c00da080164f2dd00080dc8f998800140faea00054075d480024093c51700001080280803cbf000ba080541d20c800140f7db0006a0801d09028af4801e01c500015808000bf0bc5f081cc16cd88003808afda100008881b408072f50002a08140089d2000f40800a310a4b0880020245a400227e93f000320800bb90029ec80240811f6300094c801c2fdfcc0020077ca4007c08006c5062acc803c080040f0d60448060062dcc00f008001bb0f1eb4806ecf062000164bb03401820804e170013908130a782f0021808030b9001760805208010210740f48036080017b039f9080a4,
  0x80017f08001af09011502d808002597f483c8006060aa800040800e27021600807a03d9b4009604b6e000480804429010550806c080004f08000f10e0d5902260825bdd0007bc800e0801945004c10803606a89400529687000012453e6402cc08007cd03e00c80d6027528002c080429d00ca40806408021dd00607880603482280020082a38500048880701454e8007a080285d0011cc8082080c461001aa080b008002a10cddc0800a02a774003053d0e400540522b4010a08005c9006d70816258b9f4001c4c16ac004408004a327dc94808e127050042c1080a8001a08021f100924480960800dff121d48800622162c00220800d85096588805470d4c000240801b4f027108800608994bd0000b48014024bbc0030080137b0a1f3c81120234c0004803a1d0047c866cd80012080066566eb1c802208009a306b2508036080402500063c80540d6fbc003e,
  0x11a7f8002408004b105859080360804531006c24801224c840002a082bebb00015c802a090a0800440867a95000070802808031ff0552c08030081c8e90001e080960800e1d1bb124820c085e9f9000094853a23558800ba5fe07c000a303420000c0805e6901ff68804e190dc400140800779013bac8022080a457002880801e7b99b40008080059308348c8294045cf4000408001f3080031300717d002608020b100da0880164aa2c400780801ad507bef480240800071080025f0c5e2d000e7db438002e4247940018082980700093c80560800185080024b0230010052059bec003214d1a800461d43fc0032080109d000ff8807608000a308000ad0cc7a505160806a7500957080a808007cf1e10e0807a0a40d4004e080085d03f2f080302181b000400800f0d2296508002080a52b005d1c80240804df901f5f48030157cfc0028080016f032364800ed11da8005803a09800c617a954000c,
  0x8004490138808138021a9002640800d870021b880780805ced02b568806a2c05ec014402cafc00ec061594009a0805d1900e37082e8a5bbe000ae080022308002d704812d0008080002b087ba4803408048790063cc801e080b61b00705080200879b5b000130803c02f5e80006092f5ff0000148036083fc790002e08024080043f080061f005de9002807fe1800f008008c30d8e2880800800b99004348800a9498e4008601a5a80468a3f0e8008e0800dfd00d6bc801408177a700023c801c0800edb01127480020803707015968802e0954bcb00000c80360800557002e5080daccac7c02b2080232f0007a8805a08025f9006d4c8066080a7590010e88046082fe4b00009c801208138ef000348800c0800083080016f021db1000626c8a40014415cb4000418bd2400301baa1c00180667bc000e08100fd000ba8803c080020b0cacd080900b60f0000a322ca4006c080018500a17c802a0803701000c90803c,
  0x8007d30b09b880ce089e37b00001c803a397278002a72df14001a0984e0000a08001cd0227f48048095b2a50000248024804ad40036080044902a4f88024080010d07db80804a042c74000a317178004808007cd00b5c880140809f2300056080060803b0302b00c803c08003a1a87d84803ad4c9b8004208000ef01d8d4808099c0a4001c04fd940138080e54b0019d480209a105c018c050c4406e2341d600002119d340012bb35680016d6cd640014a41db40042019fa0005e190224001e0557280060073a28005c08f02db00001080280800f4f02be60800808007e1004f108070b872b0005c08032cb000548807c0807fcf00768080544abd28001ebdc83400420800185052668803e0924640004080b17f00084c8014080159112afcc8018080035901fa3c80404f488c00260800737004b508048080101f3e20a08030,
  0x914a5b000014800a08008833fc1e0800c08007cf009f78803e2559dc00280e09dc0006080159721a6b08012025584003808001fd097424805e0313e000480809941003750809808009350076a08118080010d01485083b408001c9059e9880660a2a57f00000c809203ee88002a0813b2500123480180cc85c001008023b10c9e64802c080315d00d33c800a080061f02170882e808884cf0000a8800e0803db50009bc804208652df0002388042031d5c000a080ecf3000180807808004a3012e1080780801a3f0f8a608042101ae4002016c354003008007cd00312480183d3c34003c336aac009a1f4d60008603442400c4080e1fd00465c800e8605f000a01014f0002008419000541e6de801da082d4df000094821a0801697001fe0803608004d500402c800e050b780048170db8003a08b5b400381c36fc00120800059514c40846602d27c001e,
  0x2342400180808bd5000f0c81a47e0dd400421dd120000c080004731e1f8801401a2a0006a0a680c00020f49e8004808019a3001178801e0886b3f00010c80120801f99001748801e3363640030080085f0d27dc8024080357b0561d4806a282120003008016e5067680803608043e100075c80c8081b965001bac82d6020b8800be08387fb0000cc816808390050006b4806608bec0031a35350c00600807255001784800c08003a1080063d00aa9d000c01dc14005408001910fccbc803408542e700003c80120801c3d0351788054023940001e128364002465ca240036279b7000aa17a3bc005827fb6400cc080021d04233c81be080668b013bc8837c08028030ba3c0808408008dd005928800831d998001608127850001bc801208005d50301088032081eb6b000824804208400bb00007080040fc2b8005c0238100198047f80013e05774c0168,
  0x800115098f348002080018d019190804608003a9100cd4803c080051b0129e4805008006410024f4802a08207fd0008d8802e022b54003cc7fe240024a8732c002608198eb00169080340b9e6800300802e57000828807408007db03490080e208002a1210d8c830c0800dd303c6fc8684080100f0026f4802445cad4000e1677c8001c019c80001e08014cb06fc0c800208008694d8340804208e964000a0800c89154518802a080039700d8cc800803c29c004804f0c4001c0f8274000e058d200028080259703e97080200aa63000300801e95009b308082082efcf000444801408071d101409c800c84e99c0030c290bc0058080d2470001a4806e08028c101c840808a0801eef0008bc8096a1030000fc068128066c0803b2d0010d0806013fe70001c0766c8002a0800757006f54804e080019108004c10113b900c0abbd78003c080042d11c01080181190a00042,
  0x27efc001e080393d000578805a08006fb0394548028080a00d0014dc8120019b6c002008005cf01b38c838e089204d000078805c47c260004e12f6c40040080762d010164801e08042d3002bf881b206688401920802d1f0260c0817e08003fd1f41fc8150040404002c08003a90779ec80120800d6909ca1880165d3ad4001e081ba07001440806208b8bc00041a4d2c000e1bd5880004080005318f99080322b42cc0016409a40007e0378fc00022068c000120a27a73000014801c080d98b00075c80060804cfd00a788800e3c0af4009a1059d803681655780324080609d01dc30802202ac6c004e08022db005eb0806e8034dc003604bec8009a256fbc005608001fd039cc881021a0f84006a08001c9011550802a0802e6f004a4c805c080d4a500118c808e0212e8008a7345bc00060802e5b002b68802c0809f37004df0802e,
  0x804ec1013130816c080259d014508818857dca8003009e158005208000a701c32c80840800be903c2ac808c150a2400240800a130033bc804608034130758d08002390364000c0800a9f013f7c8030080969d0018ec801c081df75000504800e28d6c0001c08043cf001338803e0644cc0058080266500173480f00b0bbc00bc3ed77c003408403a500003c801459905c01a20801cf918cab0827c08000a308002c501f1e9006e080079d0f56e480220806fd301ae68803808a218000419d0a00002025c240048080613900c06480121736a802acd26cd0013e5d3a3c002e13b3a80098082fab5000118805e695e14001808002f901056c803c144504000e039a18001c0800bb70200d0803c08000c50d3068810ebcdfcc002c0807a15000634804608010c900f2888018ae45180002167984001e0800aa90054888016083324500044480120804bad0016088032,
  0x21954002c08252a7000964802a080074f004480801008009eb00f9608002821bf4003c3aba7c004e080307d00192880821a87f4000c0813c750002048062080055d029018800c07f8100010180210001a2be77c03c60800059080036d063f11013e08018b902251c826408001cd058ad481b62216c0006a0800199052944800808116f50000f4800608054910056b0807c02efc8002a0800cb38084048042080002b10e00080080800d8700a63080400800be1004ad08002500d74006a2c1258004e08317ff00020480420800b1500295880180800e5d001f08800e025acc0016080025701f5008018058050000e101df40028081391900017480ba15dd70002c0802047040ec8804c175e000006081b38300060c8096093c00f00001883000800f07002dd881980803119082668806212c95c00a2023870002208002930800373028315000608101ab002940801e0d67f4001408023530007e48036,
  0x8017f50c60f8805405a8b0002e0c7584006c3ceff4004208008c3009b58802408566fb000030800870d26000167191e4004e0800d2d01c698801208f4f6300003c812c3fa5fc01da08009230a56a880d80800b230022388110080ea3500015880e207ec2404381c9f74002a0827f5f0000f0800202314c0070080dc99001224801abd91d8006c080258100526080100804e0b00054080aa3cf7240018080c7bb0018dc8022081683d0020e8801a080050b008e64801608017950540d880260fb78c0090083ebd500007c800608049190008e08018080030100b530800c02c558000408002b367f050800e80ee34003a08001a5080064900b0410020b2dd8000f61f9bac02aa1dfc4004140aa3b80222080545f000d5c8048341ea400201a4e84005e04e10800060801b91080e74800e0800595003be0802e08007130037a4809e08003c701a1e8801c0800a6f2427f08012,
  0x8052eb002154800808007eb011464808808d29404a0080011908001e704beb500be080018508001bb0850690080173ab80066080403f001f34807008006d902222480b40800c2f003144800e07fe980370080071300256880020807e05000f6480280363e40026080082702d8d8800a213534000e10cca800524e482400060b56f8004a3ae0a4001808258f10001648042311a2000280805c0b006ed0806008006d30022b0804e3c629400ea6221a001a048d5e001e60801ab10043c480300819501000814801c11ddd400d26d1208001408335f5000050803a0459e40024080006d020f7c801a0801609001900804008011fb27b580801a08024df0139848030083519b00037480480fd78c0016080e4310023d081ac437b7802380801cf30cffd880b608004cf423ac4812ca34bfc000c1fb04c0030031e340004080038f089424806c08005c9002784803208001b10172e88048,
  0x8002870a10e080660834eaf00043c800c08022870023ec8436080074500231080fc0197e8000859d3e80034091c20002608278bf0005bc800a080170900e280806e54d324002e1abea803440800fd90169c0815a01cc8c003208004fd004718808e08010e74c3b54803c17cc040024080037129844c8036137fa0001408d1ced000068806a08009f700462c801e08262c9000f188014080032921ec00803cb1b60800780876bf70001588042080062b04c094806003a4e400fc08000b501725480240c6b5c900000483aea199d800400da7480060080036d094188801e080021d072ccc809808162370001fc800c2266c40072080b33f002e7080cc08719a50001588058080017503e8c8804808001cfc42288826c096cc750000208084080159b0068a8803c1afa20001c1cdf88009c0800dc9004e9080180df7400012081060700021c80840810ed900051c80300800061037f14802608009ef4db928806a,
  0x85d3350001d8800a1c8e1c0030080179b004b0c806608bed800180801ae3000a98800c0fdc500012da007c00680897f010000f482d6019d90015608158e100240480220e5e00001e0804bdd03d134802c081f94005a09fa2370000088016197094005a0854ec900007880300801d530117788018022fc80006020484000607b990003c08009c7042a98801e14ab64001e0800a31009fc0801aaff7440052080245f028cc8806608028bb0580448026080022300ff70819804132001ce115844004e080327501da888040080015d063828806002cda8008a08007790171b48050080abdd000d54802838bee401440804a030003e4804e080006d050280837a082991700008c8022080067f002358801a0801ba700134c801808057a100388c80360800b471d900880225cce7400a8080049300ad34800808047cb0291c480162d9ee800688037f8008204764c001a,
  0x49e5401ec364c5c005404a0dc000e0889c000122cdae4000c01f69c000c08251db0000c4800a6ef2c8005602597c001e119810008a3ed4b4002a1ead48002808003470155b8803c211ec0000c1d9f580002539dac00a808006fb077f6c802a3800002b84260c0600800d2b0175c08094080264b01fff885a208012af0358cc80762709a802300821d430008d8800608967af0000f4804210000136cb218802acde14c000a088a700020081f951001730804608040f7000c24801e08000df08001190188b9000e0803857001aec8064080051b0a368c801e080059528ac8880606bfef8002608003f100eb0c80060800071080013d03d4b1006008029a7000ad080c408000b508007f701a29900500802d1d00c3c8806408001d3007da08018d9d9d0001202a384055a080933d00375880580804d330057a8801413eac0002a0801a2f01c5c4800a08018c70195188008080019100bf688018,
  0x16755c003018d83c00200221d400a80557e403b4081565b0007cc8124080afc002008471110000ac800608003b3ce8dc0805e080a5cb0008f4803c080146b14d4a4800632e0800050bb2c2000160e6eec0030123c6c00600801a2100b5448024085daa300021c806219532800340268e0000c08005770051d880020801253001714803601d0c80010389fe8001208022db000b1c800608012c1000d6880500dfb58000a081fba1000324801e08006df00739880420809bb700098482520809aff00027080740807b01000db8805e081c447000084804208002ab713328804a080f21b000dc48040087f24000243e290005405a448000cb82b30001e080198105fa6480dcafc5e401620ba9a803664c2e04022a101fc8001e08004b1003f8c800408007b503df7480380804b07000a24804208038990009a0801c4528f800443099e00142,
  0x804c9903478480ee0803f65029fb8808043362800ae11738c049c080280d00c48c800c0800e7500e4e48038069b2c002a07d73800060890413000124801601e870002a03b1e400020be22800180455f8003408009710168008078131910000c7db908000227cd0c0028bb61ac001e09bd18004a3f746c0006082e19f0000688004441b4000968ead6c005c0812445000c44816875f5e402641fd4ec00301686f40318080275500059c81360a9ba8003c0806da50004508008925cc0000a080157d0085d48012080044f0428b8807a080d04f008d04806c4e7a9c003473f17c000e0803d2d000538801008001679a2798801ebb63a400a20803e0f00ad58805a0800b5700243c801e137b38004238970c0068121bc4002a1d5c00002257264c0036089ecd100009080c008000fb473eb08012,
  0x59914004008034ff0015fc812c080144d0016d483680a9f3c004c09926400a80801f51000aec803208148ff002128800a0801e71003e34801808039e50077f48002085ccd50000b080b845b1c000a40800edb0367288034586b3000ec080010d040ad8802a05833c001e0aeb539000008801c08001bb27d8f0801e100001108000532c5e0d001e080007f026d1880501f3fd80136080ee0f0004ec80e0080263504505c82083f201c000e080ad65000400805211385c004809c737b00000c812804484c00dcc024e4038a0800059085ad0803c0808ab30001f8801406041000544332c8000608080a5000b6c80244c372c00a00800833002ae4800c3958ec003c08002c502244c806e3b4388000c08020b10118d0801e031f8400040801b3b04659c800e0800b1b0085d0800a080134500180c806e11360000c00801c2700ad8080180851dc30002b0800a08065c5023c4c816208060110002e88302,
  0x80122b02d58c800a0cc67800680800089080017b0bf7b900100800685003138802c0b9cf0009603379c001e0800b6f023b28800a6a9164001808004a31b6b1c8074080183b005804801208058a90003b88042040e1c00ea0800bb903bf8080ee185844023008995401a2ae57000452080fccd002f2c804e0800b9b010640801204c6e4000a088d2a1000078801408033d3008de080162dab3c0084023c340056080035903bd80804068c100002c08000df01b8488004080009d06c5a0804e0e76e4002055bd94000a080e5a5000150801e04dba400120801c2b01e4b08020080039700e890800a080e135000864803c08086ef0001d4801208000830b3a60803678f4a40078080074533f99c80e408005295bcbe48026080cbd700221080d6080d1c300075c805008127a30000d481d287ff000054099fb5f00001880bc08092150002608012040aec000c06c07c006408006fd00eeec8038,
  0x76c32c04041ab88c037c0800a75007a648012048b700002080553d0003bc811808048ef003aec80300800b470ea27c80082474140016080011b00d20080b65ab2e4000a1456800012226f14002608000ad050e70805408018b301068881500869f6d0000588016299f640002080871d008738802408024cb05e5d08022312444002082898c000608012972047c080283f9990006608072430176f4801e0800257384468803e08030a900543480be6db7b0002408032cb0124088036422e8c000808a180d00004c803c0a0084001201a1d0000a13de2c0018080028d0dff4481220800be90014f880289fd728013e4c38b4006601c770016208001910664148338080ae8b0002b48142080033d3add18808a0804ed7000594806c989d9c005401bb040038080233504ea34804e0815edd0019d880880445f800140a63a00078080063d16d5708042,
  0x81e0f70000f0803c08004090b57e8802a085ca6b0000548098081f83b000aac81cc0809ce30001ec810a0823cab000988800a0800529003804800e0819e310017f8803008006a30052d8803a080004f35cd0c80b619ffe8004c034b60002408001a50691f8804202b58400a219bd50058e080008919adb4800e2098b80016047f7c006e0812ee7000910805405e348000a08015910cebd480381104f40012d8148000363f1a5400fa080119b00126080380361d0007008005270ab09080180800101027ea080bcac2f2800a60806377001e84801a4e23a800c48b9f20002c08067030028e8800408001076975c0805008000c11529208006084084700004c80ae0804f6d021cb881503ee1380072080139325a52480c40802e1908214c802608114df00086080420811ec90007ac800407c464003c08000590516fc80128bb438001e0820d5900012c803c0c006c003c0800d3f002274800c,
  0x17d01c00d22534c0004e0ee63c0006970eb8000c280000553a400c034c50568002004da38007c080c27d0074a08266194a04008a080351d00208082da080015b0149c480c6080058f04a1c080380830af90000b0806c083f18b000068800c085194d000260801e085785300013c801e03d438000a080232901986c803015f444009e07f82801420875bb700002480b40800e95015dbc8044080041900afb48078080010f4c68dc801608305150001c88006162594001e08005db07866080243eeb480068084b0800cc080181d004f9080660a262c00780800fb51836dc800a081036d002220807e6553ec00300800b65006ce4808608007cd00bfd880820801afb00096c8026080085d14b568809018a86801d401c2e00240080ae130001a0802408070c3004388808201b8f400420802383038c70806c0861a51000048805c08001a500910080ea0808b210005fc802408018490f062c800a,
  0x32b1a000120800c4100144c80300802d7100210c801e01cb60000c0800fb50010f8801208002c504d8148032a21340008208001f700f7bc800e411160000a0801093003f9c80240807169004bb480540804831010b3c80720d9f68002a08197bd00102c804a08003df0066b080100801a110c07b0800c01df2800120800e87041ba4809608000c708001c111d61900180801d7b002748802409411000304bb970003e0c1d2c02460801de10ccc5880de0c27dc009a092e1df000018801e0800e17002694801a0e0a68000a0800c070af7c48036080e339004fc8801e08000df08000e9010cbd009203c9680022ce98a4001e0220080036080090500912c804e08043e1008ca081e817567000a0082135b0000908150080c9970002708006080078b00470480320803b59001b8081120ff8f40062318e080028cf33a8000c08002ab016b90805a085044d00015c805a08293210001988030c512e80002,
  0x8001cd0f43f8801e389154001e08005ad0f5a00800e082b36f00023c80247153cc00220801db3006cd8800e50da1c00a2085a2270000c88052080009509c564801e0800be904597880d4056a70001208936fb00011c8006080010f0f12408034080a3b7000708803e0816e71000184809c424c0c000c0776b4001e73c67000300917bad00001080280806187003ae0801807491000622b9ea40018954efc0040420b7c002cc939ec0030081468700332c801e080008908000a3036359003c0801163011d50809a2b2a5c0014080023b12be048058083a21d00005480140bebf6d000004802a97d0780036c998a400360ff830020a080094d03b6d4827c037d8401560804d1b002f6880d203547c01f20800a4989ff30800408050c90003a880500802c350032a880be6978240026043000001608008e9013fbc802439c3e400181a2d4c001a080b5ff0032c88004,
  0x80546d015404803a08004490057188038172d6800dc96741000780800b5705586080321a290c0018a1fd340060080019108005d100c7f5007208002d70334888066654e4400066a15300034080058f5aeb9880120803c0d008cdc8012082202d0002a0800c080008b27dd2880540804ce70004e08054087588004a145d2c0064057b040008081b26b00026c8798c446d400f608001c16b869080187a57c00030080042543f9a080fc080aea7004978802e0dbd4400142abe1c0016b88b8800240552f0002408017ff091b4880540801855008a00801e13980c009008008cb685f448030080115f43ea2c801e08000c108002230542b900140800455b082e0803a080061f0334d480061871a00030080025f0ba300801a0808909006404800a08058a3004338800e0815c8f001e44801e3b33e0002e08019810285e4801e0d8138008408014e70bbbc080aa65ad9c0148080062b003ef48732,
  0x4a2680036074a2400a8080404503c81c803209fb49d000008801e08036610050a48012080005302d2a8800a08079cd0003fc80021694b000280c77a000140800f250014d880100801115003eb8801408022b7002ab080060801349057f34806008001bb35c5dc80cc080546100095c803c0802d3b002e0c803a08086a70008a08026080085100436c8030086483d0001e480726a7150018c13bbf800e855f4880048080074f6bbab8808c29d68000702c5260018208020b10fc47c828e03bc8001a8344790003c1a2ed8006e3aa2cc0010080bab5000abc8038080b0870024f4816008001513442ec80300c19bc000e08013f91ecbb0802e0b2a340002080070930cdf0800601c2ac0004080303b05f61c80c608005d1c5de10806c0800827035658802008578630000c881f2079a5c023209f33001ec08005299b056882600834baf0001b8800a068a24001e077ad8000e,
  0x80079f0062fc8030080161300ebe480ca083a7fb0001e0805a0809a4b0005dc80d2080015bb55e28803208000c7080010f02770500040467f400086306f4004e08011270ca3f080180504800036080f7810012c4806a083b1ad00024080360818d570005c4807a44e3a000dc080017501501880a404aea0002e0209f400ea0802dd304cc50815c1ceac80032134bcc02a00813ba900012480cc08082bd00dcc482700800ed500112c800c6d13e40022433080007e76adb4003008053f50021b4802a080034704e3f0801e0946f4700000c80562d1888001e2f8c1c003c0800a7f008bc480341fa5d4006e518990003029ca70000a080c211000474803208004c10f7be8800a083f95900003c805a507d500036b6c46c002408000a308000c5957ded00e608009eb017110802a02215400ca08011ef161e68807808182cf001d58874a08051f500155480c2211960003066bd80001c,
  0x406ce000bc0618f800062553ec002a040a38003602ea6c003a08005d1008988804e2220cc007a0a758800420838afb000094802a038a4000ae08004bd06927480960260c8001c080026b091080805a080172300753c80140887e5f00005c803009c43c01ec084f4b700003484cc08007bb4007f4800e080a3e50028d8809ab9e92c001828fbfc00560803229000f88805208127bd0007bc80de080059f955ab88030080125f006f18802c6789d00040080048b016bf080200802629023a50803a042b7c00aa084f34b0003c8801608003a101c32c801426baec00401dab1c000e50229800900800935067888805a188f9c005808000670800071072205002a080001d2f25c081322dca8c002a0803749000d98802a08003d1013d64801a0810715000100800608009a34ea184805407002400f0080051121896c854a19b198003e5f5a5400222f50c80002,
  0x80122300c0588162080007f08002690266d50054026b6c00040807cd500024c800c08000ef04740c805a080a64b00a5a880542c2ce0001e4cb72c0036081b03b0006d880083054f80016080014b00f1bc80e405db4c003c08000e50f7a1c805408022f7004494800e7cd3a80004061ef00048061560004e0811db50002f4803c46020c00b6072820005e49994400389588440060c9e0b4002a052d60007e08011a500149c80286c68dc000258d9500076081330f00051c8006080188f04a508800608156470000b4801e08013570011d08008080346d001e40802e0801d3902fafc811c1e137c06b81ddccc007e0800871004140801405316800f62154bc0094080373f01439480660ca5a80008083b11f0000b880042bffe0004408025e1001658802a0822769000074802801bbdc001441fb64004608000d30c9e4080e408001e7185ad880cc,
  0x18e14c006ca9970c000c029644000c0800cb5005c74802402a8cc000a56d438001a093cec500001c812c47a97c00460ab570000e08005e70ec8ac802a10000652312c0800408000e908004ff018619007e48a22400aa0800115080011b0d9379014eb4ea6c04e804057400180b837c004608015f701f5c0801a0807441005294811a7747b800280800a570d3998800206211c001291d9e0004c5d1db8003e0802c2300a51480160308a0003e1e25b40150080221b0151948064080a0c008c080a7c9006e14805808005d102918480ba381c00001e8b7ea400360800125092b6880c20801dc50027bc804c080094d266184800e080701f0090208028080057700b1908078098d60003003c780007a4281bc001c080008b047004801201fa10003698607c017c54b8cc0066072e0000ccd815b8005a3cc6f40516,
  0x80183b00169c817408031c300080c805e082603300006081ac080800b00468883ae12257c000a08000e5014e68809060a548003608001010d038c803e0806bdb0007f0803608416b700005c800a5e8ab000203e91d0000a080b48b001644801e0fff00001208011c3090d5c80181e5afc00200807163000c148010979d34000ca43dcc001e0800d1358390880502e4d3800100803d6f00550880cc082414300012081c206cb6400d408019b500b17c800a08013d90082e080c2af0b8c008408024cd0c371c80340800419190524800c08009ad007a34802c082742700065c80108849dc000e08003c702bdc08018080bee5001bb0801c0800061080030503289900480800f4d010d28860c0800d01006810802008022db000a708048096066d000020801e0800f0708c8dc804601eb88007e08004d501818c80de093a20004808004cd0067b0803808000fb3cece0800cb4f3f8002a3dfed4002208005f300e2508002,
  0x1e5c400387d8c2400be080010f080012501785100d4080161920e0b885d608002590135f4801e01b52000180800935628ab080281467600048080055d06621080120848eab00006c801e080011b031110805414abe80098804e480204039a3000120cbe84007c080067927d3a480da08001f702170080ac080acab00bcb880080804679001f18801c08003df4a2f2080680401b00016c602f40006d889e80036082d17f00044480060709e000a80801345008e50802a01e294015c08069b5002a24805008b355d00001c8100081c4a1000084815208dc189000040806008b695d000080823e01b39c00500802f6f00a34c8010039924000e06fc28000a791b2c00b03076240052080008b032eb08098086fe0005839a8f0008a037b3c000c238df400360802b3f03e628801207fb6c008c5825840028030e0400629d6fe802e2,
  0x17fc78002208107ef0000e4804206e19000841056d800561ed69400f00bf47400101f5c9c001e8465a00026141de400461ed2d8008a080009708002571b51fd001208005ab00e19080360561fc000c089e2070000548012d004e8004e080010f08001f3115b0d00b622f2a0005808108ad00249080a406d9a803ba061aa4000608098b10007e88040080074f035088800c08591c10000f0804e08008cb01623c80060c6198004e07c4f4002a2e8bb8000808499af00018884260800c110ea47c81ea0c5f880012064d4c001206d740000c09aa58000614451c00022ee3980048080bb4b001e68800608132f10001b4805208001df048eb8806808006a103a6288120080db85001d988102080260b0270c4801c0803e09016bb48054798bf40024080628d0022bc80240de5ac000608009fd412f08800271ef3c0082080062fb676c080d2,
  0x1f245c00ba0834da1000300801a08105430005cc802e0803001026070807808003cb307c80800c080008b31a20880da01c5340070591ccc0032080326f023450805260476400186b7384000c0800a932f6a84806e08292330006b8825c0800d5500423084500800313349dd080025f20940016080264b02e7a0803209346c004c3da99400aa0800a390090d08046204d1400740827b83000074802215a488003e02c9d4000c080015d7e866c800c3f88f400a610000350e5ce080186206d00008080103d01d26080300800dd50a7f8080540804ad5021fc8803c6c452000ae0802d4d00284c803692b4f8007003c2b800181dffb80020781a680216080d1d7003f4c80640af4f40036093e88000e02173400a683b380029609716c028e0800a93006cb881fe059234001c09ede4007e06b688007e0801a8900e6f4801a,
  0x8028130442ac800a0800a97061d1080240801381004db880a408001b1011a20801e0459a4000c0c5224001c087cb40038019c4c00780804549000b8c804e0516c8026e0955a4019a0838ec9000658802e080137b011a6c802608098cf001420802a01d27c0028080013701e474805a0371b800547e06600062080570101d7c48016080fe09005f70801a080161506a1e4854a4c44a80044080038b58b22080340801cc906082880362355540038080064901d6bc80120803079019178800a922f7400300395940030081449d000b94803c080167504b7d4800c080569b00eed480020af9300006119c6c00180800bfb00829c803a080074501ed20801402e978045a0800f250038348018080051701f50c800c17ea9400a21a2c0801223d2e8c007e080748d00023881241e6090000e5f7f640006892588000c04873000705ae610004e,
  0x80150b000c0483e8051e94041a0801d9506a170801a291a0c006a080002b080007f089dd900060806ee901460480207c70bc00840c4b375000004802206f2d0002469c768006e080df550005fc8006080017b00d0c080961f6c9c008e080013708002090dfd29003c0800df3001380801411ead8001008046b1005448800e0809947002a4c80060807c8b00305080d2080416b00113c805208002e70057a8800e0802755001064801808136270004cc804025c7ac00260fa370000c0800e6b1a0b4880ba08001a339cacc80102d900c0018080097700df8c80360801d5d0d6e188080052be800cc091d9000b21f7e2c036808398510001c483de080127d06dae080600800083026a208022080271900093c804e10a340004e7c914c004ac6aa30002808032f301014080300ff42000060804f070003b4801408cc14001608004bd07bc00801e50be3c000c080048b181cec805ad52cb8001a,
  0x80963500102c86f80801b2f013e4c80120e40e0001c27dc38001808084230002888008080138703b228803a08018ad07380c80662adba8000c0801777004ad0802c6de9c8002a0622b40048031b34003a0802fc30a866080a808179f5000f90800e0d2304000603f068001e33aec400520803095012138806208026d50025348028080392f00131480021431b0002211d0fc0008080335b052bf4801208000716e1518805e0995883000024800e081dfed000ca08052080401b014d84828407678402d408006bb0052a482184dc62c01f27557e80102152df4001e78c7d8001e080215b00c45480b4137dc4000401de740054080decd002e74800c0800e1700e754800e1c1030000a08085a900573c802c07b0ec001608006ad0039a8806c0800599015600802408249850000d8804e179cac005c08009e39293248006143e5800460801a931694dc805c,
  0x80077902d64c807e0acb7a100000880060804c550007e4801c0a03bed00000c800c080010f09a524801e08002810292208072080006108000951abdf50030686b4400301a02d403fc0800137080035b01f7ad0170d6dc84021401bef400502c761c000a084ba15000258800e080314300e44c801e08495cb0003d08006083dd9f00044c808a5c31b0003c08001a33f9bc88024475850000a194cac00080800bf50015bc80a80801dd713c1448076080022303af5080b60827575000104801e0800445029108804894aeb8003c2b0000004208008410370948028023a84002a20d078005c080a4d500cce0802ed443e4000207cc400022140a2400080803f3d000a1c80160824d910000c0803202ad04000a0808c7b00301880809667280016080535d016a4c80060800eb104281080200801aa700e0308064030528000c0687f000da0800335004f0480a2200548028026c9b80042,
  0x8016690157d080100802d890101d0811c06395800821ed074006c08001c909468c800808003593ad39c80220804e050004c8802c3c48b000ca0800283006d74843206b028013a0805d1700174481680803ba7004ef4802a08038330047e080120800a571cdfd4801601f95000020a199c000c022fe4007608018e507dbf880740aeb20002a0872bc00162c7f60000c03da280026310e4c017e08311a100018081620802fab00090c80680807c190006d480127540b8005228272c003c08000e90a5e04801e0800e59003c9083000822bd90004b083f086cfd0009608000b504190480380805cbf01df2c80360af42b900000880280800fb516d9b8800208000ad01a054803c188fbc001e037780001808079af002a70801e054adc00541de5dc001e0804ecd01c45080962b865c003413d9f40030082207b00027c8042083aafb0004c88086196abc003c,
  0xc718c02323b1420001e4be16c001e08006b90157f88026082ffc5000154803610001a301a0f0801c0801dd701b1c880022c080c006c0b58bc0070080122934a75480082602ac005a0809413009778803c080159100b800811808095170021908020080da090022d08004313ea800926453a40012220640003c1121f8001604ad24006e352ac00184513af8003208033f10024bc81ba08349390007e08062088473700001c806c2ddd540012080259d0409608010080759d000600804203a94401b8081d351000a3c801c0800d0100408c801a08016a900d5e080829ac2e404dc080bc23009d0c80406d1f1c003e97a61800400aee5800b408007276048008018113c1000420800f59056fdc802c080d3a5001364806a080eb81002d60812e08003710f79cc8108038bc4004c08003b31d06dc8002082247b0007b8804e08003a10337ac801cc1689c001a,
  0x4e336000980800d13008ab0804808008dd01b220801c08005ab4c357880804906880052930e34024207c600000408016e10016c8800608008bd1138d4800c070a640020082ba0300029c80360800fbb172e58805e080595700e094842608150e300012080125140d4000208001b70099f8801e06851c000614bc70001608003ad087d44800208b20b5000080804e0802861000914805885b81c00780800c41003444846e080dd6f005c28803608018a716104c8056191510002408003fd00dd18805230c534001a08195d1000170800c080024b00b6a8805a0987d9900001480120859d4d00004080480800f5919b6d0803605191c00240800f290bda248072ada088004c080188f24f180806e023adc004802160400be08014330118f8817a0809b9300567c80cc12123c00a808a72c00600802cdb013fa4800e081095b001be0802e02756400740808eeb001ba480041ed68c0368,
  0x80011500cf008008080028d07d05080c611b3340004080994100017480020e2f48004c08016db000b40808a08000f101065c82c008079d90006c4801c2a0a44000c1c71240008a9da1c003a08009a3007ab88014080481d001a5080fa0802903091d7c801e4d4300003696ff5400920803daf0175d080485f8660008a0822c2100007c805401ad940292256200012606a4c4013e437d48001408051a1002630808a07879400400801085004b0c807e0b9280003e01c3240016128da800323263b400640800c2f0a2714802c0800503045824811208713cf00003080a20810d2700051c80420801fe7011d788014080002f08000b509efc10012083aff3000044806601e37000720fb62400a608f8e00002080b1f100046482be08004d500332080d20885aff000074800a08162370000a8801a024e3c004e08007571d810880700800e090038b8810e08009895ca1d481fe,
  0x3ab78013e0800dfd1c70dc80303f588c001897c83c0062ca7128005408320470004d0807c08005270ff5b886f6503c6400184bcaec000808080cb00eaac801c0800779005e74803217101000040814395000fa8800e0813a170000ec8010270edc001a0800059080025f16ec99000a08003a90053ac801e080240b0e2c9880026b67bc00d21d52800024080c9cb0027f8802408081df005b10808a067fcc003408002b31ad7ec818c08011c500594c80a829981400b60800e6b6b1ca0801e32b324002a0b6d70000a3cf2c40002080139f00b81880240818bcb000730800408016ed011b08804a040db4002408003776ab59c8054080226300744480840800b2397d0ec81ce084f897000080841208011a7003fb480ec4112d40012080254f10f4e0800a080e071000a5c803803a574001c08024cd0120cc801408d704004602a750001e89c4e4001e458f28003c,
  0x3ebe400242d80fc00ac0820a110001148030019c4400803db014003c046024001ec74428001819bc88016e0801e89004c1c84140fa354014808a085b00003c802a080032b00bdc080320800eed053f6c809401ae8c004422a26400460808021005e2080780300f000500a7d70007c197ec801865e230c0048020004005a7215d8001408001af0095e0800a0cd734002c5561d4001e0220a8000c080006b058520801c0809ba7009f788020080002f1ae6b8810c0800c410fc8d082b43e73f802440800191017520805a02556c00261bc4a0006a0696e40060080021d037cbc800808004811ba8c480420dc71800720ee7ec003690a2980012316ba400fa097b300072262dc400780800049080005312d6750014081aad300027480241dbbf4000408132eb0010d480800803d3f000dcc81ae,
  0x788c8001e44658400c467d85c002c0800469010e7480900801aff0056d480120801fe1006928801842da1800360800b7b0825348046080007f2d3ba0801e01af3400b4082ae6f0000cc803208013bb008de880045bafd0006c0800137815538806608016af0773f4813808098bf000e048276080143b00303081160c0164024a08000d36719d08020083bd0000c080eee1000e1880061272ac007e60791000040815c130000a8803609bd93700000c80381520cc0024085f43100003480040805551010b9c802a080055d2910a8810202e9ec025a0214d001de07629c006008069c5000264804a090cd35000020803c086952700012880100800a8b01a02880c808021dd02b08880100802d1f000618800c1a2380002033494000ea0c4e83500000480180c311ad000004804e080ca4b0006e080160801d75012b9480120802f0900645081b0085aa21000030804e08031db0007bc80849d8aa40020,
  0x80267b0760a481f40ca337b000004807e100009772cdd080060808c8100c94c801008005d107b8f4800c33c4d400b608005b3962680809a031ee40002b1e248002808c8c87000078802c0800e75005a20802208096a1000cb480060c11d0006e0813f2b0005ec81300802ce906f6fc855208001df01a130803208130eb000e74801808000130c8edc801c03f63c00660811c770003a88006080274d00d32c801e080556f0002d0811a0830a990000548048088a8cb00009c80c23a4b5800460800c950034d4800208034450020f8803a09b2d4009608000e9467f888074163750002406b0080030080bf870029988084100002976b380805a07eff4002808002a52812d4803c08979c70000b4805008002230279d4803408022f700093c8020159d640054080011b0a6924804808012df021f34816207c040040206a504004608014a1002c1080f2080020b05dd64802e04719000180821fbf000540803c5f062800b0,
  0x8004a9009c54800802f6240046080040f00a3b080e60803871001d3c813808016cf000cbc813e080028107ad6880520800095080015d162025001808013070070d480c2053f00001008001c9080064901026100300801c4504f0808002116b540090080ef40010098d0e1000024801211cd18001203ac14000c0805c75000c54803c08000350de99c82a808182c90011b48082080052f00e85080f20803551005714801c080396b003f24806c080003d080024b0a2bad0090080abaf00026480608640fc00801e4534002a5d59f8023e0cf4740018084ca890000fc806ec7e6e000166893f4001802b47c00089ef3d400c004ca8400240800de7007364809a0826ee10004988018080098503b47881bc080040900e91080500235700010081863d0003908110083a0a500005080900801d7b0147b080ea08a2e930000ac8268080077900555c80680815f9b0001648034231dec008a01bde0002008000e5b5b7608106,
  0x1ee4240026028d50004608191110018b4803c0723fc00661637400014082355b0000988004035670000c1ce288000c020e20004e080052f00b70c805a080395b0022b0804805f700010a08000f1080023b092bcd031c08135c50000e48242085bb3700007080100801b83001a10800206ea6400848c84b4003a0347100044080ac7f006a28800a081f5b50001bc80680803d790060648012080cb290019008028080002b0800133929af100260800b232781a480700e5f74002a080bfe30016b080300821ecf0002d0803202588c01c0080060d07b03c80ce03c950003032a8f000060550cc00180801d9500349c803a08002dd016bc0801e54890400362234e80150d6daa8018608123df0001a4843a08003730c2848800603df640010022014004e0800c830372f08008294e60002a176774006c027fc400040802225008784801208bd631000018804e,
  0x80069d15d1c4806e697e08001808002ef0059c8809408003f100f690813ac43eec014e4566c003900f97e00008080017f08005f300dc3100181ff160002808016cf000e70808c0199480052084ccb500009c8080b7e8cc004817b5f4004608f00c700001881d008007090028a8804c080ab4d000300806c080018508002bd02692900443de46000461496dc008c0810751000104800c08190bb0004fc802e080181d0028688060080022329f6b8800629393400fc04a3dc003e0800e1d11a538803608026cb00721480600f4fb4001c1da77400440801efd08339c805a080179503fbd883480800493103c188534080015d00d5d080423319940004318564009c601cd4000e268190003c22b6880016284e74001e080438b02e47080320800cb51459dc80040802fc30032f48032db75a000460801297003edc800601987800540807885008820803208002ab00d6948010,
  0x89768b00002081c00801faf0ba72080c202edb40024055fb400ee09c9480018022ff800c80d68380174082452d0000b080100808e730060908018080253d000900801208028ed052fa480de080156b110160803208657a30001e4801c0804c73000e04801a08008bdac1b708022080d04f00018c8032083a31b000178800a0802581002ebc80141a2d6c009408764e100003c8008179f7400063dd138000a0801d4102904c80260801f9100128885f80309a8030e05c3ec002e0800ec30030608018388c50000c02bc98002c08012b50073c0807001da60002c06066800180cb398014292520c001808009c720a03c8050c1b6ac006008479d100008c8076080e4f5002a78812208e64c0010080012506db6c801a090c40003a0cb334000208001e7007a088054080063d7dd4608046080026b10f1f4805a08018d700d6208030080399b015f00805a1955c40024,
  0x8020290d8b58800c080511701434080da067f8400d208000830468e8800a4aa9fc0032080002f1000035291351002a304afc00301159cc000c01b7f4000c08a0bd700004c8010c77784004808006534e44dc803208173a700114880460d3c8c00602a84540072080269f00256880200fe00803b20e568c00c2080446f001de080c4080015100f078818e0802a4f00db048072289918001e0800cfb005fbc803424e8bc00420edf30000c08013df243288801e0845dd300006c812e080089b0577c0801c08000ad02824880080b6dc8001e080122300346c80a8082d3b30003bc80de081117100023080deb5f0c4001c0800b1110557c8072ca91880018080146b00adb8804a07eb0c002a0946c0000aaac34c0068080949700d61c800408004a32755a48060080bf4d000414802abc3f4002f60812a63000af48022080493d0006f0801e156dec00f804575400a2,
  0x80030500efcc8154029094000e044e1000d60a2904b00000c80021f5b00000a250d34001e080020b010350802408000e331d6e8800208000e9228d0c800a023bb00012bd9d2c00262cc7a000220802f45005db4800808020e3000bcc80be08011ab0449d0808a07a37c002c039334004c04e75c00840800ae71d4d2c803c3e1da4003c1329b4033e1a4c0800dc08001fd0212a0832008091bb00c26080660845599000094806a0800269008a0081580838e9d0001f0808403edf8003a080085909972c800802c07400160800b0300631880665a38c4004e1cb0f00008080016f1180a08054080224b09d688801c08006fb017040801a7e7324009a1f5ee8000c080a26b0006c08060a6ef0000020803e110013e4802e080378d012120802a1f3a4c0260080e56700025483761307a000600800c61052da0808a05aa2c02d608004cf0290a08024,
  0x8006b92f28ec803a080006b080008b0219a9000ebd8d04006a108678004a09bda6f00001c801ebd00b8002805a1c8001a0801a7d00a58c801c95f58c00020295b8007608005ab0030cc80c208003d1018f08801c0800443005eb0801e08007c307fbfc8062a1c290000c0800c73008368802208000e5056bd48014079de400420650680058028158000c08000831818c0828a0478240084404ccc01320800067080007f026441038adab6ac0022980a78012e06566c00400495b400060809467004b00808a70eb34002c080313900bdf480240803c65000bb4801e0928d0001808009e30036a0806a0a3143900000c80061bea00001e086c16d000054803c086bf1b00002480cc3df9a4008c028d9c027008047ed00d15c80283f6a2c000c08045c70100d4801a0801fd3033220807008097cd00054080a80800a614cc6b080b62457c401d4080b8bd0001f48234,
  0x80307102354480bc08000b308002cf03729500c005d1ac00160808b91000e5880320881cd9000134803a08383e100051081f408033a100194882f408c4259000020801e91367c00ca48d050005a0336e4001e080028317a2a080204f30600028080033511127080240802b4f00085880a490c10000a80800b93007b70807c01c398000632481c003c3dfdc4003c0801c45002b5c804e0805245000360802408030b902416880600827d7f00007880080857dd9000058805a5481f40022321e70001208002411e4b3c800ca59714002a082220b000180801e0800035191664801401ebb4000a09ab48005441cfa000660806f83007a1c80186321cc017602121801120800053074f6486601388f40054080185512720c801a0803217008cf8801e08029ab002e0c80360800313d4fdd0800cbd5498000a06dac4000e15b72800040714c000320801997221e348018,
  0x29e64001c0808a4f0002c4800e08002230617308024541bf8007e08262a900019c80060800481006f4080a24045e4004ebf0360000c6479380016348abc001a03fdb8002a54ba7400422909b002ac0851637000218822e0800283014384800a0800b99007878800c0de870006c0803d1b0124088018080213501af888014080038b00ec0080cc08017ff0372b8800a58dd8400d882f59c00e422296c021e080b6db000260801008001df05f280800e08a6f5500001c803a08002810ef7f080322dfcd4002420faec000c037b7c001c080048b05f8ec810e08021d700613883a44e2d7000840802f83001c7880302cd238002808002dd3d5c48800208054df00142c801208052c3001f90826a2f6254007201a878006a08000efbd3ffc8042086b47d0000608030024e40004208025cd018c6c80140801fbb016874806a0800463024b40803c08052ab000378804e,
  0x80b11f0024548078307f8c00b60d9c90001c2631a80026080184900135480be0805f650028b0806e0804d2f01e464804008019ab05078480501d3ce401ea080011b16c02081c41b206800960800a991038648352942b88001a080283d0092a4800418a38c001a0331a8011a080690b00ec5c80127abc000064080127d2e52e880dec7131c002408068570003b4808608021af000cc88076057a4400122e7b0800248bb63000420870fb50000b4804408001670800751011a8d002408080e7000a2480125376e80028080136700217880d2a422b400bc8d0784007608002ab01a1008476081cc1b0000dc80700bb2b400060802225001668801e0842b05000054801a730f18002808d5227000048803808d1b2700002880220802ddf0033e481c20800233080043f008791015c08b398003c2fbb00003882d2d000a24e253c0090795dcc0010081b295000ce48014,
  0x8215f5000198800e080534500381480420747f8003c080953900179080060801a9300152c80400853e61000084800808021d70040648006266318011a2095cc012423ad2c006c08086c500dd7c825a0803c890009a085b60800d7913764c800e20f7c8002e4ceeac00500cfb44000608001bb080024b0318d10016080142f02a09c801252d6400078088b9490000f0800c0837fdf000408802003b2780022086bfab000024801408153c5001f948018080012508387c80c60800b5d639e30808e0800c2504ded480c00800a490043ec80540661bc004a08005990a2bd880420800c0b23be3480180801ee3001184804224d540015002db6000cc08001e7101ac8811a080139f003e6c8202080d3150059d08012080b5df005a9c806c01b51c001e01b4680054ab0cf0005607a954006408002931ae4c4815808214e10001b480100800815020184806208cec47000038800a0813ed3000c5480687776c4001c,
  0x8173ed00023480140800bcf0ef5048018026b040016b4d230008c080629f0076a880240800d812cc45081f8080035b06fc8080b408d868021a08535d50001d4823c081f415000374816c0800239011f04800c08000470800137520ced003e17db0000580800e5d007350803e0804b6d027c4c803a104fa0017a0981b7d00000c805ca8b6140016231258001aaa72cc00340803f8b05af3c800e08003f500c9b0800a03051c000608009eb161d908018080048b67a2808014081d4800fa0800a97019e84804a080d32100025080900937300010080015d266c108068080440b001640806c0813f3f0005788046080013305222485b2080275500dde882ea08001c101384c803002b70c000c083604300004c802e081b811000690800e08000c7012c74800608009e30af258800a08258d9000d5c807201e810004e0800a3d0040bc80060aa47800840800059080007f0877810030080fd9f00012080561346cc00223346b00024,
  0x4e14c002a225ce8008e08082f10002ac8116080199700c9d0801c031218005a08001eb016044806e0800db75736b88048271ce8006c080157f0cc4c0803c080025901713880820802513029a5481e8d5623c000a080fd0d004c20804a037c7c027c08007271af05c819208000e522ee3081680863bdb0000a0804e0806c5f000844800a0802e97090990803e0589e4005221db90000203169c00280800e9b009bc48030d4559c001208004d50aaf288030116bf8002a08b99e10000b4803608007db0a375881b8080064d07e63880880801607008b38805a08515d50000b48002c50ce000068c5b3402b60800dff0f5c2880fc08031c3001830837e12de840084254a54000207a938003a0800ac107d9c4800e064a38008209dcd8500000c800e745d080046620c040068778f4c001008009fd004f44800208012b505bf1880300805a130046b88042080e90f003c948040,
  0x802ba300052880ae08000d31cbd2c8038032c44000a076bd8008008c73190000888016080269f005dfc80140801bd100ea4c801e0801f010016588018026bb8001c080004308000e50c98d100600ee95001f8080364f0027c080020800151010894801e0804d1b0087808028020910010a080017f2da85c803a080073700649880020d4404002a096290009c02ca980036080919900020c803002a8b40040cce3ac0068080286100443c800608005114cb230800a0895a1900009c803808008e1002314804e01acf000a208027b30f436c82da080011b0524b8803202a1fc04c20801a350d6f908034035c28002a081b60100126c804208083b10045f080500acbd000284200c0004a04b844002e08cf9550000908038080cd3f003820800a05d4a4002c1491d4000a0806607006c60800208682eb00008c800a084430f00007880bc080260b013210800408296800300c2088006e,
  0x8000c1080031d0977d100420829909000624805487cda4005a080428500f99080840800565091db880f8841a18008e08033eb00d224803208067370026d8800408054df00d5f080180801349040fe0802402257800420802abb050934801a0bb760002a089879b00002c806a0800f17007158802a0800fd3002d3c806808011d7344b3c8040084ce6d0000e480181c6a1c002a1cba500050080120d00a03080d0080fe69005e5080b6a3eaac0120094f9403b887e6ac008a380fa000de0234b4001a0801655008390807621caa40042080001d080003b84a501000e080103d184b6480540ff31400100803565001e5480d4515284000a08001c9049020800e080b9030007fc80a608026ef0ba5b8802c08003cb01c7e081721ded4c001a0800d0f058d1880480a2582f000008800615ba6400520800067114c4880d201b42c01704555b400420c6dc000b2083c36d00042c8260080294700067c81ea,
  0x834d580018203dc8003a1a0f7c004803e1e4009c08013ed1191cc801e0554a000360c5de400800800d3d01302480ee01cc98001e4bc56400140801d35021634800c08002e7d3e154802a0800b5d0d3f5881a40801421214f4080e4082687f00011880dc080023b071ac081ac0805c0901e63881500800425c17548813e099415b00001c81c21cf5c800640aef000044080009d1a1b988004a2c570002478b388000c02a8700002080013901846480c408008bd0029048020095d0400dc080288100564c807e080009d175fb0800c45df08001e08000e382f2e4801e03cf00003608000e508003470126fd002c086acdf0001948024247a9c00f608030d7064a7883ba02f0cc005e0802db300406880d40800c6d2e063081201c2ad000060806227006814803a087f9000121039d40084d526ac00667f8be8006c0800bf5009660801e08005ab048384805a,
  0x8018b911ef0080100769e000660935a6700003c801e80c2f8000e0c935c007c080158f08ab3480e633f488004c1a24a000260807cdb00076484aebd913800660800f4300716481aa080048100b448800e0eeb0400281dcde4003008003fb08004fd00b7fd000e08026830015b080400800059443eb0801801e900000808050710009b08096362144001cc1608c001408001f307711c802e081c6c7001a88809208004450158ec8036080085921d4f8803c08005db053300821037e860005205f3940044135a0c002a080a4ff0005e0810008037f700762080620805aa3000a9c802223f41800323fa15402b208002814fa5308190080026b02b29080020824bf500040c80460800dab0fdce0801e12fb64001808007c9002e5c804a1379e0001208000b3134804810808009f700217c803a052578010a6a5d0c01d808006cd3ac71c80e408002410185348006053b20002c,
  0x89d20500002c807208011a1005ea0800403b5f8002a07da840038082e3f900010480462015e800023190640046083a27f000048804edbc7d400c2044be80022080065b002b748086080005317364882a408001610207c080f0080143b022e608188080708d00a0f081420801f750014f480484db074001e080018508002230d6801008c0b29e8009604cf1c005e19b300025201995c000609014010000308068070d8000160814a0100015c800802e73c001e080374f04bcb880160dae14001a0516080012055144003c08046b100098c800661fa0000d601f80c01a008836c00820801eef03ee5080080800089033800803a0845c3500030c81200803a7900090c803630702000260800b57047cfc81d804cd3400744d5144013608018c103f03080f20c187c008a086a777000098805a85b9bc000445d344004808030550723b48026,
  0x803ad5065e348462103ee800d6c59ebc001a08013d900287880300815eb30001e8800405fdf0005a08003f10756e4804e08000f10111c0802a93d41c0050086e4ef000034801608002b3038ee0801808001fd009db0801808039410018c0805a08021b300d11c800208000e308002a102f2e9001c2ccb5001467cf9c4004c813c6c00260276200012080de3b00085c8016080280d035df080302cf1f0007208000610271d4804a0460480054080041b00b6b080580ff96003e6292edc001808002410cb51c80281b09b4026a0803dcf0003c083383d72900076d93aac007404790c000456d7ec001e2d2c280008080006d0a83b8800c2ff7d0001e17638400122a67f0001e0801e6d053fd4800a04e66000c00809851001da080f20885e370000ec8064bcb88400441e097c0066098319700002080780801e7115325080820920340014,
  0x812f3500015c8042087473d0001688012080017b0a7cf4803c07e27c00203cd5d4004e080931f003c1080a001eab0003e0801039001bbc804608055ed00b658804e2eb3cc0020080075101372c802a95a5780084080094f007390804008003ad037dd08036080065308e71c800608002e70123d88072269f4c0020080698301d134801c0800f0b0d806c802a080025f0728b88006c8ffdc004e1c4be0013a083fbb30000ec822c0ba98400141b5434001603174006f8540c500028080028d8aa380801e080009d0800529035bd50014080aee500018480460806a87000b70802413e22800140800cc7004ba0800a080766f01b9cc80263d8640000c1189d800362f0f24001c11c0ac003008000a708000df01d9ad0096021048003e0801591000a5480d0080425500558c8002080550d020278801206e744001c099054004808052b10008ac80440332bc000a01bc90019a,
  0x865f6b000108805a04f98c002c0801393002aa48072080143b000e68804e433654002808143cb00021c803608000c5a102e0804a6b7dc4003c0804b13008adc802208008a5045f30801408018df09a5c8814208ecd4001208092f3000cc0808405536800140a0930011e08006b9003b4c80a44ec20c0036080007f0800335037f61050e08536530002c48110080f7bb0052048054073a740028080094f004884804a298228001c1fffe0003e739c9c006608f4313000038800a08000a70274748008123ed4004e0800da31068c8811208014cb0092648006080025900d81880480805e75010098807a2463ac00405d3c3c001e08002f5ae51488032089705100001c80d23066e000ba080091d0e19d480362a5d40007c0a8b28006608016af00b91c80862d29f0005408057a90279f884ced5fd240288071714001227638800525358cc0018080387d00072c803c,
  0x800161019ae08006080715d00982c822e0650a80012c90914001603961801920803aeb005a24801208020890485a0809e072394002808000bf1e954c803608003fd00d69880140800de5001ac080040800fa3054e88818c0800167089fa0801a23f5dc007208003c7008378803a080830b0014c480480cfb7c0086264c0804e4095790001432345800180407c801d4080009516b370801ed2716c002e081ba7f0000d88024162690001e05a2c4006c804fb40038080010f08002f501ab0d017e08001bb0089d080441a6ae8000c04d350001c08048130035b880240644d00018080006b1ed800802008005b300d340801e021afc005a08382af00019080ac0809151000d08818c0805b0f0075608236143fcc003608010c9258958801652b2640032381328005808005270311b882a00801f7b0117d8824c6d6dd00002b544ec001e0812900004,
  0x80019903b7cc800e080044f10a6e080240874ec100002881bc0804bb50428e0809a037a34001a4beac80004080952d00d4108054080028304186880a238e94400aa034a9004a40a74e8002408003f501012080240801cf9003ab880048ad5f0000e0262fc001c080037108006d30047f5007a023e4800160af92c0038043634000a0801885002c888018090c60f0000188054080329f003d808024080016f0abfd880301853b800a2080292301260c827e1167b8002808127a9000138803c0800e7d001710804808080a50006c080fe02111c0016105e2800264422340154a57014001801d9dc0014080020905f63c80129a7518000c6485f000b21d2dc40014080050ba863bc800c0201ec00b2097f6800e61a908c031808cdccd00001c8028080432501db2c800c0800b47001494803209a8400040080004f080014b132fc100ae080803f0030548182,
  0x800223147f2880601c18d8001e0802fcf0025f48004080229f00987c803008023dd0157d480aa05e3d000120808acd0061cc802a08001c100c1e880705c7018004408019330a1770805a08017c9045c7c800408083e9007f8c845c080bd6b000a8c82c00800da301bc8c8004080029519c1048020081e3cd00026c800a08000175c8aa0800e0802f4100262c807c065f34001a0800af30672b880300804771000c888042087a5d90000ac800608008bf021ff88006080413b00053c801604d9700104481838000634b59c0028087710100002480c0080004708001f72356a5000e08062530018d0802238934c001a080c3850001a880a608006fb035d5480681fbf04014e0d0740015008005f37ca8e08026036ae4002a0ac60000300806e330016a08082080c51d000bc480320800ce5001348803a025314000e0801279016bf8805438e3000078d02710004208422d10000d480244a1c9400decc0bd80166,
  0x7746c001a031150000c08001eb080038f00b85900b41b34d000060826d890001c4803608021f500d5b88046080035b00bea4801e0acb90015208090e900a5dc80c02c339c01149025fc012609ce98300000880be08018350027e48050327eb400ee080014b0547e0802c08094a5000f38800497e900005c0803d19000e388052080013d01eabc800208030ef08102080b8080545f000510802408002330f8808807454a100013e08003c7132f94805e087383b000138800c7e86700024080003b413b3881a4559920033206574c002808005170beecc80541701fc0098080028d02a4b480060814ecf003278800a080cce9004b3c8044080089f00691c81000622ec0132068808005402c460004a08011fb0ea374802208004a900a818805612f6d4000c080007f025864803c04c0f400360804f750035608054a0eba800100800e8f013008803808008e100372880400724c80170,
  0x1000013080002f1d007d001e0e9f280018081d61d000138800608023290b1e4c800639fbd00096080d721000c9c80bc02d0c403d208000c106aa68808206f4140224227f8401e4080c8cf005e4481040802395066e24800a88c3980042080024b006f0c800208009c702a530808a082a499000b74804608008e1002130803e14ff8c0036141bd8001c8fa450001a0387bc0022b60b08002408557b90002708002080215f00094c803a144b5800020b0fcc001608827230000488006080502900e4e4804808c6b2f00003c808603bf00002802c9d00108080006d04dbe082f40802fb30335e88056080decd004984805a188a0800180800b2300bcc88042080085d07c2f480ca4013d0001208032f3005b2c806e081183d0005f080763edffc0048080397d00b6948048080028701ee7c8014d76924015478ecdc0008080020b98bc6480d208006f70c328080a2080027753aa6480ac,
  0xc1f5c009029213400360a1bb0002a0808af10022ec80301dce44057e0804fa9002fe080960611ec0012080146b0010f0808e0b889c000e7de2280004086c1d500003080b6b16644004ea1ab18002e080085f0197dc80c0080295d04a6dc807a5c3338005808003c7080046300502900120c6e7c000e087e29500003880c408002e72dfa8080b417fe98002008dfe6d000028800a029b44008a08018d703a23080480804e530212a0801492d5d8004025f0c8000e01abac002208010c93ffc4880300ebc08014a080465d04509c80f00f792c011608000a30313888016791f1c07320c3048002ab72d240032080e045004750803c02bcd8001888b988003c08000a7080049302b0110036098564000c0801f9113e314801e08009772b6cd0803a080230b010f4480500bd4b4003016b2b4005a3dd2b80036081dc1b00019c8004,
  0x2adfec002008110c5003314808a0641f800121bcac40058080228700cfcc8032080e68d0047c0802842f7b0003e03271c002a11dd600088080152b1391d084440800101080033b0165a9000e080371b00055c809a080501d010728800e08028db00a88c8006081a3b900071080d20801565016dd4801808051a70002d48012080dda10023c8800c0800fd9137080802433b9780040054eb800740800871038290800a080023905e0d4805c01976c001c08004a907269c823cb184ec000c083c65f0000d4804e08001b1097ae0807208017b90fe86480060800049038db0c064080143b12c078806208003fb02d50c800a0e5b30005a7f7334001a080098901ba18800608003fd003764804608021c10f3b10805a08001d3140ba4807808000c1a8654c8036080001d73db8080a4075b38003c080032900c7c080ca080158f07ce0c800801cae400420bac58006408005991821908128080078b015b808148037a70002a,
  0x8254bf000b908034061d88001ab4ecec003408ddb7900003c801e1f8330000e2d361c004c0800287095a9c8002080023bb4cc98804e0800f470ab7ac807208004a304cd1880040800cbb01767080d208020a104bc0c812608004d508005b300918102ea095799f000034801808013ed0023cc800601f73000160801b3703215480080803e41001084809a0800c73001500801e080848300a4dc804408000c101ce1c803408eefc00bc301574004661d730006c58c338003c08031c7030780800204144c002a049e28002a080089f01174480401ae32c016408004190da7c4803602d3e00066102c1401b008001b701b1c4806c0865c4005801b00c000604da60004e080564d01032c800c080280d00561c8012062f58014608012bf002ffc80720800125292558802417659000c4080008b08006a10399a9010a22f6dc003408009eb01335c833c08126490005dc806c063e4c0018,
  0x800a9996986c80be080026502be308242945d94002841e9ec000c08073c101818c800c03f024003e0800ae5001850804208005bf0f18c48018080567101cff480640800e593bb14c801208012530d8750802408185e100055880023f4e2c003a080080f0035d0800c1a0b08006e08028ed00490c802a08536ef0001488078031bf8002803caf8017a23402400c2080a3f1006dd0827a083029f0005ac816a0896d730000288118049638000c502ce00006080015d0fd34480ae3c27780048080b1b9007d58800e08005110070c4802a0367b8006c080143305be2080240808a41002e488018024308006608133cd00346c80360975631000010804223d8cc0012d083b80096558c1c00c40800313012fb4802408074e7000564804e08003f5020bb0826c080021d21d7c880e2136f7403d80800fd902ee24801803255c00140800aed0132d4800c080dd390004dc802e0800223045ee88014,
  0xba03000600806811000ff0806605088c02be0800d0f00cc788072080351d000a5c803208095b1005e00800646ff4c004204c270006601f574000c0fb4d40012080bc83000748806a080038b21a2fc809230ed7000420341d400480847d5300020c801e087bdb1000020801c82a8980020080bc3b007778800a08022a3004e3c8044080259f0370dc83e8a42d4c008403b97c011a080036d0e6100806c08142870001f88020080017f01d6d8810c080aba70017d0804408016f7078488804e080115f00a87c80485a247c00d01091c4021223d66800ac020d00000c166e48001a080953500883c802a02c7e0007008068710109808014080373f0009988070080020b01276880440dc33000100800347008d30804202687400060cc9c0006c0c0528003e08043ed00319c8078489cd4007208018d904d138828e17035c031608001cd0083d08002,
  0x2227b0005610f61c0030080577d00055480401c6134002a05601000c20800b2d0015dc811805ced4014c98aecc003a05b110046e095ebc014c080d4b10004dc80a60800cb9003750801e0806859000924803e0800359089668807ea5ffa4002a2c8468000c0802e7f006e9080120ae1dc004e080005308000b30b7c71009a0800337080067900530500b408227c90001ec80206709b400040c7d0400f6080004708001cd0771c100a81ad99000b604eacc008816a544010e03f5e8044008010fd0575688022034434003c0801bd700291c803281e468003c01f3400024185d68002a0801cb70117ec8048468acc00120e5f1000488e59a00066083092900061c80543739c40004369a7400ba3ec85002820808bfd00201c80f008002b324d70480180810df5001ddc80140ead3c00120800bfb004db0804808001f31553808118,
  0x87b365000044800a0800a8b299b80802408007450132d880864417dc0034080063d41085c81d60808329001388802808013f30442c880720804c0700096c80180806caf000a2c800e0cde980070080d6a5000498801203c6e401220802da900b05080fa0810b402d81101d401f20835911000058801608005cb035034801404c61c000c081f7e10006d48042c61f28011e0805bb100072c804208000b508000df02bf9900980800f4d00aa6880420a0e1c002e3cfcd80012082d6f7000204803808052db03854c80404c10c400320815d130000b08012080006b07808c816c0800df34e7cec804e0e3388009c0800071080009703c541007e08018d7004f2c810a0c715002380813ab700054082360a1ffc001208007131034b08066087f48f00001c802e0828df500016880c608017410044c48084080021d007fbc813a0801003223d80805e0805cc9008acc800e0803e6301ebf8801e056074001c060b94000e1c63480064,
  0x1a524006c0afccc00d00341ac00f2081500b00027883300879c3d000068804c053940000608001e700ea248048080059500462c803c05d95400428949d8000e83c4f40016167ca0007e07bf840054035dfc0030080077302bf7480e639c430007e080f47500194c8016692c88006ec4859c001808abb7500001c805a0802197047a388046088dd37000084801408019511c69648004083316900006c80666e1ea001b20802ea5018ea4803c08005b302147c8040080109d11175c803e080088302a148808e0291b4002a08004e12637188008080006d080012508a9b900160800287016164801e02b920001a9e19ac00960a19000004037a8800ba08008f90e6ab481d65c6a980342089714010204a4d000100859c1500015080ce0800c0b009224803a080038b34d8e0808408047bf0031f8804e65fb74003c08427c001219cda00026,
  0x16de44005008075a10013cc80360802e79014da0801619f7ac010a5dcbe0002808001b7018510801808003b90629a0808c7c6fe800360fc0d4002a0800b110529b880280cefb8000eb9fb94002468180c0048080051701bf14800c080e16100066480720e48f8008208002c50193bc80a40850d8b0002cc83a8080864d0001e481d802da14000e12dee000a0042ba0000607c074000c08033f1012d14809c0a40a8700000c805a08b9f170000308078080bbc9001920800e081dee700014c8066080122300173880b80800c730442f880b608004093baf748016080fe410009f0808477257800e60aec8c00ea0252b80078027e1800fa039c0c004a550f300088778b0000560662d4003a46b5a0004808000a3940e90801e3d6d94000608005db017598800208010e71cc8ec804c082609900096c802a0801c1304f6c8805455eff0006e,
  0xd5ae10001008009590ba930803210d8c4002e0434700014404c38004c08722d70000f0806602202c01820358a003d008011f500990081c8083f5830000f0800c392f5800240807853019a10802008003df041c30806c08b2e8006608006550c2fec80d008004fd005dcc801a01af48006a08006fd22a40c80180800647008e1480d80804b6d02c93480200809247001304803a080268101455080300805363001470800228495c0058080128f0406bc802c0800a63004334803c0802597002d7c80420807e71000518804cb7ee500038080038b01c480814217e16401be2f3a80001006d8600014085a7130001a8801e0c41569000004805a0800e5900198885a4080058100720080840800dcd14abb8800c0a6620000808000fb47f81080b80801e6d0011a0804a080900d0003f4808808015c502d6e480180801dc5000f24800e698470000c13fb080006080017f00e89480820fe088004e,
  0x8420f7000538800a080084115e16c809208008510f383080d00801091000f3080a215e574000e080038f0043908022080028d29804480bc040cf4018004e6f4001c3489cc009e4c25c004fe08002b3008bcc8162080035f7e7a80801007a0a000780800b2d0032108024146d48001808bc3d70000a88054080013902f7f080140804bd90046d880580801e4f0017e8805a0805fb3000654802acffe7000320e67c40010080a1ed00b6ac80025c5508000a204cfc005a0800e750023a0801206d2e4000c080020908007ed00765d001ec9088800780802969001068803c64adc000840b2848006604adfc00140802e0306310480ba04f01000e8080049306e700803846bd30019e0802c5901de2481aa080077912dc00800a08008e10021cc802006bc7400160802063163980809c080862100145880540802d890017a0802a33b43c001a08006f10b25e880701c64580014,
  0x8002932ab2fc812c08053ff00343484f208020fb00856080340801aa7000ca8805408002d7009db080060800329037f14801208081df000360800c05e8a8002c08002a101735080181ec5c0002e08006650259bc801808011e71c6cbc80480805395000834805a0800821076c50804a058a9c015003e6d4005e0801e25003d8080420801231010d4c80080802d1f000c74802a0324880004080005308000ad375b11000e0857f910000c48010080075700363c803cce10840012574ea800e4969ab0000c023dd80062096604009a0877200134032ba803f408059f30155d080960802ccf003aec80ae080017f015e58802c080138700601080240803481001228804201979c00400803b23000d2c800c05cae4004e0272d00024080ed070001c8800e07fa9c0046080110b0096c0801408b838000604061c00040800c5f0019d4803c08e374001e673a70000cab63780008,
  0x2270800700803d33003a68803808000b3021f988090080164500143880280d03f8006c06cf30003e14743c010c0805a6700168c80200800b23002c54801e080e419000220816e01a48c007624edd800180802c87000c18806008003fb2911c8802c3c25100028080000b080033b68a6c1004208002877f764c801844a33c003008077e900d8cc800c0800dcd0022d4806c083fe2900003c806e0810e53000820800a4b0a14009666666006740800b3f002858817209f408d00000c800204da50001008114c1004dd08008080016f01af6080420802f4d0081dc802408016ed0a3c64802a034780000c0803ae5002758801c080006d080007103d651000c1a4f180018b25e2800320800ce304a08c80100e6f340030080472f012cfc80a81e3b4c001e01c818002c0711200004080042508e908803801ab48002808041e701fd28801a32754400b208003e52b0ec08068041110014a,
  0x4b24fc000608ea631000018801a080b6d700224c802808001cd056e8c8072050c70000808052ff000760805830e0d0000808003b909bc60802a06b0bc0016080002b05d960811012cf800054035a08001608004bd0044348036080394d0026408044080102b0378c8800a08020b900c3fc8006080137b035298813201a10c0062c5267004744e26c8023808024c505a708811c080b45b0002e0803a08001915543f480080805975007f6c801ebada600018096ec59000010801c08307df00079880020807aa500d3dc800a080151109a4a080180800923022c508024080055d0101e8803608784c003e08000a708003130b0541004603bf4c000c082240900006c80c80800eb702284c80d80805d4f01574c81a417793407200f8c6c0010080153d002acc8048198174002a16473000068bb5ac00360805035001a888012080024b7bb4fc802a0263a00012080160700a08c806e1fe460000c,
  0x800d8b007f0880260800b3f07c964800c70ea540030080fb4d002644801e0801ec7001868805a0877c3f00018480a208028d506310081ce0871c4003408016cf0012b480060f2a300032071c8c00c630170001da08001b708007cd00dd0d05a60802db500da00802208058150032f48006082739700009080500800f4f00257080042d9198000c080011b08007c900d5f100060800a3d002a6c8012080215b054b4080180800049080010f0525f1003208052930005cc803a0800e170b7c7880360804ccd0239f48044034e1c00160803a13046e48801a08022bd00d87c801ea5e498005208014cb0013a480b4088b84008c080095f2694c481360953e8d0000188006100d7c002430356400242df294003208019c70010b8801808029a100e248808202affc003c080794b00b9948042080006107aaa8817a08027a707c55486328db8300018080244d002a20802e03b61c005017b4bc000601f92800120f074c0028,
  0x80019103a200804e0804c2d0027b4823603813802880806cfd01a848800a0800577057474801203a6b000480ab660003207929400285b4094001a0800a8b004e0880540800e212448b0808808000d302628081080802add017970827808006a30173808060c87940005a1f13b4003a2bb2e8001a2aeee4004604b1380062099b44003a0800329028e60804e08295d300041480200431d402383960cc011c20e244008a080138b117ad880940800fd327afe080606e0760000637e90c001e081cebf00052880a20800dd500204c80e608008bd0020c8837663384c0032080169326b558803c13cc0000d20211b4007c023c34002405ba94002a05e128003e264b8c0010080413f0004448006080188f0044a0804e0d37f4001a023090002a142f94005a142918000a1841c4000e90fdb80010,
  0x3bdba4007e0803a51003848803a081ca2100048c800c0846efd000114802c0814a29000bd4800c5a274c00460805ebb008610801801bc0000380815b470007d0801c080a4ff001d28800c0800ed5546b40801e01a9dc005c08004bd00c1b480700800d79039c54809602bec001025314ec001e0800eef487200803e9c912402440801b3100fe6482ac0800617042e04801e0aee8800540801c9900eac0813e08000b32fe734819e0220c8001a0822d51000104804e085ab750000688024082db8d0002b080a80b0e600006080008312d2dc809a01e2a000320c9bcc001289c038001c0802c17003d20808c08000e51962b880e2069bc4006008154ab0000b4805a080010766ff30821e0c576e1000004800c05ccb400060814bd3002350803406370800d40b5660009684571c005a019c00000a080173300b124804e0862f330000908074080017f912988800631de84002e,
  0x800251021cf48028080568d00075c8084080074f00605480309a1bd4001e01c500002a080051714be3c8050080289f004e34801c021d140036059298000608005ad056ea480ae08023450fa200804e080011b0b7d2c802c28bfec009a08001f34c08788038080023b03e8a8803601a7a4003602317000780800199089a2080c622d1d405b208001f7114cd081561e323c007c155c640006080010f1d5b008012063da4004808230a70000b480181b51e4003c0801ec50eab4c804acb3e10006a080652f004c7480420807415001ba880a4a88ed0002e0801ec7038784804e952ed80018271db80044080037728a14080728ae464001e080854f005c2080362a5d4c003c06cf140052076188000c080006102f40082400800905006780841c08001991be88881260802a6b006ae481d408080c01020807dd5003e30800c08b9d41000038801c08054370069008026,
  0x8008271d286080480800e8f10fcb081b09a0e900588080acf70001e0803202d26c008405abfc003c0806c550008748012100009d04e4588036080095f006b0c801c0800b0318732c8098046dbc001c080064700426c80060834d3b0006c0801a080223901234480120238280024a4ada0000c080051b006ce880169d19ac00260803cc702ee50807008001bb080061100a6b100ce01cacc00f695100800b20b0f64000c080a9c10034a48060083c19d00029480080801a3508716481420352c800da080048b0800709003815003601f358016008000d3265c38801401fe10019604824c03a40801feb03386c802a080033b058058802427b3c00052080010f0800185013d650042019e180014021cd0007e08004c7bc19048006080026959706880a80811821002b2880280c6858001e08065f300087c804803609c00d208005c9086bc88170067a0800482c756800e80877f9f0000a88092,
  0x80092f004a148016080010f191dd88008215bb800220801d890a1454803202ecd000280802f8301290080020800d5507a86c801208005fb002978801c080009508007bb019e6100664df8ec00b40800b8d0110c48030080092b3551c4803c0803d91001554801808005a7020e748068022e04000c6183340070264c0c001e08012b902aae0809e0800665004ccc80124eec00000604853c000a115fe0004a056a14011208005094efb588224080946d00032080f0080425500f500814402cff8034808128a5004468804003bd18008405ad20007208023590037bc8026045b3000062abc2400342cf6dc00da029f38002a19fb040004554db4009004e57c00500800737003f8c804608001d30379e080e0080001f0800047d248a1001008010f100138080c0080035f14370080663f68dc001a24ce00006002f5400010081451b000d2080f008025d9006cc080f0,
  0x807d5900106c80c40800e4b0b1bf4801e08001398f0880801e08194c3001944801a93c650007c0817beb0019088152080b82700018480060ef8d8002257ec9400205c11540036036758002e0800c4102ffc480125333b8004e0807bfd018b64867a0804261010168801608015910e3f1c8062c2e528004c3385e00036080229103e82c8050080020b02b04c80180805dc1005804804208279b50005e080840800c1101d58880400805d4f006e888032080038b0800a57003fc5001e080b3ed00111880247af53002520800859c38284800405e9ec00320802e6f082520807c2c69b800060294e40086080161502a2908010080017b362fd0801808032cb0654c080fc0201780014080469d028d608072086fd8b00007480220804a1d0044b880b6080836900e2fc800a080008b024918802602479c01c20805c1d000808835e058c4400540881679000024802c03741402a0315e2c016c07d13c0050,
  0x18839403f80753a400bed6660800300475f8004408003e5005b4080820800af1013ac4805c0801633001e4c80d008424c00020801de10121a0806c08010870045888064080018d08001c1013ec1003e0198c400a60800bc3002358803208c8c400340273e4005a080007f08c028802a08132650018fc805a08d23ef000030806211551c00ea548768002e08047a500461480969fadd0009e030e84007c0abf3c0024080dbcb002b4480380808ddf0095e4802e2c6988001e66d4c400360802ce30031e08092135484063a080a55b0002e8801808003e57fef78807404e830000a0887287000054800e019d00009608005290ff9d48022096cf0002408058270002b8802a080064952b69c804a04106000b20800761005a24805c0806f4d00096480180803341000d3c806006abdc0024080052f00490c804617ef8000620c53b8d000004802e0415e0000e,
  0x802c4104d084806a08032e908d8b88048080006b027c1880020809e8f004ef48028078c0c00026958300042080637d0002bc8022040c080024080004908aa20814008005fb005e60815c07ecc8003c08093430027d0809abc397c007a0800c89002138802e08125d7003624805a080044f049ea88044026cb0036c08e1ebd000058803a0800be9003b64800c21102c003667bea0004804f650001408001d305dbd8802801b0a8001808000c108000e505d2e9003c0948ded00003080ea08aeac000605d03000085000002a3e730c01c080099b05a8e8804832fc28011004199800ba0802b6f04568c80342ffc9401500801147003f3c80068801100006080078b01343480685ff9b4002408375c002208012370361f88014080148d011900802808001af040e30803608034690011c480600a873cb00000c800608032750503e880a20800fa3005cac80140265540070038bd400cc,
  0x91f4e0003c080002b3632a8800408005a70028e0801a02af7400040800a57017db4800e7a6d58000c08008f5005590802208075d10004bc800608000fb01aca0805608e4ea1000014803a08082fd006300804aa92b5403f401ce5400601a859c0068080107303818c808a0809de70009e0813209708d500001c82260283b0016e082824f000264800e08002950224a88042080d6e1001a8c801c2d5b8c006208022910ed4188036080103f02b32480761376a00006b471dc005c29156c002808001b700f0b480080b3a8c0040039c8400200368d4003008017330a3c04801028dea400c0080241706327c80aa0802c9f037a78809a090e94002c027bfc00fa10cb78018203372400221ef6600020080013304fba080780677f000f4080100f0d7cb88182080083fbf921c807c96e9f402fc07258c00160800b577ca628803c166a700002,
  0x8002b30ce20880d208033d3002244804e081c7350010f8800c0986d002b83872a0002a0800ef901452c8026112240004008016ed04674082124becd402f20802485003bb8800c0800029080017b17cbe1000e08008cb00a6c480a0080120d00e5448008748ffc005808001fd02cb148008bad00400060d4ab80024080004908000ad4ec821006407fa58003c01b8a000f82d88300004081c489000198805001c718008a080028326f87c80cc06d9b400720a18bff0000088028035dd8012e082be590000dc805808391c30000848056084abc90003d080a601ce6c01ec40182c024e08075b90017b0806a0801df9001fd4805408001b700c7d4802ad9ae20001208012df063294801421bb4c00460b7d3801f407c120001c080042d0045d88008080249b0ade48829808021e90f6c78800c3620d0000e08036050006d480b8c409a400143b5454003c080817f0002cc80a2,
  0x80c82700054880400a9ff80018066d68006608006ad7c476c81a408377870000cc800e0802fdb0011788010a3f2a800449315500034080258d004cf880420fb5a4002c081624f00110c802808006a107dcc4810a0804465002be8806402fee0029c0809e5f00176880b80800709db6858813408002bd007b70812451340800e40e718000480f35d0001212887400480800b570401f480380805471001c048016080015142f360804a2003bc0018071504009608001f3025250800cc036b8003a49d904000c0800133019f14800e088c233000070822261ef7c038ea60950002a083f76d00005480201190fc001008002590138e480b60800f0d002db0800c080a2af00027881d408939a30000b0807e575c8400ca0811eed0005a0802008000fb08001cd02f1e100280807159007470801a10216c00101838c4001a28d368000a32a744004a080008b100009502e06100dc,
  0x86564001c37b81c00143b295400603835b40022080154308b8d88008035408000c1ffb4000661131c4002e13d2380044080698900a9d0803408000d3037fc883840800935008160805091f2800036417d4c001e19fe98009a0b75c4001a095d38d000010838eda52cc005a0904e00008080035f18cf70804e0d83c4000c1829fc00a208048550073e880120737d4002e16ae08003ea77cf4001cc125c400482d67d40054080044500824480440d540c01860a35f8009c0802173002720827a0bc7e4001212d9c800da7a6d140018080a4ef000574800a0801b25004b308020144c5000100801147001770807206ff3c007e08016bd01b7b08156080062f0c864c805cb6adcc008a0808b91000b4883a8080512300c09880100801d53030618807e07f8b4003258c1680018,
  0x8023f903dfa0800a24df44010808003a9080051b005bd500241d76b4001e080040726317880184f7e68001e08004c70066fc80380ad3bc003a08000e9080021d08d229008a35136c00200800e5d08b924806a2daa40002008013d51b3500818008006bb04ac0080f652646c0216082ae8f00006880103980280008900788000608031b102648c804008041e7004a64819a293908001008003f104a9288044149a70001e0d94fc0016a2f2e80006080ab0b000564801e080007f05cee0801408002dd0800373005b190004027ed0003c08119e1001a288042054894004e086676d00004880380e5b0800ee18567c011a0802bbd001b4886500e6578007ccfb040001e195a7400c60f3e280026080575f0002e4803608002c529b84080d6081d65d0005ac80180806e75000594801a74a4d0000c77f8a80064413250003608000c535220c80787d9b2c0014,
  0x34e6c0008080118100337c803008023c507d92c80280800935300d5c800c0801297017afc80181661940018244b24006808006b901613c80060800af3ab1a18804001ea98000c1980f000d80800529032a00806608009fd0df70480120800d8100c5d0800208010c1011644805a080e537001fd8800c0800b6f004f408018080012504e410803c082c28700072881bc080083f14e5e0812a084f83100003c802a09bd1cb00001885d802e088018c116a5000540800f530012088006080009508000d3028a85000a025ae800381b17c8001633768c006e8a23500012081bef3000b2c8034ce8d4c0008496664001602ac78000c060ff0004e22b0cc004204bf900036037cd4000c22c1f40036030d80002c080184d00873882cedc11e4009e0800bcb0021d080d208155150000bc81da02072801de0801cb7000a1481d643bc50000a02ecd4000e,
  0x2561c000a08000e3080011b040fe1004a208ae400040dcddc000608035b7026718800c080207700096080180801073014130804e0802ff5042d5c801201a4f0000e31d164004c08038ff0227048096416a90007808029d5000d2080de03a4ac00de0800a9902896881f204cd1c00f60a9638002c2497c0001c0800607275cb880180c5568002c0809103000200807216b98c0060111454007008180ef0000b4806e302aa00270080010d4a8640820e081fb010012fc80360808c810031c8802ca74320006608089b90002e4801207901000f4080043f0138d8801e04e7bc00560802a65000560800a403014001e14667000200805c39000eb0804e0800925094fb481080826c7b0001fc81001c5c6c00c2828ce0004c097e0b50000188018030858009606c0b4002a0800fd900298880780786d80416080314b00178482320d1028001e,
  0x153e9000300847b2d0000508016699e7c0042142aa00054a51cf8006605e46400f8080028d017bac80a23d995800068291b401809b8f7c010828d824069a09b52bb00001880780800dd30deb28804808046b100b838803c5820f000084b0ee0000a020964002c1a0294001601d7a8005608020c509dae4803041c16400160801fd3000c3080b41144c800bc080010d03293080341016e8000806708800340800f072fad508012093f82f00000c800622faa000149f3fe800be0c735c00063f86d0002c225818000a085ca400385a97f4003c02a184009008001f304c8dc8042080179b0365d881e0080039706b558839c0824f29000080801eb80f3400220800e87285900800e6e717c005a0202700102a69ec4000a080051112a90880320800c0b6843a48234080a9a3001564812c,
  0xae1f001fc08001d308c778800608073c9000b3480321d65e8018a0801e4f007e2481b0080003508000f14e951d003e0f7208035e08030d7005c4c800e0803d2d000a60805e080bd170002c480140805e75003d1c801e01c5400064080d7090021188024afdaf0007808018850f78c08018100004f1d20508002294d3c001c0802c930aabbc80020800233012cb080060800dd3001c3480a208000592aa000813e03d8ec009a05e410002662a06400ba900b90001052fb3000fe03d45c000c080bb6100017c85f2281e08010e1e5db400020803c7100488880180800a930b879880060800dc90596a480180d3c24000a0800529003e88803c3e44e00024080664d0130f88038080101f2c49f88004066de0001808020ff0132f080323853340070083b7f500003c80b60804ed10014c0800c0cc5c8000a08342d100042c804a79c100001e0802285004e14800c0833a3300044c80de,
  0x80061f0800683003891007602a20400060800d13013698804e1b20f400ce0801541017120804003d3200066080036dcf822c8078180a2c001e08008dbba0f48801808008590023b880ba98befc0050a2f4b4001c08001af09c9fc8080114c5c00720c1fd800100b1828008a2f26bc002a08001e72ea7c0802a0807f87000ad4801e10d2b0001e081a95100027c80840801517043e848006080121d32ffa0823c08002417c14e880ca0800773006f84801841fd3c00502b21ac02dc0d253c01da0452a8004c08028d901c200801808000a302e650804a02384c006a01d7d8000e0806fd70004b480b8496ecc004e2682c0000202b3dc006408002e300525c80660805957000288804e0812a5b0004d4801e08006df041b50800c0c637800380807dbd00147880a20811f5100334480a208001cf0e5cc080065268f400760804c55031878801e18186c003e,
  0x73676800d8080a8d7001318807e239f8c0036080560f02bf10801808005fb276f80801686b23c00140802a13001d3c803a03ca68001208014cb021624801809dd64700000c805a078c90001e080064d00d0148036080016708003d7017b0900022fce0c0096080d2830030e881ae080006508003130db36d026a0803e09002178848c08c30bf000030803c0802327009dc88014936a30001208001e704fccc8036080273701f3a08046080a29b0002f480140801df900164c802e33153000020ca30400840c515c1000004804c08131cb000744804e7bc150002a1000017397fec80020800bfb0574288030080143b08c938803c0801d6300e1a08048080108500c410804e08056ff00035c8154080079f00684c80800800529002ccc8088080013300ed3c802c08004cf002e9c807008018350058d480f818803c01740800265037ba4815608006f1003040800c08098bf006ae880300800abd00413881383b9f6800cc080085d251cc0811a08540bb00035c801e,
  0x7b67e0008008072ef010a60814e080199906a35c800c083514002c59933c000ad5e640005c08002a52d48f880460800cf7032d84804e08030a30004e0803210a024015a080804b00ab7881be08017bf0066448184080aed100405c80a408003b306910c80ee080108725d0a0820c1805f8005a083cb4000a7e8340002c0800ffd001118806402d420002c080266f003398806a774e340002080006517cf50800c04f2c8001208018a70de4cc805206c6f0017c080035f3b90188046095078d00000c8002080543b00f548806c040f3000165cbe54005a8ec2f00056080222500948480d00800f53228fb4800e0d140804de74bf2c001a9bcb28005e38361c00480800ed500387c80b46d6e240032020620000a102b4c002608014bd114d0080782b391000180807c4900c320815a89cc1c0162080019908004c101ea39001a3b915c0036,
  0x8000bf02479880302fb7b80006080520900c39c8008080042503e78c80ac0800a9705cd6c809008242b900045c800c08002e708002f5008035000ebd08600024022358001e080075501480c80480800f950104a4801cd549a4003c0800047080008b05562d00022beb38004c08000f10125408066a10a54002c06baf4005a17d4e800960327040718089dae100003c800e01b1f0000a0833c1d000144808001b91c002e085e27d000180802c08186b3000388801c027510000e0800eed0347d48024080125f0010f48046106800004a0c42fa30000048018088b25300001c800a08033a3042cd8801e20a1440014082602d00046480ca080015b00a7d080322a7f240016833ca000982bc430012c79a5d8000408014330197108074082be6b000698804e0800209472694800a2432e8001a08073bd00172c806a08037010024f080120d5dec007e0deab001140953e80024,
  0x8011a700be14803215e9d8012413f350002008009050052f081d2080229100074480b608003770c99e0804e65ce6c00580566ac00320a593ed000010801e080127901e194800a3314a000183144f00020afcc9000120801e4f04640c8076dc06e00030082729900024080fc24457801c2080b1310053ac823c0802ec3002144822608053f301b18080b42a2fe80092080144d00f61c800c05debc004006579c010219eaf800027862a40022080018500d65080e004c99000280800c89006f008006021ef400a2080341305d570800e085603500002c801e08007db133fb880a626e56c003029b98c0002d4b13800284790280002213604002a080063d0a0300801808010e70dea9080c01d0bf004fe0807121001cc4837208002330108b0800454dea8007208001cd08003f10156cd000e0b9008008245f33c00120806ef9001a40803c,
  0x802f4b012ed88112080078d06d04481be08006fb01c46880100801e2f001a88801a28297c002808000ef62d75c8014080cb6300125c8018080083301b7fc801c053f1c004408008bd07763c80820802903000708805a08006bb0916a4801e3cbbf800860803c6501806481b6080061102b0f0804e080335b00454c80342ab8bc004802e5240008055e8c003a08003d108003fd00895901ee08013570544c481a208000a390f4f880300805c4d009588805007f648000c1271800010080163d026fa080b608011450151948048080317f00097c80640a211400a81cb984011612d4e003540c9338013e08029bf00e1d4802208000ef08001fd0ac4890024240e100006531ffc0014080edd7001c6c804c08f22f300003c80440800565003bd4802a080045d102e088054a32f20001e080303b067abc804056ccc400c0a54434000808d291d00001c808e08001cf02cad8800c08201bf0002a08062080298307277c80a0,
  0x1ac200018471b3000c40803ae1000ca88288081d8eb0016c880c2081612100028480060804eb30201b8803c1329d0000602431c0004080a0bd00258c80142a16ac001601abf8008a01ca0400720bb83001f20806d610004ec837e08070c3008130802c0804fa9019b08804c082d0ef00006080140807883000358804e08103db000874800a710328005602cad4002a08c61ff000028801e081ccb100015480180800347959a2c8136ccb01000420813cdf0001a48230080041ba93d14808a0809e810001a8802e080043f0d24a480380800dff062f5c80121758380078080042d006cb880d804190800220803c9701344c802c081bc77000d04801e87187000460804717001e6c80600801ae3001014804a161ff00358080006506a80080c802321000ea4ba8ec0076c70fb0000c08004693c05e8814a0fe784017410f5e4002447f874004a080122b0253c08054,
  0x806d2501e028803a064554003c08001070c69fc80a208012fd00589884b80800ae54eeae88024513490048408019971ddbe8801208045f50004d480480800b1b01ae8c803008012410ab9fc803ec168080054093228700001080240800c2f55c6e8802a49cabc000a03a920001a080d415000b84802e08192a7000750800808058ff00bbc08078080229100089080482509c0002208004ff0117b4801e0802507113f40801401e458000409b2500080080015b00df70801c095421d00001880024cc624003a080783d002520804808298490002d0800c080044325c2a880da98d8fc01680805bc90008fc804008000e302706c80120a599000780802ccb011160800c090ee0900001880080801597000b48804ccb6ca0039ebf06cc0094031f2c000c08003c7080049d00438d00aac91bd000a608013490033cc80ea08023c90011108036080046900365480a201eb400014081c5c70019788030078f38000c,
  0x80016f1ed61c80640a7392900000c807e080c91f002a608024088f005000078800ec1049c000a0861d800f00861180026080013d080020b00c8ed0006134650007c080020998b158820003591804f2a159b4000c2373440024080da8d00391481fe080b53f0002c880100b6d48006208002bd4495848010081fa870005ac80781c851c0038080102b0962a4802808228b900027c8012519f60000808008239de59080940cdf680014162e000046087e43f000144802a080010700d7a0802c080154304ad98804c080002510e870c04e080813b0002c4801e08001eb3d93c8802a08001d303503481160800f431e5318801008005031a45e88006081ea010000b480360801e71018540805401ce480018080a72d0015a8801ec286bc000c0215dc0026bd88e8003a090c15d00003c805c0848bf300007480660808803000710805801bba00012080014b08c49c802c080040f035e7c80f408b5e490000848002,
  0x72d6c000a0801b9d007ff88066617874000863473c00640800233036dbc806e08006a101b14883f40800a81001dd08282080497300063c811608020ff006920801208004b10093bc806c0f65240004080b0ed00071480240800dbd0071f4801e070608002a027d44002a091df290000308056639344001e05bad80024080179b0097008010ac0620002008002590741e0811808002ab00d050806e0800125080051b00f43d003a08000ad24bee0804a081a69b000d9480400800ddb00708c82a008021c101b95480260805563001480842a01f59c0030075aec029c08011d1047f2c80180815fa7002e24801826334400401a4054001a0801da50c8080802203090c0006a932f0006608000b5080031304af4d0062b7776000360eefe400120262f000640826dbf00025880b603b56c00a00806e33012e0480260800565275830814208a7ec004e080094f28bbd080200222b00006,
  0x47be500018080387d01552081c00db7e004560f477c01b208014d52d57708004037a8800380807a570051288090080346905a188800a898824003eb60878003408408f5000180802008afd2d000040801c0800af326908880440802653002080800a0349a4000e403630002206abfc00c2080223105fd58804e0731cc001c097baad00000c8024a87e6c00444ac65400c6518fd8013e16f2f401e423a24c0002080103f001010806008755000d20201d400160eb6800024086b3800900d8f78004e17541c004e08045e303d56083f80b89d001b6080e3e1000344801e7ddbf8001e59164c001c19350c003208011ef4104b080040800b510e3478801a113f8c00280801c33000ec48036080ce51002cb8801e1bb5bc00600a44fc00bc0803ec500c1f4800a080d73f000bd080b608033b900350c803c,
  0xd389c001846dc4c000e2ed36800040800b930a09e08014060968004216f3c4004608003290113b8800c099cf0002008003059ed650801608005572e6e9c8072080016f07284080600802a8b058f8080061cad540002080092f01781080761ab56c00bc08029a100271c801e0800089080017b4513d1007ed71454001c0800d8b491ae4802608000a3d90f30808e61554c00800849f8700010480be08002653df2488210080510d0100f8850408006cd33dd10803002af30002a0adeec005a0800455025278801a44ae8c001648c678000e94899400225b5c78000e0801a35008e048088080013901c98c801a01c4180042a3a534000a0dc9b00086080191b031814807e085d39d000028802a4432e4006601c508001808030b90010e880640860bd700003080aa080015b0a3664801801f0b4002a0a57e800100ef088002c080048b93e0008018,
  0xa8090017c02f038001e094f3db00001c801c030f3c00260803fcd000fc8801608017cb01767c809831520c001cb923d400420800eef00cae0800208003e5033824804860887c0016084120700012080e00805d41013ca0806a080028d0ae51c807e06f810002607931c005e7272d8008c08000c70595f0800a67c044005028b44c008ebdd0e0004229e4c4000208004eb06a1c8804208006f100bc8c862e0eb2a80048080008b080009d023b99003008003ad493ba880087586a8001e48c79400820800b65477978807e084077b000114806283c398004206a934007e08010e70d3da8801c08131530000c0800c08000c50800239083c890006080de4d000294805c2cf294004808004e100eb9c800a08604000740286b8018408005e74aa5d0801e08006bb04296c8050080285d008f3c8066044d6802ce0805281003a74853c085cced000134806639aaa8000a,
  0x8009710ff474800c0807ead0022a4806c08000491536b48018080035502e0bc80080862f4b00020c803c030f04005a0800161013000803408001d30800359012bb9002406c390001845a86000300814f4d0000c0805a0804639002214800c080137b27546c8038080a4ad002ecc80942ba274001e0437a000f068f0400084080262709553880fca6b840010a0c9514004c0801b6b02b3bc8012c54b70009c0802f5702dc788096aae29c000e080118d1d3470816e08e8d1500004c80c408000a709350480f6023be0001208009ad001d34813803fc3c021008001850aaa54807433a6cc001e084342f000068804e2cf33c0012108998007c08004250bbf50800e129aac00720825c2b000950813e080060d4d12b481da323ce0001c5efe7800248ac7e0002a7baee4008a082dd6700010880140803a03000f7083409602d0019884126000ae0802a7309ab6c802a,
  0x816055000b58801a5dc7940082185a6000b40802e190007f880080800ddb001ac88024080047f08004eb00826100222d9aa4005020e18c000c01ff54003c0807e55000c44801603ccc0002a08029ab00402c80084b1e94002a3084e80168262ef8010010bbe800c8080014b143a9880a8791e5801720800773001efc8320080563f00061480f6a31f1800300802a5500167880d80362980034028d70005008005150b88d080349b3f88000c08004b116b870801e026274001e519fa8001a7bd70c00223ceac0006c081b7cd000dc8809e104a14007608001bb009540801e08003c705e3a4803835002400040802d1d08e944861a080107900101882a02956d8000a1dfe8c001a044d700016035b7400440803d1f006df48024080d46300092c800a1f8fc0003602e7c4003c594bac0036079290008a,
  0x4169c001cc8505c004419e34400cc516b7400581b4c4400140800c410020a480483886e400b40ee90c041a0436a000e408013bb0dcaf8805804a268006c041970005a01ad6c0006083fc67000090805a080080f0d64dc804a45965800ae24b5cc002e0800139133410801808006f780f220803c09f228000608001a3109494800c08008db28f884806609907770000188024080236305d810812c179a78000e084194000608007db05dbf0804608020ab00294c802008002f5008944802808032b3001a7c8084080240b0d5b34802a13d4d800360802443005fc48020080089f013d6c804014025c040a48c8980004080076100cc30804207a6dc00021931d800460caecc0072256068001a08002938df00480042ca99c000e7b7de0004008000e9014520839008059bd000540803013b4e000300421800054,
  0x8065a50019d8800a0270e4000e0823d8001808010c1023a38800a02e8e4000603193800022bd39c00d2268180000a080aee50020948086c1a560002210aa6c000c08001f30ac5e48018080063d665ebc8068154b4c0082080112d261300805a0801ecb001b24805608011692fcea0801c0bafd8001208506d700003c8048382bb40012660f30003c080016f294f78800e0ba0dc00284e7fec018c08dd45900003c82dc0801a87004b5484920801459000f1880120816811000b04801808006cd327c84805404686c0050080ba0700098c800a8d55380020080067936d918801603945c001a04df480018080020b080035b023d69004e0800fa70294dc8012081952b0016d880180805a17000c9880120801b6500959c801c06906c001e08560e90001b0806e594a24007e0801e2b000f08806a0801c3d03f804803208048310028a08012080055100b23c80540800eb700e21c800c,
  0x800a630764d0801e5fc724004a11d680005e097c74002a080ec69000690801209a60e100000c800e64abf0001c02e1580032062264008e030af8054e08000a70c2ca483600800283007cdc8024041f8c000a1da2400030080b0cf000c60803208009fd002bdc8072080553d01bd48805808002bd1ad2b8804e0800233006fe48098a2c61400307e7d8c000c08058c100c0448070056934000c365244003c08006f702748c800608b1280008113e480088087a0ab0000a88018080217d00be68801e1b49ec006e08008f5032bc0801005c8e00014080041b0b5d18804c08122530010e0803c080035b010338803c01fef0002c08069a30087f8837008038d50004c885f608860590000648028462ef400b412177c006608004b10031f880020dc09c002e1520e8000802b438004c24fe400050d275e0001208040eb043294802a,
  0x8040b100217480365250b0000a5ef98c002a0995e8008602f1440012080067f22301880e210464c00b008022310014e481440af78400c4080078b021744810ad5c5f0053a17b51400180810b2500027480c40801e2b001d648036080224f008748808c08007b50043008064ab0e8800120768cc003018ec04003608120830005e88050081e67f00009880120800c77002d64802208418d50000c080120804a7d0246b480120805111000348803008ad980038a5d108000a080086900573c80360276a8000e034384000c1eb4940126d042580022970adc00c60800e95154de8803e080017f024db481f608009fd00f9f0800809aae002d00803145025240831608008f51547ac804e0c94c8000e57b7a400b20805fa100136880080b7458000c08005955cf9f0801226195c008e080091d003c30804e06d704008a080032b6b7a208048,
  0x8000e301fa3c80700293640006080027708002f902b021008601c60c006c08702cd000034801606f7b002ac0e37a8023015149802bc0b9d60000c078348003c068970007201eb4c002c775d54000a080026508002c5035d01003808007bb055ab0801233efcc00420ae0e80064080035508006c5006c610108569970000c0856adf0000d8804ea0e8f4000808002570606bc80360800617441620801202de6c007806c8440042477008002208005d51bdca4806605db280032080253d0035548006635a3800700319f8006002eb7800683e9878074408299830006d081680800137080079d010301008801fe30001e08018f507751480060800de50c6708801e4f4ff400301e45e4001208001b1080045d00b0b9003c0800c9d0f00f08018080002b0f7ec0c01208004c10132fc803e0275e0006a04059c00300800a9701581c803232cd380006,
  0xadbc0002e05be9c00720800a7b28fe00814c0802e57001b5880dc08052c70177f080cc1db428004448cd90006008006f1131590840008007c3008790809c079b7801b0080028d200418800821f06800222f45340044bc6aec00ae080033da24000804c3050e800485ec78800300803b21000d98802601cd14000a08001b108001df049879004a02d044004208011ab0e95008066080004908000df073b05001258b190002e080027703923480d808000a303170481520794e000100812a510009c0802611944c00c608000bf01b78881084d9c1805a06fc6e8000608056230010cc8040056274001e0805701002250809041ba10000cae904800b40fe790004802cb20001a081a35700052c80d2081c8370002c88028050d78003c080655300a380803e58a23c0016cb9118002603d48c0046080001308000c5276001003002a960004a,
  0x8018df07a950803c79cac8023a080017b0340ac81c0080077301188c8012259aa000180608d0001e936f5400241b6d4400480af62c00680800d4f02c44c806a08009c701e078804801cff8009e85c21c001608000591f038080203a6fc000460800b5d0063cc8008080021d04bf4c801e36e1b8000c65b5700022080356f00293480860d0a0000d205335c00a8082fce900044c8096080307d0293608030080002f080014b29668100e2a90a1c053c75242c01a8080097703108c80720805453000f9080420c050400b403549c002a1c5750001e08073c00660235380026080026b0395e48022081259f000108800605b2fc007a08003e500b258801c0800017080028313ec01003c0430080008080008302d418806a0fd65c003c34d4cc000e1cd230002408000b301b178803c0801541188bd080a6079464002c08020271206a48036,
  0x80040724bac480b80351fc000602d9480276267b34048c080180700507c801808019fd001074803c080043f1252a480501486040060080007108001330255f5001802771c01023f0458005408016130cd52080600800035b4a820805808001c905f01080324f0bf400520d3ba80014261b00004808041f9021ad0800608029f3000fbc80220802b5501c1a0801a6702a4002a080151717b768810642ff3c005c080010f01a2e4801c080075508009230021b5006e0858b730000408016080aca90076ec8038461dc400180b27fc007c4fa9dc001464d44c0078080006108001e702b20500600472e4000a080013d0132308006061134005c0baf47d000004803c0801327031e74806c2aa4a40496085fba500003080260800dab016694800601a648000629eb3400221ee568002410dd6000080800977952370804c032c88001e0800fad5664b480780801d6900078c800e,
  0x252d000520800c911f3e0c80120804e85008238805a05fcf4003c0a155c00180a5c4bf00000c80561087600046080074f01f77c80fc08038e300245481207826dc005402d804018824358c03be0800a57012ca8801a080076d01e914801801e91c02c20d70400002080009701eba48004058434000e871118001e082fb730000ac80400234b4005a7fedc800140800cfb4ed000804808b8697000070808844d720001208002a101ef24801a08010b101ae588004080017b53a600802a3dd6dc021208002e78c88b881080824fe300006883943826b0003602931c003c0800935b5c0ec800e14c51000d68d8ea400d802c454000e084fd51000298801008047fb001b78800608000b30361d4800e080041b00ec5080e222314c011c0800515cbfdec807204feb0003a08001372b122c800e08161830003e0807e1ffacc000c0315140084,
  0x3826001200325a0046e080275508c96c804e080a7b10070e88028159558007408003550da81080829d095c008408007c9415d3480da08103630006d08072080877f007ab48012080002508001fd105f69005a2ec30400460233e8001208ceb45000024803642dff80014080052f0800745003b51004c8156e8001e10e4a40036104310007801d94000ba08001c992271c801e08062dd0051308294082f9750004f8801a0809acf002944807e08f139d0000288004080139127e5508078080156700594080d2080094f02bf2c8060080010d08001cf0229d5030e06f4c0003c08019a300edc8800c091a30004e1f12340154080149f002b1480d408310bb0000ec80600800a3900161c808297c200003c0800269a8a278800808000fb080083f00fe4900242121500076100002b08000c11279a500aaa13410002a0802f1101ecf4801c38556c006e63a5e80010102d9800b637d26400840233140042,
  0xb18d00014080079f0ef1f8800463f12000120800a570062ac800c2d9f3c0014039ee4003c02a91400fa0769b003aa0802b3d00169480ae28c9a000183cbb70001e0b44840144208e6403525b2108001208004cf2978f48030057264002c20e28c001c72caa4004e0801445008b6880360435fc006208008151b00f8803a0fff9c004a0885ffd000020801082d940002a08137e300029480080777d4003442fc840018080067f34e834805a17aa500044068228015c080508300253080c60805f3b00190481e0054d24038a0801e6d002590809a0800a6300fb4c801e08001670198008006080010108003c701fe0d007e0817dc1000168801405bdb000040800d850015d8805aab438c00360800ae52dfa388072062d6c002408033c100a554800e0800b9b05b1e08070428280005a09829a100000c80bc080caed008114805a,
  0x2bf23000243ad298002a0800d1f00117c80263a00e80040080008b54a4b88006040ac400362b5ff000242ac49800200820761000098804e0454fc00a084a47c01940800e5701459c801008071ef00be8c8170082582900089c8036098528005201ce840036080006102c6b8801ad125dc00d21659d0036c080017b02a6e88040080031d01144880360813d1d00036c800c04cf2c001e0805e5700061880540b4330002408257090000788036080018500b4e4806e3be18000a82a58900318c937000004080033d01198880667dfdfc00081a85940016080003b44ecb08008080021da8c860802a02f8b400220803d79000558800824c50800a0080085d31d9e8803c080061f1f48808006122814000c080001f080004911d5dd003c43d244000208044650041e0806a6c13d400660800a7f0ce7c0805008087c700cda080ee08f9bab000054805a,
  0x80d03d000564810408100b10006048036080217d11b6b881da2b69f4000a08003011dfd60800e1099cc00125bb9e0003c4bd2c800d275da8c008e08004bd17e998801e0804c0d00c78c80da08082f100255880160802e8502235c8008ba3f4c0052080085109e1a880020ebb5c002808052ff002e74804e083362300004880840802905040f20802c040b58001e05a0a4049610fda000380800287106f7080ae13e04c001c083df5d0000b480f2081129900071883280604c800306ebd28000e0352cc000c01d24c004002ce2c001a58a4e00024089f6e90000288066083bc330004b4801c080e0950001a4803e8b1738004c1138800002080975b006644800a08006ad5f5de8803008018d900de48807a08284b10001cc805a6bb2a0000a286eb4003c0625d4003e084cc810001d8845602291c0030b08ccc001c40e8dc0042,
  0x8007e1005e8480e20809b63000d68801a31b38c001008510190000b4804819d13c00240800de500285c80420802333026ce8805622e6c40078080364f00742c800a0b812800260b371c015008007f706794c861207c1a8000c08017e903bd80800a08914d70000b4803c08028510466a4803003f60c0032028070008408003c703e378815c08068630011f0803c0808843003d8880160800029b8725c801e100001719b630806608017ff128634802a4ec570001402738800ae1ab7e400660862ee50000a08016080e203005e2c800608010a300169880180802267006a988048063318001a0802ff500049c803a019f80004808003290282308282089feef0000e4808460aa4c0126080c5ef00148883bc6543a000180803c7102899080400800aa9012ab080a823f460004408004c700bde880160806e81000b04807202a16800441f7b00003c08048e500987880280800ce38246e8804e,
  0x8094c300021080c208013871077c480341c50fc0020088f340046083fd850003a880740b24f0002206c8ac009e080951700b8108022080090500ad6484c408013bb01b124816c0801b9d00dcec8320081254b00083c8036aa1b60001c08000c709c888801429810000161ed104006e0806817001bb880587f9ba800620894907000034802401d89c003a03790800503607d800100ec898002c080438b00ba10801605be840014080357b00179c8010089400f0000b48026ade090000408018370099a8803003df6800c009fbae70000188096143844013896cb7c009e02327001b4048bb8009c0808e250081f085b40816d75000b0880a6080279d035c6480360801d5d0e9df0800e080086906e9cc801e79530800400800779003e888008597b0800301b57f800168c922c00080800a8103185c8006080014b0b88a08022080184d00d2e48068,
  0x800b030d0c08803820ae6800300212d8006a08002bd08223c8092447370000c04311800760806fbb002724805c8f680400643e7a4400da709f18021a08040210066cc812c638514006e0801e0b003970802e0801b5501e5348078049a4c00067b121800a22e41b4001a0831c1f000760800c6d1528001c1ed590003808073bd0002e0803a37d51400129f4728004a080322901b22c80060800b9b1f67d8804e38bda4001810a2240024085c8df00002c805e30b98800c808059d101bc088100080214f00c2e8800e080013304c7cc83f403bab401820800251080043f00ed8101e0080021d032b4081b00800265104ce080480800ab5b4fb30801e087b56300010c806a4f61400030080ab110064e0803e08001cd013024803a0801159164610803c1fd838002a08008dd00c0e4802a08454a5000090805c2e5a58003ac11f34000287c9200028,
  0x800c890304f0807881d60000340800191560b08807208aaec00c602053800d808000c50c77e8803e080099b00f334801c0242f4005c6b374400480805c0b00b95c805234c57800380800b93a28ca8801808072c70007b8805a08021e5006d1c804003a95c007e080481300bf2880f8196808032865bf080030082ebd7000318801408006470592c0802e081212500039c8072080031302e20081d006a8a0009c0276e800f41e6b400020080082309e50080360699140010080110b14ccac803808003f5019eec802837bc84000c0800a8503b334805608b6d00084470248016208030a90727ac810009a524004a080275301309080b80800287039720814a08004ff0944ac82b808000c7080018d038f1d010208004e101f788817a562aac008028d36c006007b31c008a08000df08000e9104651001278105400c608053e90350e080401f09e0000226263c0082,
  0x81bf3d00096c80560bc618008e080013301f7ac818808004e10057d481b6080008308002391c28c101985d52300448080e9d7000180800e080a24d001d5c80340dc794003008067c100105c801a080e6950045e8805e0800737009f3c804a082027f0000f8800a37eedc003c0801e2b001ee4806c0800301288354802a0491a00024917838001a082f1eb00025c803a7973d0000c0828219000678801206900c00080800bfb01a054803c0806e9500931c805408000a70c589c80d80801849010e64809a7154a0019a08002a10355f480ee031d10009e08043a90033f4801208002510800301017651000c09e228000c60f280000a0800f67001a1c80200801b730031fc80040800b5d00186c8014080233500157480240520f4000a080d7b3002220801a0804c33001144801c0836de100048c8014086062300004c80e8080125f004efc805407fa04017c08010e70ea54484c07db7ac00b6080a673000bb0802e080509f005d6c8032,
  0x8001af0f15d8806e0a2b9c0054b08da4007e081bda3000f68800608071400b208006cd22717880e60522440024154d2c005a0613d000049cf0d8001a02e6fc009a02cca00132d09e6c044a08000bf080010d01def900245e4d60036603705c0018042ccc002a08002d7009e10802607648c00062b3a0800062a3724004c12366c00020a00e5500001080100800bcb0cc810803e044ad400300c886a5000004802eb54538001a08002ef2dbc0c803605042800a60e103c002a86f658002a69a0ec002c047674003c4d09b4000c13199c007009b2ec0002052778001008000a308001bb1018c9000208020b9001034805a08012730010c080123e0bac004e7282000048080095f1d2db08048085d20000a0802c870020ac80a80803f0b033cfc803208009d99141c8800c56710000be,
  0xdc6c0000a10be1c012003ef04004808003fd64e084801e08003f5004860809c839d48020022949804800614c8000a0d8174005a0831a77000060808a0802581013f5c803e0800b11026f908030080130702ab30806a05ed7c000608062410002708038080006b4bf820800408005d5003cd880960c476400420803cc7009498800c0800359080058100def1003e141a9c0088080026b00765c800c1f158c010a081f580010060d080024084055f0000f0804a08011d1001dfc805e08000b30166e0801480c468007808092cb01031884d8081ca4700049880ae753f5400c0082c8f70001d4825409bf83b00001480406aa4240018057cb4002c080094d063ecc800a0800c8900ff18800c080010d08001750b20e10050211a8000a816fe50010e10ee84003a0785a00002551b9c003402310c000608002c506d998800c3683d000065a3e04007e,
  0x824e0b000090802408135af0004c8801e07f164001408145030000bc802802742c00540807ca3017934800c3ac4ac001a08005cf00fdc080ca0802bfd012f54804208014710012788020185df80082040efc001e2c6d48003602343c000e08417af00056080460802c5701b69c805acf27600066080022d00bf048032080013d1c6970801e06e974005211ce50001a08033a100ea8c80ac0800e9558e0e48020080006b1ac09c88dc02c7a4003429f9340002057c2000180800269b515f08004081d13d0003188084080017f39cc60802604a11c000a1196400050157720000c1393d8004c08001cf034530801202ee5400060d95c00030080a6f7001f20801a080079f14af7c801608000c708001cd068101002a10c1040012d8b418002aa99d1c002018cca4000a08003ad00d4a0801415f5f8000608005e70107d4802a0c98f8000c,
  0x85710d0001448068bc180c002a01bd00008e08dfba3000024800c08003730079d480066372c00054080035f26afd8804e080334706ce7c80b00314e4006020e6cc01e408009adbc475c834816bbdc00b6080038b125098802808000a308000a70769090050080267b016be8800408000531495e08026080a71500809c801208000c72fcbf0817a080128f001b64801e08054d10058008016021ad4006208008bf160eb080a209b834002a080ec5d0000f8807008e638300001880140801349011570804e0802263000d1c81aa08039eb00088080166154a4003c08059990293c48012081157f000498805a08007b505aedc80e61061080180080aabf00d288800a08072d900b03483864e447800040803d2103ed90801e081619b00033c8066168ac8004e0800071351bc48024080543b0011048024212fdc000c099cea700000c80500802ccf03916c800a20c5500008080214f104000807008002dd925620804e0e0b8c002a,
  0x7be65c001c29c7540006080013737a568800608002930716c4804e080742d0034b0802a02d12c001e08001070dbd80817c0801e8f03d01880fc08011c3028e7081f2080737f0005b4801c080a91b006aec8002080004f080035518623140162038ec00300819e8b000dd4801e081122700106880500801c4b000a78805e0820381000774802449005c005008e79c006402aef4000e080946900298080100800acf012de080960800053079af4801e080014b075a08824e080980900517c82140800133946be48012080003b0548d08036080023304be04806c05b65c001a65e108000610837c0004097d04004a8d56f0001010daf00056080240500533c805e90ceb80002026df40012079dc001367aaa2c02e462909c0088512c94003c45f8c4006e025568012c8c25b000d60817a3b00018c800608006fb0528d88008d022380046080013701e06c81ec,
  0x66340004208000ad01613c8046080074b042210803c13ccc800680b50280046020c1c003c11ab64006e08ffc8019607275c02e83fd5fc02ee03ad1001c208008710522fc801208009a3004d5880a462c2c0001e14a2a400061692e80082080146b00ea9c801802a45c003c080006d08002230c60b5000e6a86b0002808000d3080064902e32100b0080021d00db8080ba048094001e066fd0002a01edcc005a084846f0000b8800608003f10070dc803435c1540014080abf10067ac80c609fbe000104789800300080040903d080822e080009704007480684f3f4c003a080341900d260801408013c30073188060080065b034b0884980398a8005a1c924400422545900004084dd71000108800ecfdb5c003608002bd00e000800c06113800240812235002620801608ffb7b0000548060836f04001e5a2658003e,
  0xb83233000004810801a69c01ae08003cb0b4a68809008004a325c2d8803c6d5cf0012206f71c02da05db580012081b4d30000b4806e02eb0800720834c450000d4800a080010f00dfe0803c4692d80054080179b021e4080180f66f0000807af8000360ca9ac004e08003d101ef38801e080052703304480e208031ed030438809c08000530f87c0808c17f7f800cc080358d0008308052b9f064001e08005774dffd0800c08003b308006bb0051490002495cec001c08010f1003294800802752401c601c140004408010b10010e8807e08004ff02f4ec83903efa1c025008084f700333c8132080008398e3688018080018d220338800881fb78001625818c0032020ac800ba080057737d1a4803c726464003408002f5004ca480e05b5d34002208005f3008850800c080009519a5c880265c4ea400420251380036047854001eb35ea00090,
  0x801387001230804e08000d304e8f4803e1d0368008208021b30bb41c8006080abd3003af8805a080013d080037702228500021121f0003a04f91401bc08009eb02258480f208006f1011e6081a20f3e64007a08001a3080028703c8a900f6080116f003a0c804e4360a00004041ec8001204ca7c00140a486c003a0816bfb0007388020080017b0186c8803a09909b700000c800c085d98b00003c805c080cca300031483ae0818d9d00015880100802d4300aed8804480d3700052080026b080050b005d850048080003d0800107045cfd00320d56980154251fd0023c19a978000608000e364238c804001e36c00560800025080002907c6a101bc0803e870015f880a00800059080020b0cd1890050254488001c0804bbf000b70800808000c7018ec0802a4752c4006a76d08800600814107000648807201a454000c8a960c0072019b780026082194100089c800a0e8758012c08012bf00dbc0807408017e900b4888042,
  0x801a8721387c815e080e14300011080181cd84000d201b58401cc09105c00500809d01007fdc801c0a116c0044080348100407c809cbc029400dc019b3c001408ab0c008a060e48025e6f88dc00640800c414d93f4800628a1d8000e080262900069480b8714dec00e61499b0003008026dd0739108022ca7fdc00060800427064aa08018671df000420806ca100bc34801e064b9000f80800b15042800805a05a374004c055d7c00860b6a88034c,
]

theorem S0 : RSFrame.seg 52065419000000 52065419997466 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500504154150045140045050455545104505114145145055055154415144501455105541141551145144105544101154145445544511045114144145555045145144145055455115045544155551144051544541105555511044114501115155554155555555555155511555155155145155555555555555114555155145554555555555545155555055155545555555555545551555155105115555555515155555555145555555555555555155555555555545545555555555155545555555545545555555155554555015555155555545555555555155555555555555555155555555115555555155555155555554555155555545155545555555555555555545545555555555555555155555555545555555555555555555555545155555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065418991808 0x0 D0 7624 = true := by decide +kernel

theorem F : RSFrame.finOK 52065419000000 52065420000000 52065419997466 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500504154150045140045050455545104505114145145055055154415144501455105541141551145144105544101154145445544511045114144145555045145144145055455115045544155551144051544541105555511044114501115155554155555555555155511555155155145155555555555555114555155145554555555555545155555055155545555555555545551555155105115555555515155555555145555555555555555155555555555545545555555555155545555555545545555555155554555015555155555545555555555155555555555555555155555555115555555155555155555554555155555545155545555555555555555545545555555555555555155555555545555555555555555555555545155555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065419 * 1000000 ≤ n → n < 52065420 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065419000000 52065418991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065419 <= b) (hhi : b < 52065420) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065419 52065420 RSData.cov b hb hlo hhi
