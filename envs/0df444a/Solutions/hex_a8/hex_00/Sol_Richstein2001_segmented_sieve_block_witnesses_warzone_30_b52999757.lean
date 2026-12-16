-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999757
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:49:47.148482+00:00
-- url     : https://prove2.me/submissions/f8c7e595-1857-475c-bf11-9bf8da7c71b4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999757. Every even n in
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
  0x8360ac01a4080577d008c34807e0800517100c38804a0804dfb001064806a08039a1053eb082227acf4c0444080031d33252c80800800a9300382c803c0800043080006d03f1c500761b73e0000c2a2718003201ac5c002a3257f00034083fccb0000a8800e0820e8500016c8054048e44001224518000703b94600002080329f000a34801c08056710053f4801a5d7f9000240fcef800060801e9519d8cc80340800c5b44fff480020800199080071300d3310058080398b0276c08030081ad710001e08002110e240084080262701c9b48012080150b003770805a080099b0176bc802a53f4c800a60800161080021d011bd5002c08013ff2429fc802410b1ac003408073e500a1ac8032080024100a330800608276df00077c80b4085833700010c800c15d72c00180802e1f086b0c80e2080042d004830801e08000fb1c0764800c05be54009c080144d30f12c805c08000e90a7a44801603df8000c60905fdd00003c95be,
  0x800443044780801288d9a4006408002ab0166ec808408002d703468c826a0800a6f030c48812c2858a00168080017b0684f080b408011e71004e880564edba400160808c270002d0804a08003d10be97c816c080143b021fb482be0e48b8000e17027c001806943c0052080003d080029505e7b9005008030290004d8805acc496c003c0937413000014801e080142f005b908030174970005a924704004808117df0000dc8016c77760004809e67000140a0ccf5000008801226c59c001c22ab8c002c123f5c00d0089fcbf00006c80260800709ad1268836a0802e9d00bcf4800e0a86b80040565188007808001c1080023b010489003e08004690a689480242710b40084081bae7000a9480ba20b7980084080044f00b4a08016084af030002dc8050080118300380c802e0938a8b000018803818d798001c04ce30000808001331d9840805e1c1b740042080009d08000f103b8810102,
  0x80824f0091ec805c080022d080042501787d00360283000018080f7090003b08090083fd57000130808e019e840024055adc002c029d44002e01ff6800080520880024037c4000360804f8500165480180d1dec004608006df023b98802a07938c00c29f1940001e08000a7080016f0379fd00520ee7a0002c0812f8005408016250702a085be080080f262a24810e3397180270080040704b0e880a85d7708001c0803b710015608024080305906cd388014aaafd0001c7758d80020081b1c9000878804008002812db5f8802a0801c1903ce4c8018080137b001efc801408385570003dc803c080569b0311fc807208101ff000bf08042027ff4000401c6d40042268b6000900801b3b0165c0800c080033d045678802c47a410003608009550992e48004080860f00b514804e09bdc0003c08010af019668802c2248f0000a0800c31570e1c800e08004273dc6408060,
  0x91058000c080b8bd0003a0803c080d4f9004168809a0800c9d0014ac80420851c310000308018081205f000240801806e8b00096094955d00000c80200802ba5002c8c80280814d53000594801e20ff28001a08001079c19cc80b882494c00120802f41004530820a080044302ffac850008002e7008fa48088080013313f77c80980836bd10004dc815a080013d080016117944900320802a8b003704808e08006f1006f1880181d9b9800306b68f8004205034c00a452384c00160810585005c408014da6dc8001808007510048b8800c217a50001e081731100017c80340df074002608007270033e0809438b938027609c30c0110080004916ebbc82bc25920c0072080010f3f7cb0802c7d6128001e0803ec3005bdc80161fd1f0000e080032924221c81f03ad5a402c4080015133f3b48002080503500057880180b85b80058080004f1f9c38801e983de40020b3191c0004,
  0x82cfd1000180804208005030101348024080015b0bd2f4826409411d9000024826c9124fc001e0812fb30001d8801657677400420800abd001518806e1dccfc00160803d03003ae080080802ec1048670802a5dcea400420524d800340249f000080802351007b40800aa89ccc00420800ae5b40be880600808c7b003318803c080001d0800137aaf55100200801ebb016d9080480843e7f0001a08060080031301e0a0804e090b740024177eb4006aa06f68001e0800e8f0538a48062871168013c19f3b000500802b8d003e50815a080da0b000564800e080022d0f8ec08064062088002408006230fcf30808075875001fe01d06c004203ba70045008013eb0ded30800a6f70bc00240800ce3047604804407e514006c8d01e400400b51340030047d54001e391b4800060800a390a69d4805c0806dcd0002bc8046080002b15925880260221240072,
  0x800161081324804210cd58009808019b1003368803601a06c0024068ca4001c080017b08006ad010b2500420800751034e4880080809bf9001178801208019a91ce01c8096080d745000cf88034062f1000420808353008b8c80b4080112701de14800e080015b041098808a03073c001e08032cb0321b8801e09d735f000014803a08038d70004f8804208002090d7c3480140801bf702323480120b08fb9000008802a08010c901c97c800a084715f000090803808004cd01090080220802add00d16484b60800277006270800c97b3a80290b3af0801a80e8998001408df2000282f0190001a080073700386c8054080328d0009dc806a08240f7000360803807e250000a0b0c0400300809bb100573c805c0800eef00266c800408222e90000cc804a08411df000188803c080089b0186d0801e9aca8c003008110f5000104800c0808dad00199c8024087ed9d0000a480a00801cb510290c807e8365c80350080047f584078804c,
  0x80f079000720801a080219700bf2c80820800b2d03ec88809ea3835c008e100003d4ff2908104080430f0006b8801c17a870062603f79c00244cef5c00840846ac001eb1fa58001c0816501001f80800c07aaa8001e06cffc00540801f49008cc4800602b728000e1474b4002208000c5038208803e657b740016080b62f0017d080560802a97001b74800408115630001ec8006a7301000663ce04c0066080443f041ec8800c01e600004a10fc04002208003c70cb808802a080836f00035480560809311004fd880287e637800c2081507300014c807608256f9000468816a09053c001e0812dbb000478807c08006b902c22080360aa0ce500000c801e2f16a8002a14a27c000608028610089588054080157f000c908090821f70002a080063d005fdc804803117c024e080e63f0004d081480824f89000780800c0804283004fc883628201fc0004,
  0x8029e30006cc804e04e01800de08009f7010be4802c035b64004008008238593ec80fc0762b4003208001010c7bc8801c0800151872b80807e08020c50073ec80e408002e3104d5482ea080013d139748802a08019c70640b480040800493006d8c801e08058f10046b080c8080147500fec080220800a7f1259ac803608231d700015080440801cb500138880b808006ad3fa8a880c60801f0d00123c821207a608001e298f6400660804e0b0002e080a8080a5c5004a30802a0803701002714808a080016f0caa3883a2b22914005a081c35b0001108066739a14006a17c3700020073df0000c08002a5048848802e0801885005514801208470e10000d8802008592eb000118801e083de1d00010480d0080d21100732c800c1d9ebc000c03decc007e06c6f0002a0800e6b001eb48012087ed7f0000a8800608043690123848014080c93d009a7c8064083de67000054801e080007f08008cb0257410038af2170004608002e700549c8072,
  0x85808d0000b483ba0807e7d001368801e323b8c002c1942b400460840ae30004c880742bc99000060948c57000014801e0801a11005668800c080046307eb508024057548000c24ce30001c223bd8003808019ed0628a8804008007eb1a698881c808002930d3128818608000e3080011922209d001448fb9c000408002ef4fce0c800e08056f30023e0807e0803b1100a96c80360821a8d000338807608000d304a2a4806227e758002824c6a8001e20d15c005023c6bc0048080006107637c801809fcc40006085b58f0000508028279fc0003c0613c8004e305e74002c206f3c003c8b433c001608134830003f0801a09b3467000014803a08024cb0a1f88800e1459dc02b8bb38bc01c23538280084082c75f00041081c21f223c001808100b100518c803a0805e7300112880140f1f600012424e7400d00805e31008cac800208001fd00f1b8800a,
  0x80007f5d07dc8138081306d000c0482be17ce7800280c868800360800d2d0d5ef48048b787840096080025917e44081b0080109306102082120806b5f004994807e01f6c00018083f5000160802dc500b0dc8042041be000080801d0007e08002231e78a48028080031304c3d4804a0805491005ab080460323c400140829c7b00022c802223f6e80008071138009a08175f3000114801208029f30459f0806e095b35300001c805219167003b60c6f4c0024080b9990001cc801c0800b031b3c2480060805471000ee880963ae14400ec0953b57000014803a08011a10053a083c0080023b57a3e0802a08126190001a480620800e2f0074988052080003d08000a3ad9b5d0044081023d0031cc808408005cb003afc801c0800c913110c4801a0801c3d0084c8801e08000d30cc904803654b44000488213b0001c0e16480032275d64001606358800aa0800ad90018ec803c08003fd0087dc8118,
  0x8678e900013080220465e4007e080946d0016b080144713e8001c02d030000c0800527037f3880500800859001d7880280917ff500001880d2080161301104c819a08002931d8b10801208075bb00d6648010080007155197c803c0f375c000277f0b0002a080531d02098c80780800edb143dec800c08029a100500c804222c4f000041dcc580008080397900a9488058219af800da083438d0002fc80182d716c001c080018511439c81b0080616f00170482603f4d14004601e3c001b60801d3907eb7c80de0824d63001158809008003c700b4a8806208f66c000a08002cf099420803e0800ceb00130c801c05cba4020408026690ecbd4800216882000300a1d80007e083249d00013c80120800b57031d2080064762f400188b76ec000ca288c40030562f1c006c0801f91000cbc805e090f4800080ce708010e0c410c005808269f90001a4808c,
  0x272ef4000c5ea77c008408008e947ec34800c089444500002c808a080049300b39080ac055c6800140800c4103829080580811ecd0004208020080238f08c4208046080281b00339c8044080b31d00b47c800c07ecbc003c0b1734000a08015910057d88176ac834400241a3fd40006080f4ed000ed880280800097080027701bcd900300a0032f00001880420556bc00080841d9700005c803c9a83f4001208005db02708881269cca1c000a078a98024c08014332cbdd081f2422c64012e4a81f0006a17379c0024119ebc000e71acf800f0c53d3800180a87d8002e08009c7009174803809c8e4002e046e6000c20805c6f003964807808041bf03e85480d8041d3400b401c2dc00460ca1e8002a0800dcd019914807e3dd4780086080101f1677dc813608007cd15ab008164080150b0abc5883b23c8ea4002c85c4540006,
  0x80003d1168f880060284f4002409b604003608005d10f01c880440801c330d69f080420801ab1000b2480544c9b94001e0a3afa300000880d2924e5c04b6080e01d000188808208061130005c480060bac180006080006d0800259040e0d002008001a3dda254803408026590cc5dc807e68968800c6d240bc0036080010d019800806008001af019ec0801e081ef7700156c801e080220903bbf88048761e9800180b3298004e0807d9f00501c8078080eee100015c81c808013eb074f1c800208006a30088b8802808001850f499880140812f050032f0803408002dd012d38807a0800c9d012644800408000470ff23480740870f4007813901c00244cf054005ec727b0006e080115f1ab0c480ee080166d193e18809208108d900061c806a080a5cb000a80801408440530000e8804663c684004208006074f4c288354053d6001400801f9d0239e081a2080158300477c8246080181d001830800c08003cb070518800e,
  0x807f8d0006588060080007f080009d0259e9003c080015d00ab208082777f24008c082eec100023c84f008065a50056c484160800641148f288006083435700017c8046051720000e0805419000fc48012081b0110001a08034080263b0062b8803024e508003208016db001ae4801608006c5016428802408003a93d51808012031c4400a4080011b010f94800c110ffc003a0a5a980060080161900484880481143d8004808123dd000288800807320800160803481003fcc800608738ef000120803c2e6818001a08006fd003b3c80220801ae30fe670830e1c64d4005e05701800080800d692fea08807014740800300366a80014088ebd70000208006a31c0c0004080acab00024c81e6080a1c500114080481c13d003380362c00006080055700b98c804608b7db700007880360802fdb0195e4800e08025bd0009a08006d69d3c0012491cf00058029040001e08024850087b480c6,
  0x288050003c08bd841000098808a0801a3f0172dc801c081da400660802e39088680808c28be7800180801c7300d7d8806c08032170184a080120d09e400fc0837ffd000044802a080ba65001150801c20911800960a60be100000c8030080035b0d4bd4800c38a9fc000c0801db700c144800e08058c700fce0805adc1e84000a0bd258000203baec0064080096b0021848054052f5c001a0516d00028080022d036420802a080568f00528c8024079ee4005608011a5000d8880600800af302ea688436080543b0016ec8024080546100033c8096080103d007578800630530400a2080098504c548833008000ef08001190e179901560806efb00335480180809c9d00048c800e03995000060d487c0028c735b40030693b7c0042265cb0003c039c1800320801bd7004b44804c0800649248094802c2137c4002a08007bb0064f0800c1d4308003c0408a00024,
  0xc1d4b400a8bb638c0002271460000a2542d4000c0c393c0062085043100005080040800aed004cc880140800dc90e6d4080583d203000b003385000962a8f9c001e08261d7000178803c3df510008401ecf800120800cb300122c803408003b900cfe4809e18f58007260800dd300218c806a91f0e0001a03670400160804dd7000300803002d5a0003204813400463a4fd0001e08373db0001a4806602cd78003008001b70354a8801e02a06c000c0aea5c00300803b210005dc80365aef28003008009ef7d46d880080863559000118809017c49800400800167760b18802a0810e6500030c800806820c005a0800dbd696800802a058bec002208005d5294588802608092d5000364801019737c00560808425010b70813c522498005a081b65f000474803601a328001a080040f173a2c868e08121210003d8802c,
  0x801fe702065480100801c130c1b9c802a08000c747587880621b2ac400460800469165198800808000b50b81988004080019931e7e08074740638004c08010a30092a080380800c895d5b10802a03061c00240211e400604052ec0010080042700ea2481080800c41005214801a0808065000af0800c080d181000e48801608003f1003b7c8044081135700013c85da0805b0101d0108026c6a39c00b40808ebd005114810e51886000700801d5d004b00801e0803701002f1c8050080c9170010f480360846993000218800679b65c000a19fb1800660800af102a90c800803cd8400520801de10027a8800208b94cb00004c806a0801b8316cec0800c10e97800420822b8900024c80360c55c800600b27b800ea09ff97f00000c80927ad580003c86b9e80334086622100006080cc080010705d018829a08001d35004b482cc93d3dc002e08001af174120806808009854f4dd08012090855300001c801c,
  0x80091d001aa880ac080025f00a050801208004070a99a4800c080397d00a014800e082eb8003a0eceec00260803001006338800c0800359021400808408032e9081ab8800608119990010cc800424419400122643c0008c48f638017a080008b019d5c82dc24efa400160806b870007508144081c79f000318805a08001fd1282ec80ae0806e330082f8802623fb04000a86215800865ca734000a09f6d800d203aa1c02b20800f0b354e7080bc23e778001001f6680020080b21300c148801801a3680010080008906fc4880021c23a40070080dabd003f24806e10ce28001c214770000208011690016f4800495d4bc00320a3ae0005408002e70800305007f89004c60f120018008004bd00be2084d608008510037b4801c0572640078080113900825c80140801c81012e2c8022be8ae0005a088c053000024801e34c7100062919c040018,
  0x82c140018080095503b184808a30e5080002027fdc01c0c1cbcc00447cbeb4010e080078b00b6e080880800b6500303080ba08009230691a4800c08008bf008664801402be34005276d95801e80803c11001a7880120dcbf4003a0934fd1000030803202657c000a0800133080015b0396a900740804d1b00077080ba7815a404360b75d0001ab1545c001c09ef1c0024039024000608002cf0082b08036080025f00c87c801a08013d507cf9080540803ab7058ce8804c0804d33000510808a8918ac000c138e34001a0800a39003bb08136080004f08004e10a8e1d000204b02000280803dc1038af0801211e02c00541b2544002c080309101970c8004080dff10008c480a208002bd08f22082fc08030590148b88048019e880012080432703bce480a614083800ce08056d500e45c80ac01fcbc004e080166f021f48805c038020001008003fb009540835c,
  0x8000e308001fd0d8d2100240802c0903d9f880180905e800cc0804c93021630810ad135c4000c08039ef005a8c800c0805d950024ac80460800293080031d01800100261c690c002808040310003fc8044080103958b1e4801008097490002dc801a08002dd18de68802a2917dc008e01dc28003013ef18003809ca48001608045490017348054213084001e447af8020417d9f0035c17e1480004080024b00f03080544b6cd8000e0802ff500d3dc804c080150b0060fc80900381840032879fd000e2049a04025a026ea8000403c45000080800599dde100802808001390c7d10801a08051f500040c80180806d0d0083ec80160802e1f069ba080620806f8300ea04803a080006b080010119ec190054080431f0015c080060808b0d00102c801408003f137157c80726c9db8007ec6875c00540c3995b0000048234080026b073d1480223c8a18001208020290096b48266080db23001588814e,
  0x59d93800041224f0001a0b6b6c000408073ab00f3548020080ee7b00274c800a080042d059e2080080800a5770ccf080b8087b139000060800208bcc8300001c809c083013f0000dc800a1baad0000c0800fbb002a48803e0845c5500004c80045b2fe4001a5dc880006c04745800d2080046903617c848008092d70015d480b878c7bc00180807d39000234801208006f10639c08008080107b0319308036086b6350001ac801602c3880018080c997001a8880de01b60c00b408002e308eb0c838c88649c000a0800ffb049cf88020034378005a080026b2501d48004080201d02217c800608004c772cf9080540836649000318802c080014b080044902b031000408010e700508880bc18d030001686d2f4000608005b3004518802c080006d08001b103f401004c08003d1114be8802c0cb0f003183ff5e0035a0b5bdc001c1305240018080164508a684803608008cb006dc8800c11f9400030,
  0x80033d2661b480440800a1f1c8d7c804c025c2c00420801df5009d8080fc080003d32b008806218025400642a894c002a08002e704b108800c5c7c3000c2080474d00241c800608006fd005300800a1c3ee400060800335016da08030b20680000c439f680032080aa170003ac801601a4180012080051501e654806e19b748006663ed34000ccecbac004e082e5b900005882f416a7d004320805a6700046c800a03a8a80008079ec80054080433301eec0802e058494001208056ad0006c0801a08013f910ef74804608000490e9d008026436ff4001c029cac00cc0225e400862a45c800346371d000bc5e3f48007e080017b06c3d4807e08001e70f82008058aa6af0003635e8cc006008256670006fc80420805441002be0810202378401101394740088087ebd10000b48408080034700903c82cc080f87700013c8006,
  0xb13bc0024a17e6c0066080085913bf20801e05cc2c002436bf44003406f234002c0f3a94009608119e7001490801e080610f0003f4802808056ff0152f4809604bf48005408049ab0005d0803808000e503be6085ec4c53d8000c0bcb50001a08012790435dc801008012b3170f048024080487900173480269beaf8003c080107300ce50804c01dce8003c1c5a80004204b4ec005c080198104691c802402a754000cccc34c007804ff4c00220500d00014af63280054097e817000020800602ee940024086edad000154800cacb404007008006071ae7f48024080007f08d1bc802608000ad13000080165dfbc40062082e735000310801008005950450f08012c6bf340026ceab8000540997d800420819dff00017c81a40800c070374ec803a036eb8001a02fc5c01200202b405620801c330088e0801e,
  0x5601bc002a080003b08000a7066b09000c03acd0006a08005bf00297c80260a5a100034080aa15002b9880123a72ec002c0801bc513c064808809b3940048a45a4c00b608080ff0068008060080031d0595c081e67e846403e28f8110002473ae6800541c3bc0002a085b29100012c804e2f8650009208100c100209c801eb3c150002401b8c800186ad5180018061298005e5b722c0056080023b10b3e0800a68b77c002c32fdc40070076fbc009e080037100aef88166080008b080024b0994bd00ea080399500409882ee10ff5c018024224400ba080336b0155e880a408000c11dfe6080480800a13d87bb0801e0801c09004e34802a16298000820827ed700006c80445a01f400120801e9500cf70804008004fd3955b080b408390a900037880d805aeb800de080d8290005648026027a70000c09c838002a0e6bdc0048,
  0x80ca93000268802823dfd8005664657c0064360bdc006e08004c105d2c880721743740012082ccb7000b50800c099f28006a0804d950014dc803ec2aea8003a0a8d2c00185c219400502caae4007208061b50009a0805408024c5000d58802e77e5b400382d81d4004608037a902c8e0802c1b61b8002408000c108003a107540100a823317000460800bb700b8bc803ecc7a4800420800acf03262c800a080061f090ab0800c08129dd002f28800202d52400ba080146f28bb808064080017542349880024846cc00c07baf1c0054080157d002cfc805208019ab1715888014080044902e040800a0f87b400c0042a5c001e0e007000d81bdd40000608004c12b2d4481da17c580024632eefc00c008017c90017f482b8047184008605cfd8008409ff1630000108024080785901af68801808000d30d29688060088dba1000028801e,
  0x1593300020080df5b006b308022187b5400363e2bc0000c41e038001208f484002a01dd3000ae121e2400ae33f40800320802b2702ff24803c6e223401cc02a0fc0494d6829c001208003fd0062a88052dde10400082191e400422bb080003a08068c50009548030080044506660c802a0812e41000a98801408000c12d209080f631a79400160803cdd01006880260806485004ff4800c08bfe850000148030080086901457c800a9228c00002084cbf500006480281c032c00a80836d6900078c802a0eeea80018080622100ca388056081640f00010480ee0805527014b5085ae079ed4002a080b39b0002e080a0080475d007aa0815e3ef084006451cf6c0006a1dab0002a08d2f400020803401002b2880100800f07209838803e6b525c002e0800095080021d03f3c1000608098fb0004a4803c0a89240018088ba9f000114801a,
  0x22cc4001650557800780805c1d01d71881b80365d8000c08003d70054d08114080521b0010888034182d60008a080029308005ad010ac5005408003fb0936e481320800c7701aac0811c0800d2b00887881cec12a54010814947c0046222690001802a660002411485801887b11c8008e080d8bf0027e480120a2be8001e0808ce300d854803609e3a00006080033b6e73b480020b6c90001608003970044c480ec27f934000a419178001808000590c4548814008054b30092c881d4080690b0043a0827c88a3c80084080a5350078a080520800f4f013b6c803cc03e940030127cbc00d408001eb264a8480760800aa9009c90804a080037102dcf480d808053db00b8c480ea0800ceb0052b881c27d875c00063e5148002223a7a4004e05b3f8004208082330092dc804809798c000c3bebb400960800a811969b080240801d410141a8803c,
  0x207a5000140513b80042080d3fd005884801267daa000041204c8001a08000977670248016080077373a988802601b4c4003c0380b400be70279802766712d4007a08313c9000208808e15e1e4014608003770b0c5080cc6d4768008408044230007908088080003b1e00008002b4b9bc003401a27401ac08090df00973c80d2087642d00012880166c828c003808049e70092a481fe8d22000070081b47300132080b4284b68001e0800d871463ac80060808d23008af0802a2ab99400302ddc5c002a0837add0002588044083f8870000e081d8080043f03b1f0802a5a0b4c00f808009590100f4838808b1df1000054808c0814855000bb4803c08007f7001ffc804008057b50020ac800c0802e010006548002081f75d0001d08060209750002e08002dd2b54ec80180b9db4001e080026500874881b21a72d4006603b9380054048590001e,
  0x9f951c002a0802b2703477080860806c9b0063d482d40800049080017b0dea750048080061f013104805641adc000f008007f700dde080ee0801cf300282c81ee0800e7d08baa881963f3c3c001808002955ace348026da048000280800043054e7080140800223026a98813e081d44900172c800c080f0350010f480640800c11067d7c80900afca400061d3580002a32250c000208000ad0f4f58807275ec54009081245c008a98b1b0037e0b72e400dc0803e810039548330080125312cfb4801e3d82400044080016108001750105e90004c6e8b00008080011501ee60800a08ffac008c0489f40030081af8d000dcc800408012b5001674800c08023dd09c114800e19ca78002a080004311211480180809acf0001dc8046080031303046880ae488a84012e081831f000230801202eed4005208005570215e8802c080025100a510810208108df000a34806a08014e72b330882de08006cd5154348016,
  0x8045c7000f1c802208185270008108056216f04001240e5800078080258d0220308010080ca25006150805c0803091000c088070080183b00280880e40800de7002490837e10b57c008abb1d000002828e8c0012584948001608002d71c740c801e0801dc5004230801808002930171c08090027c6000380803bd700c5b08018082283b0006808472080184d00201c80c20803d9d001688805401b0b00022080080500546c8008080008b089c748012c85a9800420800233006b14803c08028750006448022080024b0332b880180c9a98004437910000e8080014b080016f034fb10006456a74003e0a8368005e02b2e401321000017922548800e0821f470000ec807e08030cb07ab7080361e14ec022608017330538f8801208065c5001434803c080356f05d0b4805a08072950006a880e60801a2303b00c80e8109e3c0032080035906a53880120cdb411000004804e0800833003688803c08004cd007d508016,
  0xaf0d0000060854cc018c01ff54043203a37802f8080130714adf8800e080040702e8bc8072080d7bd0050688052080803f000444805a08009d953e0b08012080137b000cb48014080a12f00244c80b20800649002580800251e66c005208185ff000138801a08000530c7e34800a08046810028508012080a28300027c80244b32ac001a08014990441108016080a6df0002ac8002080017f0800373017e41004c08000a7080025102cad9014a080079fc3f0b4802a081d059000240806e080368f0007ac82928e0bc000a4ca1eb803e8056e0800062b99a4000808131b30000f4800408003a90090e4802a0804739025b308044065d08000608aba400545276bc005a0810ccd0028c08030080138b00136080760806929003144807a0800199113c80800c080026bb27e4880840429e000401bc960009c0800a6712907880f828892800103629b8001a5dda3c001e078568001c157710012e,
  0x800de7001268807c080033d532b3084760af51401980806809000364800a2141a00014906e08005e080072750c48480440800985417f9480ea08002c57fe1a0801c080491904795880305f3c28002a080127300716480304b37140026439988002a0806c7d000604800a080005908004270cf12100120809b9500c1ec80382ad52c001208020770f6178800a08001b13b2b3c800c0707f4000e0378e002200805beb00fba08240080f8c9003ea08324080004f038718826a0c240c003e3c1d180030080116307d8e8802221ecf4004e9652c8001a08000b51eb60c8060080035b00c5a480a6080388f02a378800208215170001dc802e061758000e1e3ab4001c0800e3b00111c800e08005931b4da8805a284d8c000408000610437348014023bac005408013450116e4808a08563d50001b88034080176306e7f080f808020e700d0c0804803dff0001c08001f300d818805c56a9400060,
  0x1a8ac40020026c84000a6d2a2000021d226400044d6d6c007a08014b70038e08034ca9f38002a2494d40012080021d0a608080441e21e80064080074f042db0806e01c1ec004e08012411e1af8800ccb70a00070080010d04674080780804c57000b708008a86ec00018080031d04cb70804006e6d000c84f9580000408e9f8004208000d3102f3c800c08001372c0fc4803e033260004c01ec1801580807133002c7880ee0800455024a2c81ca097718010803b2580142080683b00798c81e008011c5011e148054649ddc0098465b5400900a1f9c00060800fd3001130801e02b5340052080010108003e5014c7100b008018ad003470801e0808f9f00926c8016068cb8017a35d984001808009712749a4803c08023350a7fac803e01ab100024080006708000c5ae6c59001e08066eb0002448016080079dcecbe0806208077b9008c3c80ea,
  0x804dd701da9c801e042d3800900807af5000df88026094cf4008e5792d0004a3d36f4000c025724000408428c500008480180800e2131db8c801a08006df01db5880040816ae3001410803e04eaac004002586c001a68000028a5c1ec3ca0801c2d018204806c83b8e4002c0803e4100056c801e08326d700010080be0803f790017f4803c6209c4004e08007c3003ed080c808179b9000be080f0261b00014e0dcddc017a0801f39044b50801e08134ff0004148042080003b0800089045cf100ae1a46b4009208000650d53b080100805dd300db30803cbbff980006080020b006fcc805c02c4bc000c08006a1013ec48040080de5b000a74801e0808333001200800e08002e3012fec801208012cd0010408054080082108f6a880b4114a30012c645d28007608004cd067eb4817c095b9cb00001c85e8387de400040804423023694811401b564003808006b947188c800a290e50001e,
  0x8005514558f8800e15a6b4002445725c005408026ad00104c804208001073b3dc8802a084b2c001ea7a668001208077f3001b94804008030a90062dc800e0425c80138c522b8002208015c504f71c80d253e2c00050031ea00054206f3800367950ec010e11ed30009408021b510abf880f20801949004e2c81ba02019001d60c6ae400400aedd400369d2a68029602c4dc017a04dc080088046b78003c0824b1b00015080200802a8b0c46d0801e2ce2140070080074b00612c8012080c547000e10801e067494000e01adf8013c2198a000080800bcb013630803c8d149800163851940008038224004c7cf31400e60804c3300054880400800eb708800881940801ca3003190833608017cb118aec833003faac001c2e36ec00560800e9b00bce0806a08005150f30848012080031303d758802a,
  0x80059f0230c88036080112749c5f4805401a59401e6043fe80094077310001e371b2c005c48814c027c08000df01618481f8080036d07b4b4803a6aac400030080122b00852080120807e9b0019ec80600800fad001974801e0414c000060800b2904e4448012027b1000961865f40024083899f00024c80a80efb74021e0806a7b012850801808404690003e08028080b0ed000330801e0802821068dcc803e06d1c8005a3942d40030ad09140042d0e040002e091761d00003c8030080167501d34c802cd944bc00be01ee70002406ab78004a0801025003ed48058080013705e704800e04a01800100262c8005c08012b51da4f0813c080026b08003ad012fa907260808249001c8c800c0510540048080271700d83c8042b3b74000320e0b940034080040709045c804a08006550a5da0809601d404000a081b6d100012080ea08002d70214d4802a,
  0x8000bf07e89c805802b2fc000e6e5958002a0802719001ab4805405159c006a0801c13006d088024080001d1fe000803208a50c00a80875d970000bc8040144804001477e03c00067fa9a800cc0837c4300040080060fe944005a080159b0aebc080be08012530682748122080001f0800a7b07348100700800d690f3a2081ce0804aed002eec801462d184004e026d40000ca571c8002402e3a00024080a6990002d88022080577700ee7480180801d87001df48026030d18005a08b7a4003a877dd000c008020b10eaab080c010c9b0004e0a39bc018e1e9c380340c9a9c8008c0802419000be0801e0803599007ae4803408000c73e0f0480129f6e8800200f1318004645c00c00380bcbf99000004804c1fa634002c8d20ec019e14eed000e89cada0005a02bb0c0038b319ec005a3543280078,
  0x8003f106a6948166027390005c0806e450002a880042dd170002cbd6bc8001621f2dc004a081846700083880fa08378230000548072080345500918080200800c250a21c0803641bad400227a8bf000660800059080008371fdcd00b4080163d01a3c48002298b680034080d1710026d0807808006d3019200804e080386500bb74804e061b4804b80975f8011a0256840048080048100437c800c0802a6d019d9c8004080024b2f5a4c804a08023a7005ba0800c6e99d800d808043f1012908804808014cb001328806a080a943009e94801a0800b8d074c8080100810f73005460803c080046302c538802c0800647044c3080a00c0a50001a46855c007c080004908000fb030c9d007202754000661eeb1401200800a610a6aac80d20800a6f0074d0801e3479dc003608004d56029e8820a1461cc032a08359c300018080240803ab70340f880022beadc007608009c7013c68801408010871bc6a0801e,
  0x802485001998802a2908ec00a808000f1080023303b49d003e1121c8004608002dd5ee71480f21ceae8003a5e55c400ae089cd7b000018808c0801d8700634082c40598d8004e08006850035d4848008193790001c4803403f36c003808019930009c4807c080268f01331480240803c35023eec808c68fe84003a08000650545e88020bd4d68000a529374001409d65570000148040235ca400900803ae501f5fc806e08009c700bd808010080640300daa0801423f108001c08009ad043b00804e083e76b00003c807808029050005dc804e08050a10064988126080046300b304806c080385300837c80eab2c3e0012008000c101b360802a553d6400060800ce30012c080080805179005e90800c080266f012098807c08009230b0820801a08016ed00166c8052080120d0031f8803e02f98c009c02632c000a0800a6313b780807a081222700074c817408011c3002554825823db3c01da13e7c000a2,
  0x80018508001f30220950046056df004f20810213001cbc81f808022630ff90c800e0800047053e008024080038b005f98802812e448000608007790088ec80440800989005074800a080267b005340805a0c3204002408003ad268e9c802a080baf1000ff080320800853c3c4f4803008135e500011c802a08009a306600880360808fad000224802401ab6c00700800bc316fc8c80f040e4d4002608008ad0d590880720800cfb005b248040080b37d0022a4803808d42400600800287007f94815659408804a808001eb08002230166c9020c09156c9000010800a080005908005d102e0bd001401a9bc002a055fa0000c080a09d0005f880e81d2308006008001b108007d300a849001e080284906b184804401c1d4000c080468d03d144802a08001b70128d8800c02fb90007606117c002408004e18265b48054080b2a9007344800608000a702f7a880e00800869002c08801c07a850001408005953c773880220804bdd00045c802408002cf01b4a48012,
  0x80011b01c1a0810201b7bc00e62a86b0001208015910440d480360edd4000040e212800500e47d8001008002810127f881220711f4002420ce0c00220267d800120800bcb0097ec811a0800047080009d379d7100188e52a000140829567000cb88024621710002e0832ae50000b486de0800209d9f6c8800e08007098b41dc801e08030230025c0802e0803605016f8c80600800fb504d754801a0801c550077b08022353604003277c70800247794800058038b50002408003dfb515988044080006508001af4f900100121a76ec005a1bfff8003c0802d4d00c170801e0ca10c003a0801855020a00801a546cac00ae0800373017870804c080277305245881040582b000c408001f3028a2880da1198b400183241e40106ce8de800c6b9c6dc00248d3c0c00320874ce90000e08054045548001e0800abd0021bc80420a493cd000008801e,
  0xa3e7c40052080d03d0007388050933968002408032e9001af0807e0803455000c34806c08026ef012bcc810c08000970f650480f208220df00010080340800773660d3880e089d33802e80c1e380078080b1e5003568813c08021dd0049e0803c6c7ea80002a3d1bc005a080013308003050699110040080088308008bd0021f1001e080006708db04806c1eccb4010a0313e800840800035080010f0a6041411a0804a89000d24801643cfe00024080002f0800251185f89000c08077b9000300800802b390007c13390800d20254940068283de4000a0620d0005a02ca840056037850007c5c170800382ab73801125496fc001e0802b13001ed8806801d758002a08009350021c4808208041ef0068a0829c08acb801480227b8006803f5d8000a0800515144b348062115130010c364f98008a0804e9b00c924803808012230d9de48036d80ad800c4,
  0xe3420004003d320002a05535c000e0808edb000310803a08001fd04bc0c809c08022db00cfcc80480289ec00980c609400520536a000f886f9b001fe08008f94c5d0486fc08003a101a7d480041edcd4001a06d240000a03924c000e08c450006017363000040800125080036d01dfb900360803701006924801a080a9a30015f88018080457d0041f88028080da09001f98803608097370006fc800c080ae1300024c801208002e7026280800603a56c002a037320008608006a30a99548030080a05700022c80a030bdcc000808007730f6eb480221736a0000808000ef155e7080462edcc400060811a1d0049f880962a5d0c012e03f610046008177b30015908138080217d0048c0807a1b4244018008767fb00010c8040083fd990005ac80300805227000384801409d4d97000014801c0801c33016f148014080594b013c64804c080035f031794801808019db000cfc8020,
  0x819c39000164821a2cf910028a080033d00455c801c080068529043c800c08000df080013906fe95000608059ed00bdc080e00807e4300040082a408106310002b881aa01dcdc00263df448009401c2f00032080048b013ed4803c08000490800061135b150036a48628009608017950922b4802476f3cc0004080041b0063b48006394fe0000c0800d3d017bf8803008004a300b748804ab0bf84001008001611870a4802aa02ae0003008000470792c0808631e2a4005408010af215b54802a16a0f8001e01aa04001c06d3ec00ba0813f99001e90800608000353a6efc800edbf598009c0225b0009a09486810000248284024f94073e0801bd90040a8801001c4e8002a048774000c0802dd3010fec807e08e45ab000030801808000c525098080140807fb5009748802e08180670001bc8020080035f30415c80221cea68000e0803191001654800c0808365008d04801c0801e8f01d64c8056,
  0x5b13c0016e080694300079c81c2080393d008aa0807e0863d7f0001f482201111d4023a0800511008730812c0803b59000ee88062412ad4002e0800577cb38c8801478379000823d4a0c009001e51c0014080283d01256c802463ae04005e9eae40004212cf84000c037adc000e39ddf800a630186c00481105d40362083168d000058804604749c00660800d85006630800208003a90060448016080103f003960801a08019b5002a44802a0803ebf0005d88048081e335001588802e0adbec000e0240d0000a701cac001402fda4024a08000834738808234080d1030018a88222147864004e08001851dce38800208004ff0098bc8058115f2c0050080022302095c8018080fa9700208c802a0815f350004a0802408025190020f8801201a78c00480813171000424802a0abe300028045540005a0806ee900e004800208002d7008b2880d2,
  0x800eb105f9188094268d4000a208018550ba474801e08030d70063c0810805ff1000c20800373011d1c8262bf0e9800240801115002a60801e02ba94000608097b1001728800612fe1c00684b072400941068e400bc6a96f4001c08004ff21d4f4803602359800ba1d5fd403240800d5500222c80603c122400140852a6300004c80cc0235fc00886c92dc005c085db9300008c802a033ca00066bfc09c001e27fec8006a30d0a401381f4ff4012208097d300103080600f2a10009c059ba8000416e510011008007d30021708054080518f009688802e08031f703f0fc801eb9c8500078475680009005bb60001a0807591000d34802201b528000e2976a40042080041b02786880280685f8004a12400400462fad08001a08025cf0622848010b798dc00080806fcb017abc805a,
  0x8001f7066f6c80f02ee83400c6084a2a50002a08552947604001e01fe00004404f74800180852385000038800c0800815005c90801c08003590e1af8801a080085d006b9c800a08000350800727072031000c08549b900007880bc0800d7900f6a0800a080112700633c81083a71fc02780801afb06659c805a19cf7800060800d4f00134c80300bb9807000004803c1a7c44002a080015b0317e080040808eab003858801464ed1000a008082cf00c1b080aad9ab5402d408003a102a4448072080074f2b5c30800c080d5c10015a880507cd9d800e2080153711e7ac815c0f4a640002080052f009e4880120803581027784801e086050b00005880786bd9c801e403e8800014022a98001e08000f10aac84805a083c3d30005f882761d32640114080b91b000e4480100800a5710fcec801a0801169083e00800c081b973000428800a1dfd3c0078068e140002088166b000020800a0800577039bf48032,
  0x46604005e080555b0006f0804e08036d1016a64806208259bb000190810608000b3014fac81c208000e9425700801a040ef4004c038ba4004255dd900018062580000ea17d1c000c08133910006f4804044745c00380800df300797c801808061870059cc80106ffc84001209e0280038082dbfb000058801c08001150db6c081ca0832083000064806c080e90b005fbc801e0800dbd02039880420816a41000704814a0823e67000f8085460800fa70057ec80ba080017f0a2f8080c00803f6500b80080101dbb60001e0800595c23e5c802a080157f0020d080360807aed00087c805a0959e3500003080060800b3f094c14801408f56690000148048080445100211c80460b57a000080825b8500041080408015d000240800c25006c488020083c8bd00008880600802ac509273880700e63e80176afb4f4007e08001d32e7840803c08000a3083c48801602019c00260801c4f1a7a708016086ebc006c,
  0x811aaf000150803808055a9008f808036081172f00097c801e0f40e8022e106d8c00124e04b800b80800d79001b788030035d1800120297cc004a0801ef704acb08006065ca400d67da0d8000608780400600efe2c00ae0b6c7000149ca7f8001865bc48008222e4d400200806caf0003a480043f1cbc021808022870175f48036046df00010080006b08000838c34f10036181a4c0078c9d9ec01320803b2d00add0811436b1180054233100040e080124109147c8002080c6a10001a080940821563000318803ed2037c002487e90c004e080037344e2b8801608007d3003624803e0802c4100461080120f7fe4001c03ca74002a0802c17000f0080660800047088c44802a081a07b0002a0800e08004cf270cc480540890a400b2c690a8005c1639000076081ceb90008ac80f808023950014a483340802f0b0516fc8188,
  0x3a954015a4c018800de080018d08002bd074acd003e08001cf021bc0804284a7d4000c19fa14006c080560f000b448196114c6001dc080006507c358800c08046030418d0802a08001cd0e3fd4806008029870262648046080017f2ca8d080a4080038b041af8809602fb7c006a1018c8003e8922640016082ba450002408032081c5a300023c800a08001cf0294d880ec084f34b000190802a1824bc0076080005908000c7070e9100a814232002ae029ee400300446d40010080062b00c3fc802c02e0dc001c0800409011f1c801249f1700024080050b0a06388006080028703708c802a080063d0c5988801a78dccc0060416e04004601a20801e8a5b1b8008a0802c35011b0c8066080c07d0002d880a6026e14016a075878004608001df00cc24801883c33400240809f6d009204800c080052f0e40e4807e08772790000c0809008000bf06c96082300801d7501a3c08028,
  0x80069d014658801e555a2c00440800c0b0013dc800608f468001e0800c77037a4480602f9a3400240ac9cc023202f550000c081e7eb0000d880080223e800520240fc00e00850eed00004c807e0ddc3805beb99cec00be0413d000080800ef9001c40804c08001df0af5d88054080001d0800265094801001202a68400120833b1d0003a8806809fa18001c079950001e080002b09180c801e077da80020dc42d80006080a1b70001b4801e325d90001e0801b31022b7480160bbc3800ae0f15fc001a0d21180070579ca80150200298004225e2c4003c0800c2f01413c818608005810e6a9082ca080042701b1bc809c76f104006201a4e0001006f480001a55c2bc001e08ccf000c62dcb6c002442238400280638dc00140535c4007008001cd095f4c80502ce2dc000c,
  0x1ac604000e080337f0106288028042bb80074080e383004ca08028080152507be108008080127d016040807e0800d3f0441948034080002f0800199834385006e03160001d4080a6c1000158821c1992a0000a9706a4002c45ffbc001608002a1201ee88006080009d0515f4800e934e2000880800515687f90808a8a01d400863b761003b20b1534003e0320f00106079ac40002429740001c08009a9259ff8800c4f8e100014080229d002ee88094080007f045660809203305c00880806d7300023481b60803ba50009008032080336b08097480487e87340286080044906090080d260e76c0018080058f01803c801a08003fb09e27880280885583000078805a080aba7002724843808022bd000fb48014084908b00033480484e133c0010080283d000e1c803e0c2ab0003c080029351524880120819ab70000c4800633944800300b9f98000c0800a8501c2108064,
  0x813561000cf480720801c3300144880040800c25306180809e026c8c005e0800301029088803c080089f1e4f508018478c20000e30283c00240d22cc00e2080028301156881c20835d8f000594802c0c8866b000004800a0921f7b0000188014c025a0002a0a2ad550000148018080925700499c800408005db41f31c803e087836500002880661a1d540030080300d01228c807008007c909b64c825e0800347326cd08234082248006c08045f7024f9080bc044498005408016f70024d0801c082aba5000168808a18576c02960801471123fb88096080025f0b066c808a1633a8001666a38c00361f7fa00024073b180062082386d000cd4800c082e6b10000dc803002692c002a080091d1b5c38804008000bf08004a305ce09001e0d0cd40080020b2405340825e370007ac800408024cb0039b480420800f5b0f9f18802cbfe8400016830e140008080cca700011c80162114e80072,
  0x800ef900825480540800a3d59fef4801608002410173b88014058f700040080001d0d5150800e083bc6b00041c8018080042d1745fc80340801471015aec802408044a100e5ec80f00800257007b848026092a980018380e18002a083e1af000404802208070ab002880800c0800f6b0018d88116607544023eabd5c003da081f90d000764806008036b9001724800a731118008c04cba0006c0803d2101dff880946077a00122080027702a7c480360468b0000408142e10000d880327c0864000a0802f510010b0807808005cb13710080b6108ed4008a08003fd021c8080700c4860000c08029a1001de880309e30b8002a02289c00b047774c0066c2a3f8005a0446ec001870ce7c002e0ad0e8002008016e100a62881720800e8f00a7dc83f808006fd00f34c800a851f40002008013ff021200803a08111a30008c48074093e2401b4087f0690000b48068,
  0x7aed40302081d5390000988058080067f32c50880140867607000190823841664000b60427ac008a0800971b06d408004052998006c3629a0002c08003fb011f38803602278400220800b57009138800c88104000960815a210008f48008057cbc0006081bd930000b8806008002dd0710f880060800fa30683e4801c09b613900000c8042080099b00b7f080c60800455021a7482f60808d9b003ea88334176010010e0800cf7475c5c80f2081ec0700017080282e2e40007821765000d40800fd302a538801e03f604006c0dc66c001634f2a80044080080f001be08060071260001e0800bb90068a480480807e670003348076223b78000208116590001048040417bdc003008098f5001e6c800208059e900038080dc099b0eb000018800616c16402d208011450030f8829413285000464584b4008c080123103dbd48160080052f0051b4801e0802f5701d1908032,
  0x3aba8002009b57800340808f8d001a10800c5f2c98001208009e3024b4c805030acfc02e60800409024ca880122b496400560250b80004080354101a1f0802008004cd75c9d0805a080acf9009694800a080139d0e1888805408013c300dda0800e0805f3b02b5448060080207d00104c809a080064100fd5080560802cb30b72a480162aebf8006c08000a708002c508a121001a0800e2709071c801e08deab5000010806c08061c900579880a21516640046080eedf000a3882160a8c0c015e04c760018a080cb1700039c81b00800a3d06eacc80b008014bd002c24801208011830079e88016080440900bf7c806e8e52600004021bb80078080276d04a9b8808c08011470426b080f0084110003608056ad00739c800a1157700086097c9c007608004cf0a0578804a04e8d4008208007cd056e20800608000538283cc805c109ffc0048080008b0afa6c804e081159d000a10817202e10401e0,
  0xc0d88001c49e2a000b019d2c000180800bb9002d1080c4080f8ef0011b880c008005a70ee098802008004693f1d18802a0886cc003008004c10067c4804e0804d2f0005788022083214001a183f8000700b50200008062390000c080b885002708800603843400422fcc08004020155800900a1f28005c2d32b00030080024b01747080123905bc003008058f10036048270080214113c084818405bbe4017a080020b2022f0812c0801813001db8802c519da00024080bcb90001a88318022bc80040080033500bc58806e080076d0063bc80720892927000038800a2098bc001e0519d8002408000ad15dd70803808013af003ca08028040bf00018080760f0002a080300802597040c8080260b651c002808005b30ea4d4800e080271702fd68806008091bd0053488072023ad4010e080375d01409884b43c0660007a1711b4003a,
  0x800199025c4c80660804c79016478803001b96800c625db1c01e406df44001208000530db2408026080085f44133480180aaa740060290c6c002a9c6a300046080137b1de23c8002080961f000220806c08001a5aa83b8803c0811f000400802659000b10806ca0bd08001a0804a5700076480243e1d94027608007bb0062f0811e01c2b401881b72d4001e08014d5015688801c0800509038c70806e0861a6b0000648184080290500078c800e08022e101729080300800d690149b080121b214c00480802a890008d4803c1be9b40018c1de6c005808112ed00036c80c61403e800980800c6d00fbf8801c0802a73017f70801208011c300a3ec802405de7c000608000490800083048829002a077ba4001208323d70007808030080002908001f307c3e100a408060bf004b988166080119b0469ec830607110000ba100001392ee9c81fe08000e901725080321e00dc001c08002ef0382bc80ce,
  0x880a1c00ce08003df018d30816c080014b391ab8802c0800b8d03baa08064744138001e080247d0ffa5c80020800fad000fc8800a08001910da28c800203d0c000420801e95000914802e0bb1a00030080854f005700803c080dcd50005e8811408006470626a0816e11ada401460800611002a5880ea080c1e100a78480f684bbd800160802bf3003eac801e0800de53b07f0806e080ee73000134803c08d3ac002a081843f000128805408016d3011380800c082be590001b8808208117a900012c80360ecd18027608001a3026e5c81bc0803d37023d3c8096081f1bf000b58803208009352821dc801ed71a4800060800af324e33c8076ba20d0005008022910dc090800a08020ab01bec480323b99d800102775d8000e080058107831c802a439b68006a080002f09324c831e1b27a800f001b7c8007224680400560800a31004e088024083c51b000620801e080031d00eb4c801c619b9c0044,
  0x80025700b45c81c60678c0000808000e905b310800a1c14fc001803d05c004e08010e701c230800c08166990000d880060800683012e94802c0804aed001abc8042082e12300019080be08020ed00092480e60803341011c38805208002092b1b2c812208c3d81000020801008054190003008020080082100d340807c08000a30387a881e60800dfd0c3c6c8018080d837000f24800e07f130000c0800eb10016a88016212f9400de08d51db00003080aa0800b0361c2c480ee08005e79ee3808282080055d1a3d9c801431ef8c00240803b530045ec804ebca790019c08002f9071a48807a080016100d2d48016082feb50001f880721d204400500800e2f0028ac802a3c6a40002a09cfac00c60800ab50038e0801c0800aab29d40880021da0ec0106055b48000601a21400540eefec000c2440bc00360831c0d0002a0800e081a0a7001d6c806c5e9bc4031896923c01b0080241703638c8118,
  0x80075501db3880301112b800800acbe800483f97480034577e0002a82edd10016c08d09bb000018802a029ff401764eb048023e0a5914700000c800c080018d0149c480020800a85002e00802a0d3844007e08002ab007f30808a169f8400100804ded002394801a0816c8b000118802a0812bed00040c803a080013d0c6480802008039ef040ac0800c0801bbf03b248807e0551a400540310e4015c08135c500122c802403166c00060881721000058809a01f7c400186f58a400a8080107b00fdd4801e0b5e7800feb030bc025c1f7664009c0946515000024805adbbad80014c28cc0001008074fb00fd208008080022d006c10805402c8e8026408447070002e081c20801d5d142dd48024080028d00fbcc807c08031a900411c8062de0a1800460802f410182c4803808089ef0097e480160801fe100b4f0801e02a59400c60802e5b00b4a8806e,
  0xe7d38004a489ecc00b208002950304b080020835e3100065c806a0308b8002a0800f4f00f114801a020e70007e26d9bc003a2a6c600008180dd00030080035b009310800cdcd5e8002281a314004e18d818000808d9c80048080aa17000ce880767e57fc007833bcc400020801ec11975d8824c0801b41041320805803ab3000b4080009502899881ec080016f0159f080d2050eec0030055a0400021800017bb7f38803c514eb0001608163c700045c800208143cb000e00805408039bf004b08817801ed68009e069904011a05f4c800220236dc00423468f001be0804e190123f4801e0dfc280030080281f06ae98804c110880015c0824de10009a8801e08000a302886c803e0809c650002b080120560440028549bac003008002771e7314801402f9540034034e9c0014aa0c5c0016,
  0x80d88f000198816e0800083064974801808004bd00465c804a0824780004080058f71f880804233e8bc0020095b3c00f008010bb2010d480a80806c2900040480040b9f3400562a26a80028080bc33000ee880860800185328aa4803008a69ab000064800410f8b400260800e2f001028801608090230005ac802408026c90d03a48044080035900a984813608011d70146a0801a3a1eb4007e08a4f09000050802a023644004e0801efd07a44080460879a2100003c806e85f3b80018708b9800ae080900700037481c2081a569001948833624ebf4018698c650001808002e71b23e0803a081c61300042c80120804e5f001f68800c17be300042080514700330c801e080033d99c270800e04e7e400063b87c8001899fcb800100e0598000c0802c23021a20802009189b10000208172087840700002480a209244801da08097d900206480ba3eaed0008c080cf7d0009288448,
  0x9bd620006c1f7438002a053edc004686bae8003c08312ad000270803c11da9800240800017080001f33243100ea02f39400900800dab076ecc811c03e3cc00e20e6880005008032c9049be081c807d9900240080089f613c3084740801b650031d8800a080259d029874800c04eec400300b7444000c08d5785000024800c080048b2eaa0c80300611f4004e113370004808000b30ae5a080020804945006a4c80180652dc0004146a24000808005573bfa74803c080c7ff002f6c808e62f940006c036c180012083124007a08000df352cd0802218165c0032060a58000a08001b79c8544800e1262a8002401d9b0006a080010f0d2654802a24ea48004e191e8c002008304ff000254803a084a7d900007880a886eba80024080059f018120804e2770bc0050273c1c02640c1a54015a0800295493ba88360,
  0x73518002a021894002c08084a900127c805442f60400060802507008f08802a01f70c0004081994b000114807e0500a0003e08004eb00a1bc80240824a4300007c802273f99800f20800fb500a4b480463caf3804fa3fb0d401c60482b80008221b18003c080044908836080480805df10012b08058080010f015720814a0b0d24002a08001d32659688002081f1d7000bbc80400a612bf00000c803e08000c508001fd02bb89003677ba84001e080e8e5001cd08004080468b000d68802c080022d007c70809410ebb8002c706a5000220e5104008c55525c048a07788002420800be9002f8c800608003050217908028080efad00126080140801f51023b48806c27f5e000485f5990011e0803d7900056480680807dbd004b34804608000c108002a103b479000e0986e400100800bfb0ffd2c8024080768500119480140405ec001601f62000080800551028eb08018,
  0x8000a304a1308020027d30001e08005031a462c80160800fb50013088020030898005a21079400ea0c2d40025e080d873000224803a080026b0143d0806057c5d0010452c288006a14619c004a080035f24aba0817802f7f0005608c60df000014803a080028347535080847ea15802c0505fd8001c080014b03ad108050080022304b97080303ae0d0000408010af00595880b0080016100de08814208002ab3185c4807a843290001e0bd5d400460800a97179e3880600800b57481ae880120800a8b004c748020023b540034735114004802343c009c08012410977ac8014081e12100015480a202c198002808ce93900001880f006fa980230080167502072880600689d800640800b2d007e3082f008257bd000f50815408098510002588188080307900af48802a08297df0000d480220829e6d0000608020080018d08cd2080222e0f8c007837668c008a,
  0x83ffe90001a485be05935800f25223f4004c080058f034d348092100001d1e5318802401d33000480217600012160d3c0012047188003408000e58c9f10803c85aa4801103217b8001238b1d40082081ebcb000a50808a08a78bd000024806007e3540026028f100010028ef0001e241f5c005c4644ac003a8941380038d562d8001e080015b08001cd00d2c5001c08005f3192d5c817c0800fe91b991c8042080079d002a8880040809ca3004860802608315730006f4801e024d8801d80800e750041e8831402e7c0010c5a69d8001adbf8b400040800b9b01446c8042080930b004a288006032ab4001209c9a8004a0896d1f00001c801e04ad880052080349d003abc813e0800407810b58801e01bc6c001a08000952968a880665bc304001c0803071000a2c800ecca198002ab41dfc004608027af0007388054,
  0x8095cf0015848042080364f02f97080320808b0900371c80a057a464002608001e74f73e0804608445c001e08010f32013a8803c1b6060001e261abc001208000c7080015b020581004e029a9c006002affc00120803fe9003300c00c0809d61000648800e121dfc001e619b70011208261e30000fc800c0802ec100cb4c804e08038dd001bd8807e0803dbb0020c4868608018b900a670801e25a1c4002e0804e19000678800e0800a7520963c802a0801b4f000a2880580800409006a98800c08000950f906080148153a80096080035b007634802a08002a56a9d18804c2a2520003e0802dc500aab480de08000b301be38806408008f9127f20800c0800493017328801a03a124004808009fd00af0c801c5d58a40008039f7c001608001c108005fb00b4f1002a080059f004f44804e8d1620002a0806cfd002754803c186f9c0008c81d2400120f482001240800da30014288084028fb0013e,
  0x881caf00002083e20800935001dac801e8a1aa00008080078b002530803008005c900f970804008216890001508092087a0c00460800d87006fc080380ddb70022207f77400221a44c800780344e800ba080040901a16c8008020434002873da6c000c1a0d24003e03f0d0001c0808153007d2880665c1edc0012080194913e7c88084116040016a0800ed500a15c82761ab180002208007bb47ccac801406d0fc007008002ab17a00c801e1e025800260801b41065cec808e080020901f7708050080048101b490805208053b9002f64804e080045500ad70802a08016d9003924808a080011912676880da0800ce502561c80225aa0b0003805d860001605e77c003026da5c0020086c2f300010480524a96700006080252701407c80060988821000018808a080af330090b48030080010d020ae4800808022b70ba14c80040801d230020dc801e0805fbd001710807e,
  0x80a0bd0074f880042862000054080041b003fd8802408008718a1e30801408002b35675788016080d1170008ac8014d50584001e0801b31002eb8801c0803b81000f6080a26511d40086080083f0191f0814e348954007a0800bb764dd408514196608001e0801087204e6480aa17d518001814fc98003c08095ad0003e080360801f8500293c803c080015b044044800c08029c30017d4804608007c9003048806610251c01920805c7501c2188038081234d0002088004080038b0372f080e6080069d0061b480400801e6d0719dc8024c3afd4000e0801733187e40800c08026f500d04880360bc56c500000480420824e830002a8801608017d5014a6c81b0080b28b0060fc8140281f240004080a9eb00d83c8050521a7400165ffb68008a0821b9f00036c805008027950e47f480b807be34018e080010f04b7a880900803d9700123880120da014001208038d7000410800ab951f40018080128f0630548086,
  0x5e39000060803b4503d184807c0730d4000880e774007c05f7540074080d43300184c82bc8e4b44002a08041f3025bf08032083aadd0000c4802e05a3f0002c080078d00db08800a61c4dc0074080577d000c7c80280800c770a074c80fc1073f401b26c307000360800773649f7c800a080fbb10007b080140800185080036d011409000603ae2c012a051fd8009e08056f300044c81440812c250007cc8120080539f0005cc8064080142100a7f480420804c15000768801482c39000181fae600006be568c001608012710137b88012089659500011480d28180a0002a084bbab00003c809608006fd0bf220815632217c009e06132801300814bf3001d28810808006d90081a8834408000c7080021d019601010c09623af000018807a1457fc001008000611d8cec802a033d80008c0801b2f006778802ab96764004208021b300091080a20808621005cb4808e088c3e10000908014,
  0x6331ac007c03aadc002408c2fb100003c809608002f512723080140838cb90001b8801202686400d208036530324a0816272cd1c001c68e7dc001808134ef0000cc8018080022d11bdac801a08693850000d080221425fc004a0804d05000688860c080010f2922a080de080215b03bb6c803ab1d41000120998f7d00000c800c08024430690b48026055ec8006660976c0036080003519f1b080220d1a0c000c02e55400180800a1f103b0c800608005bf0d1da8805a157944001204a0400020080e3ff000c80801220359c0048084e5400580810a0f0003cc80321f6ca8003454c090005a0803a5103843c80bc0babec011e01ce1800240800c110f1860803008003cb36fcc08014db5f18008e4a6d0c007a796d0801ce08bf54b00001c81eac574f8012808002ef1808a8807208010bb0016cc810c080404501787480a802c7cc00b6,
  0x2130801b4261ab00008080058105b700802a01b83c01260812e41000620824008020ff070120812453fcb800141208b000ac01ee58002408002bd08009e300537100262368ac004c024264001a0807b9b000b18803402cdf0004808003e50696c0807236087c02cc0800f670010e480b20804ed700a860806e0800133080082900ed75003c3211dc00100d6c140024080019919fc14804208001f31c99e08018094a44900003080ae08031d50214a480060804eaf0330a88038080312103a9a8802a081e5bd00031c80f60800db7003c5881c2040cfc009c106b1400420801a2300e94880300940b800c094e878001c0800259007e00806e080044f02a644805a08005cf0073d0802246ffec006c080050b08009a9002f1d008602763802f809259c30000188014270310004c0804d2900acf8808008159070009f8808e0800c310e4ffc80a813dd0c00181c9e3c0062a0ade8001e,
  0x373fc000a0800d55216fd88050080069d013da880b40816a5f00023080e40800e1d00234880100fbf280096080648d00252c809c080025901647c811a0db2d002b47eb4c800d6080094f0137c483620842a930002d8801008000c701c0988026061dbc007e01b3d0001208009230283dc8046080073709a9e080124304f4001208019fd0043c880020819f2100024480040298440042080028d0755588008080138700cef880220807ef1016fec80142ad5a400c608048cd002f808004080010701af588024080157d029e50803e080206500244c825e10000710bff088196071acc026c0800c8900d33c80a001e06c001808af6c00060805623027468800608217c00320b47a80046080c6b9002a6c802a05bd2800020809d5b004b5c805807c53c023aacec0000aa01f97c00241cb58400781b96f4000c08003df008aac80460800107026d90800c0995b80020,
  0xdc359400300514b400760808cad00e20881a00349a80100080139d0027d8800808104390004a8802a02786c0034080041b0662648026080158f077ce0803c080cb5900057880480805563001078806c0805a1300028080a20f9a6400122df2f8006408001a3be4790802a080c15b00282c800808007cd0049ac801218e9d800541dea6000420800593006ebc80660dd3b0001608002810762e480140804ed1000cf48088081c89100057c842008012410182ac80ae080022d063450827c0811e6f001038809e080258d002cbc80d20814ed5000268802e0e2ee4003e26bba0003008002570061408042285044001002d03c00620803c0d0078888010080006d051eb8804208014750021848044658c64004202e738003008004c111a928807e0800d872a073480060610c0001e08ac15d0000a4805a3589700010080207d007cb0802608095170006d4804c86ced4001a08002771ea7a88096,
  0x8005ad061474808e080007130c0788062080074517289480600805fbd00025c80a60804a87001d88813e080b04100054c80fe0ecfc0003a080002b080033d097a7d004408012bf3baf0480ca0801a05077010802a0806b890005ac80c608000e50800265111ed100680f8780001c0800503180138805c046d5000280c78c00068029b70000a082bdc900086480e60353f00072080006108000bf24ba35002a0801139035948805e09687c00480b89d40008b55e5400466c8b50001a08014bd0097c4803a4ef1c8004e080b91b000b7c801401acfc001808018e50016248040080fe5f001ac4814c0800a3100242c8154080037108c8d4811a7799a0001a0289ac004c51018c01e608151b5002058800e0800d55511b1480580800e1d049e0c80480800d3f042a8c82c45720ac0002854de000ea08011d10159a48004080110510eaec800c2a6aec00320801a2100eac8801835de980072080e005005ecc8078,
  0x2e5900003c09d008006298b95400600644b4001004446c01d0085478d00002c80be0afff8003c0800be90030f0800808000e9016240800697afe4005404ea7c01240803af3001d948054038a84011c11bf24006c08000a704130c803c0fcd64001629314800301ddfa8002008032f9014018811ea278840132034c98008a279144009e080a88f00ce68809608004070037b481201214bc0054080509300df4c803c061604001e08001b100abb08316080010d02c79c816405cc3c001605253000080567a0000479fff800440800665958b70805a0800851004de480341fdc94008a0800269a799a0801e08118fd001cd480483dbcb4002409813c001ed6c0b004320806b57001e54806c08dff7300003c800e9da848003c080006b03c3808010080085398bf20803e2c7404004208000d3036be0801e,
  0x26e190007c0800133080021d01ca890030080015b011238800c0800c4100e820804408012cd052c8880644e9030001e0800ad90038048054080b26d00af2c803808000b56fb3b4801e08001a5da9f8080960d05ac001c083d6330005c4803c0815bfb0021b480360b4228001a080032b398254812408000a778cc2480b60802a9702393081243ea858022a07a1a40024080b60900016c800a08004b1029ef8804258e15c00c217ecd00102080016f00b614838a08383450000b880220f0e9400b0090c8c0042080022d09427080100808c1d001950800c0753480048135f78001e1b41340024cd2fe400c80800d0f14c5e4808e0807c3100370880080800a1f024fb880280800bcb00f8e8800cd4e7a00002a8f6d400760251d0000c08002330f0588819a1ce58c021a02c85000740802ba500a23880a60dfadc00360800295048330800e42a94c0006075d880034,
  0x800185081828801a080280701afcc807601fed800422def7c00149d31bc001c043104000208007090075b0805a024544005e08000e3080024102a9c1007408001b100950881a8080143303f3a8804812a9080234023f10038430721800320800b8d002204801208244f1000080801c0b4528005a971b5c005c03cebc00a2270428009a08006d9043194800e02a458000601cc5400240821d430000f4803c081545d0000ec804e08169e10005e0803c6acf88003a0802e9300cbac80260800ae700e06880481f88f8001c0800d3f0012608018059370002401d748003e021b2400760804bbb000600811c0806ddb000218803c080fb4d001bb08534080047f6c09688162080b4950001fc81ce04fda8003a0800c310013bc805a12ea60002a08015f7009c54801208000650af6c88038080fe09000968802805b638001208659f300002480120800047080048b0f50a10008,
  0x80c6a10015a8806608001395ac06c866c0802abb00203480cc083048700066c803e0801e0104f5b08058182880003808000b5032d5080a808c540000a17838c000601ede00050080003d08003a11df301003605309c006c100004311cb3c804e08005515b906080060800347013a8c80240800d2b00238c801e08045c70012708040332910001e080139d399dbc80740803a3103ca6480b4080075500c8b4802a080ae7100bf30800608002ab01d8ac80220802d6100426080782c32500038237280001602fae400c209fc100054075838009c0804d41005ef080360334540004105c6c002608010c10019f0803058c2b000540800a973ac628837024991802e4080060d089980813277050c021c02b60c0040080048b00a11c801408006fb0f0cdc804e080049d026020802804b690003ca09b78002c11cc80001008004a928d520800e187c04002208011c319a4008024,
  0x802513035fac806e0238e8033408009eb54dbc08110b4cc20004c041538005a3dbffc013808018550114cc813406338c00160800043400fb0804a08bb39d0000a48006080055d002cb080160805d410008c4806e163a18002867ff680002099464010c967c140122080010101160880340e577000380885c310000a080780800259008b1080760800083080011505aa7502ca08000b301f65083c201ca8c006a4026a8004808004ff022d88805008002b309a4a8801608ac1dd000024809e080015b025cc08046033f9c00240802ff50173dc801a08017e10095f8800408012b300ca5080200d1470002a08011ab0824b48042a78c88015008115250000e88036080795700167c805a4f77380006114d04002401a84c005a02afd0001c0817c95000138801e1b5ba4001a027ce8002e0d686c00e4080250701b26480b0081f9d900019480240d0bec003a,
  0x4cfde8003c0800083026490805008641290000d0805a05437c007e080208901c58080360823f6f00056c803cc7ec0400a808002230083a4808202a91800f205c4ac0030080d21f00058c804e01bcb8002a08053b90003d4800c265cf400280229a400620537c8008e0f351c00c60da340001808858cd000030806c2af4f8000c062d60001a0803a4b01825480124f4158009a21f5640032080e351001570803008062ad0005508018053aa0005401a93802a41b7170024208010a30012bc813e083ca7f00019080221a5d04000884fe14006a0800d690a3b18800c08006f701e0f080980800b8d094240801e0682ac00284b1584005a080035f007b0080780fb1f00020495e50008208bc62300006c802408002ab06372c800808025cf02cda4814a0800a851f402081d808f430007209aba8900000c80140800869004cfc8010,
  0x8044290010d880120283fc003408000b347fe748002ae25d80024876f40001e08014592f9dc4801e0a95380028883038004e08000530760bc802a08047bf000d98807808000130e6b68821208022e100706c81560802e5700635882080815db10003788044080013d080062301a271000c08aab8000c03b80000460835b2700039c804a0c42e00366b6ec6c003408001b701262480080800bb93c366480e20802479010ea8805a080055700750c800608001330800259018df9004a08001f729191c8004d0adfc000c0323ac001e0800755049f9880480802ab90838c880960800bdd012ec480020286e802fe0801999001f2c81081763040056653fb000720800b150766e48012be35c8003404cd40003c2226480036056814000e0800af30014c080641aaac80044cc79f000ae0207ac040ca62a5c0012080b6870011b8800c12e1c000ae0844a47000354804e,
  0xcda9c017818489c04d404ab44004a035e60002a0808c3b00472c803a08007d3002778803608001b10852fc802610e46000160800277069ccc801a080040900d3008028080103d007dd0800608035c3011ff48008021164001027954c000c03c0b4003e08134810021e0804e09efd4001e1b20d800520800295009e64807401a22400700800761011f1c808a08000c5273d68837e08001eb014c3482420803f59002878802223781c00068e9338002008112130009b8802aac462c00d61d0b6800ea50d05401920815151000180800e02c53400520800f29024cc0801498ae18001815f4b8004608013af32a6e48056080f1d50002308072080184d0047248010050334000208025b1013838807809eb78001c08003f108340083c80802527000e5080e808001a50bf9a08048180000d2ad8308002080010701743480420815f3d0032788022080082901deec8116,
  0x80029501bbac804a02ac58030008066e30058a88016080e44900045c803c0827dbb0002c480120800dbd4c8f008078080135d096db0803c09725fd000018800c05778000420d2c6c0066080083301d430802608014b110a8c4807652ce1800420802d490017f48012081219f000c90803208026d5098d5c802825e8940056052db0004008004bd028bf082580800101022440800c082e8410000d88038080229d106cd88046080d0ab000924802c8d3acc00405559e400205c9914000a07e180003e851644006a080100f013ad0837208000350995ac8170080023b0ccdc4807808086750012f480162d2fd0003ea1e27c001e087bd8003c0800167080076100e5a10052080bfe1003a14803808011a701cad4800a0804ecd0054d882c0080067f007b28801c027b40008008000ef150a40801c08002837b4368801a2fa7cc00466392b8001208004090287ac80020801b55000da0804206110c0048,
  0x44d72401f60207900222080042701f91481bc080204d07158c80e4c49dc4001e08a81b1000030800801dce0004808006f7002890801608db34001239420000560b10640090033d0403160806e8101def8800208000d308001851ff01d000408075d900132c81107b6a4c00120800f31006cb8800c0801ce1048da08028080033781d530801202c46c000e080020b097910800a0e3cac0026071890003c17a54800129a6414000615fea8000a0803cf100165c802c08023ef00176c80fa05113802660b8eec002e11b380005008010254710208048080762d0005f08198617260004c041868003008041cb000558800208051350038848010496f7400b62e3d7800340aaf70000e081450700151480041bfa740006043500006e0803ae504592c8084080268302173c822e080079d45b8408180097340003008001f3289e208082,
  0x9d408000c016420000721078fc00f63ab2f0006a2f2ac40036080006508005090617d100b401b31800440801bef00440080161ade64004208000f10800119097951004a60335c002e0a7ee0003c0800175881b988030239c880018080023901c308802455605000501ed8d0003c1267d80064080245f0027f081fa0802b3d049544801e08314f5000100800408006b9d6e9d88084080673700393080200a72cb900001084ea4df63400661cbb1001560272dc00560801837009a8880f083966800660801d350c3bb4801c08017bf1a223c80a8080070906d11c80020806e7500a780803c11a6e8003424cea0001208192bb00012c80020d6fb8001c08002f5912e40806207f28c00220800b290142c880266523cc000408001a32b592480440802fdd000b848078080062f06739c80880800a1f003114800e023a40004c08006bb24aa28803c963d50004a,
  0xbdf9401aa074978017208e1c1900003c803e08aa46d0000b88010aaaa08002c08244f300007080280802c870098a08014684058000c08012b90015a080100800a85d00980800c202848000808005ab7f8668809408002cf061bf080060801ce11c3434804201b4e0026008001b1021a6080ae08015bb006ed481e608003f10a00e881ec43b520001c7656a80042080524300302480080679fc0372080018508002a104bfb100180800827120b00809a04898400320803ec9063748800a0804b4900687c80607851e400600a0c9c300000c803808009c7003b248016080268102092880060366cc00320803103001348803408003d1010860803208002a5013b8c8052121ae80048080747b001c388012092a3c004203996000020800d1f0024f4804607869000de083b8cd0000548066c74d480122080009708005990203ed004601af2801b20a2f2c0060307a0c013c08154930000b4830e,
  0x91b87f000014807208034690006f881da2a6fdc0142085a49d0001e0800c081ab550001f88026080ff1d002954808484d13c00a66947880054080015b0800335061c81002008388fd0005c0800603a0840054080a80500dacc80100806485001194808a0d24f8010e080052f013b54800c0804603029d9c8036025e7800386155a8004608001cd080042500db2500da08163070002c8807e1879cc006a08000bf0800827017e0900a212a47c00fc0800745016e3c809e01c4c0021a0a5a1401ec128f640002d36b500078082146f0001c0807c08003a918cdc8800e08028db081f94802408b690500004c802a081de1900127080468ad644000c08035dd076a7c8044b81ce4000a200000308000fbcc82b1005c6034580034019fb0010e307c8c00cc08b2fc01a6080034710c390800a080118d0bd09c800e08ba80003c0801a7d002d088202080033508004bd00d555007e0de3d8002c08035c301187081aa,
  0xcd28d4007e028e88001267eca40060019f84000408003fd0a2ffc8002085986d000028800a08371f30005dc807857554400787ee76c004e08c3f1d000048812e081de67000e9c819001b60c002cd0156c000434350c00240800dd30eb494801a08020fb067430808405e048019c08000df080017f0260d100f6080173300102c805c082223d0006d4800c0800fe91330c4847e080587300a0688008a399280024273c20002250142c004e0801b4f1b7b00803c0b4618002a083aafb0005c4800208041bf001f7080360862c75000254805a08082bd0031f080b807ffe001402157e0005808004fd1c60b0818605148c008c0800083080043f04624500b411f044005a034df000460803e330388748032080025f74fcc080120800419043c04804608013870307b0803c5fcec8002c08014a1005ec0805a088d15700002c8078063c14005208012b31df4d881a00214a8001e,
  0xb699e8000e083633b0000f4800c0808a41001f64804c098d3c00180827fcd000e04804e04e9c0003202a874008408027c104c634809a08023e30abf608002080029300e894853a08018ad0f0998819e08078bf00220480663426e0000a1add2c000e0801f4b007070805e01ce9c003c225abc006e3e85e000beb23a4c00d2080016f01f5c080fc033b28001ab11b74000a080081501d88080180800095056670802c04d6d8002a1b0cc4000404fe9c0042080003d093be8802c2011400072088941900004480100d5f9c001a29d218004611135400183a67c4004a0800ed100d25880341c8f9000120836b2f000114804203cc4800780802bf30041e8801208003cb01ca1c804808687fb000114814609570e100002880460802d61041fdc802054e44c00a0b7e28c01dc08147dd000304834c0942e4014a08016af0022988002,
  0x2cffa0000608000ef16d8bc8024080910300021c8012085fe7f000048805c8d7bb000280802309006360802c08198d30013288006081814f00035c801e07e2c0000c08066c500036880160800cbb0068648024080ef9f003c3c80126a017000020670ac0028080013d011e2c804808304af00006c833c0800c9500210c83d4317fcc00908ea7d40012080037700527880300801afb02d02880dc080099b01e4b080080804c8d01c060800a080025f0cc414800608000530d5a80801e08020ed03060c80ea3faa10001408009353c5be880282000007742038800e8c00fc003a5f0b6800322479940012037d600010103440014008005b32ed54080580801f99002250808a080d7450014dc853402322c00d408084f70004e48022098ad801da080006508000c14ba34500da0440c0010c0825a75000648800e0809b6300218c80301c3acc00c6081fe0003c0213f8001603c7bc0012,
  0x4866d8003e080142f00cafc801008001c915cef4800e0990f13000010801c08051230007f8806e2d4e5c001c4ea524001e06f618005408002930086a081400805bf1002b6082580367f0065e080149f004284800808a458500008c801819aa740010032b2c0048085ec4900005480300610bc009008027350007a480920804121000be08004080010101fc68801a082facd00080c800a080009508000e5b43cf10044022f180006080127900e7dc804605d030007e1744a4006c0802e3f00063c800e08000b362e000800c080071f003b78813c080642b005910800e022474001c0800595002bbc8008080075101142c800c082c32700058480ee080006705f11880140805f77001310807064bb700060082da250000908074039cf8057c0809467007270844801c6200014080230b008678805401cd50000a0808eff011dfc8020080015d00b5f48036080032b1b7730804c2f6b38002a01fb840042,
  0x804c67039074816e0800859003a708040080061f75d0b084b80804d2f002a20837227470c009408016e52619cc801a072b20002a0801d4b014fb480160800373008e208024291c78000c08010b10918c0800208f01c300002c801c08008f500be14806c080036d13d70c800c08077cf0006cc802a726540003c09bdd80020a2a018000408000a30eb20080181cafd0000808003b92b4e40801c0805ebb0159d880722d11c4004e33fe28003c08046df01df1080680837b070000408028080031300a770806e10a3e40046064c98008603b0cc039003136c053a05e8980096080224b000a348018080035b005174803a080f403001068803008193bd0017b8803c29f4c0001409d16f100000880183341d800104728d8000e080159b0085c4801002478c00181d1d8c00060680d000183419a000420800f534902cc8018085305d000174800808005d501093c800a,
  0x80085100f7b081320799ec013e0801a69008190837a04cffc0244080316107665c804805afe40006d48de8000e4f6454003c08009850a43a48054080c853000e5c800a080014b08001750128590032080009708000b52395f5009c06de7400c628ff60012c08008a500a6d8801e3514f40010911034000202e9780004080aa5d00042080120566f4005c080044533a0ac80408b1214000687bda8005608b9f8300006480400803701004bcc82a6080041901d7c080f614921402d008015bb317484808405c9f400d20800e71003a98802a031d4c00567d7518001e26889400dc080539500b9048092080015b08001910233b100540b49c33000008801608fafc0086080025746d8f0805a08016c30017cc801005814c000e08403a50000e0801e0ed17c001c5d50c4001a03c248000c4e9620001208039e5000d7c81122670180008083b8b10002f880ae,
  0x800e950d2768801e223e3c0036108810000e08010a503219482da633de0000638db7c005408017950039cc8030080100f21528c800e080672700ce50805e080170f001404803608004bd08004e10046f900121f6d6400480555cc0078cdef6c001a081d04d000170804804e520001e0338240028080014b159834800844e574000a0ce910006e0d462c00061ef5a8007808104cb0025d8867208167c021c084c8d100004c8018080872f00065c8016a1b26000020801ab90039d48028083814004e095010002a0d3cec006208000b50269a88040485268001a06ab1c0030473c5c00100800443007b5480240800049080040f12e365004808003d101b4148006080006138238080a208016af0411cc801208004b1003df88002080077906cfd4804e3a2cb800480a03e8001202659c00340811e2b000fb4802a08978e90000d8803c080008901e3f08060,
  0x83c7b10003b8807e08011ab000c9480301aff8c007c0260dc002608397801800b58980024206fc00012129cac001e0802d43002de0800404bf1800f20877b4004c08016db12c3fc802006b45c002e0812b3b00054080420cf7d4004e055560001a04a914001632a3c0003c12991800120800dab004854806e08062410004588070073c08000c08025bd0153f0803844f3600088b173b00270080011b012bd083d408010b1057a28804208001250626e4801c329034001a0800565019418804c0a4940006c060eb8003008007cd0885188032071da4001208ba0a100008080160800a61002ae480120801a17012e10803c08020630007c880200735c800120252ac003411b0d4009e0804e35013fd082162e88ec010e65cf78000a0800293016f74800c081262b00039c81dc17faac003008090df00721c80a6,
  0x80dc6f00259480340800161015d2c803008008adb07534804a081f4cb0009988028047bc8006c080476f002e20807a0805003000afc80422fb4080034081cfdb0000c0800808054d102e450824608b365300001c813808001eb09ac8480e20c23d0000c0800a5700e8688062080c5950079cc83c07e3cf40048041f2400280a4dea100000c801208139db0004b0800e25ec4400b493215c00640822dc500018c8078080958900e1cc80060801a51005e38800c0800071080010d065cd100300800e2102fdf0805c0800665004b08800c07ca0000d203f38c0094081e515000264801473f10c00160800a63003f6080140802fdd002ca880040800d0302415080a40816a51000838808e3846fc00bcb720540094080008308001850fecf5031a0d4ae803120808b1300a3fc801608002a5017328802a083e51300051c8018080003d2b33bc80ce155038000408003a918e1008036080015d080025106ac8d003c0802d07003c9c80245a3a140056,
  0x8017090022f8809c080032b00daa0805a3c51b400420807a9b0008b8803806d35800fc0801eef106d808192335c74033a0800aed90f768809646358400200820741000874801008015f704017c800249784800541087d0002808000953d9f2080240801e89001f6880d40821dbb000d90802e26c754008c7c74bc0028080050b03005480960805945003180814a0800599b56efc80980a6874005e0809751003f0081d4083e2eb0000d88032830d94003c0800c775d892c807808019990008b4801e08000b5081cd0802e0e6994009284809002da09f30c013a080503f000bd8805e24dfd4000c0bbfd40140080b3030095cc802208019a3007950806e0802ac503cff480480b81b4006402699400965e76d0003c08065f3001248809808000df17a878800a12687c007e0801a030046988036080d0a300096c801e7b9690000201ad140102b1c2480012,
  0x16c58c0076042588013e08000b508002ab0492b5011608000e90800101054b9100ae98b34c00069ed1b8009c080091d010d5082980800d1303d50080f208000df021cdc80ae0939c5d000040801c080137b005b98800ca1a3f000d8080008908000c10326410020420c80001e05347c00462812f800480803b39012978804e87d08c00600802a8306daac8032080f6ad00267880de08009251df524800c0f8c0c00c408073c10043ec81320805e9f0003a881e80803b0300ab38813e3fa5ac008230000030800029844f1940300d41a800fe08eb8b300002c8148080ddf500335480860815bbd001a2080460286ec0080303d6400060801f97005998800412bf40003c93c8b8003c0816f7f0029708084647388012008000ef018f18805a1aae0400b64ec3c8012608025e10014fc80c00804b49005d3480b810404c008a08007c900862880d4114cd000304f1170001c0800a6702230880c0,
  0x800a218e0e34818c080399b005434830a081de9f0000c08128080229d05263080c06e5eb0001c0803db50299b880060800151024e94800e22a750002e34095c0006307a28002069ce38001e0800b510077cc8016079b0000320800ed102d55c802e03e94000a8083a00d000210801e06b0ac003c01b23400020800dc9017d68807043aad8003e0428cc02c2080410901768880cc7a78400216083dce700009c8002082d4bb000230801808002592f38608022080188500108c80c20800557887c48817801ffc802d60801393003bf480380852fc30002e480162407e000063b7114000212863000123b203c00ac08773890000b4803208006d300c2b0802201e5ac00440802831034b04808a02f170008a0809b8d0058b48006080957500775080040809af30002b88056846694000608083d50003708096082c5eb00008c80481f187c001e080e6e3002848802a,
  0x801e4d00218480a8081fedf0000e48072932418008a049764005c080010d01c36c802e037e000048080076d98ab70801e0801741003624803e08175db000388800a01a57400120800a3d001680800c0800df37c5468805c080154300ea5080300bf570015a080023b1b828c8002080020b026a98800a4f87ec004a09bd8670000108010571e300018080046304ba208026080ace1000ff4801050e4c40048080291100747c802009be04050208019a9038160811c08040a300cfc880780802f41000e68807203e2ac00162419c8002607c69c010c08000710800151022b3d00507819dc00a032cf1c00201344ac0064038bd40066080009572ea30801a0801069419f74803c18a4fc00180d8db400c408000a3b820cc801208f7d800863ab79c001008277cf000e1c80480807c8100030c807a0829459000128803a080017f0ec25c806e80b08802b00805d95014238815e,
  0x10236c00027a744800480eab98007e0800b1507f69c812607f52002fa52f2a4002487588400480817c6300030480e80c3414003803ec9c005208005a70900f0803008000ad7028d0806c028f980002080686b01ac5c8004081e1490008f480067c3da0001e0ad99402f0127edc01560275f8007e082dff7000154801608001a30094b080240803dab004668809c3ef790002619960400b207f440008c08002e746a3988004080df1300036080240800281400308803cd4832000bc0d99e8002808004cd00d5788078080247d0079f8801a73ba3c00d80800a7502adb480942768c40038080aa17005abc80220aba9800f60801a4d00185485a808106bd001444811a11f8b8005a18b734005e05f8c8000e90cee4002808010911c88048048143b8c0032273a280042811e74004e080007f08000e504c5590016,
  0x8014b1165f1481b00dd5940018081e44b00034c801601b37803000800287080035902629904ac08000596ce0008040bbf68000060201e4004e0e8518000808066d1000a28801e08010a501177480480803ba705dd6c8046081e12100045080440800035080006b063999002808069490005288020503788001c0800905083220804812ecd0001a67375400240211cc004c08000e30a134c8078080786d003c3c80080210a4007c0801c2b03402c808a055b90006e209cd400160603a8012e095d12900001c802e808d1000ae4596b4027e02e598014206774c013e08057ef00d7e8802008936800ae0be400d00000480d207907801ea27fec40002080f233000140802808229130000f08008033820001e047384003c082dc010000a4804205756800a00805ed90210a88024082ec1f0001e0803e04b5e40028080203304ee64817a08019ed03ab608012,
  0x800aa9b14a38803c374410000407e28800060803edb001794800e05cd2000e808109e7001170805408105f1002898806008108ad000828801a8e4dc4009408027c5060c54804261c098000608024f70d580480141ea9c40030080086903d55c80d8082af41000a54801202bf60002a06cbcc00220800ffd0019f8800615cd4400140cd364003c1f49a40018080246b05b924802a7a3ed8004e08015cd175eac802208057d3004488820609a61e500001486ea080756b0011a8808208009a324aa7c801408008bd001fcc8040cec0f40006030a20004e0801645000f9c800e29e808000a0381cc0008080188501ef64802a0800a970228b0801e0801fbb0008cc804c18d5cc002c0800aab8ca484800606bc78002e511b3c003c080021d00e25c805008027d10e6f448012080727f00b02080280800115015b70800c0811ba9001008802408008f5004650808008015650376f080ae,
  0xa10ba8008208b28bf00003c80aa03caf0001c0803dc100b77880329d7384002a01fd6000480803bc3001d50812c0810c4f002998801208022bd028604805e0800dd300208880241ce3f004100a15900078080017b00a78080b80821b750003f0801426bd680004080215b000ae0802008002410087a0803408016d3000b8880200742b80046a02b7c000e08001cd38b750839a080044f006c0c808a8a5028005c08717ef0000508028080001d08000350ac8010002022c84001e0d57c0019c3754f8004a6a6dec003620b9780058080006108003cb046de90002080016101004c80e41246fc0046b2ae8000e45b210800660b5d4c0188080033d071894800c05bffc0036080233301c9d8801008015d70015d880241684b0002a0f27fc00260800c0b01d0b0801608cffa9000054800c08037750004148014030fbc00760802eeb000fa8821c08018071c95c0859c,
  0x805a6702b7b480460a27b001c2bcae1c02f608122270000e0809009054f300004080460813409001a1c80800801ca50d3694800c0800d210025ac800a0998580048035b68001ac7d8b4000a0800751006bd08032b41784001e0fc49000280802777004740806e08499750001cc809001dc14001cbaa1c400a20800fd9004cc8801a08f44400540800e2f001a14803610d9000034806cb8001408012bf0af4b0805208a8dc01040800ae71ad874804c105084002a02e33800c009154800d230e4e4002a2c44e00024d3033805180803d6f03eb7880120ca3e4015408004550259d4823633ecf00016087892300003c806c9688d4003c21f834001403589400460801db7007c80801a5419b4004208003ad004ad8801e0a3da4002201e7c800560800209080032b033dc5000a080018501bfa88002080124100d0c4804e,
  0x836cd300023480180330840020080619d00025480d80801ab900dad4824cb454d401da2ee538001c08008bd019d708044347c08001e0810ae900055c804808003b30436348004080cfa90018fc80e4143eec000808002a101aaa4801e2d82000028080025f007170806c03c948002008002650399b8804008a5b3f000048801206f3e40044025e7c005208089630005b8802a0800aab126ce4805608063710063888046081c98d0001a4802a080082101f368804433e1e0001e020a44004608000ad08001af03f5e900120a895400c0080001d3ab90c823c01a38c00a802653400040836f6d00014480540456fc001a0800e8f001618829e082353d000b34809008017a50028d480f67b5d0001e0a098c0001408002870553b880061c62040030c6ca0c0040095165100000c80120801dd71aad38802c1adc10003608008bf295b74813608000ef019ff880361bbff40008,
  0x31f5600008089cf000ac0cfbe8003e08002b301a63c8012080232f03c668803a080122b0055ec80d2080155f001980800e7216c400f60800305aa44188016080013902259c80180800409021b7c8074080011508cec4810eca1368016c9d71c0003612aa640042b391300030083e3cf0003308006080ef27000144802a1b2f100030080751f005df0800e698d44000c404024005e08000650800071aaf3410678080025107e690805a439ca400142134e4004eb500a800241bc95000540800eef17c878805a12bb4c0030080f6dd000794801e0802903010568800a04d454001e0800a8b16af58801e02538c001435d8ec0018080008b022cb4801c0cc6cc0066088a3d300003080d808000970591008366080026b0d7064800226a130000c08011ef04730880d208005cb022c9c80b808040f902fbec80020802d61000500803405eb48002608393290000dc801c,
  0x8145bd0000b48008080048105d88c804010bd440002084ac0001209cecc003011e6e40016180930005c22e788007e33a4140046084a2ff0002d0804e5e827c0452095ba4d000010808a0804735012a64804e308720001e080d085001acc801c080067950958c800608c8bed00006080300804a0f0004808008041230001c0803379001fc880321044040460271824002c0801aad017d4c801c08003fb08007370061bd00542aec7c00121fd6880008289588005e08035e7001ee480807458140064080810d0016a482b802f004001404ceac00400817f830008648056bdc7600022080058f002d248116080039700fcd0804003b070003c0802225000738803c080020b0208808038080356f00203080303c1cd000060804d9b002f14804e0800679021b78806a080157d0229148054042fe4038c08000a7080044f02b305014404d3a400540807b3b0002748052,
  0x8003f134c99881c20804f9100030c801e0f8fe8006e080aaab000c44801812a2d404f087a944025805dce40038080085304be54800408077f3000bc4800e0808edb000598800c0473e000d80800977005b90805e0844a1d00006c80260bc58800700803d43009fa8802c0800dc70030b080180254c0001c08014d5001068805a0800ec301b684800e023158001c0800251098b80801208000bf055e9c80680801525002bcc800408117d100018c801a0809ff500283080460802029014f7c80aa9bc290000608000470dc8ac802a0802b6f008330800c065c68001c1d2140002413c938005a081c80b00015c80242f061c003803d2d40096046460007c08004fd0413b884100801da50037d881c0574b18027601aafc0042028158001e1f10c4004a08107a1000148801008017f3020fe880e0065408004c08022a30224d0801a19a204009c01b79c0028,
  0x80079d00c91c8264076b7400300b53fc001e0800445007fc0809608011fb000fac809c0b4dcc0036044bd0005e081a77d001c2c8012087c23d0000f0802008008ef0455f0803a08006fd004fec803c09c6e40032080005908001cf054381404802743000160802fe70031448018662c64005a02262000780809343005c7080ae080035b0083dc80200800bfb596ddc869a0867c2b000120800808002ef011110804c08002e300e59880481615980020080ad5d005f688030c5a23800340812839000120803012d680002008001c10098c0806a2a0f5401b808550390000348016080156b011c10800e06f8b40024082604001808041ab00086c80420801e17003548802a03e3fc000a08002c508002e70055b1006e0d21fc004e096783d00002880947ef7b0003c08054d102b2a88092080591700065c801c08092870036848056055e70000c080051b08cde8800473ef30004e08007f7223b3c80c6,
  0x24d98c001e4cdb80000c20f3e800801f18d80076aeccfc003e080004f0800427066b01007e072f140028080061f06d1f481920e6730001e08003df006d74801e077268001459281000340c20580038080373f00e8b882160801a2d0028ac8396080beb10044c082ee08005fb003d548016080060d0cddb88042039cb400061a4df8003c094d70000608000e9080011b02342500120800a9301cc8080506be760000652d1bc006a1000017080006710ef01003c166f9800267e38a4001e08000b5085000802a080055d01ecbc808e08000c50250b081220801a03001ba48016be60200024152fe800540218d0003c045a98012208006112e804480181d5634002e2adbd800120803e63000c3c800608028d5011bf8804a0800c610086a48010080012504df4c80601386540096062bc800060241bc0426d2e1c0009e08fb4c0030,
  0x8009f7009fdc8006250ca800361191d40010080775f0002348060c2261400120e22d800240807267000ab0803c080ddbf000138800c0800011080017f5b5cc100300826437000060800c0801c7300160880a40801b41075b00803a10deec00420800371004878800208338f300008c80a097bbac00300932f1f000024803c0800c251acff48104089f2dd00004c838a02fd700582635234002e080080f35e350801817f4c000540351a8000c14b680006e08008a5004fc480a2080009708005570274a100464abf2c000c0800dfd0b6e748018064ac400064fa580001211de1c001204bac8003e052f5400280801e130041c4801a10992800100800d2d0024d88006080161904a40c80120801b91001308800c08005993075f08020080065501019080600801bef18d8d08004080026508004690064090042180000baba97480680a11ac0046051198001a085136100013c80340803d3f0004ec8048,
  0x8005f3dca6f4807a08183770018c8809604660c038a0263a800fc080c97900014084921c828400d2a1e0780012442ccc00060800509a63828802e08000f119b5f48030953c1c005a8bfab8002a0802e3f059b14800c688194003c050c340042033e10000c0803307002418805a0597540018083ebc003c0813c9900060c807452664c0004027a44003635802000560281ec000a0ff2a0003c19ce7800e410bae0005c086e4a900009880462a8094007869cb04003202166800c4080001d08006f70e5b01000e079f24007205560003e20800cb300fc0c821e024a0000f603d5f40076b4e77800321226bc00043652d4012e06bf20001e080085f00c0ac803601b398000c08005d52eb3a0810c08000f10298988036085b25b0001d4804e573780004e080013702d48c8068,
  0x8001c903ac14800e08000fb012328801028462800080801039007f4880426682cc000608000c5243b78803a080002f07c4c4846431244c01b40809a0f00177c80200802f4d0064b480340c6fb400de080043f09d1d0812c080003b0cb9e880900a8498000e08f57c000a08099af003a3880088fc93800540820bf100017080640801e49000c4880860800565237754815408005cb08223c803e6debd8004608099850006cc80020824d2b00021880600e54c80004306360006001caa000862b10b400d807aa2c02d60e22f802ec8a276000420801d3f045ec4811c875ecc004e01fbf80004529b00001a08c9d8700006480165055600008056450002208004cd6bc694804208001d300958880aa0806023007ef4806408002bd0105548050215ee4002803b5ec001e08008db0c7380808603ef9c003a08020a1002700806e0ca1ecf000004801c,
  0x9e608001c080178d00489080240e91a800d8089116b000048807e080015105dbc4808c0c225400ac03a7f402e2080003520ce98826a065a84000e01e0980006765844002ed09650003859d26001ec080a32b00968880600b4bf80136081178b00104480386a8fdc00cc0801f1b03b24c800a08001a36c6180805012baa000404d1f600120117ba0002c0837211000058800a07aa0c00560491380012028174001806a82c00340a5166900000c804208235cf00016880a20801ab9000ad482d0080aa8100126c80ba082bafb000b108326080438b0007f4800a08000c1080013d0bceb1002606134c001608001bb048e5880440800c5f07caf0810006afb0002008012fd1e2cb08004080532302254880681e79e800a60801a5101095c81520801b9d068c7880766494ac000e080025f09d700801e080229106fb84809c0422d401c0093914d00000c800c,
  0xbafbcc0024080c3850019648018080507700b9fc803c0826fd10001ac804c06408c000c094256d0000248012080001d1374f080800805ad30151f0803408007bb00d728809008bbf2d00004880240801bd9007080800e0822ecd0005548010085a51b00003c800e7a16b8003a080b4e500039c810e080148d270798807a59486c0096081251d000b78821008004eb00a0b88124088b171000030801e08044fb037584803c080013dc39e048054030edc005c087e1510000dc806c0800aa906d84c802e081596b0001088068220408001e20854400220666d800ce08007273286cc85166b599000a008144910000f080143a53b800160c2244000608c778f00003080cc080092f00af9880060809fb3001c44802061268c007808018eb000d34817e08001a50a1c4081166c20b4002208058f9014130801e22baec0068160114001608014710062e8800e0801147001654803604361000181143a0000c,
  0x800239067b008056080006b080033d1375cd00720800419068950809c08015c501ae78801208032a700b90c804827a04c005a178e50002808000d301f680813e2a0dd4002a01ce300036080075102d93c80084d2e2c000c08de00500002c801e0802513008c2080420e5844011808006112db694817008016d900190481f0ce624400b01587a4003408003a10088d480ce0802987000c8880c0080162500d04880e4bd94400318347e70000cb0b808001e77b3cc001c082543f00047480cc08012711584248036080006705d600805608003d7288004807e01d4e80004083fb870000908018626fa0001e0805e6902b9ec804801ded4001211d6f00084081fd8f000618802c0800c7300f3b08028080161506d68080380a1d1000400bc37000186866a001da08016cf00843c817c0238b402e20801a5100bef080640309a8000c08001a301bb108170080285b0ddef0828e,
  0x278568006002c92800ec22105002aa034b3c006e08005110035e0804c783258000605ced4000e037f60003408000a70542b88068130f780046030b1c001a2df39801fc08003012547f081b808007b500278080280db5d0005a080087105a90c8036080db11000150829cb8959800ae59ea74003c01bbcc019e0801ae30034b8807e128ac4001808cc7e100004c801008004a900c474801e080008b01fd40805a0800a57002ab48026093197b000040801c4b8e0800487ccf98001e50b044007e080189d0b9c40809808092d50034d08022080151f00d77c818e0729500226222f84029a08368ab0003f08048080007f3b6460800c08012cd08fad8800c08005150cd17080aa08b878900001c8042022d0801120a82edd00000c80bc0df2ec001c0806cfd00218480a4035e0c00420803325000de880340bf970002a0831a630002dc801e,
  0x800821010eb4808455dd9c00c83c5fec003c08050ed008c54800608057010174208022080252701a40c8008055064001201f0a800663b059c00ca0801855005688807403f4a00160080a31f001860802a0806ac1000cfc80b60805c6f004ea0807c01aa48004802eba80008080078d02f618805a0811087000b7480244692d4005a143af800360d7ac40006831e20000a08001a306d41c801201db080002080807700050c80540cd5a4001016d5440044080136d002fd481fe030aa8011e1cc0ec009c01f05c00f6084511b000168806e3aba4c00f4080109d09b184833e0237e800180801f7b0092f8800c08001e7013d3080661f6c7c002440e35c0064025b6c000c0851b6500012c80120801951169218801808003375e73e880f611beb4006008016e1009ec48072030bb8000606504c003808fe5e1000014803a,
  0x8005d54890e88070080013705b96880d80800b7b01f9c8801808077cf0003d8801223a0540044111b9c004e0800373328780805208003df07eb9480480800c6105286c80320800a670041388094256d4000664a6cdc01920800407004590829c0869eb7000098803c45e86002f808321830000908080080038f0151d0807808082090008c080120800209498cbc803611c7b000348f9ad800125de93400241c23e4001808009f702e4ac80322e5d280006087998d0000f4800623da10003a08002e70fca2c809c08002ab4ad30c80329895a0006a45e4b400e0080d85500031c80220800d0f4759988006080274d0635ac801ab1d2880042080238f003df48016096b2800262763d4002208040a9006b28803cc1431000140804b0d0005a8805e9624fc0068080c85700016480481330dc001c05883c00ba08059890258608038080dfb500071081301e603003ea,
  0x8266890000f881800809d1500242880a0aac718000608002f51e7674804e985b300152081cb19000a3c82eeba4370000c30c188000a0800c0700c534802a08003df0042f0802c08013df0690088042080035503f394803a08001992ba400801e08005e7013b24810e054d98002a080051b0b0f4c807e0817e5700115880200801ecb0101c882280806ef9000608817808044bd000348801208020ed00156c802c0800dbd1c9f84800608025430247908004091b71b000018805c08001eb05b43080462fdedc013e0801a030013c8811408015c50be020801808004431052d0818c18be08000ec36aac002a6a3c58001e08029650373f480101eca440122138698001601b4ec01524b732800840413500396081d7470000dc80e401c294001095d63c00080800955016d44804882d8dc00360803161004c30804cb57838001a08006470d267c800408000a708002510429cd007e08016af000b40805c,
  0x8120d70008648092537310025e365374000a08000c707e9c08036080b39b00975c805a034c200048b96e5000020800b150b4e848052043d88001408009ad0037408184080015b6c3d9880240cc030007e1f6374003008137350006b480783de42c002604dc38006c0802d49047b0080520814e73000384801431e8cc008202f2b000fc0809a8b001c3880f80800e9b39749880a208005fb0075dc811408000950480ec80dcd328c40458080065516aa948126080189d00b458801802d5d800100dc9f8001e09beba900000c807808017e900275480625834f8000a0a1da1700000c80207ac39c00baa2b660000419399800384ba9d80070041448001e05c9940066084e4c90000c08096da5be4010a0809af700d48080660c6814002e0800a611f8f1880ec306f80006a4fff740018080206901e4bc80560ab31000cc,
  0x9b5a4003cab809400080802f5706b9d4802a08395a5000650803a0800d2b0227c480320e6e28003c1b718001981b9c7000f401e88801d6080036d01ed04825c080486d00078c81eec7a8b8001001f188006086cf2800369960fc002005cf6c000410f1340006080015108001cd00f709003c368c10007a0bf32b3000004809611423000d008000a708000c1052351004a3698440022080007f0800373068479002408002930131d0802c0804787000ba880240832d000401231b0007215f0b4006202e5b800fc03443000b49e8ad80174080024b20306081080803f37016a50801e0800d2d01cfc48028023d240072933ae0000624bcac007208007d33a0a10800c080166908b668802c0803ee1038440803401b0a8006c08054df013e00800c08a505300007880a408019510008e083480382f0005808001f301b36080560800269012dac8040,
  0x804c61001f04800c725bf40016085239900004880240801d9901e960800838165000281f01400006081596700158480140803761004c64809c3306bc01f808012b3001c6c80760800dc70880f880600828ed9000a08801808001b700ba7880060815d1300294c80420800029084078803c0800649907380807208020290070d4803e08020691162a0800c08006a3017ff88016080013308b50c804228bf1800141568f000220800f7f2d99e4801e08002b30057f0800608062d50017ac8018080b1410016ec8036080138b003d08803853f5b80226085ddf10001bc812c0824fcb00009c813e08060cd010038806202687c00c0109594000c080015d080025903f3d5000ac602e8001e08004490f662480320a3058002e0800071080010d08bd1d00b6080f95f000260801c0809e950017e8812c0276f0021c035778002a0e77ec003e74ffd8001222c7bc004e08054350295b880f0080089f56f1f880460396fc0018,
  0x60dac020808040a30145ec80725e020000d409aac800780804b7700105880e4767f6000c008031390158e0801808008f5002f908252080118d158eb480160800b936767a0805a081bbef00008480080800bb904e88480160800b6569f57080067ff38c008a0823729000750800602e0140012081c739001ce08050207640001208001cf0ecb1c8046040650009008057070005d0804208313550001a4800e080594500e9308030080008b09fe3080be08b54bf000054819a08008413a6b4081f608008bf031d7c80c6080077903184881040800c2f003bc0801c0814b390001688014080004908003cb066ee1000c0413c8001608037ab001f1480680801093000e6c800a01b258005402865000240801e4f01714880d82577780116080a291001214804e081b70d000410800a512a840066126a500026080867d0026d4801e08003d100b1f8802808000df066be880a409bdb006a008000b595709080080e4e00002a,
  0x89dc81000030801208001bb00d56c800808000975edbfc8076080a35100d47080960b9124000e081d6510000e8803c05e21000820814e1b0006fc807a0803143023248800a080040f067134803c2f190c0006080015108001d314988100322417ec0148056cdc00d8081f6ff000cb4809c109d34000e66b158001c38cf1000840939c31000018800e27272c001e070e70004668a1d400020824b650000a0802808009eb00e5b0807a0c6223f00000481540800059080020924126d026a106da0002c08be709000098804608173e3001d0480149d621c00120800bcf01507082040803d79018638816c080027700d95080020800a1f2ac6f4801e0805aa300061080100806b39000c3080b6080435705267c826208058ab01d7008048d25010005009920250000108018174a600006c4684c00721773d0000a085e3c002408015250294fc8026414fb80034026ee000188562f0033e,
  0xb1227c00ae168760003a6fafbc000608017e10049e080141a4d78007c0804801001500803008001cd01bc60806c08642e300004881580de11800580801da5147eb880140229c000b20d6e2400c008041f902b3a4804e080032b2ebb408032083f1d90001348180427cc4017408001b10c0ee48294080af09006d6c806a08001f71cb498802a03da4c006c080020900acbc803202d2f8002208057e5009e1c800608118c7000258807202577c00fe091f48005e3af26c009856897c001e05d85000a81ea04000e41d6528003a0b83d4005c3fdd24007c0b8bfc009042a974000c1ce1d4003002fb2c0050080385700b7a4802a0807597006e78809a0807a2d0166a481260810033005dd8802038d178006c089d9df000070802e063534000e374d3800400d2d3800740800557025c90857c08002ab0870688034,
  0x80002506078080620812a870003d4800407d16c001a944f80000408001918dca08804e080b885000444810a3098f801ce08006bb3b036c815c081994b000f7c80360805411000358801602ed940044027c5c000a08000350800115178bc100845baa780006335f04001e4c88d0004a0809b95000cf480464dc07000080800c250025c0801608021dd0072e4806c0800f290010bc802a08ace410000a880e0080061f07e3b8818a0857af100009c821208001cd02695080102b0bf0003c0800bfb44f208802a7561ec000c093299700000c803029cb7400621c46f800dc2871300066997f140062080010d01ca00807e082c7730005e4823e046998012808001510f4be880ba0801253006af48004a4709c005a6e72b800300802be70077b8801a08002e7080042d00a725002a080266f003f208052080070901452c800208006d30056f880cc086faf300002082640801f9701dfd880401269d800ce,
  0x8015c1008bf8814c080087100508083840802b6f00599883e40b3bf000160800427004884801a081e6910000d08024054a1800420670fc000a092c700002159ac4003a080b3800260800b3f07e22c80e8080b4dd00b3c4800c0800fd300a5cc801e080ea35002e3880200804c7901499880100802b4b00052880b40800cfb0012c080180800ddb031a708030080078b030ff08012031e84000c08001a501284c805a080039706a74080de3d134c00720806ffd0031208006080114715d0a4815e409268007e080015d06322c803a0868c690000a8808c1169b0005401b62800100862b2b0000d8841c0800b9306d970800c0800949017b28803a8ca474001e080276d00c918813805cda8006218133402346f205401aa0d6e98008a08053ef00127480360824c3b00009880520802e5705b9bc807e1eb9280062080055d003a4c800408006650b0db4802a08578cf000048805ac088ec0012,
  0x49654002aab2f980064db5010002c081088b000458805e09f0540066080011b114630807801e5a000b408005db00e6288012084ad9b00027c800c877c7400302eee34023c0624940036080138b0108b881302cede800de08000e90800161170dcd0086080020b023e9084c8080004f080025902e10100464152fc0066080048b0523c8800e2d212c000a0801237070cc880120437dc00380f87ac009c08020770703cc80123fa9480042cfed7c00641ccb24006802fb9c0012080bf5d007508800a0ac134003c080059f1841c480540802e2d00ad94800e08009fd058018802e03a9ec00420800d3d00241880120a8474005c0c38fc008408165470003f480a81343540016080116900a5d880200801d1b04091880fa08030c70006e4806c91302c002408000490aad548056080062f0a7948805e08544c001a099158001202acdc0046,
  0x2e943c05140811fa500075c800e081741d00095880400800c5b0ac8a880420800dfd0e7ad4809818ef5c030a068220008c057f880052063114002c08bc35d000034800a08017f3001f088060080006503dba8805008c1c07000028801c0802a0100e82080140800ec3153e78803401c2f0002c3e4808001c0ff9c00006080002b0d3434806e131468000c3a4e40002a0805db9026e2480a80b4bcc00120801a350625188004083e023000210804206c3fc00500b6624013c08002e307ee0480920af73003d80805d790029808360590e40002ed14c9c0042080e68d0001e0803c1560a80020080296506b138804621c3e4004e08000a3080035f06ea0100a808007c9014fd0801408042c5007ef8802a0f526c0016035538000c135cf00042054c54004810a94c001e08802c7000060806e42de6400123a48a0001608001bb06c6e48074,
  0x80170f00b520813808006f704329080420f03fc00500800d81004eac8046080004308004bd07cec1005008255010000a0801239a56400420e8778004608000ef080011b034d3500748ed65400302593f40114080258100131c801e08008330acb4080582b9b30003805e8a0000c08000c708008cb01443900180a2d48002e0835d370000b480861a8190009c10dc1800281c5a9800bc2f47f000b80804121003180839808067910008508132741f4c00042f02bc004208118ed0022e0803c0a5828003c01f350000c0800dff4a54e8826408009f70028b080a808001f71cd04080620d09cc0006855a30001804ec400028080003d074670803616d55c003212eb60005a47b69c006a080249b0119588018051dc8001e0b204400080803e050028dc803a08002931e5fe880380800851014318802808005cb02a948800607cc2c000e03b8c0014a,
  0x705600024230e080002520f1c002a0800bf5001880800a490c5c0050295904004e08024290eabf0800408002390122e88026082cb3300047c802e080018d012d80802a37521c00020bead8009604e284007e48000020800053d4a113402e0818c970009e480500801471030164806c0811c5d000d2480a8a377bc0012063428003c0802263001b40806a43e3cc049866e78400505a5cbc04c608039b3000bd0801e72f3cc0020d86e4400120801b2f006fd08006348c8c0004080045d253fec80202ca2b40064080fdf300027c800e0801c550859188084080043f00e6508030024b500016588b1c0026b0c1f80046198bdc001e0801f6700ecd080200801b31001a90801c358ff800320806d27000bec80220803d1f000630823008171310000d0811e08000a708002ab03eba5003c90e664007205038800380d0148008e07d2440246,
  0x80011508002ab0424e1000e0800cb3008a6481060805a3b000ac880de0374dc003008012710035ac800e082a800022b2cac40020080007f08000ef20c0750018bbd68c006c0c12ec003c03173c0048080597500457c8006080cec9007b20832ed40d9c0120080028303179483c06221940002080012503b84080240806fe900f4d8801809f08d90000088012080340100725c80241e9c3400600902840010030ffc001e0800f95017ac0818e74389c001e0804799048db88018074218000a01ba2c003e245fa800d014be1800d40513e0001022c2c0000e08826ed00001c8010081834d00047480803e6bf40016080002f0c0378801e0800acf2c0f4c80a402555c0040081b529000174800209d670000c0801b590026d880300800133146a6886c40800ec3006390815c32b9c80002078d4c00301b1d2c003a08022e1030e40804a08013f90273dc8046,
  0x8008e1002750802a08005a70062bc81fc0800cb50033fc8254080024b1022d4858c080020b54ca8c801ec2a108000c0267f0000203465400460802581039f00806e0804d0f00c52c801c08009432fc484804411e91c002e0b230800240800dbd0038408014080139d010888804830357800603f3938000c0800665004010801808003b30800755004901002208073c900b79c8050080080fa9015c80520802c35007e18802a2db094002a080015100beb0801a0853f4006c081a1c00240800a3d003f8c8012080018d1bbdf88088d45338017660e26400ee0808bfd001680805a1eec7c00de08000fb0f53108074056df80036080017f02f9b4800c080022d039b3c800a0cfbd0004e08121430002c48122080166d00317081b00c083003e80803ae5027a8080140822e1300008880ae08016a9001544807c080019901c1348060d2e5bc00020801c7302d640803a01f97400540802db5001fec80a2,
  0x80421900249081862f0c4c012001e57c00f008000ad029c6480142686b400240806bff00b5e4801825ae4c007208003f112d9c080286079b000b008002dd1924308034080141b005208801408004630b1080804008000d3184800803cb1e358005408046a9003ae080e003ad2000fc0800a6f08f428818a078e1c0014080e56d000d6c800408000fb08002a505f1fd004e08022e5027b288018221478001408009550503b080d80810b8900014081ae080029309603c819202034001ce080f1fd0018fc808603bf48001808f67800580801d9501e07880da0800397024ac4802a12e350000c7f5d88001603b10c00320808f1d000568804e0845b71000044800605ada00004082f62300064880480800e5d0011e88008070fe8000c08063b3002860806a080047f008c64800846c00c002a0802b6d00be28802208024b50931ec800608045bb005a78803224b7ec004808019fd003eb4805a,
  0x3a68bc00400803a15000d44809e0802351092c808030396020019ed3682c01bc744acc00820809bcb0005e8803c84c270002408024f50160988054497100000e09ff8c015c0c7ed40270083669d00019480ae0802d000ba08005e70eac44800a083c1c10003d8806c0800067080008b4f0e9100303a9cb000080805c4b0005208106080da7700210c800c0800295023364802a08084a90001f880300e4a08001408ac91500002080288ac150000620ef14000c0800a97007b0c813e0800da300f3f08018080002b080006d13b90101e008003a900dbc081b80800a57007cf080340803c350608e8806e0817a35000124800402316c00420802629001200809208006f100e204801297007800160800fd302432480020fbb480016029f94017c15ea7c00723e5b8001500819eb300062080a8083e60f0000708028025ec0000c1f747802e20ac2b400bc081c0400be,
  0x8499bd000074811208008c30ce9b8805c388340005877d81000086ae500001e08001b1280b2c8082080810d0099c0800c099fa09000018800c08000e5080018501fbf10030caae500008ac3fa0001e2e48840040080013308004fd010e55000e03105801740800551087aa0802808033470667b08188944000010c03298800c210c67c01080894ab900001c80420800565004610808208133c30008dc810808005c926544c81a60802d4303d630812a080a6730051e4800cdade64003208007270ff6e0800493c438001a083426b000884809a061830003008001670c5d308002080443b001a9c806a9727c801bc0800373016680807e0233ac002c09b5f4002e1338f000a4a1802800cc0807aa10003d081f00800107029a308008080380503c20080ac08005cf0e848880a4080ae4d00ca60800a080014b08006490144e5001a08000c5080060d02396900ee08000d309c15c8006080a291003f3080660c5b5c0014,
  0x9ef444003008095f900d1548048080f2b100067c8052080149903af80800608000ad07bc9c803608095b90026b8804809341f7000018803c080001fb82f0083a8106cb000320800f0d001edc842c09f2fc00364d88b8001008d356b000048806e0918fcf00001c800408008e109cbac80600ac50c00860800bb9002678802e048bdc0006080314b00201080245db538001e2b5624000e08062db00c3d0801266ae1c003c042214000a08005776fd800801208af06100003c80120800bcf36e1a8802a14cf1c008c73eb14001251438800cc08077e1008630800c08002e3006688803a100004f0ea7ec806e08022910180f8803a0800b5d006e64805c08016d9000c6480ee080061110572080860ff70401d4080634f000304825e5f3770004601baec016248d02001d4b3aa3800149ec7d0004e8ee844000c822ae400780806f6500512c803a03e628006e,
  0x8018491c28b8805a0800815080086900215500120807b2b00627080c801ac2000b808003a9387c9083c00800cb9046cb0803c15f5580014038750006c081972f000548800a026574005608016f9002518800608002f500569c806c08060530023d4802408009d9009194802a01fa680052080156707f5b480020807d1d0026f0806c0800e57046018801e0806ebd004c2480841e5cb40040129d2c004833d3bc000c08ec047000024805a08127630027a8801a0800a930122a480280cac2c000208547f10000508052032cc4007eddac9000ae08012cd00177c834804dd2400420800185017280801a081782500182c800625f6c0007808005d5c4ef50803608260a100088c818c0800287020b3481ae08000b30eec50803e7bf7e400780983d4008a08020e3004510802a479c8c001608018ad0c46b08008a9d660001213e05c00482bcd9c0052080260509df98809c0b7750015e,
  0xd6788005a0814d73000b1c80060800dfd003a98803208000c109f59c8022278c700014520ca80006080023308004c70086250004098cdc00801ff7ec0046080040717b578801e0812be3000e0480380800ae7002aa4805208f86800b608005d507997c8096080066504712081aa1be9fc066408370d500014480b4081f9bd0000fc804408002cf1d9b84801c08007730621248014081d8af00015480280806251000294801e049728006808005cb0108f880126465ec001c080049300882c80140800971064fdc803c11308c001e0f51e0000c0e36f800240800de5002540800a080079f00246c8036028a40002a0d0af400240c5ea40018212c4c00180800c2507d01c8002080138111cec0802208003cb087da480120890e8006c080008b0a8c00804a080f03500019c84fca0781400440815fd9000d7c80181a894c000a160668004401dce000a8278fb00004,
  0x83a265000060801e08321910008048042080060d01122080b4131da800c248f3d4002e44a4c800123eadbc001408019ab003a248082a9b918007a0964f40024c8ff14007619452003540822a1b00043883ea0804fa5005f1c8026080179b035cc8802a1e58240082021b40005c0b5738001e082fce10002148010027f24000e0863f8500025080100809f7700c99080865d7d9c005a08012c10032308042080005912a264801208003f101a39880401db0980038081afed000128806a0801a0500bf9480ce0807f610010b88048d64798001e0801343002ad48060363b4401f07f8aec00180803b590033fc866208000252ae8a8801c3097b000320801ac90009ec80340802a2f009a1480080800a9f372d3c80d20aa7d000181116e00022080011908001b1022eb5001804b8c400441d8d1400040d167c0038080020b080032901a7d5001c0800161661044807e,
  0x3206800760823a8f000da4803008008531bd80c80a208047c30041e88024080021d057f00810848a1d0001e08187ab0000fc80c841197c00c6079fb8012c076340010243d29c00ea055fb8004c0800ae54674f0800c02a198004e080051b003cfc800e1c10000010622920000608071fb00087c803c080b4650002048006080037101a8b0801e038acc005c0807255000c3480a0081897d00009c80f0080082700327c80126ae438008408004cf0126f08056321b1400c0082080100143c803a0800be92fecb084f8080233305f280808a0800f294bbb74803659ac00004808017b3025a1080324370e400240800b930da71480760801d23003df8802008c04210000288018080004908000c104ff49001208037f3001204803c080d6af00127c80b40c0dd8b000004802e0e4af800a408001d3019cc0803c054148000a08634c0006081dff5000c1880ce99f7940076090c600060,
  0x90f90000c080087102758880e608000e542a57c808208000e910d4488036170484002c081bc9b0006ac800a01e5d000aa04771c011e0e8b6000060323ac00e404cadc001a01f808001268c564001c087f68d00003c801e115f80004408286d500041880e2080ade7000e64804208011ab0c9630806e08046d3000334804808034a5000d04800c0801a2f0427b480e24f8828008a080048105325c803cc889a400380615a400cc5bae0c01c84ebe1c0210068adc013e051ec802140800ef9002880803c08012bf00e7a88014080038f0bc1e080340800805044988803802c4e80064080015b0800175015cc10036099f9c009c0824acd0002948030080507103b7fc80a4081324100112480780d76bc00340801517000b1c801e0873a2f000060803808012413397308058d3f8c0007e0a5c75300000c8024080184307f9a4800e0dd62003606450200024,
  0x80e83d000d34801e08050d503b858802a080207700b1ac803c3883c4000a107cb8001220a33c001401a0cc00d0086d49500005480d804cddc006c08059e901839c8002080178d0310d08010294a5000b603e7bc004205354000600deb0000606809c000581a5e90031244fd6c00382151c4009a080112d003df8801a0802441000b5480ee0801a7d008a18818c08007130039608104091256d0000388058251058002608003df01007c803008013df00304c800a54c708001e533afc0002080041b078b1880ca08001a50105e4800c08007e10250a4817604d570003403ed7800260c3e840024057df4006c8583a400be0802a6b05b50080b647e33c04fc08038c90247d481200c7a7c007a0800557008188803a7ecb04000c0800419004ac480a40fb80c00300800029080015bb42b65400608016d9000b3880a208d52c003a,
  0x809947000a048006153da000180801c551e10f0800a080fa6d000714808437b564003c0800e9511688c801830b8140038080038f023cd48010053a84000e08003a9019f4080103418e000a8080092f08009e3001891023608002090126f4814419da2c00040b22e40006080023900da28804a02088400580800e2118ab3c803609e9b9f0000188012079884005a034140005a08284ef000324801e080050bc2ef50804e08004693bb5b4802a08005cf0031e0805a080059fd3b6e48030a4298c010e080139f00429082e8a1a7e0001a08007d36a354c8066094d63500002080580804ed70011d080da08000c708002a508c84d0006070cd00004080006d02182880060800be90068f48062063968004c0c0900003c061f38002c1ee410000c0800683046648804e03e554008e283fe0044a08008cb03e64c80149bee1c003408bc66b00002480ce0818827001ae0800c080d73f0002688012,
  0x186ba0005a0843363000144801405bce4001006723c001e01a0b8000e84a474001e080f743000170802e080435700056480080800b030aa894804608000c111e9388006085d6590000e4805a02da3800120802acd0006fc80080421e400540818d3d0001ac8024080013701688c80a04a676c00480938040012080bb970012c0801e0823a2f00021c820c080e1f7000d94820e082b7cf0000f08446b3a9f4004e0893451000038816e0800c9100734c80180800335005554801c0800cf101926c802a0617d000060c44f4000e0819ad50018688010089f25d0000488042044e8c00320857600030080037300f40080100fb160004808001bb1347f080124984d400420838d95000108805a05859c00140c1d2400768245e000021fc87400120b28ea700000880c623846c003a08006791b92b8814ca023a004c22aee04000a02eed8000e,
  0x580400006080033d38624c8034569ed4002a080035f072738804e405ec4000208004cf01c7d8807208a6df9000094814403125c006a08005cb00892880027380d4000c080013d93f2b480468ad290008a0800989005ab4801e35e26000360801faf14745c8014d706fc004208010f100e6c8800a0fb3c400d2080d7d100177080bc088118007ebbddf405ec0d0fd400080802a01014c9c805e08002bd5606b8804208003e502889c801a0c6c8000a0c405c000300800a7b6850e081404297a0001e056f3c001005ae7c002c0806ebf00022c804c087a759000114801e0801fb5070ab880481e5a7800120a88d3700000c800c1689240014185b3c00160804705009ac8801408006d908007d3002b91004e08236e100042480700800b5705a144804808c9d4900006c820c9a49740400085e6ab0000fc807a73e14802b80f476800a20800f530393948052,
  0x801279028af480080800061028144800a0800373047628800649bf84003c58dc1c000c0801bd901e21c80260ae190008803cc0000fe35994400b80800d015f063482901d982401ec08000ad080010f03d48d025005d39c00080800c8900139c80300203bc0022021108001259ba64001e080a279003318800e0b290401141205d40036366e4800b808048e5002ef88020069938004608002e3013b3c800201ed28003001b32800220802ea30018848026279118006407d040001408450d100036880700801ad51a638880325cbc9c000a0803d0d0027c08096073ac400140801459000b2484140955c4b00003483a208013d50a07008004080d7ad003a38805032e19800820802309006e4c8038080083f0130fc804010f944002402ff340078b7803400200806b27007b5c800a080050b2f4108819e08199a500015c80420838a47000168802c,
  0x8035dd00862880b608171bb0005a48468080027701d74c80700812b570006e48014080118d01267c800a0829519000060803608014750afefc80060809985001008805a08013f304f5fc801a0801237006b80806c0800241037bf880408697180056020354020408000b360527c80061b8ca8001c0801319000ed080de05ab7c00c05fb2cc000633fe580042429f54003c0803437010f74803c080063d006cb480380b7f5c0078080be9f006fa4807677881800200800a2100f1b8803a0809e230082d4808c3d3d24005207c128002a08001c90092ac814608005bf013988823e080085d0068348182be3d98000605258c007204b2d8002a081800d00274c83720802d61000dd0819208076b7004fac802e29ed700096080c919002184805008011d10b32cc80162aacf800240fe0d0000c08002dd02b54880020800827002204802a0809d01003100805e19019400486a064400cc,
  0x5d6a5000120800dfd004b5480620df138005e0800a3d60ec048006080230b00d980800c0800805039888800845198800180468f800d61a6ed4004208001330e89988006c5b9bc0086080001d0d2ee08010a8b4c0006609831c001208012b904227080f82167a0002e0b874c004e4a6bf8007a02b12c0294080e327000a048058185c6405f60a0b500040d139d00030080bc33001b308008b4cdc00018080090700cdd0801603dc14000627d788001808032f305cce8801808030a3001548801a08058f901c8dc805e0800ceb1b7e78805a287784002c088f640030544bc400a00803445062a0c80660800cb507bdb0802656a7ac00180800823025e14802208259ff000d50800208352ab0001cc814a080006702a96880de71dbd4003a0804ab1001068800e08212a10000c480461cf26001500804a03001a40803c01b5580048,
  0x801c4b0052088050689f48003a07c884000609536a7000018801a08001eb00bcfc8160082b8550001bc8174129dec02ca05ec0802cc080236301b5f0803a02c3dc0002638d58001c0802b3300f36080140827b1100033880162f57dc001a125228001211d6ac002a21c4600004080e6ab000108807403c9100058043380059a08000ef080010d0220d5000806f5cc004e279be0003c03ba28001608002ef148ee480022c70380012080008309cff4800411e5840038080044502911c805808000e32533748020ae6424006c2697a40006082bba3000068801c0860c2300009080d40800833136688804e3dc03c00063bc200001623402400b408696d900003c800e1d5eb0009c170c780084080049d185db0872c7b91b80004252b10004208084cd000dbc800c08018b300bd248044045c5c001e14cef00010,
  0x800905009fc0804a064d1400100800251431db4806811627c00160dfc50004808002dd0c6d8080140814615000298801608003df02822480126316980006208c5c003c0800fa104feb480de0803277075fa880ae080161902fff481f23fedd803a4a6cc4000060cf38c01e0a0bcac000a8840a0008008005a7012fa0803c0803d850011c8800c080ac450090b0804002c2b0000e1696b4001e080955d0001e88010b0b3f8015008007bb043788807208013c30034748018081320500015c8056080052f062ff88004080204d0d491080842000005a9e2e880265212ac01120820d110001f882cc020720000a085bf3f0001ec80200803b8900c97c801808003cb01820c8058085407d000204806ca5380402421369d000781b5c20011e0805a1f0008048038080016f020fe4800c8f108c008a1756d801c012ee98000203b704003696d9b80010,
  0x8023330247108288d804a0004001c260003801dfb000541d1b08001808021e90018988022032fac001a8354e000340383880020b0ca38003a0800dcd09144c80126875a0009608002bd014034801a0802af100094080100801ddb14d2a08036080296500a5e4811c080146f001f9c804c0814a1d000c5480244fb474008408174e5002ab4802a,
]

theorem S0 : RSFrame.seg 52999757000000 52999757998172 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500510410004114500555040114115450515510015510504155455515551514514515555515514545514554551554410515555555555555555555555555555555555555555515555555555555555415555555550555555555555555551551555555555555555555555555555555515555555555555555550455515555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999756991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52999757000000 52999758000000 52999757998172 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500510410004114500555040114115450515510015510504155455515551514514515555515514545514554551554410515555555555555555555555555555555555555555515555555555555555415555555550555555555555555551551555555555555555555555555555555515555555555555555550455515555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999757 * 1000000 ≤ n → n < 52999758 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999757000000 52999756991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999757 <= b) (hhi : b < 52999758) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999757 52999758 RSData.cov b hb hlo hhi
