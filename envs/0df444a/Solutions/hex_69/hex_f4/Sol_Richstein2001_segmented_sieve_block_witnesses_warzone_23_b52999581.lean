-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999581
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:23:33.205298+00:00
-- url     : https://prove2.me/submissions/29efd54b-a4db-47e4-8e69-135ae0340445

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999581. Every even n in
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
  0xbec1400008080010770111080283908a00012080172701d604806608004c132541080da020f84002208006fd00a24880420800a39012e048002080637f0216b0800c08051f5004e0880820814d550000e4801a05f7e000060230840006099728007208005d10e0324800a24b190001e20be0c00a811940c04e2422440001c088f72b00007884680801421022e78804a0805c2900eb4c8030080017b0100cc800432007c001208033470006d88062081a24000a08001eb01be40808a08006f1002fac800c255d8c004a5a5480001803f6d000220800a9f498eac8012080247d04ed688062368a5c0016d18d280026475b2c0010080065b027cfc800e08027b300637080de0d9b3400221ebd90007208001f725755c802408011fb066e94801e036eb8001808033a10505088002080b81900975480160800407003738804e0812037000b7c80140800e17004a749636,
  0x800ce501b31880380800035080007f66a559000c04fc10006427880800ce080fd6f000e14801008000b51c8fe4804e08001af080065300f151009e0808fb900085c805808037f303a38c8018080a9eb000d1480140801a21020e0c8010080dd8900033c80860af7c0004608002f90070d480380d8e84061843e64c01b008006f107321c80820801e1700915080f83d6cc000c4082864300028880420822b5900030c80140818d9d000ab4804608008e1ab1800805c084d569000068808a080c71900305c8064119ff4002a08012b90500b880066b6664001a048cb8001c0a2d200008064ff000221d028c000870d90c0010523674000c6dce3c00960800425355188801408005cb011b70801c08004430bc35880242fa810007805cdc00006080401b001734801208007556982b080722fbbcc00800800fad006bbc808e082543f0010b0803c0be5480200080204d00081882e29165d4000a,
  0x105d080014286250006408006550024d88014080094308ba20802203228c002a08015c1006e28820c081d1310000b0815409eb0802e2287c94027c11f51400de080001f2b24b08018080ea8500336080801209e00012084c0f1000154801c2212d4000e0800a1f002128802408032f90103a0804676413c0020080b8d5002b348076120a680014240100003c080021d02a51880367596f4002a08066290002d88004080008b03aa40c0a20c9d74004815bcac007450d464002a08017d5023410802a086ee4002a2f0d9800280824389000138802606b884003c0839db700031c812008001c9137aa483e2107c1000120cdc1400ba0823f8007a0878bb900008c8072080011923518083ca087e94003c080c6130024248042080006772bcd0804e9d38240036080059504372880140802dc7003dc0800a0b640c00026a91780028,
  0x80029508002c5014ac900406fdae8002408080c9001ef08026053f3c00a605d6a80060032c580050a699d800040810dc50008d0808c0816ba9002a288064080130d018f308012310ee4002408001b129d534801ece5b48006e8442940010080e7530018cc80060821bb30001e0811a08056ff0005ac805c081690f0007fc8162494a5002c8080aa8300a6e080120801a510087e48006080056506483080149d80b8000a081863d001404800e080501b02cf08814208091f3000b7c811698837800100807b1900049880360db054002002d0dc02c8080268100207c81e844230c00220801df90116288056103b8c001208020e7004c788006080552b000b9c8004112104001808004092fdabc8066080017f08001eb0d0d29001a080082101b274800c080013301675c806608008590023c08046080329f00165c80620a1ad000281d00a000085db33000b408017e1016058803a2c26d4007e,
  0xd4e800024080a0df001758800e082b295000a1c800a0ce7a8000c08002a512b0108026080368b00187c803c08024f50135dc80180a91bc003a08298cd00016881e0080155f00f16881a60801223000ddc81e6da3c5000181c2b80010c08017410027d8816a1a9b9c010208245750005f0801e051464006408235c7000384806608000351203c080260800199017a5c80b408041590015f4802a50226800640800151080028d03105100080829baf000460800c0804bbf022ef880282c78b8009c32c040000608dbd3900006c80a8082101d0003b4805641b358013cc0d5c0009608004c100600c809602fe3800180827cad000eb8823c033f40001e0976d3b000014803608012b30113d8805408bd293000070808202070c001e08032a7015870803c087c5f50000488018c3f19800140e88e00064080156512d968819a08023ad062a1484927d4a400084224df8001c055e000044,
  0x80378d008684806408001a303a1f480fc08075890063fc80ec029a2c000c0813b3d00016480480849c3f00007480284ebb5c00600801a4d1c311c805a0880dbb0000788044598f70007c0803023002688806e09244c00b20a76e80062080232f053b3480e20801ca3004530801208007ed00354c807e0800059b265f0806e08676870001348054087d6402ced1f3d0030e08008538d0d0c810608ada5b000018801a08015b5001edc804820785c002e081c36900172880200800b291ee308801808b8b5b000058801c01c86000440800f4f0014c880584857780018080486d024df8802a031d0400060dc84800440583f0008e07038c00ea08bc15300006081e80800119044e10808a0800869007bd480ae307de002e27b0be4020a5b2e4800640802291001080804208031a9008dcc800808030850005e48040082dd3f000174801e0826725000090802008000a708000f1079f11001c0800f6702d588809c,
  0x96ac002460800ffd2417748058081bc8500023480729e136002041feb8800180f96a8001a02c9a400060802735098d388030bf5228001c08011d7000e10805008006417c763080583ecf40004808002930066308068084afcb000160811208152bf0026c481fa9d3cd801e00800a85003dd880100803299000f788020a9718800580804a4100034880480bcbf8006e08003fd0262348010181194000e4c0ab000f6d3f91c002208001072cf3a0800208049df005c2c80100800a490146f48008080048bac918c807208106730001d8802808000ad138a98801e5fd0e4027e08000e31e898080ae038e4c004e051f58000a08032f303ddac802a05eb6001580801459369470808e0803161004e0c802ab83200002a04c0ec001e08c84bb000030809608649f3000054816412f6c4002278c7f8001e0805ae501c7c4804206f6a800aa0814bff00116c8084,
  0x85725f00009c800208017a5005380803a08013ff0296dc80780806c730034d4806006e214005c0800eef0014148154080071f01d13c808008dbcc00b803e91c0128080402105e9cc80900fe5dc00160543f000620c607c00100e9f04007808016cf00168c8056080015100f83084d2080022358521c801805e6ec0002042cf8001008000590800065033e29000e0e7de400040359c4001804c83c000c081216d0000e4800608083e7000f00800809f4d0007c222fa8002a5bbcfc00ce08001f308003a100e1290256095ed1d000024803202669800342631300078081d3ab000d2080020801ce10067f481864810f000340800e7d003fd8801e0806e75000aec802c092df2100001c801e080428900668880b40806241001ab0800c08ad3e300002880821b5c4c005c080018501f76c80ac6e6ba4006c08005cb0629dc803c1a088c006608025270009188284080648d00a12080f0,
  0x8005770a6fe482f4dbb89400040803f7d001ca480500807079000d1c80e20800b7b00e160803239feec002217fd48000c0326a0001e08015d700ac5c805487d44c0032080b0cb0004a88006080973700245c804e46d63001ba04e92400060802fd10004b08002080040f005bfc80100801f8500ea54800c0800d555aa9ec806208003c73fc010809008007d30c593080be41a114009810d9240144083e33f00065c807e6e2de000b83c4ef000502e591000be08005db012f5480360800b3f0051d8805c080219701f69080100235500030132d50013a3da7f400420a3cb4b0000088018080b7ef001b98809c01cc70022c08000c50a5558812208c70f7000074800608008e10153388070cf9d68015e01cdec0088389cc4003c0800e950724ec804208000d308001cf03ee810024080091dbeeee880e408000b323817081fa0801e4903dc1c80d80fa2bc005a08011d135fbd880ca,
  0x62f54003071a3dc004205cd88000408061cd00b700800643122c00681e00bc00d008000d301467c801223d060000c8469a80012175af4000e0803fe9008cf880160d1db4005657f0d00016083329f00057c810a059350009c08002bd270d4880a8032908000c080023b0141d0806a0761c4001e057e4000544e0d38004e080d6870006e48026080d7db00019081660802c93002fac82fc71812400ca6daec802ae08001df128d4c80b8082b87d0003cc807ea73910003622af7c001808cd969000054800c0af794000201a828005a08039a1004174800a4ed7d0006608224330001148104080ab71001084802202d468003c086b8000020e9e1c001275464800185c31f8002eae1fbc00a4080060d004064802a1468f0003008002e70194f080160800175110fdc80c80807fed0004ac83f0,
  0x80051b181a888012080164f0a4e7480060cf678005a5fac84009c0800241008d6c801406f58c004208005b3004ab08018026780002878c270004a08000950cef8c802e08152a50000c0801a1e92cc002a0800f530031e880dc08039dd00060080bc08d8dff000028807c08001f306fc30808c081bb3b00036880280817eb50011b88044080009508000b53b3421009408009ad21892884228113640084257efc005a080e84f000f28800408005d5003ab0805408007370e82788020767d98000408003d76caf80808c03df88006404c1a000300339c0001a0807897001a6c801e0b58d000365de9bc004608006f700ce2880027f6544010c1a865c000608024410191d080b007ca50000ab1e3f4001a0800d1300773880040800e754b4200802c11be3800280817423001758801808669f50000a8865a028ac402780800251080028300913d005a07fdf000540da7b8001e,
  0x8fcdc005a08034c9002c108084080081504a6b8836e0850f11000334839c0816171000184813276aa70001c080ece90006d8800c08000b564c9e08020039220000c084a3a7000058804c03c870002c07e098000408022e10851d0801e08001b1010b9c80240801183000f548006080007f080008918e701005406b35800441600f000dc080215f000a68801a80d85c01001c2d2c005408003e500dadc802c73b6c4000a0800301006990800283d27400d808015c102411c80460802b7b000a50802008086ef0002508046080069d669aec8062080021d069500803c0800cf10b88088096080065510499c80c64a767005c2080144d0a1d0c809608080cb016320802008756eb000020802e2c955c00321b6520003a08016f901761c802010d3e4003c2151c4003c1e1c34007c02cacc00300800ae70f3ef4803008004630f290480bc081bd79001844800ad0a808005aa972ec0006,
  0x84630300011880340803bcb02a06080d8972c300032080841300049480880f2ebc000e0800101094be0805425efe8000607b39400543151e400120a41a000485b3bb000344f2ee800a8062b980038080277f0051288052674454005c080a1ab00256481a2a6015802e808000e9041c28803c080177700a08080080800515019f90805208030ef07377c808a0800b5704edf8801a320a2c000c0b8114003c07835c016c080110b00414c8056665f30003c080013d07b4a880ae082b021000784801e080036d6c87e080f011d68001da05b214000408003f500795c816e463518002a0809b270075e480200804dc900b074821c08096a7010684813608016690019b08014082aa570004e88028053058007a2bf094000a087617d000030806e0812121003a4c801008003132a248480080802a9d00cfdc804208009a30087208088060270000c09c8e8008a,
  0x1a3f18007603915c00540e142c002404d5bc000808001cf02fc6c80420801e4d0026c8801808002d70905788024080017b32cb60804c418638002a080005315522c807ad1a1400012082247700011c802408000b508002810587a5004c1f9ac403f074d7440104229b7c02760800ec3063ae8809c0bfd700072512ccc00940804adb01208480080801e07010d14800a080003d046800809801a1d000468e0c74001408219130002e48018087b2f300002c80240800fef00a56480221aef20003c08019b10030d8801801d11800f00805fd50002888072400c8c008409d377300000c807408001bb0088548078a2da140058080010f01f854801818887401e03bc8bc05a608000b34fe288803e080ae2b0057448018080398b011adc801c10c3ec002010630c001813fcfc006a0800edb2fd300804408012b500117880300800107054e9880c00802c09011e5880a8,
  0x8087f700e07080300800cb9010ef0803613425c0078400b2400900801a6b0012e480020801273295310850408004630786f880543562a0000c979a7800ee080d9790008c4802404e2c40012092c400012080b4490001a4801e885720004e382cec004208001610138c080ba0f13ec01d40805f33015b6480a2080048b00582080500b11c0003008026b3004ea0800408009f50cf3d8801208c581f00003c807a03d0c000102715600002083c8bf000064800c08116c008429c324001e06c440008217aeac00500800f5302171c80b808041210016a480aa08092b9001c88802e0806899009d1480420804f67018c18857c08005030b1f0082180801d870041f0801604f7340008915a3c00360801ce11034f8802e08010a50ce34c8050080064101381c800a0819727000d98803e2f54840058081cbc7000d5c800c3f728400c808002e308d0ec8006216b980018,
  0x8195d100012c803008020e7000c9c80780800f31058914803c08ced400ce093e29500001082080808b13001ce082b808015c5021b10808c043918000a080031d033edc809e08043f9032fa88004888a800044080028125bea880ac080043f5baca080260806c5b0011bc801e080116f005ac8801808000a704b838805e080374f02060480360805e85002340806e0800e8700f454809c7d441c00720219c8000c0800191024610803023b0d000060801e6d017d4480100800b99144a44802408002ab010914803c0800a8b11790c8026083383f00030880060559ac0030080a55b009ee48066080096b00292082800845563000060826c1027e8001c2c0670003808002ef1422a0804208000fb77bf04801804d7bc03fc0800e8f066014800608795730001a8804656a7a4004205593800204b49280010080079f24b9e8806808067c1007588804e082eff10001cc801e080006b02dcd080040800a9702563880060802db500de6c8066,
  0x2f97840266080387100243880120800c91049ec4802a08000679823008076093ef7300000c801a08021dd002b60802208002511b180c800c0a96a400ae0826c93000228810408003fbb9ed6081560800097080082302680540be4ea908013406aab0000408c0580042436dac001a9f88d00058093420001a0200a4007c0829b07000c3c80f25d8ff000c6a9042c013c080003b080021d07224d00b608021c102512081740b7b48000a1aa7bc000c08071fb00285c804205f208005408011f501f1a080bc08033a10005d882b24bdd44002807c5840030084522d0000b4802a080375d00e280806208000c108002a5030e45003c06b6d4000a0802dc704d4908020021ef000760805e1b00567c80141f15e4007c89a09c004208009f7026160806e0824c170005b481980356e4020e0803dcf005358800e1032bc008e423600002a081bd6f0000e480200804d270005e4804c,
  0xde35004c608096c10002ac804e08004e108004fd00c829000e080c4f700016c80120e9ed80060081a2eb0002188010a7a3d800860a1bac002a4e1768001e08002330f26fc802810d40c001e08001b7c876c0802611464c001e03abc8001005767801d4079050001a41702c0016c050d00108080042708005ab0081010054084b88004a080d4e3000e8c8046dc98480044be55f001ba0991e4500000c837a08028f701c0a8800608422690000ac800c080a7290059ec802208003771018e08006466d4c005408001b703c8c480180815bfb0010448296091566300005082200800071080008b63e0d10026224dac00700e688c004a080f9cd002290800608108230015ec80220800053080010d059b81000609f234100000c802c0d1d4c00400805b3d01707c803e98336000ae085b2cd0001fc8054080045d208d44801c0800139080028701e21d005c0800d875f426c812a241a5800900800a6700367880ba,
  0x29c98006c08003cb157300802e14fb44001208000a30a5d80802a67eb1c00242540f400480803ebd04809c805c080188f00b56c800a908c2800269a88fc0016080033704a610800639ab840026601df8010001ef180074214d500028080076139eb80813a080189b00be9c802e3286b000120800d0100494481940fac84018646391803480800529027a28810208001a5016c2481020800ad90a54c0802e069f84002408046f90376a48026027cb0000c080077301af1880460d81bc0002080028d00adc8802e08013df0f588c800608028510444c0803c0800035080007f052f390024027600002602266c00f403453c015e0661d000101323f000de0801b7f0a5a8c800e3c68a8000a77961c001a081a100004c088f8003608850ff00009c805a080f8630006a8801408003f513228080060820f23000094804004e6fc01e2,
  0x3af48002a082c239000124803408006f13287ac8072080d117000cd880020800e6b212654801c3fd434000c08003df25dd84801808004b112756c80062e9578003e0862afd0001e4800a3bdd38002a27e85c008a054a50007812f1e0033201cdcc0030cf607c049c0800b9b9d7a6c802a89e3b0003e084c140012073ff0000a0624e40030ab22a400560808be10019d0800a03b5a40030053634002a0513a8001e080033da8e84480140f709c006a081003f0000f0805c08002ef006cf8805215ea6c00300bea4c001208009850e01f0808c08008bf003a488018080008b0408888024080007f114c20804e080092b01b41c807c080610f000bdc80c016941c018e0804f8101a1108660080163305c8308024098519500002880040809985010620801812b43000200804e95023870802251e364006c278bbc005a049c200044,
  0x8009850029a8801045e478000c3575a0005408004a3006258801e0c6d440006083334f0004b0802a2ba48400781fa244002a08150b90013688008082017900170880461d9cc4001240c158005c080156500412080a8080be79001f9080162cca24007a08202370000708064020fb804320853eeb00006c8266080b52d0080f8801608000a7015a4480180802eb101fd9480061c0350006c0839abb000048804802a7c8003248454c0004080235300192c802c0846a40024080153d0116e48022080322903b4788008029a68005a09c2fc00540c046810000048024048ddc0046038a1800144fa830004809090ab000020801c0800617005b68802a041bd4002a42e4000248632ed001a808004e10035a0812e08006c5238a24830c0f1f6c0198080be5b0004cc80300802abb0038cc806c3c54bc004608003a149ae9880180815e390001988008,
  0x8008e9009b64813a0800061080008b050d89003aba6c3c0008080058f01061c804608006114783f882b408aa0006100801aff0109e08030042d8000804e5980003a087536b000174805038645c0004082e043000354800808001bb01930c80128068100054080a2f70007d88028c52ed8007e080038b03c42c802408075fb001494802408014710103ec80140832d4f0005148012080146f009220800a78e4240032080ea110013188046c10734000e080025106ebc0800a19b92400205198ec005e0800bf5010530801e023c7c000c01b95400120800905185b6880180801cf302605881160802eeb0004c4804004865400365ce050001e4dfd24001a0d1e000060080cf61000140807813579001020809f3b00135480de2f91d006fc0804f63011908805a06af1c0024bf876c0012080033502ee88800c101b600012922334002ab10fe800a8,
  0x82993b000d5c80684e07fc00061dd5f803ae4e5104005a10a8b8005808017cb03b088800208099530001fc80940800581083784800e100004f1030c080e44442480010031698012c080042519290080ba08103630002f480900803c0d0007748108da7c3c005c80cb840046080013d08003f500bfe9003008272a700010880200f44a80022095c1c0024087f177000024806e08009e3003cb08010cc6c300014113d98002a071fec021c7a23c4018608065fb0013d0826412beb800b204f764006c07b2dc002a080142f0028f88150478098000e01bde40114183b440018092aedd0000448006080df4b0009f880100802881008b08800608000ad015c0c80b408001d3153a74804e06c8e80024080217d02f4c0806001f680006202545c004c0940a4001208001eb080021d0a0801001a081623700011c80060fd3c0004e08064490002b4801c,
  0x6f5998001e35e34c00f608001d314da00802a0823623000f8c8016080006d2da68080020809cc100228480100800b15bafc0c819e0803f7d0044a0810844aff004080802beb00b40080200802f27030bc0804889c21000360801f91000cac801008079c9000714804a022550002a9331cc006c080bc23000614800c13e7dc00660268000030080468d0091a0800a0ba4140050040844000403d944002cbf95f40016080009d2932e08048080003b0471f0816e029604000c080002508000d3389eed0062082e2470003b880060f7e34004c080144500102c8120084d00f00006c837a0889c000b80c8f70023c39edb800069bc6fc0004080041b007f8c8008081196f0004dc804e680df8007c080353b01c1a0802c08095b70003c8812c4fb8b0006a3df8fc00140800259063304803a08043f1022080803008001e7befe60802ac09744001e080085d0a281081b6,
  0x80a8c1000724839601b350001808005a70078208004080766f008a78802a01e744000e079e980076080010f14c394808407ee040006080028d724908800c0800af3005c7080440800283013c1881a20800e87094c7480fe08025ab0320d880c073ea780078080077903c148801c0800b2900162081400ad7e0002a080417b00d364801c0803c01001b9c804801a36400800817371000bfc800c078ac4007ed4ec70000a51831c002c024d3c000a09ae30004eda6c4c00380c96d4000a4eff3000cc14c868004e123b1c006c085194d00024c802c0674d4002e08003f521a9b0803e08de04300001484600800a6f034b0c801e05fc5800c0209e6800061434fc00740800da302995c8060023d34009a080629f000630800e08014d500292480a605d768015c080c499000e7081927bec64003c06a40400068370480020,
  0x2efbf8007639af2c00b0080033b1fd924809a08986bf0000a8800e0800f172913a4800c01a894007208000ef080013d075e81006008572f3000040802823f7f000a80800313080049d00e8e100b6024e5c0120081ec550003dc800a0800107013860800c30853800780801ec1015528800608cfddb00003c800c09b93400660a9d880012080b11f002694801e09e57d1000018808c085c2ff000170804c0807e2b002f2881626702240074080015d0164bc81a802f2bc005608009d9015fb0810e4f0064035e036fd800140801381004f1080360812491003694800a0800a210b055080260801003003c7480284b2d6c00d41a7cc4012c0800af10111ec803a0801c450538208044086bc690000288004ace390001a080157d000dac802897cfd4008008000670654d480b408062d70033948066085b4f90000c88004080025772b8b08090080001f080011b0c663100720802c1703a80c80300233340174080319901bbdc8104,
  0x2fea880134080163928aae080a608003b908005bf009d5d001808090400120800035048a808032abc2b4002a18d79800940800c770014a081ee57c34c038208000a708002c504aac1001a025a840046027900003208a2e69000074801002217c000808000ad1aa6ec8034080403f00188480121e61e00002080013301fc04801008002e705c01c80080808b13005b84809a17f4480074080396b011830804608c73f100009c80560c54380022037fd400b001e97c021a08001f70e5c80824c0800d2b02d3488170080c71b000b98819c080019908002cf00a05101e00827d0000e10dfd4002208003df454e9080380807fcd005440806ac425340002080274d0035d8805a3464a4004e0800035093b48801603702c004402060c001698ffb800800812407000e38805a08425710000dc803406711c001e081eebd000de0806c08003a902dbb880806113d802f808001191e7d888200,
  0x801727000c60805408019811953d8804e08007c305c97c80204cdf6c005a02f9f80030080066507965880dc7e7890038c080035b004d98800a080e6cb006ffc800608032a70075d8803809297800222a762c001408225890000ec8004081aa2f000444802c080007103a27c8058afb054018808009d9445184805a7c6778024005b9d800223579cc007a0801a2f002c9081264314d40004084496b00008480420800137080026b0568f900200487d8008208002691581b4804e46a2980018335958000638f36400780809ba10006e4807401d50c006a02ed100140724ed000d617bc8c001a21da90003a0801f0f00e8a480aa23baf801ba8ef74c00da080021d007b8081e4bdb598003e94b9f400302f058400160806a690066f08068bf83a0000a0a841bb00000c805c080010d0102ac803a65b7a000b608e66a100001480d6,
  0x84aecc00020800b030dd2b8817208002a501b84c800608377570001c8800c0800ab500e970802c458ca8007e136d5c0040080b819002b7480141f738c005a0880fab00004081c00f6840025a0801aad20753c807c1e9b1c00420800a612fb7d080ec01a108021cabe00000dc0803853002418801203489c0002080083f004f6080460ccf24006c172824000217c16800dc27c900004408bef8007e777ddc00360810f37000110801e08337870000d48022074f700050080006ddded5080100800119013d10807e08152b70003548036080518902eb788018047b6800ce08002510f775c821c08003130a3c8480ba0803e0f00a750814a032ffc02c208011c50036d8804e1677e4009803ed1400400a6c7a700000c8026081186d0001c0800a01a4e400120800b5d00e268803020e8180036ccbe4400422aee380098081686d0000c88094,
  0x83989f0000488006080789500a95c801a08001af08005f30101c90286080059f1ac034805c080522701f844804c069204009617d870000c0f6018002c080267b0462a0806c0c968800240c62c00028182a30002a0ff5dc00440802b310007fc802a134fc000043398880044521410001224b684001c052e0c000602d798005a080013d14d5c4805432916c00e0080058f12b78c804813d26400060803865001130821a0801517008094818208031c70088788030052478008a080032b004a2480c06e659c0082043920000c552a98000608008adb05f2c802a0800f5b02ffb881920808351008ae481401cba7c00420801e490aba40801208079250018d4800418ee14001a0804d8d03466080827b4854000c089b90f00003c80da08195e9000fb081600805d4100069080e6140014003c7456e40054080023361486480125471c001a2,
  0x801051004c20803e08017e1104884801c0950b4100000c800c08102830050dc800215b3b0004208069c101510c80e209f5b800440800119021140806a26175c002a9e7f78003203415c000c0800ec359ef6c80ac081924700093c80d201c56000620801583000dc480460e7510001202c0c4001402b4bc001e080b8670001b8801894c658006c080013908001af01afc10172082154700072c823c08041ab00112c82da0803ca70016b0807e28fadc00d4063424013e0811147000af08046080015d389ba480180800edb00273c80120800611003330813ebc226c00500358cc008436733c001c58e33c001e05b4280020080028d020ab8802a0801421003cac805408001d32876448006080019900caf0805808101330002a08038080ae4d0003108018511100000a36e7840044082475d000ba4807811aea4003a1737000066080010f052a9481b0080086917b2fc83de,
  0x802c17036aac801e20e6b800604337f800de324a0c03ea187328001c080503f001ec0803e080591b00046480220a0e0000320344e400b8080091d00d98c8102197418007a08006d93505f480280801a7b0117e480300800455515f7c80620800edb009dc0817e172bcc004e059508001414b00000100801ef70d48e080360804b8500033c80060801c4b02bba8809605688c001a2f3bb8000a0976bc0014080015162e0e48004080114501887c804e080c6a9000648802a01fe240026082ec6f000338802e080080f02eefc803c0800d3d00c72c805a7bab00002a17d39c006c080021d00d4c4801e080074f078a68801a0819cdb000634800a136350007e0802b13000f3c8066a173d8000c02e05000540800d1f0d79e880900801f390ac9c8800204343c007e080016108002090368f9000a0804a030062ac83e6080010f0c25e882c8050898000c8610600060,
  0xb3724000208011d1045fa0810208148990001b48030777734002a207818019c080010f010e3081640822fe50011a88354461f80004c0808759003828808c02a9b0000605a1dc00e40801f0d00447481e0077ddc010e080201d0012a080580800017080003b41c0d1400e083d0c30000c48028080009d0d1cdc801a083988f000050801608122750008648030b2d34c00660ac248008408029e30152d08018080051b0351c0809c0803b5f004ab8808008020e30db9b8808851163800241cc290003228a20c0094080b68300084c8078074124030e02937800220800b2d003edc807a07efe00012272c9c004c0800313012f54804a1c54f0005e08004431db92c839e0807a7d0002c880dc08000a301a160800608018eb0116c4807403901c001c0800af16285e480020834b550007308070081bbef0018908012080085f0124448036080016f0e9f408122080c3c700947c8030027a34000c,
  0x47f9800e408002930167f080ca01e1bc00ae310c2004380ad37003a808000b3021d20800604ade4000e045d78001808005db0382588042080095567085c804e021178002e08016251f57a480b60800655011c6080302be7c0000c08004251c00e880180800a3902f048801028a3e8001e04275c0002c027280012940c6400340805b790203c48012085d9a100007880145594c000902697e0002408175490001188036b35a5c00d03a134c00260804f07001b80803c023ed8003c08056ad000f50862a084c777000034809a81f7980084c6a8000012080016700c99c803c080031d1634dc804e080001725c6c8c08c08de500018080c4bb000380801c62c748003c08000e508001cd0171910006080119b04cbb4800e754088003c7330d0002a0d57e4002e0802e3f00078080680803d2d0003d0800408019791f8738807e082754500039c80e4,
  0x800397005e68801e7bf72c006033329402ea080244d000f8880e40802ec1008b7081f035019000c00800049040290800c0800e2f0015d8800c0800dd324b4c080180801597010710804808000350aaa008066080079f04eec4801a032b00000a08017e100a1ac803e4873300036080d1b10003c48046080081500361880f0080022d0b2158805a080773500153c800608018a7037668800c08008e103e040801a0c02e1b000004800408005958e239c8038080694f0042bc80a20873bbb00005081620809cd700016c802e080008b0cc15080aa08035b700150482ec42885c001a0668900012610c340198080089f0150f48130080395b00080481ac0c1e985000004807e080e0170026688090115b28002a081acad00210480460802cad0742c8802408001750800233016801002a0b5bcc006c031efc000e080079f08c968800a08515530002c48030080115f07976480240a355400240265a4001a02eb80001e09875f10000148036,
  0x992f830000248012212238002608008e900337c80287059cc0012080009d1c6368808611e844002a08005ad036ab8807e08214a90008848016080102b003b4080300801a2f0e42a0803602e65c00300833d3900035480320521f000a00ee710014c11c4b800d8080bafd005d98805a1e7a6c0022096008b000030804208140210003fc802a080f7bb000228818e0805f6500125c81ea0800fd1000f788026b6df7400480804a41013114801804834c0004079b54001e224da8005c4aea200112a39e9c009201d5d8008221e10c00200815c190006dc8016080d1ff0083e8809203adcc00fc52957402fa36bf08001e093776500001c80a808001990777c48046028b00002a082f5550005948014080008302f9ec80125c28200058080018d0aa370802008fe429000010807008ebfe700003080540820bf1000408801a0c347c008202211000e4,
  0x777b4c0012195690002021d3f0001002c430001408155290020688010087af8006e96e4dc006404dcdc00068cc05800200803e3305d4d8802e08073ab000e0480c269ed68000a08022db0646d4808008051a30006f480040803d75006204802408013ed2929bc800209360b1000010801008078dd000750801808000c708002b305304100f8080166d004970800a02d5dc066c08043eb0035dc80600471e4002a01adf0003001d3d0001e080057700486c8014d4cfec005a828e0800163be53c003e02e0d0001c0894ffd00001880620375dc007008000e501140c80b417b2b4001a0800265017af8802e0801231002a9c808608bdf0007208031c302140c812c08601ff0000bc8268080999500eff480d4080116f00e95c801208011f5027bf8801e0810ab700052c800608008dd0a8470836008387fb000070806008003df06589080065359e40022084606f000360805a,
  0x6119c01c6080004909078080cc0a0cc8000c0800503006b10801a1ee86c001e08000df080013901036100344bdf080074091ffcf00001080460362dc008608000ef599f38801c0c60c000360812e230020f48012080055d0129f0802ab277cc00360800eb90020108074080096b042c888024080018d010540808207a88c015e08016d31f7200822e62164c01362120b8000e0802d4304ea94802e6dcbc00060080085324a200801e022854001868415c00b6080385f03ab8880661ac3fc00520945315000018808c0806ceb000e20824008213290006e080840865917000058803031f49800401086180030080164f1cc8d8801208014d502dfb480b601f3180094080139d0041a0800c06a878006628a934003c080dc51001b5480960829d4d0002b8829039cd5800d208000fb080017f1a011d007c08006ad003b1c803006231c002a0606480080374c08000a,
  0x498e4c00120801607000ff0801808beb5300006080240800107519348802a026664003099f534000e0806ee30131188022080082121c9cc803808020ed0148c4803065b654004e0800853991da880342a0bd000022e3ef4007c7325c40002080dfd50005f0801208065b9025234800a07abf8036654402c00b6021d40005e6d72ec001a0800a3908ed50801267160c003403726c01745d06cc010208012371d53f881ec080044fc139808030080008308001cd0702610020062560007802ee700030c85cd0002273b12c001e08000610814b080323b3cfc00360800bb7001ac0802a6f762400180802a650208e480a808983b100005c805ad2f478046c08278db00006080060800bdd075d8c809608000d308001b7048829002c0af5b0002e080f5b70015cc803e05f9a8006a0802d1d000edc800c08042530012fc80120801ba70023b880380800c070012b88276,
  0x8004552f9d0c801a038a1000220800a1f33012c80060803a7900f7e0802c08019ab00f068800a8dda34002008105a1000c94806c0f23fc004208007cd0778b8804e08000b30319f4801001bda4000ccb055c0048242a3c0002a9e9b000300800fef006d90856a080850900184480c0081912d00058c805a08006170c9ec8821c08051f50005f081080800c9d002a40804608000e9080044f0361bd000e08007db003c6880060c8fe40042080230b0077d8800a080341b003bc4806208013f9004a90802e0804273000c848090080b2c700114c801e0809355000228800227185c003405a9cc0012d16c58003c1f79d00008059ae000100564c00054080004f0bd5e8802a08001d30b80ec8030080074b5fbc8c80180828fed0000e4804e08004eb1d995887c8080007f08000bf36ca0900f8080051500386880640c0030002001bbb0001e0801fd300090480960f056800660818289001a44807e5e0f600016,
  0x808db501159880b61eac2400a6081e5b1001860807208000e5013b54809e3256c001680c48500064302ec8023a08007552349cc80200661c4000a080045509b520801a080026900bfa4807672b94000aa01f6ac03163723c000ea021ccc0008080055d01ff5480a001ebf4004a08004d505a538802e0387fc003608085b7001bc0808a080051100bf1c8014023f5c004e0eac68001208091ed01118c810608009071a9d4883d808023ad026ec8803c0800329080037301401100140618f800ae067b44001e08010932f8c7080186b16a0005a08114c000a50329800b60800e6b00519482760bba0000960f873400941f632c002608005bf2a81e0802a080322909322c80100848a3d0002348018081045d00510c80d81dfacc00a457a87c00e2082bc7f000600808608080e10023d482442ebccc01a4080201b020c7c8002080391d0011e0805e,
  0x80259d000ca4813602532004140800e091b5ec880020cc8cc0028080095f012aec809c02565c00441d9654000601c1c8002e080da7100030c80020b32249000008801c0201c001ec56d28802307438d80030669658000a26e38c00320afcd0005a037e4c002a080147500b488803408174bb0006c0801408077050001e88022080010190600c8042054810001223ee3c00b008005290061cc846c0818a310006cc80960800f07007878802009d65d3000008806408005931b57c0811001e2600004080044306559880020800821076e44803c35a0ac0012031558006608035ef013a74801e2c9a70001e08093f7000d0c80300803a870011b4805e080227f086b08818c19560000863290b4001608003f50048188056080298701723c80120804613000628800c1a1da00016023e2c00320800a850ba1f0807008036ad0012908032091f94003a,
  0x24c61800a808005270c0d988006329a540014080745d00d10c802208000b504b1b08006391614007e08008c3002ec880080801cf90022b8803c08304430000e0801c080521b006c4880f8486d28004208069f7000cdc82ca03662001f80800cb50cc6b083780800283094ac080a2027944004c0800a97028b6c8020080727f00053c812008004451bfab4800a05aab00018080cf3b002fa080486368d0000608077b9003da480300a368c001a08010390011f0801e081f1bf000074801c04134c000c277ddc0080080149f0030948028ab3d2c00120800da3006810801e0d418400300dec84001ea371d8003c0801b9d01542080980800137494d5080ac0e8098007a08269bd0002748058080010f1b41ac802a08000530533a0804a23bd0c008808019a90134f4809e1b9340000a0882e4003208006a100e3488082080018d02331c810a08007c3dbf0d08070080025f0226508062,
  0x9db83700000c804208004cf431820802a083cec5000474811c0641fc01200809f05000fec805a01b5e0001008000a7821580806e1742a4000403219c001e06dda0001e0800d3d046be48008080227f013f9c807c080458f02a5dc832608020fb0046f08202080239506ee2c82c608008cb00904080060800b8902a814805e0988f2700001880380809301001ce880540d68e0001005a3c000020bfdfaf00000480280d1f04000608000b506042080420ab6b400c625f6b000140804541001a4880240847a000105c40c00176bce5ac007c08002e304fb6c801e0800b8d0020a0806e0a66f4001c080003d22c464801808834400ea197958015e08a2e4066a080008908000c520bae901ec0ece2000028cdc2c001e6d94e0000408002f958609880141750100010080010f015e70800e0916eeb00001c8090055ad4001608026ad012dc8800808007f70096588070,
  0x1e92c001c042b94002a1b276000d2cd2f9c01a005e0e4018c0819ba300137c8114272f54008208000a3156648802a0802ae3010e54800608017330023b880721661dc001a0803d9700248080f007b0a0002ead871c000e031418000408599ab000060800c02a0d8002408000b5080010d0e7cc1001215d62c035431365c00500c568400661235c8001c0803437000690805a0800e7d00191480260800b03001c9080540c5d98000a08003a15054f480b405a204007ab435d802ec08007c301c32081166b2a9c000408000fb14a0848056080013d01978080480618b0001008296a70005d08032113a1c002208051070145688060afc938000c08220450002d08062080504500092c8048043abc04087fcd74018c0ad3bc000a08006bb2e1f40802a02c31c00bc08016af0055cc80520fc2100008203240014e,
  0x34bc18004804b43801020801a890089ac83ae0801d4b0018d88192499a4c004e02a73800260802ec100c6ec80481f3f4c00541ef3940054310094007c0214ec000808018ad0144ec802205b6b000861702cc000608022e50018088078134768003a0ac967b00000c801a10d680005207883400028451b80030080020b00a8e8806c265760001808059db0002b080f0080578900049080240800bfb002ba880240800463418900802259af8400560800cfb001490801808f5a0004608000f108005ab012dd5011aa0c26000c205159c000a01ffc8027c08000650800083053d9101ac061e28002208713ab00009c801435cc24006438bdf400140808e1f01045c808420efe4005a1da0e00216081290700082c80900801343001c3c8048081313b000164804c0806a7b009eac8012084e0d30000a8814408005cf0045008056cdd60c0054,
  0x8044fb051bcc8048023f2c008808004fd01683c819e05eed80008080097776b6b8853e08003d1016e3c81800800ae710d184800e0800f5333c6a0800a0800b5d0c9f0c80140857a4300013c80426fa2e000d240be84012408001a500fb04802603389800060802d070015bc80100800a99075b348030080609d01aa84802a67e558002008080a5007e3880120801733007ae4806c0fbd7c002a028f2800284a0cb800906e5cc801500b2ea8004e082c9f500008483560800eef0b25e080a80800c95242e30803c0a4d08000ccc6e0000060800cc72fceb48006080023b080025101a1c900ea080df3d000a1c8016080010f06790881265941a4001a080107944b94880300801a23087a58807e080049309da3c802808020fb00d62c80a4366c8c009a0803c85000cc08110079420006a031c2c00200785bc000a0800d0121688880380800e09001f588052289d940018dcd09400ae,
  0x51b420014a14db6c00d802165c014408010a501004c8174387214001c0800119080062f011dcd00020801ead001130801cb0f808001a0800bc32f773c80a0c3afbc00300fe34c0044d7fb54003488a7cc000808000e5080011b0f82dd003a0809b9f0005d0800e306ee40028080188502543480026a46c00010082ccb10001e0808003a9a0002202e0d4020008283790007848346260490021e08610cd000134801e32bca80028470fe80054080064d046620801e02274c000e11fd38001c08679000f215df340046084eb81000060806608024bb00b304810e36db180068c52fa8002a0ce4dc002a0801a87001f00800a08e24830000248026758320002a086c71300002c80160b53e00030051e400074081ea390001d880240c3bb000a803fdc000dc080384700c3a8801a080085d26d8bc8016080004308000e31a40790002,
  0x80004317c0a08050080003d0b20c0800cd8a37800580808fab00043880320adf5c00160801dd700e5c880323fb3ec00fa0813bdf000450802407dad80098d3fbf800520d75d4006c08025f9002184803e08125090018e08390080038f0800407004b81018007388001ce037ec4005a70b07000c60807a6500d474800408167390004a48020c3ff74001008005c9150fcc804e0838e000560800ae759478480be080279d0021d8802408007ed2b3ef08036a5045c00860b22bb50000088016080022d17efbc804808222d30005c480f6030870009608d274f000024801408063b3002294801665d6f0005008001330426d080280800035080009760bee1405a085ffb10000b4804e8bd910000e08068e1000de4801008339710001d4806e0801c2d0243088412080006d03a944814a02aa80003608022ed012e04803c028344000e074a80003408000533d8b28805a050424005c08c51c0006,
  0x54715800362c23d4007808069b5000354803c08421cd00005480a808048f704a03480302a55bc006e08008e1004448801c0800ed5004f20807234b59400740800f5b0034b4802e19ab08003032c3e803980803445036b48803c0803a51002810802808000e901a820803e02fb9c0046082467900097880120801867058dc480660812dc1002298806808016eb2411d8806a0800f4f018da481d64bbdf80058043c98003808006b98f760880960812ec500055480ca083afc10000788050100000d0800047555e3900120808aa3001814801e0460480066080c37f00067c8012052748000408012cd007140801a08005bf2c8bdc800ac969a8001403ffd000280706800138080009d19ce90803008002dd641f1081d606cba40268080156503003c801a08000b5080026905aa0100220800a1f232bb480380801ecb02380c80a2ca961801c208003b900415c80ee0800dd50c898881942a4d80000a8a486c0006,
  0x2df534002009c82400120717b80018080b629007118812c080076d0de23080849106a8017808021d7005d48831a08030ef00187c8012080072761af00804208699c002e081f741001020800e80fb6400542dfe140012894748007613560c0018256434005612b7d000a21ffa540004083abdf000144803c11a5340030080009d757f4483ae080f1fd001d70802602bf3c00120845d01000280807008001850332a0804e2fd4ec00120803feb0007e0800665a3e4006c080043f01536c807802fb7401fa58d0d800ae0806367010de48198092e8bd000014800a080003d135d088032080018d35b9848016499038000c08001990096908060080001f0c61b0807a080038b00d3b4816808d3e6b000074802a0b0c180046080251301d10c81d608627ef0001c0803c080067f031d788144080017b0477408090033b200082080029579742480061a3610000c,
  0x9f228000420261fc00020800139011a08801601ee0400d801f74c003808dca1d00005c807c0801b65013df4801808005cf02e71c80240800dff007584807809096c002cac9934003408085cd0030b4805006973c01fc08004fd046fd481c21c4b5001e2c21fd40006080003b080011b0505a1003a09fd49b00000c80b00802cad057a3481020803a3100b00880940eef2000080acbb0000cd11de8002a04c5ac002803ff2400080802543096f64809608001517ef928803c0801c730443e08084466d4800c60f1ff40012058ad800dc0801d7500b7f0800608003b9080055d0055bd00240821c83000564810817dbc4018c0800c95017124804406819400a60803835017fa080cc0804e19000378834246ce84007e08454a500013880140801475005ea0800c30d2e800780d509800400c17e8001e01cb3c0024080831b001be480262317880046,
  0x80090723fd308036081763b0006e4801ac52c1000100800025080003d15a95100841fab38006002227800503ca9480070635f880014d2370000fc08293d10000e880a826cde803ea080042d01a17c801c023c94001e080605f0040b08044080094f05e83880460803b1100078c804a1922980052080236b047c4c800e6e4f080034080024b301920801208002dd02898c800c0511bc003ec82858001c03471000844380d8006e2b6b7c005808000e504bfb4815e0f0e60023401eb3800c608003f5004a1480060747e0002e01ceb40036081eb7d000b28800603e57400600800035080011910bb35013a08002ef059c48804c1ee4c0009808002777fd65081e608146cf0005fc8232080139f00636080307b6c000018088410005008181250008b080d211767401023be138003c0800af300677080a008002230800329011fd10206765f140022,
  0x5123400863ab5a8002208044bf017184800608002c530037880140260500006080c7fd002e04805a080109d014f50800cc79618001c0803b21000d20801e64fcbc004e080015b08004b101f00900b608059ed009f74803a08012b53c103880025c9b9400520805c4b000300803c08000ad0414488074081b7ed000ce080160802db3009bdc80c808005fb06269c8046080038b13eb8880d40a3730003002d190032e0800d793be64480d8080015b07d58c802014842c006c08034af0232e4800a03cac80020056908007e080cac900022c802208009a9152dd880320b9580d00000480ee08006bb00f438839c241b6000442a867800a60a9ece500000c80b408059b1000f6c8002081d4530000a0803c071728008a02d04c00400800ce54e3bdc806e0a4ed29000008801608005e7002c7c801a08013ff35d6088072054e2403e2080b71d001230801a0807f8d0073048024057274001208281e10000708010,
  0x446600052080008901d8d480c01715f4054210c4a8020a083cce3000044800a0a8f9000060803acd007d94800e02853800dc080015d053eb0805013f0f0010c083afff0000788090080103902c0e8800e047bf4005e0800035080005910d581003e01d0cc00060379d8001c3c8940003e080082311d9c4807c06438c00180815fc5000f24805004319c00ba0808ab30007b881f01e25f8017c4887d0005208023e3001254800226304800404a5cf800240de540004a01a344013c33801c014a9e2c20028a080101f000ebc8006080329f01b800802a705efc002e06d2f0003c0805c800a22caeac004e080006d08000a303c4f9000e329e24000c15f8e4006438eb240078080029300602480140e34dc027008005db010b34809a07b4b0010a083ef4700016c81fe0800acf28ccc082b6080014b09f9248030,
  0x8281d500024880640802c6900b19080601832d0004e296064003e103988010c0800265007c8081340868615000028802820000034a9fe8807208002770064a48096080006d0800107124cf9009203a3cc00345c895c00240d9cbc0006333e580012742e0c00200459f40012032d50003a0801091001a04802c2db204000a08000bf1c58d0801208002c519dba480140800af1002e9c802ad1ff30000615a0f400360809a910057b8856a22cc0c0426082e68000c0800e7514e3a08010509100004a083b31500020c805e08006a11aa750800e02e834005208042970037b080300f8fd0004e2df294003208001df029090809a0ec724000825f8c4001c0801bd703384c803c0ca56c00181177bc002429679c000898731400100800cb5001884803c14598c000808120b300021480460800065039960801e312a740062,
  0xc7ec400160800fef0019c880128cdfe40002081afa5001270800c0800e7d1a8be8804206ae44000408016450b082c803c1795ec00d2080083f03717084200cc870017408006cd068718803e39287c0066080022d08d50080180802cef007e1080240806295003128803603490c009008cd1c00123a329800180801f4b0033c880064cec1c00220232980026080040976d30c8028080492b0029dc80aa080024b0411e8801008001d3080208800242f0a4000c0810a7b001a3c810e080a72900ad508024080211300096880ca080092b349824800808001750401d480040803653000ffc805a080122900166880020806ef900b224802403f124014263868800a80865f510001688014080031308005270059610030081de850004c080180800c25014dd08012098cded00001480481d50b4015408017d51c3adc82ae0803ba506746881c2086af40078082624005a08017ff27e63080282e27e00014,
  0x8094130008f08058080009508000bf027721007eab07bc013a080243d0ba5b0814a08000430800517083b05058802069c0016023fa0001204f41c00d45a314c00640fbf04004808004450283a4801e2927400008cac51000360c2fbc002208000d301c6808098080028700d430805208062a50004a480140489ec00301a802400040800b9b04203c807e5d0de0000e8c85c400540d33cc0034080c2a7000f3c8078080120d0c10d4805a44bdd0001e0801b3700099c804e03d818000c08003350088e0800c0803c890325f8803c037e30004e0335f4003c0803eff0016bc801808030d700915c821015c5f4019808000352ad9ec80b60808b210008b080a25a7de400040ed7440066afca5800e40801e4f0054308204379d2800440800e5d0048a080960800d4f385c94801c080134f33b364801208045bb002fe8807a5ddf040012028240001e,
  0x80c4f10002c0800402bba80032080268300112c801e100001da34d58800c080008b175a0080641695d8004233fd74001e0813ba30016f8809e34076c006a05f44800080a0be8001c080a4b90001e08032080565d007f6c80520bee7800060800e8700984c800c4d0904005c7d0eac003008001b707c39480160a6e9000d8080665b00060080d204ea4400fe08125f50011e0807808029a70a9cd0803a080115f005064811a0805399028f088290081779500050882be8e5b0c004e348b50004c0800eb900325880420800edb0021fc803c08012d101280480180520ec0036082bfc1000060803c01a208003805bb9800640804bb502b1d0800805a3e00030085866d000140801212ccdc005409148400160869f5b0000a8801e67e87c0050080010f3df53481980819f330007c480520800683019ab880300807a650166688048082d280042081c8df00021c804a,
  0x53e3e00152647b5402ee080746b001160802808071950010b0800608129830001748038135544001e0803901036fc880240d1c90001c08119890003188066051aa400080800925055bbc800603d1b000e40370e8000a08005994e525c80300803f3d003e1c802c08028c100c884808808377d10001a4800e059c500076080074508358c8006080f367000ee880c8080c99d0005388028a1b63800360ace0c003e0d89d0007801a14005c2032f94027208034190189b880240801ec105c53080a80800bdd0d0b408034080632f000258800c080011b13a04080120cf4a4005c08004c1061e4c803c0a3864004608007e1005ca0800c0800eed0011b880bc0f9170005808000d3080044302fb21003c0800fa100106880023f96bc00280801f4b130b9c808c0580dc00a8080c28f0002bc8022080076daa32f881020800f6700143480b055613c00cc6f2b7c01384f66e4037e,
  0x80273705181c80020804ea102c0f8805420ab8000520834a8d000294810e064140008008004d50e0b40800c080b9f9002648803a01fa940002080085105f5f0800c08073c90085d8800a0aed2c002022e814002408009c70edea4805e08000e51a2a408044572a28003a080223112d98c8102080319f07aac0803201a51c029ab37ae802260801a23005f04804423af3400ba0803607005ae080c00800047059ce0821008003b92d9f4080ba08002650ec774808a080ca75000f88807008001b1080028700ab49006c2c9d0000061f128c006e18690800043a27500026080022d0f934480340dca34001403e9bc006642882800040800b9b0287a0803c927eb8004abc9f5c003a08013df16c560802a0802cef01470c80060800971003a80813808001c9180ab080540803fdd03c468802cc41390004c087fd802ca080fb3f00015c81680373bc00681e1b340052,
  0x1f816000060800c4170033c809408a35b30000cc80ce0858f03000070801c0801843002028806c080222107170080083d41b0001008042d30027f08068080020bae980081242b36f8002c0801d71005f20801e6bf48c0012036700004e27bb7c001e081610b000118807c0800d550431d0809e08009e3002a7480660fd6a80036873c040262080013705ec0881a4080690b002af084d4bff77800e00496a800340800d1305b4a0800c080419304db08803008010c1004a88800e91a6bc001c08000e901671c801a17966000420806c5f014c74800608002cf04a330802a02032c000a097edf300001880120800647014a3c801e164568001460b8a000c0afab600030080d1810002808028080047f01fd108048594420009807681000be1daabc015208028d5021410830a0770c4032a08000c505af7880140803703001540801c90e7a800369e2e6c0078,
  0x80165507d2e0803008006499fe400801a0800c31002624800a085a5290001f880060708cc002601c2e0001208014b702f29c80040a9648900000c80080800137080031301afe500ca0801dd70023d08038080006108000670429a1004008026b3000a2080140fd49800040806f53000e70800e18de64001e1df2a800b408048ef00b75081b0080051b049fd0847a0813df90001cc8012080031d0b2bb8805e58254c00500804819016694817e0800d87004e6080180801039055710805c5d0ef80004204c30001a09fae81000014801c09e1b400540aa84f700000c802008005db06036480b401e1dc003a081ad31000840801208078d9003f8480120b7ca800484e9dc8006e036ca400c008805ab00009480480e8f2400220459d8002a0800871433dac800c092b70700000c801208016c32868d8805c080008b08001850bdd9100ac08000b5063b88824002e7e8016808151ed00016883060808ac10001d48036080035f0800509006ed10038,
  0x427a34001241eda0005a2f6d8400d811cf1c02ae0807cdb008a2080460811b8100198c81521e827001c634b8dc00f0178c2c00060817a8b0002e8811008022850c61888004080833500405080360809043009444802408007bb01b0548008080065b2fdc4c8034080336b07fdac801208073ab003f0080500492e0004e0e252c003a14e17000e6a5c994007208000b50b9c608138082147500025081ae08009070034d480e60800af18fe4a881663dfd1c0114086c88d00009c808408004d50bca0c8008042e54003c023914007c0800a7514cf7c8102602a480044080022300f70080966ecd7c00f40804207006474808404830c002c08002a51538848024373e64002808000c54bd1648018080b213007c5c80200805afb0241e4801826cd8c008803069c02d00c975c000e0800841037ec881e40b4fc000663504e401b208091bd0056308118,
  0x1ef0d001420800be10331448002044b58004e16597c005475f86c001201f60000ac9944880300082726f000318833cca55d000440ad708002a08032ad01cb4c80040804f190004d4800e0803ee7017e90800a080e455000a5c800218945800180801c730050088010ca816800120807a5f00888c801e0806073008f58805c08000673441d080120800be953d10c80820808dcb000a68801a08145df001dd4801c08005b300687c80060802beb004b9080b0080c7d50001308006080010711bad480960800f071065f884140820b9700007081e01840d001482ec500006271564c00fc089f9c002a1299d000300816ed90001d080700800871013770801a080090500517c800a0800cb500b748803001cf3800b4080004713f6e080180810f79001d708080363df0001c08002e30578e8802a01db1400324f3580005e052f8c0008c181fc003a08002695d1ec0801e,
  0x8000fb080017f282799008c0801fb5004630803a0801af300b28c80480800397008d6c8018080d597003324800208c76f300002880d6080125310d61c80f60800e5d2e1d00800e1965d4002404fed4002a0291b8003a05067c0192080051b009bd0801e072aa40416080483d03b368802ebfce5c01860803325095460808a043344002a08008db23ffb8806e0291ec001008000170a17fcc03e06e800004e0f862400540725bc0012026c68007e050914005e04122000140a63e800be0293dc00600800a211542b4800e081514f0002e0808a3b95ac00be09bcd000442359b80036084dd6100016c80884708a4008404824c0354070fa4001e080a4cb001aa0800c080e97b0001f8802c0802ccf003530803c0806421016f88802401beb00030c5383000160800fa301934480c80439b40022ac1fd000c00293100170,
  0x43772c000a08006c500f348811c0e0980001c0810b5b00085881023bd60c0008025c54000a08006230319e0801a1637d4001e2a9f100046025b540024080026971a9e4815208006f706fb7880fc0801e89007e40801e081354d0019b4801e2c9f48001c0800e4b093a50801a0806191020ce4801e351160009a0810dc500222c802c4a5214007608001d37945c88144ac66e0005608003e579133c80ee080005908002e7028f9900060858c090001148042080035f0406c881b2084dc2700018480720e84c0021cd8b038002e0e79e4001e36fe10001a080040702dd84801e080442903e0808028080009d165b70804801d52000241e2a4800600cb71800120801367023a9c800c080094f3bb34480300a43e2300000c80c6a38450035681e01401d4080082300244c812a06e98800c60fb544007a080006d08000d306402900c016efc8006c08006a308009250028f10004,
  0x8a34c011a0808cf30012988340080023300e4a8828a149c140012292cf0000406148800120fe214002a080283f005c7080380510e0003a08002ab0183fc800e080009501fab0802e097fec004208001fd014fd08008080a0210002608006c8eabc00040800a7f001bb4806e01edf00042080a4ed00176c803408000a308000ad039abd003e08014e3000c98837604c5fc00180803455015abc800608000a30316e0806e03e284007008006410174e48242080015b0a7ae0807ca6435800a246db440224043264000a0800dcd140688805c080040702399080240800d2b149858803006a718001e0800fb503a7fc800c083045100017c802a02e6c0014808003cb0e457080d4080042d0657b88048080ef4d00693880040847c71000090802c51bc98000a187314004e026e0800d2080064900297c817409ef6401140278f40296080008b03ee1880180923a2d0000388006,
  0x2800003ade8e080380800ad900b2f0801825dc0000420810e07000124807c1d024400ce08000e95925f8803c01a210004008004550635d0803817f180000c0802b6f000f288090080a2bb008b58801e1948cc006a7b8fb800183872e8005408007cf3d8660800608d9b0b00002480120803fd3008550807806dbc0009608219eb000804805008068bd0219dc8196019ff805d60801ac9104a848044080dd9b0011e480ca08039af006780801a06b89400347623fc003e08000ad08003a10411c9001c08002ab00fe10800243f6cc0030201a8400c00801a6b065114802473908400360a251800660803a6d00217c80b40801fd30697fc800408545450000cc800c0802e9d001284803c080e95100371480a208001150a2f4881b008263690004088032088343d000034804c0800f4702b854800e877ab0003a0295d4001408a7795000044802a01daa00004082caef0002b880c00433c8018e,
  0x800dab00e0e8800c080008908001cd04d5b1006e0803ba500400c80941dbfbc001a945a780006080ae4f000c64802272acf80024080f709000660803c02c418005a080037759b4f48006219a080014c943c0002a0584fc0070d0e414013208048550019c8802001d318016608009ef03b2a481680bd7a4004a01c0a8003a0868e15000204806008022bd00ae3c82e80662dc02eea62888006c606a800026080033b004a6c801eadd9e8001e082250d0005848016080007f0854d0804a170a640024080291100ebdc8090190f7c00541d93e40048080c29f002314805e0cc960003c0800c310fcca880142e6900001808f810007e0800b1b00c14c800490534c00660800b6f968700807a08016e1001bd4804e08000531d8030801e0800ed103c5b482381b46d4009c08011c307446c804e3c8c100008080028708002a1044de1050e08002871e31bc8012,
  0x520b800100803d91000678809009d7280078036ac8005a01aa240036080467f00d1e880440801307006fe080e854f2100170080585500a870841e1d412c00060281b8006c90c3f00086088d87b00001c805208008cb107220800828e590002a08002950491cc800608000a7080024104d9910016080724300126c80a2080038f0636c0817c0ae4b8003a252e4c006c0808321012f84800e08336a90000e080100800049080019105514100200802fc301948080120937f7500001480a87c3514003408000e901e8ac8020080292301262c80304fb3d4004808035e7012b44802804dc34006c080017f080035f018895000c04863c0024036a2c00d2a80cd800e6080055d008c4485be0807bb3008900821c080038f030508801617d75c00e0097c9400220812ca1000678800c0804705000780800e080ab110011ec80362b98680070080629f003e58801e02961c00020802983003e788028,
  0x807bef00127c80e208005d10cc1688018a03338000214b9e4001c080619d002afc8044879d9400642800005d6ac04800e0807d45006580800a08001a50169d480d2252eb8000608016b50161ac801e60a68000e00800da32cd8c0800a1f94040176083537b000340807e2205f400f0b2eab40054494e94002202a018000270da2c00220807eeb002970807e0802fed0063cc8024050dfc005a0a89a800660809c650016ec8012080069d0d4c88c2f002501800f00800593011d58834e08003295d76b48084080015108001eb0ef81d0070080f521001764800208015b500e18080400812253000600801e0801c450010bc80361dacd8000c3df5c000720808df5004e9c800c01ec6c002a080021d03555080480800a497f866080e008000e501c0a080cc080166f00483880c00528080040080158f016218801e13bcfc002c47857c00120800fa1543cb080460800e0914ea4c8026,
  0x8609e50001d881b6080c8ed00076c81860800071315d30805408002393a6a688082080160f000b1c803632ad38001e0800829001e2480060826dcb000090805408d519f000018801e24f5c4001a0807e7300a148802430e7b000342804b8002a0ea57c024c080177701b8ac813208004a342f7f8800c35d7200008097b8e300001080cc0803571053828802a080b6ef0005d48004055c7400022587a8018a0800f31062ae484a61d25e8008a187a740024080023900a4cc801e04dd20003408000d3080045d017779005408b7d000c602330400c6080020903e8c880120ab78c000c0800d7902f3648002a19968009c080f635002cc080e808001370613508134079b880046080095f02b20c801a080059f2abdf88010080021d027948800e0800e75077ad4801e0800dc7003c70800408035bd00916880861627340046134850005608022b7042f64802a1643b004e0595f3000ea,
  0x800ceb003d448024095617300000c8006080002f081df8801205c70c00a40801a69019fcc809c08a06c3000034811408022e1002d2c826a080035f00942880160801ead00162c804209f85800180f37f80018914598005c081aa4d000910801231247c004806980c002208005b307bd088240023b68005c0594e00060080043f08004cf004661034206650c0102039ff800221273ec000808007ed0b09a48028089f0ad0000cc8024577f8c0036080139d3a8f00805c046cb8028601b15c00660800d132aa7d0802605288c0004080103f001494800e08000437d6000802a08001f301facc80fa08006df0499f8803c080010f038040804e08020ff00222c800e081108300015880601c4128002a0805e070125d4808e09a2a8005a08139bd002484800c080032900bed4804a0800c25005d0880880310c8011608006537a530c807ed534c000ac08032c9002c88809808035dd0015f88168,
  0x4b3f4c005865f4e40012080016103c2d0801e24c174004a080183b0947c0801075576001b00800c310edb4082b808005030b745082ac0858e2f0000488050667fa8002a080023b080025f06d51d00b4080008901f27480301ae97c000622ff7000182fc80000280802d49002af080120fb1e4008a080008908001df10933900aa2118f4007e08005bf0080d880ba07fe7c00a0080007f080021d05c79d00960800e2702e51880cc0800df305247080c60800683070cd48050080236b00a64c80603a23c4002271da80006220056c00280c9e64004a08011d11613a8815a080076d00c9cc812602c56801da080586f0008c483c60800b237023d880081476b8002e0837f210000cc802c0800a63062dd4802e0802507118e7880204bf578001c08018b90018008014080b2810009088024080055d004d50807e04a3e400cc080016708008cb00a42d00040817aa300015c80560803121011818800a0807af9014e2c8054,
  0x8002770800301007fe1000e34d2dc00461233a8002c047020001608000ad08000c703cb95004236303000540801b7f000a988080026788000c09afd000120a7d7c00c60801253021200807c0825b310001f880380446d80004080022301d2b080440804f8501ef68802470d5c0005a0804c0f00cc5c8334083e5070001ec805c0801c450030d4800c0b821c0136080a1ab000378828a0800b4708bb7c80baabd4e00018080386f0031d080a0c3cf90007e01a2bc000e0ac593d000008801c0801499001fe0801e0800fbb0035ac80620807e6100fda080340804db10003488012080280300066c800e10d1e8000c0e82a000400800ef9037b60804203210c004e0800239036cc08042080ba250006848038208c3c001008005c904572c80323b34b800ca08000f12aae0c801490e2ac005227169800120ca1f40030080049308201480680803707000584811e0801537000e88813a,
  0x42f5dc01e20884c1d000088804e08088a5000fc4800a100002f05fda880440a0730001e0809feb007d3c800c16044400100800b23004dc480ae08002812ab0a0801489aed800520a86cd300000c80426a4af0015c384c78000e9cc6140010057fcc000e037d8000d008002f5009f6081d09277c0031c33a33800260c42bc0022021d980006080631d000bdc80020800943207538803a080094d036dec8020080017b00f9c481bc08035bd048e8c82ceabb820003c0278b800145bbb0000100bdde000380800805027490808a0805bfd003a3c8052080091d009f78801e034164001a080dd870001188034080d12f000360802a08010a5145e0c800808010390de55480521305a8003805de0800120800a3159c14c800a77d1b0009c056328001a03bf9c004608392db00016881ec0818f550004e081a60806241008fb480a8025f0c0052,
  0x581cc40024254d9c000e081a809000b208054080b939007ca880160800af1096d5c803c33a73400321bd19000462546940048080727f0019ec805a828d20017a080009708002ab021ad50296055540005804899001760812a5100037c805a175150001c075408004e1b149400e40804e0b00621c8002080a6d500c17080280800595390300809008005cf019b60803608003350b5f8c804208d1b0004e815154018205e090002e0234cc0126252048000208000ef08001c9021dcd002a08010af037ed0802a132e24000403e964007e08006a300d7b8805a95bd64010e4ddd08001808035770193f8801a080115f00b92c8010a98fe400aa08383ef000050801e13e82c010807180c00280800ce50044048194058dfc03660a8040001808005cb031c10803c08ed0eb000068800c02d100002e0800fb3031c2c80b45c06ac0048,
  0x66220c000a9ba4200024080189d01399880200803e810005488016270624007e08004430d42b085a80800d4f62e1e0819c0802501006b5880c008b3f9b00004880380801297003c08802a08007b50ddc84802a08012cd000f70802a08008bf02a05c80640804937002514806c0d368c0042080501d024408806608000b5093c9c804a03e54800120839b2d0002fc8028080bd0d001e54801a0ae5f000d87778e0000a0800607161ea4804e08002ab04c29080080836701000320802202ed6400bc0fe60c004e11820803ea0800e5900256482c40805d4f01d9fc81740c5998300000480160802fc3002bf8801408004254e91108022057924000c17721c001836ba6c001208009a3001740803ca1d468001a0804b77000fac803608091c9000808802e12b6f40066080013706e280802a211404009622c800006608001c900b6ac8032050650001c2f6748001e080d0c10002f4800c,
  0x8027350266488010403ae8000e0299240066080010fd1b000801608002950256a4803c0800bf528b2f48092086ecdb000068812413a5b005960802f83017f0c8078080336b001324801e0806511011a588034492270000208002a1107b9480220801da50022f880cc7efab0002a080079d0290948038080927100071c80120e69780006135124008208606230000a8819a080019101650480ea084190000608462970000f4801c0806d610006b4808408001190ac82480060633a800c609299f500002480240800b3f00381c80560810d230004d88004080739301c3b080247b9fa8063008029050d2138804a08200e100065c8054096044006c0804ea100b98c8034080d82b000a748024080597b01398c807401c90401180802a7300630c802401babc007a08088d30005b080340456480026080080f00296c802e157320007a0806e17000c1c809605528000fa0800ef900ac44800e08989bf000070801e,
  0x856a350000488054080020903dbf0803e9317540196042f1801b25a95e400542c744c001e08001612af46080060823a65000ddc806408001d30cfc3c818cc8c2ec001e0806371000d988032080179b000c94801208015650038b0801e08139c90000d480240c01c400960887abb00008080b286aef4002a28eac80090082d98500022881800ae9180026145c1c001608007c306ebb08044080040707c538808408001c101b220806c0804f09001d38802a08021fb00074c801c280cbc00260844d910001d0800a0dd1fc000e080801d0002c080660803335048064813c08079c90007bc84fa080024100752880ba0832cc300008c80f408066470011ac802614bee0003a08000a7a940ac804403e9ec0004082545100033c805a080162502fef880560806c3500223c80ac0989040026065de8000c080159106dc40802a13d164007e0801d6307ba3080400a46d000600382b00014,
  0x8070ff00249c8002052aa8001c321420003813a5900036125a7c00240803d7b00ce6c80061346b0005414de7800640800551058500802608000ad080044902d70500060eebe8000a080348b00060c80720908fdf000030804208101a50055a4801408089ef002fd4836a02781001aa303f24009268159801a8081938b0005e8828408099fb003fe0801008009eb0132c08002080154104d2c4802808005d115fdec80720808d0100091880380802b99075b488028080ff8500025880fc090008d000030801e747e64001e0801619114078800c0800b57003e40802c8d3c58003c08188cf0002508018914cc0004e4adb0c00666460d801b00838d6b00005882d6082ab530006048034089962500006c80621b3aa0001c7f468800380566c8000a080064d19245c8014082337700034480060813643001310807c08051a3001cf8809012cf4800660a977c0050080035f01480c821a,
  0x80c3d1001b1c809a441810007e0801ba700279c820a06d26001e60806a7501c3ec8050045ea4001808000431de81c80160806f79017fb8805008001cf00855880e40808f3f0001f0801631220400740524cc000a080013308001bb07726900801e3e780034080071f0bfd60804e0800e590e088c81fe095d39300001880de094764001408008ef01fedc80120844951000040804202266c0036024490002a08001f302eff4806c08900c5000094804c1d457c0032456a1800185b02f8000619edfc001c0800a8101272c803c08002bd080041b01298501dc035224009c06dc9400c417fd54028208004b1301a40810405c58800241230d00024106a48001c0b6b5000bc08022e10008488018cdc2c8005e0801cf303bd3c810e01ccb002280801bf70ee3e080bc08003a101b4e8801008006cdc6ce2880901506d8003e0b9ec4005e750ff000ea,
  0x8001eb01858480283a8924002a08021350129f08060080028104eb10801474a428000a0800aa918fccc80fc0800985db8c34808408017cb003b0480ea0801b650b26e08078080078b01191080480801c8d115da08008080007f03569080040801115007f6880240a008000d8080838f005bb08072065724006608023f9008ca080fe256f94000a08001f35db9d080140801b6b186f0880400806c83014e088128080bf7100636880dc6612600044284f68031e081a0a10005b4805408008bd037afc803c08042e303b9a4809adb7cc8002c01b25000882aa3200002081739b0026d4801c0809409002ba480061027f8004a4a6f240016083e07700043880d27d597400840800ce500cb7c801e0800fb50d7bb080b40802aeb009f1883de2f2e3c0026080044500b680800c23da88000c081234700095080720807357013454800408028d900867c8026080007f080025102d7590054080116900a4f080040456d80002,
  0x81c4dd000300802c9ab78800060806a4007e080058108005cf0069a100a208009e3003314802e0800101252c00849892d1b00024bb1a48003c4b6f90007a080b5ab0077b480100800fa1052fec80060622b000260803fe9000cd48060080e38300739c805a081a1230008b08070c32c1000a80810843000300801a081bc43000a34804208030710321b8808a08810c000c933604005a2645a8004895ab6800480805afb006c68804e9a95bc000605eea000280bd4b0004808000bf0288c080260801b4f1b2d4c804208024cd0207d080c6080081502ece4852e021f3801c80808bd50025b8807208324d10001948004080031d06603c804205812800140fb260000608051d300059c804c080715901692c80200678ec00120563d8002a0f5a7c003a10000358e2330808c0800cb5860df8803c03bd800040080035f10b600808a080006b02a3fc804804980c0044,
  0x8056b102fa1c801e0807703000460805a0fa0dc004e1b24d0000c33f8380012080862f0005848016871158000e08001fd1c156c8022161178002003572800ae080cedd000ea4803a080823100d9388026080127934628c805a7a9f18003a402b64005c084e2d10001cc8012082d725000808802e082c20f000714803019e354006208137e10000c883d282e1f403de0aee380034100003d081ba08044080823f008b58802a4bed940034080cce5001d1c808c080082300766c803a0559b0002cd68d48002e08067bd02457c801401cc3c000a08005291a9fa080141db8e8001601b2ac001206259800a20800083b7b1fc800608015970080b880240801421014df0801a6d310c0004072444008a080bff3006fc080300358e0022a0802d61005a5c82b00804393005de480d230133800060802b99000a748020035d04000a08006bb00f9d88054,
  0x804b590108c8802a08047e10073cc812c0aaeac00041d0514000654dd88000608018d7001c5c80440804357045d34836c080364d000e2c80060800239068240804608001cd1f593c811c08000a78fac4c81140800527018b8c81c01d6de4004808008dd001dc4801208006a100af2080181f02f00020a11590001e0caf2400108c6e1400120482d0002a4fccd40068080114007e01be90010c02536800381336d8005e0800185ad8e6c800c08053f300038480780d88c40032080ce65001ea08028080676f023910808408b70a100004880325e7c8c006032564c002e08009ef016998802c080b13100745080725b5bec002824684c00ce08049e7000fe080460800cc7017484800608012fd00aae88056104924000a1000047047bf886900800053080010f0ca3c90186080b8c7001554806c080800f008ff480861de4d8000a087fc8b000054801e0b17080026,
  0x8007b50050f080960800d8d01b0bc804008087cb00096c802c080e8bd000a1c80160800e090cde60800e0a12f400061dcd880012d369dc002a0800083191a40802208402290001d4804a02075800d209ebdc0054364844020ec351000128106b50003a08206350006b48008080ce8f0011e4803c080688700247c803c196aa4005a0803d210015b880160801505000cfc80300801a1701845c80080800f4700362c80ca0800ffb006108800e26bbac0022081ec5f0001388098080fd9f002558800a080011b03f9e4815c02cc340042081e029001398803608002690144e480681f75f402a608001eb0f0d70828c080e7fb00166880020244f4002e08096fb0071e88032024bbc00344e51b400260801c330213e082d408019ed075f78806001a928002ad1d17400120800097072d80800e0f6c8c003083f164001c027b640084080873500057c806e3015080078,
  0x27c67c0150029e2400040805bd50006848032080696b008518801c08001cd0972c0803201ba94003c1c0e940066080197901ec68804205db0c00ac19170c009e8c6380023e0800f5300591c8114218ab402400800b51019374830208035a1016a98801820c528002808176890010c88048080199903982880080803d1b001e38801608010f101f11c814008001df1af2ac80640862bc70001a480140802051013f4c800402a96c001408009c7382d0c804e080058f0039b0804c081097f00076880388c78a800122443f4003c08166550007cc80640dd19c00f20823209000080823a080228505714c8064080035f02f304802c08061ff000a9480461d7420001a30a864002222ad78002a4a0fc4004e380b9800660800199080037701020d0018080ba5500039c800e08024190045208022080179505817c807e672060035654035c00ca0801529088260809004d6400098,
  0x801c2b02eec8804e082943b0000ac801e08048590235408018080012508004b1010e11002a0802a9701388c803002c374002a08bc880072080019908005bf00cebd019cc6dfa4009608006df0021c0804a9a9c340100087282d0001a480c00800eb1001bb48042088679d000138807a0800f4300878c8012080013d0eef308036120d3c000c0800a750024448024080ba650035fc801c1eff840270051e04028a08007550034d8802405fef000a00809509009570803c9aaec80038082668f00026880460802c8709a32c832a08059b3000b588150039dc80002111fdc002ac79c70001e05038c0018037f6c001e69ec78001e0805261029bcc804008000e90188f4802008027c5008014803a0836880032450e74003a0814c1d0001e0800c07f9f800b601f4e4003c0852a110000c4813065e86c0068080a1870003bc80c0080028700ec14809a060a80001a17bdd400e4,
  0xef3a4001e080050308007510030b100780800305d6d8c080523a166401802cd8f403028cc8e8004208013f9153074805408534c700028480d60828c790000c080860f983c017a03d54000d608069430002dc8008265f9c000603e8a8014408006b9005cf08046080013901e1bc8008080098f0d63e480660800a8b2b0448804608022750018fc804e0800a750418208032031c040016086c4a9000030801208003a908006f70043bd004e080321d001710800e080144d00739480060913b8008e080008308000e505562d008a04cdb8002c3617e0005a080059900a9fc81c2080026b012ff8806408000290586e081b608021f50858cc8014080c8ef0023b4802222ba98002c0800dff09dd90801608e393900003c800c0f1344000608011a101bf6080380800cb53d8730801c08003550167e880120801a3f05dc3c804ac2f9000058076b30019808001670de8a081b008001d301a940820a080040f05385c80f05a1e9c001a,
  0x80336b05b7f88030152f4800d208001b10188e480780800e590097f480760804c1b0009a883ec08b875f00002080160804d0f0247a480cc08024a100246c8002080afcf00345880180827f9500009880220800133010e9c802408c5bb50000848008080202d00fe548280a366d40146080033528f100801849a830005201a3040014087af400ba08689c900005080660483c400280800bfb0aa1b4803e0800f4f50f098803a080cf9b00093c80660800af3365ec880320807b0100135480d80800097080010f0484cd00160801c450639d8821208004271dae74812a08001b102fd00805a080003508004a9070b8500b4080008903d644802008007d300289480348d5994005a081073f003f1880c808ffbff0000588268027a3801682c341800500389c8004829d0f800580800bc3007f0880fe06f394000404ba2c00020803be3042ef080160800419090c84806e080d9430001588024080059f004720800408099850005b8800c080006b080006d10fb01004a,
  0xb815800180c4c0800620801b3b0205e48076080077317fda880140800755079790813202890c001822ee2400280800aed0049ec8024099bdc00140800a850046cc8022080d0bd0087a8801e098cac016a0803edb00183880220800493080057700483d00540800a5700663c80560806485025af0800a01a99400569d4810001c10a238007416f1300036581da40078080040905cc2c821c082b79300007480161a1210008c086b51f00011880820800455009e3480545ad3d400ce080044303c9108082080008b08000df046975044a100003d0fe2f8805a08006530032f48018082bde70009548008080b7f5005a8c803c0649c400120897e2b000038802a023dac0030cedab4000c1d04ac0228080f96d005c74801004d9c400780269f40036d60050012c4d3ef800480800b5d09ebf88044163d60010601c01400140802203000ae480580508a40032,
  0x802221008730802a080058f00488480ba0c712800bc080043f05467080060840cd3000224801c08095e9000f24802aa7c6b80056048c74005a3dc3180058080179b00bda881fe08055ed00171c82de0a506b700001082261b7914029a0802c2f00213080020802e790acc9c8012083b48000c1dad30005a1206ec000c2ff6ec00480800443004bc4800a7c386000d20803925006114801208a99fd00001880082b5ea8003408192af0001208032080034700e8cc800c113a2c000a14e050005aa5243c0056081c451000410804e083790d00016c805a0801d890049a0804045f660005a08002410336fc801a033a7800c43ea8d00038080020900c58080840800503016ad8802e0800d3f18ddf48074039bec000a08f3a001343de3680106084f1bf00015c8210080aa590001d48326bc21c0009c530de8007c08008e10cb5b08038bba6600004,
  0xdc76d8000a51155400146f256c00280540cc001208007cf0730388024d0167000720930bfd00000c80240805e8b0039b4800207d14000720800529005f0c8018080800b000afc8010080071f04467c80240800223080023b014b2d000e0fc338005e01a2ec00deb38530000e080eac700158c801c065a8400020800bcb002c48803a0800a8b0033e481222b8aa000300801231019dc08264145508025e08018a7016bc4801801cf54001c0807be90005dc8054081f54100018c80600800ffd578fdc805a0800bfb02de888066080220f022f8c802484d9bc001805f22c00200800989050d6480220800265919b3080481690e004580808dc5000250800618a0cc000401c91400381d0584002208003f10045488006024d2c001a349468001e08000b3049dfc802e08005031626f080660582e4007a097d90003a08060cd0019bc807897173c001e,
  0x70b76c002a080bdeb000af0800408013570d05a880aa080229f0250cc80040801b3700195c800645a0800026080cb170007348028080010d97cf2c80a80a4e5c000208fcbcb000010802403d028006606f8ec00840804e9b00f59c80ac0802beb0b532c805011df74000a080095500946880b40801849056700802620d904002e319a2800562be9dc018ab791680500329738003608011a7000e5c80be080bf7b000210800208e54c008a2658080060080103f46ed788022080650b00042c801a080c37f00142080ca08006531be874800e0801ca30ab23080240ab1a8009a08625eb00005480120341d00026080215b001acc800a03219000a20800f6709e3ac8026080065b00f0a080482de050001e8a8614003ad792e000203951e0001008418f10001808132080545300ad7c803c08001cf8f390483c808044c900255484c0080008b02427c800209bd700054,
  0x8000350800a3d043f75002a0811069001d10802a0e4c2400140802d7109db1c804e07a738000c08000d3d5a600800ab88c6c001e3c29d000440800683010bf880de23f77400e208003ad020b08805428ef0000062ed25c0020081a9a10009ec8034080245f037a7c80ce08006fb0064d0809a054174012e080030504ffa080d808018df0052d082bc6ea8e8021e0808db5001f34802e0472e0002408a0d8001e07089c0074095f74003c080148d085ffc800c10fa8c004c23a9cc00060af4400044c51608000608e6309000074801608018eb1be40080e40803e0f000eb8807e080045d00f15c828e0800af10070e0800202a45400121970c800360820fbd0001c4806a08029a10c50e880920803071001d44805e080002929b488852848a2780032080033ddd2ea48046086d61f0000d8802c08001df01a5c0800c5305b800300a1318000c0895100036,
  0x1f386400280803d970006e480120801af30f9db0808c0803ed70044a882a6080161b0181b482020e1ee800302cb7880024085503d0000c0800e075d0400582afa4400261a544800be0801915081a14800c0c75240044083f3c003c834b44002802c0ac002c0350a40010089e36f00009c803cc903b401380807d7500210c814488d1e400800c2764002e0804c93028e00802a07e57c0080080501b000ed480c04f8904006608003471ce16081500800647010c4081000401400078080065b0065d08026080013708003010621a500102f6bbc00180800e4b41e32c801e0800443041178805608026c3071abc803601c7e000a63b712c015ed58fd800ae150a0c01f608004a3003d5080380801f99002c60801c71af18001e0827fe30008c48018080b705001164818e049660008a03c164000c08064670245cc804008040bd016b9c8018,
  0x2f424000205cda0003408031d5008238800c100004fc6e520809246614400d21d23d8005809291e5000018806803d52800a80af708055808025810074d881cc490e00011c082bf690002d8807e080205f007e1c801e08087cb00215080640806bbf0121f880240a3f8000060a35fc004e08053b900091880480d9968004808003fd01e3d8800c147f600030083e9a700024080747623c8007e02a7e40024080036d87a3348018080e401000524801210a44000340800eb700a608808a08030bf00a0a4801411c9bc005a0a323790000088082722c64008a045ab0004e08008c306231c806008018a70fc1448108274d1c02a20800a21773e60803a08016ed0248c480440826b8500007c809a08005d515d050803286e33c0028080087100939c804808015110088ec80c604512000560c9fc401f608001c908001df01033902480800dcd13866880540a006ad0000108006,
  0x5a7cc001208022bd00638080300532a000168144c400780800511035ed4801207dbe0000208239a500023c8046085ef9f000030803208003cb00453484b6c73d8001860807091014cec804008000c709654c801a12d6c0000c0e6618001c08016d9053a30807e03ff54006e08192b3000ff8800a080a0b500042c809259632000ea027ddc0022202c08006008776ad0000d880540a66200048028230004e0805761001f5c802001f96400940cc2dc00860800445055cc08028b3553000020552ac00400f4f4401440800bc3002cf4802075ecbc05640ca9ac00061d9390001807ca20001281e29c002a0800c73014c6880c401cf2000480801d41050a9080200801d3504b4f080120c70e400760800d1f0567c0805a0227f400320f5d980084599960007008004a90426c0807e0800f170296948030,
  0x801a1105bd7080081adc400004088f19b000048800808012b5083528801e03908c017a606c38027008011830814b88046100001708000711bb1cd002658a14000703847e0003208016b50ce35c801c0681cc001e6086e800060659040054080035b0132fc80240263dc0078082b2250000548050b2560400340807aa1000654801205c91000320670b4005e056610003c01b8e801520800133020e7c807c06357c00ec091dd5d00001481a2080b1410002a081aa3bac3c008a6bfa48002650d304000a02faa80012b619b40074080022d0800305033ae5020e080336b0121b080fe45ffac001e0800b6f01cfa88072094047100002c802a12c8c00054080baa10001d8808a08043a500a7ec801c082250500099c8008081663f0003748016080871f0002d08018080397d00e9a08038071e30003c08309ef0001b880b808023bf000ee8800e6fe63c0024,
  0x801f6700873c80aa0214a8015c080a939002860820404b0f8001c08133390006608032030a64007608000fb080030101563100e60816fc7000794800405f2ec000e08014590080e08088028ad00060355890000286a9bc000a01c24800121672a4002a5605800032056f3c005a08088801420cb79c0342078120000e17b0ac004e300d18001608004250076148002084471f0000388042080147100242c801608003cb02653882ba080044f0074cc800408003fd92d48c80500807a2300a27480463a63e0012205e48c003a0349f800620836ea10002bc80d275fd00007c8eb9d8002c080006704e650802208006df01d94c800608184eb000360800c0cda28001e1000013080006d546745002026ed84003c01b9dc003c080092b005cec8042080f583000368804008000a308000f176a7d900de080098f0027e480c60802dd30067b0853c180f980064,
  0x803b03000768801e08202a500144c802c0800e21107fbc8088080997d0004d4814c0800b510146cc8120080d86700021480466a5690000e0803067004ab4803c01a90c002801c89c000c54bf4c00740803d37001e6480728afd28000408000e90800161010801003e28e8bc000a08001a50800335009e7100f20334cc006a027c78006608000f112870c8170020dbc057a30f048000e0252a40012adf428001e01f034001e080033708004c7011fe1003aa24fa400c608652000e008000a708002dd02aa61002a08e09d5000034806c08001eb08002410080bd00420802b9907559080480800a1300dde0801e0800c0b2579d480040a513cb00000c800651d65000180800e6b0289e0804e46e444004203fcc0002c080334100ada880e20800ed5003d5c8020a7eb44000a0ce4f000120800be90093b4800e08020ab037930806c08612fd00011881a20802b6900360c80de08000c7080050b014a79031808398b30000d8804e,
  0x84dfb30000548012081799b00013880300807d330069788032087e5ab000064840608000df01aa188032279d7c0028080105100cb348036080028d007938806e4bd7ec022e081c9330016a080100802ea3006e4081aa06c63c00240800c6100155480140b692c0028080038f260f34800e08034e100349080100807edf0112b080080800e2f0025a080041af41800a21bba6c0068574fdc007e0af8680072080065589aeec80180804dcf000704805214b53001a40800727c3fee88456068a84004e080141b056d00805c0800de5002c0880240803805004600801c080058f061e78802c080008b25bd7080580802b6f00294080080800d1f3f7310800609b4dc004208004b1004f60801e02c6b40036c62068006a080011b47fbbc801ed484880152080010d08001cf1bcee50252080009708004eb0629210076080007f01e294800808014cb000b6c802208006f10b6e208020081744f00146080b20802027074f64802aae17280108,
  0xb79c0006c033e2800140800527002e4080b2783e4c012817d9f40172098b57f000018801e080303b002fac82060224e0004e080fc430030d4802216a8800014038a380010080224b00e5388026a5fcec0004080015dbf1a5c805a2410b000d20801a4d0f6aec820608000670800727031d810016080069d00bb2c805c3ce51c00961294d000060800bcf001c8482940eb0b4006c324f040018080020900700c801004fe3c005a37d3a0000602e614009208006c50055f08048080038b051ca08034080040f019788801a08002cf00fb2c804001b924010a0831fcd000050802208f484005404b57c01dc021e8c013218477800b80800067049878801a0804963000f64805405e21400e40802ce3007c94803c0931f4002a08009d9012b1880224531bc003c080263b001d3480ae7fab5000120d2294001e0800907455b508072,
  0x1bf42c0030080035f06141c803c102c54000c08e2d1b00003c803008003b96687cc803e0800223972d90801c080281b001b48800c08027b9024180801808227dd000090802408001330e9598808c081727f000b90802a03400c0006329b30000a080317f02edf4805008003fb004fdc81a80352ec0146080002f078400802a080329903dc0c805a15dd0800040803e63005f7080260801ab1000b248012085e94b000280802808002cf020df0801808008dd002a00804208049d3000a8c8492080004f05881880300983b802ae08026ef001544802408022b7063b8c80160bc98800245bfb60003274035c000c0809d310001cc8064182acc004a74d75800300800c0b3a7ae880420471ec002208000890cb3a0804408001b7018a88808e0803cdf061e6c808008064f100071c800c31637c002808005b30285548026242ea80018d87a68007e08033d3007bac80523570d80014cd2d700028,
  0x1eb7300006081e61f0005dc833608044a5009a6880601f6cf8003c08730db000180800266cac400180c875c003c569c74002418059c003a272088003607e984001208002bd088ba8802608002e7495dfc804201cc48003a0813c99000b4c803e0803e1d000ad88006080042500f44c80a2080158300b43882760804e4f0022dc80420810f7500081882580806e7b00984883f408013f30395d080781cdb8000a80800cb51d5890804a6466cc0012027c6800304deeb8000a081b65500033c801a042b5000460800359009a5c8036b11968001808002a14fbee8802a080b1b90001d4801e0877c4b0000a880300809f05000fd88060096018001a01aa8c000a08003f508005db00a111002c04e1b8000c3389c000040800d4f007ed8810a28cc9c0168080139f029c8480f0049624000a08000f13de9608078080258d028b90808608009ef5e0b94860c7227c40058,
  0x8000833362f8807208005e71600cc800a0806a67000f6080020800841006cd4801c0820969000ad480180800445042f0c80140800dab006014802a708aa8002e0813a3f000ce480b4080032901a9dc8048092c79f00000c803c080183b04bda48114212f4c0084080008908000ef01c23d06ae08043e1000d208030080159100d800807a3f910c000c08050e300032c80c00800871001c9480300a6db4003c080afab00022480284121dc0038087b58f0000ac8052a21638007a1fd414002408106bd0002b4801808174370017448024080006702285c804208030a900e90080d808008c3006c708058073260001808011d7003690808008000df01bc1080040815b290006d8806c0800c41160fb0806201becc008a080023b0ba8488006648544000a08025ab00280880366d53b4000c7eab6c03aa02ee4000ac08013df003e58819807ea9800020800067335c5c80d008001b12e6af480504ee1a4000408415e500008480de,
  0x800cfb540cd8803c03234000445953a8001e0341fc0036080064d09daf080060810c0300260c81de080035900be98818c088d70001e052adc00088f5c7c004ec55dc800b82ec6c8002408348d10002d080200801d690014908042662f0c00485f03fc003c08008bd0593bc80b408002dd424a14803608001c90339d0801c5735b8001a0c7a2c009c080d757000344801c6b01e401460804f1900108884b408010f31f24e0800223428c00220806b87001128800e065ad4002460862c002a080448f000820803608048130020fc80240e6b7c004608019ab046aa08012081641700285c805606b75000a804ec40001603bd0c000e3c8ee800882338f80044080321500bb60801c08375df00043880080b450800480803c1f000e38805e050b7400500806ca10211e480240800d3f001acc801c5fd8dc007e0802011001110808c,
  0x6c8d7c005208000b5013e4880121d41bc013208016b5005a60815c0795d8003e14947401d2061a58006207528c0034080edbb000e4c805c06596c0006080d12f006b7880ae082e75d0000948016a16130001a080095900e68c80a80804d1b01addc80e2084487f000048805a08016932bce6c80ae081893d00091880aa22369400280803bad004e3c801a08174f700016080120bb073d0000048058080049d05e34480180215f40036080017f08006fd00b251002c05343801a208027a70664a4827008579400a80800679a65114806e08315110000b8801601d3040008492d4c0010082598700078c806805bd2c003c080128f000bfc81b405987400240800223080029300b94d00ba08000ef080061f0119410032a81484001c31ef24003e080179b05511880721e4b4c009a037e9000ba080091d022eb4809e08009d9005c208006084528d0000ec80540aaef400120802ae3010fb880e8,
  0x817627000858806c3ae2a000740805e2100a17880a20800647215c8c813808047170148cc83fa08000f103273080200251f00064080b82b0006a8802402ca0000140800823010ef8806608057d30010cc80460800083025f8080020803e6300c43480100daf64007428eb24001c080959f000dec802481d5fc0138165bac026a0802f290b0430807283cd24003208297b90006c880585030e8000202442400300806859002c2480460524b8006608174ef00045c80ec419e940028036b04003e091b283000028804e08000a308003a903c945002408003710064e482981a468400680aedc4009c08ca5c00ea02885800340b7900000808071c30048b0804e02c0ec010e080010d02e108824604724c008e174810000e8bec3400647dba4c0036080403100054080380804c6100077080040a2a6800063135240084bf29440134,
  0x6d40c0016417318001e0800647007644803e08007d34385b0800a080248500323480421a87b80012037d7c00aa29a6a0006608088d3008b9c802a08242690002c080460801163009804805a0829a89000900802a27756c002cc262040022963810016a226b1400ee08006d34f6c208278093597d00001080e401a7c800104c7da8002c0857bdd00007080ee080a511000b7c805a08001df0749a080140801aab00101880120800cb50397ac8480941bb40022080ba410007b08054080028d555c4880543d854000200805c6f00568080101022a000260c391c00040800745002c6480da08038e3000898805801dd78001e1db5e4004808000612e6ddc803c1dd9cc00020801951001160805808010b109e9d0805008004d5003110807204c95403de080035f21f9b0802e08001eb0184d4801e08000a31280b8800ec13e0400580800d7903c084800c081df75000144801e,
  0x4e942c0086080013304870080e424b8d8000a15dddc0024080024b00a73480a20800dfd071d1881700380d800480868315000028800c08064210044f08024d201280004026940000863d5d0007032f610003808015b50ec6e0816c0803d9701f87880a8080022d554358803208121e10010cc80280802b3d00b43c8018170a3c002408023c90042cc83d802049c01ee0800301112180804c5d352800080804ee900065880b422e19000820806ddb018174800808133010036c480162a8430005009c530000c01b9c8001e04a14c0006080085d01d83080360858feb000074805e08836800b41060e0000c08d79f9000078804a080035503d3e480e4080bc230006dc8142080061721100880e60ae8d400240e3b0c000a08024790e8f80801408a5ead00002880ac08003b902d60080780800833ba2c10801a12278c0018031f54040c6b75940020,
  0x2f0cc0024080178d04271c8084022de400d00818dcf001bfc825e0c6cd804f20800035080003d6cf87d00260db60800400803f8b0007c8802610115c00280803ad5001e3c802a080187d000a0880080801391125908801e08000b3119f2c8018dd42a40042c18a18001c039450003805cba000188e739000b413b1880090080081505ac98802a0801b91001eac804c0816c2d00038480c008220af000624805c080f88d000a9c8004080029558e2ac802c1c4d4c000a0802cef04b33080440802bf9031498801e804274002a14ce78001e23dd9401c827e7a400105b4d54002659d7c0004e080072700501480c0080023b00fbe480e4080d4dd00292c812c0809e5f00b6bc817a07a5f003303e28500028080023351b5e0803c13ad7800180800be15abf5880784212a8002a30a58400181469f40012227ee0000c0805f99012108807e,
  0x3235800a808014e71393f8803c08002238e1c408012080002f108dbc805a099e58003c60f6300002080775d005e6c801208000952198c88052068c640020276094009c080007f34c5ec80ee081ce65000210800e627afc000c019f540006401230003c08000c708004b101d0d900360e18ec00040802d4d0009fc80020800649039da0801601b87c001e09be6800140800f0702fe3080701c64d000a808005090047a0800601b14400fc0803fd3003354805c080974300019c817e3d831800a4032b60037008003cb01aa008018080332500ddd0805008006f100551082f808003550cc6c0801e602fdc002006a6fc0024080008308000d3022b1500120801367014cc88040546d08001a0200fc00340801bd900f65480180801d75001224801a0801073006a18802a080374503599c810c0817f21001c5c80020817a53000f688016037a4c004e08001b10b3760808ab84afc005c,
  0x6070f000460803c1704cfd481220801de10b9600810024300000323fcf1c02380868dc50000248006080ce150007208068080014b6dbb50802e08012970076148032080098f01ab70802a080020b04a9d4802808050a10007bc802c064894002e08002695bfba88054080031307875080360d51a4001808169df001b24801e08bb8cb0000a880800916489000028801c0e8380049408001156a475881fc45306000b008056ad027700804e08018c7001a74803a08002950073508020080125f4125b0807860f64000a6080dbaf000bc4801a080a5d30001c0807208004a3080d1c800a08548150000488006082c569000084801408236030000bc80420873213000190804608492fb0000b480a201e840002a22dcac00420800c7320a288803c080017f00a410801e04752c003c08005fb00666c8012085344700010880a20800029080013910b33d00da019e20043808000f1080035b04b7110258024080004c94f6f8007241c94c007e,
  0x81ed9700016880780808dc50008e8809e0802ff9079724802808072b300059480020800be10923388004080010711fdc08014d435a800cc08002e3481f0080be08000ad71d27c80026b5a80004e878404000408000b308000df099aa5000cb1e094001e080205100391880740807b7100c7608040ddcbe0018e3b3dbc01e6024458002a080149901930c80d008023d500450c8014080c24d000e0c80280807ded00b94c82840447f4024a0788100048080187f268c208066826b3c0008080018d19058c803a0801cb5001290804208008dd02d36c803c080251902cf04802c0821f1900009480060800175031b70805835ea40003c084c3e10000d8801a083359300083c80360803e0f020e88803a080146f03cbf480800d948c0036080eb5b003fc880fa080115f00804c83bc083e1a90000d480242066140010be2d8c00140801bc51087f480163ac920001408002cf13b9c8807808000c101fd78808e024cb4000e,
  0x80044900711880100800407005448801a4665d4002808028df016644800e40d13800400cdf98005a0860da90002048024080052f0195cc80420802fdb004938801208006551b51cc80303d2e1c0084081577b001e6c800608044fb04dca0805c3e609800280903a800960834d0900030c80800801ebb00683c81f808087a900220480d80809eb3008aec806a2c0868029008005fb08007550031890198080024b0bc3f880880800529089dd881c8045d08000c049290005c07e8a8003034a858000c08000e508002c5062541000608000a3066454801608008510b5bd880600cb9e8003843a488006a0800de7006b1c8108080fe750005c4805607d61800040423c0000e08011c314b11480400a9c27500000c804e08000b308001e7079519000808019c7230f3880340801367007e9081e8080158300bb4080d6080089f5b29b4847007a4440036038cd8004e0495ac002864df34004e08000b305e5c080fc,
  0x8001cda4143880089f9b18001625a01c000e0801fbb002c30805414c9f800641e94e000ba1103ac001a0800e4b0057f88036032a44004e0803d75000dd0802e01ebdc0090023124000c089e4f1000084803245e9180010080015d05dc78800e080006708001850a3a3d00760800305070050870a080a855005bc481a80811a1d0001d4815608034d30146408030080118d30b16080180802e97001290808a080bf390016bc805008000530638bc800a08022850119b88018080195b048438800e0317ec000c08084a900049c803008099fb007964801e02cb48002a025cc4004849c45400160232680044080729500cd70800c087ccc9000058801238bedc006c0802bf3026944802a08016ed01b21880340800f25358f808074089f08002a0d75ac00240801b9d1650dc809a080c3e90068b8827e08067ab01e08c84bc080062b09560c801201b0d001bc0a6d52100000881080a2d9d70000088018,
  0x8b53f9000048804e045ccc00205200dc000c2d3d640022086b84900003081148751480056080353300b23481d4083753d0000ec80ae081ed030007e882b8367be8007c068bb000120284c400262f8fc0001e0b5a7400220615c00006080051703ccfc80ae0800c9500a698802a5b10ac000e03123800520811cc5000b7c81c40f9e44000c1f49cc00240800a7530d0cc802208111970020e880e004fb9800be0556bc00900929c40012080650b002328803218829c000401e984003207c138001c08002a50975308006025374001803324c009e0b9e88008208005270de24c803005ca8400d801f104022e09f17b9000018826c080c937000350801202074c019808027ef0e06fc82160800e0900619082260810c5b0001d48002028880000a0b9f04000e08001bb0323908016080199917c0dc801e,
  0x5df218009a0808d290029dc801e0801d7504cae88362086a7050000748042080033752db4080400800fa3000e40802602935c00280275040006080beb100628880140811f5900133080f01891f0003cd35cb8000604060c002e080001308000531b747104102ffe90003a08025b101056c80140832ecd000094802208003fb004e308080084a0ed00041080049de6d800561b6cdc00280800e570c8e748018080076d081cfc800e080035f019420803495daf800a2080155f0044048042080cd9f000f3080ce1d918c00540805f990020cc802e07d3d0003c08005bfca156881aa0800dbd03f00c822a08004d5003b9080066c5aac003a0254d0001a07ef8c00100800c6d39a7c4800e082b60f00020080ea0328640196161100001a08005ad016e2c82bc080010f080013702619d00860b0488f00000880180a56d7b000008800a4bcd2c000e080282107968880529f04740006080025100e8088048,
  0x1f27800243e8f500014086da93000028803c08000670da930807254ba94006a9d40b8008405097000441c572800be08001670183e4809008545e90000548198301f14003202fbd8001c9859e0003008002ab031f80803808001a300fdf080360d8fac002a7f099000300aa9f0003c06d348007e9a113400be036c00054ca8ed780002080058f0278d4802a0492d0001c08004c7080052f0052990080062e580004183090002c02a5980054081173b0032b0802e0804eb500066c800e07c83800460844c35000084808c5b852c0048080036d086c9c803608058d5000298800408009070212d080980800137060c80804c0800043047ce8810e08013910371048044086dc1b00002c8258c632e40082080013d037b30800e080d60f00484c800c1a957c00120541e801de08e97c100003c801803335400300801145009d74807a,
  0x80010d08002a1010359002422732000060808c0b0034f480186ac2a400100429cc001814cd24011020dd34001c084bd310002ac800c08000f1017ebc800208071cb001ba0805808032cf017430800e0b72a4001c080d82f00057c80a25be64801d6bd6b9c00c4080250110368c809e08023bf0048388034080068350208080080800e591b5dd0805e1cb7ec026c08260f300014c82fe08022250011a0810a063724001008002e7c4584c801808001b739d944801a080071f004448801c080158f00b1f08006080f35b0001ec8014090484b000034806a08016250561a880369b9bec0080080011b07d5fc806c0a89bc000a08073c1001590804a093d04017a08003012633a880e20304740002080062b0082a0805e08004cf013e9c80360801a2f0d8918802007fdc800369ad104007208013bb3060e88054082b7f900010083d008001370124e08254043388007c543840001a0aa8e4000a,
  0x8016cf00117880067629ac00301c46bc003a0802dc70080e8803e080bed90006bc85702156bc00060800abd0261108474080077300200880040801c2d0029a0804208040910033cc8048080008923bdf4804e08005c9d3eff0800c0802ddf007518804e08006f702e02c80140801273081efc80040803f0b00e01c802605b4c0001e0388b4000c0954bd700002c801802d77c0022080049d0a7538801a104074002208130e10003008060080071f021cc0801809c0f000123281c400b6046a8000a00800053162cc0802a054cfc00420803c01000438807208003b3151f14803008853c300006c803e0805b0f0021b880040839ba10000608098080201d08f75080340800c2500e658801e65316c0066028e00001a41704400520807f8d0002e881ce68c814005031ba4c0198080035501b1048606080031d0672d0800a5bb36c001208011fb006be8802a01a0c4004256eaa0005c,
  0x80ef1b00123880421b8fa40030080064900352c80300802467000c44805a084cceb00028080126b47dc00360e6590002a204604003a08001cf08006c500c1c90116080023b04793c82e20806fb5006b6881fe03cbfc001856cc24001c08005ad00792c802005141c001213b7d0000408012b50026b8806cad2dd000260659b403420800101080010f0388c1000a01fa34003808002ab039f44801208013c30031a880340801f9d01ea50804853b9e0002a080025902d2f48012175d58004e0803c6b0005dc80300861cc00540b72f4003c08000e3012894804e080045d843ff0803c24736800c0081fa800d808001e701afe8804a08ecd2f000034815a11a00001ce08006d94e4ddc805402082c0024c05184002071d6d40052326d30000e08008e9060c8c801e0802635000e18804c3aae20001e48a8fc0008080082302471c802e0804c330005b88050,
  0x8037f1008f9c8046080179f000e70806c3b044800960904fcf00003c806c128b8c0072027f9005760808a190048e48206080a759004418802a030b24000a085c5ab0000f080f00800409007cb081024d636400200803fdd001874801208eb6bb000038800c08042550177508016328a1c00060808e750003188020181028003c0800871297b6080220800fd3000e34807e0556e0000e08016e515ccbc802402821c00300fd2d400367cc0f00012305ee4006608c11e9000040802808004cd003c90800c0803b1b0011b880fe080047f08005510035bd000a0ceef8010404f3c003c448718803a80961b5500001880f0027918001408bd4af00002081b407d9e8002408013d5209c70802638a8a4004002e9bc0002081259f0001a0802e086276d00012c800e01f1c800240e7d60001c080274d06e688805c0801bd9021f70802208007455cbeb480fe09ab925000010803c,
  0x809725009c388016081127f0037ec8038082f1550000648004085e0030000fc803008637cf0001bc801408005f3609b4480480800d0f0728cc8010434d9c00120e41f80098080a3a9000b188016272db40048c8ac3c009c1c410c00125ec9b0005c05b88800180802b3f07e7b880240803341039080807c0910081000018800e051b9c005476892c006c080032b0c6df4800404abbc000e2244680046085023900011480e0084b6c100023c82040625cc0066086527900002881f204fd5404260a2508001204baac0028095f1c0024080980500048c804e01db20000624f7a4001a080cabb006fa0806a08017090010a480120805701001b1880cc080b713000330800608001cd08001cf040cd5002c0800edb00bec4806c080074516826c80120800233007ab0804c0247f800060807de900021c803c0623f4000808004a3712a0c800a08003b3080042d005251001e0f8eec002c,
  0xc94a68002808563890000488072082a8db00009c80122ed1f002000801fff0127d0804c08614ff00028880140f9a70003422021800200afcb8007ea78694002e18165000360800e9b0a91048266089d3070000988370023658002602586400160801cb7038a0080a8d20c30002a8c4954002a08118a9003978805608068170003ac805423b94c005e51ad28009c5d81c000141c2e7801360805093000aec800e085fd790000b08048049480003a0802329016d4c804a20e7c80034080109d01605080080800089080049d047801001008001910800199039661002c08174230004288064194ac0000208140f300031c805e0800ec328da00800640c50c006c10ec9c0060080dd1500251480560801003001cd0804008065a101aaf080020940ac001e08006230360108004083f36500004880ccc096f002be110a6c03860abb2e100000880fc02eb10006c,
  0x864fd500015080fe08337f1000644806c085ebf1000064801e08017330094c0800c62ef48001c080017b00fe10801402906800aedc42b4013c08008dd00963c82fa080259700120082001b3e00004c080066500e1788014080202903fac080c6085fe2500019c800a08000ef010920801a17e16c00463c7560008a0803bd1003b0480aa080063d1a19c880a60dbe9400200800e5d01723c801c09507c007e08000e31548d8803c79e8400150a30b60003208006fb0349f4801c080bdcd000abc800e080b01b007478805a08017630299848028080013308002bd06e04d0020d85dac0042618aa000900800199469f00803c080909d0056f88004143880005a08115550001bc808608005d1056bc0803a082309f000294815e080a6bb005690814a080199701168480fc081dcad0006bc80e40800443006bbc806c08023a703861482e00803445004974800e0819db30001a880246d28c0002802a1b000120a8f6c0092,
  0x157d64003c755c7c00120802047003030805a08000b30df8248008080149f0070e4800a01d358002c29852000300804609000440804208002cf2df56c80340807859006a2c809005a2f40096080903b0052c8801e0800115080023b0a184500e60800e35036a008058083f433000150817a16a4540216080391d00153080f039159001fe08386590001d4800802bae4001e08191710001a880160803cbf0005948030038ae400080802e3901007c80f006214c00a26b544800a8046bb8001202825c000a0800fd30113408074085e54100003880b208037ab00fbdc803e082d47b0000e88004080011b0e68b080140b9ba800fc08001510f09b0801c5c14980374a00fd0002e080024b07d0f481f8080065b40260c81d624da980046086ba1100002480320800abd0a484880520801fe717094c80060824b8d0000788018080287506c16880620806521001dfc8012c6d40000222e38fc0036,
  0x806377013250802a086454900007c805a0310b8003a5adb54008cd4590c003c13e4f400460895b150000188008082667b000208804801a84800f0080077303413882a004187800060800a6702d8d4803608243a3000100801008021f50391208036096cc2d00000c80420801633026f708068081b149001fa0802e080006d080017b030da5002a0cbcd0007e06ca44025a0813d0b000140819227a7d4001608377b30003f080127541ac008a7fdf28005c08032ed028480801019dbe000b60808189004e5c807208001cf080023303f5b1008808001f75e1a00802a01e1ec00060800a75255360814408008ef021d0880ce35d7c4005208001a56fe2f88044040310001e0805d6d000784808e028668001e03d5cc001e9dc38000300800f590092a0800603275400fe0804e950036f883b87880e800e008005153662d880180295480018080021d1063a8807008002f9080032b02da09001e,
  0xa84e24001a319d30000c080353b004e988004d0533000368e9d3400420800d2d00126080180807cd5008c1080480801c45001c2080a2083d8710002ac808c32fa2c0142080097101020081200801d950ad940872e080e68f00206c8046082b8070000788026c4c09c00d8080031300c82c801201f618006c204fe000040800869460f08800e08068c5013a5c8010080d9f100027c8008b7fe2400a0080017b245ab48006067740003e16dfb4003c0801979079c848028080049d01665c804808004a3090edc8014d13704000a08024cd000cf0801a0801b23005dbc801e0800b9900634080520800097080009d2f9c3500020800377013d48805808000430800083d12ba900360820f9300035480725d133801620b1da401f40864ab30000bc80a0095495500000c82f6080021d4f8940800a0800d0f713a54800e3efef0005824c7e0002a131964004208018430084a88030089c5c90000188018053bc80014,
  0x93dac0032a020d4401c80251fc00120803dbb0004488006080020900e51c80c40804c21012534807208001a5018b40801e08000c53dc17c800602410801080361f8001e291054001a080c59f000a288040169ff8009c080092b00c6c080a80802c810005d0801402141800700800fef01a47880fc0800095080015d296a9100060ecd0c002cd5283c002469e9bc000c080195b0272cc807812021403422b9b0803f00800e6b06c6e880580805e690005288018bc797800bc15f800000c08004c7007df8800abcf7cc00260803127002e78801e0849f2b00020c80301cd39c00160802d6105f340805a30e6dc0032087d6cb00006880300800a75019528801c3274b00002061d140040946944001808048970432cc80022720680064080003d080008b0541514030080094d07be708078c93e40001a02f194003a080f48b00088880060800925003b7c8054,
  0x528d800fc0de3f0026402dfa80384af59000344071a08007e08021d7015f348022085338d000048807404b970001008076210109508014130718000c082e00f00071080160804e2b0020dc80140808803005c24807c08001fd0150fc801e02e128006e06e95c00188b3b4c003406fe34008a081f7450013208008024ef0003a080317302b0bc802a08277c30009d8805a080038b008d5483560807a9b000d78852c08013450bcc10801e05da44002c08049730004cc800c0802b4b001e7c801214e580004ec8c1ac00460800137080028d05a709001e08027350006cc80180800d2100c504806003fbc400180820c4b000eac80081ae934000c080ef27000b6c80044d307c000c1d273401b2025ed0003008000b32876308012080006708002650237bd004e01c490000a0801307001164802c0230840066487aa8004e080244100349c80a009f1d6700000c812e,
  0x802c35006a38805608004e1a2de74801e564410000408001f308d0788012080006b040c8c800c02303400a80800d8b498c6c80480efe1400bc0cd444024a303d2000aa0800b470b6b94807c840d2c0030d8f324011a08003a10192008008080187105dd90802831d3a0001ebfbb0c001408016ed001f0480820807393000ac8802608000fb08a24480060da12000180816933000cb0800a3bbe0c012e01edc000520802aeb0bbb9c82e4080566b011b9c8226ac3548023019f65802400b10b80016865efc00120800e5905c5688014de1a9000720870dbf000034800c0800e2f16cea4806495ff94000831bf44000a0b2518000808004450800449004d09003008092f30013588034081ea6f0000f080081656a000042362680024080f53500027080d45028c8000408052ff001f20802408237ef00007880180276a8003808002ab3880d88058,
  0x2582800012027af4002a025918003499a0e0004e12708c0014133e04001c0800f6b001854816a0804c790061d0803a12fd74016a080064d031768802a080031301b3bc80480800a97068a2c804e089ea0b000098800ac5e47c006c684804005a08005cf052c3880080881e1d000068801003f9d8001408014b10523108076030e64001208000c5080014b01e00100a81cb2d004aa08001f703534c81b642117000080fa3a000283108f0000c3d411800620357a4000c43088c003ca0da5c00580cd674000e58eb78002804b10800b0a5c8a800de1dc32400640812e47001fa480a8c9f8ac024e0800c313e75f8807e0807939001634810e080ec1b0008e0804e08004cd00398c80284a8b540042080067fd0d850811c0a2ec802640802263001970800408027ef002778805408004195ba700804208008bd001b548042,
  0x801f970125b08030080cf55000190801c9837180074d93c7000ea84231404140276ac004e062c7800521155fc00060800cb50be8188078088cd7300004880020801b4f1dd74c80ac0819a9300086480480ebb84001a023848001c081e9250000c080982ca3d0003c0548a800180802dc502d908803a52f86c000608101230001088006b12c1c00720a9a5800149e3410007808024d70189e0802808000e307f950800e0809faf00ea0480dc08051a1001344801e080019923c40080ce3436e4072c0316fc007c01d274000608bb97500001880320ba4119000004800a023a900068112ac0006408000890ba2b880601bc5e8000644febc00a208020e3119c58801208ada4003c08000c10bafcc80300bcb2c005c08001e7416b94800a080003b08001372d3a21002a080598900042c80080809f3700044c800408003770066b4801208001b7080023308a5110008,
  0x9ca3c800780813fb70005888008080016f0347c8803008010c9001c48802808009a304693880aa08024b500148c80360804d29000628803a3e8b0c00f202e5b002b004629000302854b002301efeb0002a0f4604000c0819ad5000094803a0800abd013e908008080010d03c8c0803605e4cc002e0800f59044b38835c080028300c4408046100003d1f073480c00800f0b016194801a080006508001670d85810028192f90003c19baf80020087bed70000288046955614000c080138100311480441de73c007c080002f3e99f4806e03c6280028089b57b000048802c0800683005150800408071210003d8801e26a45c001a08163150030b880040800b1b0093f0804e13a7cc00de0803eef000588814a0800a5705547c801a08042530041b080225f39dc00061feea00020023320014a0800b8d243ed480840801a69000af4808231e60000e4080006b5c8de880ae080047f117c6c8206,
  0x802e0303bd4880080800ffd00822880189e003800044f4c70003806ce20005a101eac001c1bdbe401560800c73030e8882f60801003000de4800c245774001208053810185e08016035d2400389872540016283b48007808003b90e6fb881f2108aec00120800059076320807a01de34003666374000421db21c001c2d5cac00980cba5c00123c4bd0009c2163c8007608157b70008f4809e080082902ee5080120cd60c00ea0206a80070a43028003806ecf800f4038fa00384027198003c3be9e0009eba9094001cd5438c00960800013080042d16f80101d455c54800e658a0ec00360750e0001e0800283080035b02dfad000c11a9dc001c0e616c008c41d6f400c008021e9005aa4805a0802911003b9880120800bb9002b1c806a0807e6700eeb0805601da8c0046,
  0xbc9a900024080224f02e2a8801408007c9004e8080480800595357b90803408c4780006c38514001e080065b09504080d4080142101d7b8801808174fb000158800408006b90115e0803e88b094006408009494a4f0c802008017c905f41c800c080c48700013c803606a768009c080c2d500a420803a08003293c3c548024039ccc0074080286100138480641045a40230082c5090000ac8006080947b00af2880460801619002b5c803e08b89d30000408060080020b364a80802808000c1080014b092671002c03023800a00800ce314ce98819a08025cd076384809c03a42c03901c53040022080015102f4d8803608001cf0559d4808402097c001e0241f8002c0800cb90127c0802e080094309db84801e0803d2d04c9c8809e08085d5000bfc800a080029305263880368f0d24005a0e3568006c491a6000b68b042c00a620b4b800b6085b7ff00006480644c656c015e6752c80070,
  0x9fe44001c080677902441480620ae30db000008803c080074f0062e0800a03fe640024080204d000fcc8056080065b07f73880160800a392bcfa4835a0282a80018080fa2500049880260804bdd00a2c48012064d480058c95808000601b27c00380576d401200b2b0400240540a4027c0b255c009608005e732d340801802bdb00078081354d003fa0801008020690061808078cddf70007217117400600801f0d03af5c80140803e6300049c80947b20ac003c080615500257480140801ee315367c80040b4bc40014089eeeb00007480dc080033d0630b4800c0d6b24006e3d21a0009435929802e4a39730001e0802e25013fdc801c04afc4000e11752000b4080009d03a2f8809a080f0670002c48054d40b44000208006c51750888046080016101a3f48018089163f00009c800208012d10bb4688048080173300108880ee0800a8b1707b4849e,
  0x802bcd00f1ec8006475ae8001e08001d33f60cc80140800b5d8d02bc80a008031ed0118bc80c20801837000f10801008000df77d4b0804408005650029d8818c0800c95003cd081b4080341901b588817006779800e40a4600030c08017f30011a8804612d20c004e0f90c0003e080c3ef00051480840807ead000394801e0800ad91f2500801c08004a9b41248804801a238001e1ef5f4000c0fe3ac006005fdfc002a080092b0965d0803e4b25240036911458000a080016702cd9c80f208b4281000050801608002c50c996c803c0b5b24000c0217d40054af2c8400e0d96bf4004803d714047e087f3cf0000c0805001cee0002206e7cc0038080016f063bcc80404a169c0006083097d000a2080966bae6400385aebb40082080229d0137408126930e4c009208001f30800397016f3100225e48bc002c051e54005a080006d08003a90592010036,
  0x9b42a0000e08065fb00b18c800a86e8f00032213724000c08171bb0000ec804609e238004a082cfe3000ae4806608000833d2548800c080143b0046d0804c0a6f080066080575f0056f485540813c1b0039ac80f68d470800120bca9400166c31f8000208054e9010e44802a0867333000070801cdadf48002a080074504aea480180805bc9000da4801ea788d80036080025f1f023c80300d454402129e15d8015408008ad00e4c0802c080079f02b6e88046021eac000802af3400d0081b56900119480200800cb90072ac8048080747b00241c802208026d50014e8802c090ad85000040806408177c7000888808a021ad403b61d06c8010e032474000a0b2908000207e25400281ddc84001e083ecd700019880480802ab9001ed880380748d800280812cf70028c880da4d870c0046080116f0035b880b0080006108000ad0a94c9001c083ecc30001508006,
  0x80385f0187a8802a09625c00ea080078b27256080340800d81001e7880960800f4f1e0fb480de08cd30012c0805f5d005f58803c26ad8001dc03c478000c02cc90003008002f901bbb0800a08091bd00aaf4802009a927300001481200808f23006184801e4275800052080037104a40c80c831789c03d23adf3800660c740c001608005f30025b0802493d9c8000c08006552b4850803e5478bc003401effc021808173f3000a3c801c080013d051c6c8084af3d0400320805f99002c38804e2e6fc4000a72277800740815065000100800a08153e50004448018051e9400180a932c00922f673801f60802c81000654813e0381000020080006712e4408018aeaa3000a0022ef0016e052bfc01b81414b40030081e0f10005ec8022134e2000e60534ec02cead5ae8001e0d71540002021d58004c,
  0x2a360000e08006830314bc80100f2acc003608049e7000a68814608003d70074b480282d2d84002c081c9c90000c4802a080b051000230800a3bb9ec0048083c791000114811a5f500801aa08000671e560480120802dd30471608020080004308003fd042fe101da0804c2100049482f8a77edc00320a1b70b0000088144080010d080023b07bcb100f47cc728008c080328d005210801001fcb0000608184e7000b4c801a038d1000700803c9702787080140804d95002bb88046079b24006e507c80000a08005095191d4803e06ffb0008221dd340062065398004c55d55000b601be2c00f408d83401a4230d9c048c0800eb717868c802a235fc800140802db300cb20800c0800c61001958809c1c4f50004608002bdda598c800251f680003a03606c004208017b911a858803608304af00081c8218048ba40004ca7c94000208002950091a0800c,
  0x800053080042510e589056c8c3c50003a085e54f0000fc800608005c900efd0800e0e695c003c022474000a080012508002650973090024080177b000fc0814005c0c00010035520005a02790c006608016e50011a0802629edd400700800ad90227c4802608009777e0518805e08002090a5a5c80600255e400500800013203bf4c00a0803d7b007b488026081141f002924802a081f55b0001b880160800e2703765c801208012bf001248804a174f2c0030080264b004d3c80a208211a9000d90806c1215e803c07ef7a802b808c1f8004cb574f000140802e0d069c68806408005cb0c390080420d64340066100022308e7d080a89dc1a0006608018350c3e1c800c0b0fdc00620812eb1000e488048080138b0024c8805e0807a650034d480540800097080042d020cad001eb01a980008a3e8780016029d540024080031d0084b480b4098758500000c800608007eb00ae3080560800751008b9c8022,
  0x80554f0231c080300804255022e60800c024828001803b598001a93f71c004e0800be9002168804c0b68b0000c2ada2800140801807004d308012325dcc00220253f800320800e59003c0480300800aed24b7c4801c0800709002dfc800e5dfa30000c2c24f803dc277f20000808002231a09f084ba0cb3f400020801a7b00407880420a8a6c002a328840010808c261d000070800408001f70a88e880480800071080007f1da2b9002a023bd4001a06679000520ac3140008026e54000a4518d8006eab3674005a08001378ef1788006086cd4002e0528f00020047f30004608001b700b3048002082900004c080003d08004cd061b49004409322a100002080608ba260003a0802d07000b34800c6c1914001a0804c93041320801208009fd1e8c248034080972b00d584806608004eb01f63880449d9180022e04813c014e,
  0x802a6d026028803008007cd01894880508c17e800e40c49900010080210d05bc50826a0824a87000204808c0758a40034073c8c008c0806efb0142f4801e02c278001c08008050136b0804209378c003c0800c730076ec806e08015671f016880ac08003ad0168008104080044f00e49880f008682a500020881b605ba6c02b82e0f6c00600803c0106a9b4802881c7d4005a080ea6d002238803008e4f71000048804804a178002c08018a70044b0801c0802351000dc8803c080015102358080780802173011e508044034378005e0e064c00da083ca57000508801e08007d3543a7c803a368aa80030083c60d0002e8800604d9dc003c08009d9001a3480d23293a003386d0e1001f6080f80b0043bc82300456dc00160cbda80042065454003c032ea40002768b08008e0cbd3c0002080018d00a5f880240d1330004816a4800160,
  0x8011fb0ea7b0801e080125f02340c801408525950000ec805a08014a103d7d8801e0800233007c94800a0800d2100379880060800125080018502cb8d001e08015910023a0801e14f85c0050080eec1003214802a0ecd500046080079d00615c80120800f31180d8080360809c2b006ec4800e08005cf0cafe8800a080101f015594800c131c9400c6093540013a087e7eb00007c80b2080025f080056501150900481693f801140800035080003b528211406e383534002e08152d70008b8803c0807f61004e0081266b4f2400de0ffd98046e029b8c001e08005d50200a0800e8366b4002a0800fa705d4d0803608118b50000ec80300537d400062916b8003608002090264d48060082774000c42908c001841338400760997d0b00001881320810223003a8c81d6071f0800a0080f079003ee8814608dc8c001e081768900092080103e2b000026154edc000608012470047a88022026ea40036,
  0x1cbec003008001eb018cac802a0800a9f05794080280801795000ff080502f28d0012a28faac0092169dc800180802e0701824880069d8094003a22fe78006c08002c500e790802a8ac984005a01f128002a14bb9c002c33d354012402c8bc015c0cf26400140a159c000c0801a6900dbc480481b9a1c010002e77c02f008002dd04310c809408006fb0194948018081f8c500123c802608e8c8010602b7ac0212080142f13dc688030094958002a0215cc001c08030b90080ac800c071664008008093110098e4801608006b9015c7880420c66fc005c42971c0016080741500750080e601fce40034080041b4977cc800e061510000a0801b3b026c94810e08000e309f780800608055670004bc80e6026e180072022aa401261ad48802e208141f500058c84802bf5ec000a08000c10aa5208048,
  0x800cb50324e080226a6adc004a100001f885b78800a52a55c00121853d000d208063d900083480500f97f4001209dbb8001006b718001a0226b4008e11593800620800f0d0f6734804e0800be146a498825c0590a00134550438003c0810cd30001408046cac68c00260b2179f0000088064080006702f6a0803e080187d0038a480160800151011598801a080094d17e12c805a3fe410005e2f3e5c00426b36700024076b78004e03567c00b408006df009714802608ae535000028800c39136000300800dab0d64c0803a029844004803951c0066776010007e0819bad000b64803625f21802a8922808002456e010005a0801f0d060e54802e02f160001a0809e17000dfc801e08011a703c0508004058b48001803ea18000c39c060003c0801d7b0299288036080d20d0012b4831e08000bf75ac808206,
  0x823af1000334800a21ab6000de08016f9029c64805036265c07262009080118080055d0929b88006278034000c08012c100111c803008002c505a5f4809c08003c70056c4801a0807cd500b798801e670a5c00220808eab00538880a40e1f700004080023300a0f880420800f0b2caaa48054081779d0000e4803e08026ef001460804c2e15f800e60819d590019648018040d2c0024050c4400720800ef93b30e0804602586c0054080b9390012cc808610156000dc030018061a0818e83000a9c8010080098f00ad34800208063410008f0804c080003b080006d325f0900240a371000aa0813ef100010c80a6022830006c0807ba900c048801808144ad00112880320847fad0001648028080041b202a948026071138005a080131900bb6c8172080591b01dd3082a2080356f005ac4801008b59c001441e72c00a21d2fa000060800e9b00e4c48018080c311000dcc840608001cf37baf8805c,
  0x8077a70055bc800e510a280072080aaef0035ec80a64b5568002a2b2294000c080c0370024e48066080038bbe2c908044d41ce8004c0821d0f000c9080720802eb1005034801ac5b1f800480ea038000a084469f00003c80020806641008590804e5309bc0040486dbc001a0800061080027717d401001e245554001c080181d000e0480240804b59000594806e080155f0f97e8808a29158c02880233d402d46739ec019a4f9f58002e090c54001e0800dd332c67080c008002dd0800517010d71000c08001010800199097e19411c0800d13006500805a080036d00589c814a0804c4b0085188048080024b016aa880040804ab100036080a8123e10006c081cc250007f88020100001d3da7b8803a08014331e666c804e080ff0d000648803c08038e10014d0801e035fc400063075a8006201d0b400c0056a1c00120800949004180800a0803ee10017f48020081ad4900018480460e92e00056,
  0x335ca00474040f98021008007370a2558800ebb3a24001808cf767000074806601d2400090080130d0a2560802408000670497c88076080281b0cc8ac80060802531000ae0800e02aba400040800d552d024c81f23c91c800021e467c000c0800aa921125c801231de780042080413f00356c802e01bc48003804b208000c0800a97001f7080d8129e8001ba080363700074480080800679027b2c805e462fc0005c0811771001858802e080049d240c84801208004c7077b08800e080128f19dcfc80a008002a10074c48074080056514e06480460800cb900da88875ecf5f54001e0805fb3007340804056c1c00006,
]

theorem S0 : RSFrame.seg 52999581000000 52999581997492 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400414404004110504114404114110000414414114510504114014014110404010404114400504504010014510104400414010110504114004010410500114414114110510514514114554154555554145540555555114515515545545551155545515554555155555145455155515155505555555155145505554555555555555545554155555555555555555555555555555555545555555555155555555555555505555555555555554555555545541155554555555555555555555555554555555555555555555555555555555555555155545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999580991808 0x0 D0 7532 = true := by decide +kernel

theorem F : RSFrame.finOK 52999581000000 52999582000000 52999581997492 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400414404004110504114404114110000414414114510504114014014110404010404114400504504010014510104400414010110504114004010410500114414114110510514514114554154555554145540555555114515515545545551155545515554555155555145455155515155505555555155145505554555555555555545554155555555555555555555555555555555545555555555155555555555555505555555555555554555555545541155554555555555555555555555554555555555555555555555555555555555555155545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999581 * 1000000 ≤ n → n < 52999582 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999581000000 52999580991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999581 <= b) (hhi : b < 52999582) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999581 52999582 RSData.cov b hb hlo hhi
