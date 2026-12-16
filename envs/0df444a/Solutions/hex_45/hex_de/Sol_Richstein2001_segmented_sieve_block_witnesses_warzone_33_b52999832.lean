-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999832
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:07.20947+00:00
-- url     : https://prove2.me/submissions/764748cd-c841-4daf-9f7e-877ece546b8f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999832. Every even n in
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
  0x80005376eac880a8067908001e08005cb454df4807a0803c01000448808207ffec0050086dc0d00005c804e081d47900188880360800e17002b9c843802ae7403b40807a7d0002ec80105e57d40006085b6570001088006080032b034f44800c1c808400560800ffd001e88803608cd74d00001c8006547570001610c8cc001e07b048000c08015912e5510801e080d01f0004148038081e0cb00009480883584940006080006b080011b0506b900a2080172700f7a4803e084503b000148803608114f50034fc80640800fb301848c807a080046908006a30057810012080d531005284801e080073795356080281bea30003613f6ec0048080612d00066c80780bcae4000e2d6848001008003fd00c2e88042080074b17b254801808064f9000c8480120414900012469434002a0801d890026b8803801e808005e08438950004d48012081ca47001068802a080006513f1f4804801f5e400b408001a504613495e2,
  0x800de7036f308024080007106fe28831a2f01940316080510b00a2d8800e449bdc00060800b9308e00080280808ed30058b0806c08037f1002b388006020b2c014c08000a7065f54803c08001af02aea4807c6953f4002c3a8cec0022087fa80024081823300066080022d90c40070230a5400ce139ae00060af922000362940f40004060204002a0536b80012080c839004a048096c26c28004408001914e3400803408001b103e3b883140838c8f000230835a081452b0013048064080042700dcbc803244c8f0000408118510003d8800c04b45000b4093c78003808158c500011880300ad7880042b78354005e0817a530001988002080017b08008bf00ae75009a080033b019440807243566c004808005db176394800c080035f1380cc805c080018d0afe44802208093d70001c88042042b34000e0b050170000088052080b6ed000744800e08005d16695388058,
  0x1000097125cf481020809d3d00a8d880060ac50c002a048af8001208005b300b19c80060800107080015d051469007808016c3000a68803017a618001a080b5d5003814800a035880006e0c91340022080092301bd20802a08097250001d48072080221b0006a8803c080026508006a30075f1001e08003f100b2ec80320803463002570807209e1bc001e081c8e900047082260801ca5005d9c81be6c66f80034080122b001a40803e080043f02b204802e4dc2f8001e1a13e4008608982c300002082b2b15dec01ce09930eb000020802408fdb800700800955015cd8802a1db1c400420441600030063840002008000970800133024e0100580806415021b70800c03d8d8000844b1a8001608000b50e7d74801808015830219fc80240800679015c8480260826c0b00018880480800a3900a208801e778fe4007204a648001c080035900d23080065264f40084080bedb000a8c802a0803d9d032508800c,
  0x800c31153a608072080cee70032a4800a095c793000018801450aac0002408028df0008488058083bb9d000498819a08014d50bef6c807e28a96800a606192c000209d948000a749544003008004190364d480261cbf980034080399107422080480801e4f03051080500801367025f10806608018c7064e7c81967b08b800140660d0007008045d90194d0805c084b14900003881780bbb48002008b6a8000a08000e508006fd021055003c6b27c400322f5478002e0800b5102fb8c80d808f6ac0074cddc8c00fcb12224039608062dd005f00808a0801d6902ae3c80106d584c000e172030005408182350000e880340801115041760808a080065501c0448006995580002404dfe8004e1e020400061d83b00036048b0400f81e2a4400de0805053019a0881c8080acf9004eb8804657fc5400024abf2800ca0808f6900042c800c,
  0x241140078085e17b000054809c08012df07cb0c8012085ef49000090802a08016bd07247480064b40b0000c080207d06c3788042a049f4005a2c61600002504074005a08001850a72d880160839b2d000444810a020f68005a080975d01044480ca0800dff00d7a080f2080038f6f806c801c1d1ec4010e08ced050000788012080085901644c805608000e3043f78813608300f500039c8308082d0ef000104804616b93002600813b79000470800610231c00960805d31000d58802e4e3fcc011a084436f0000488038217c78004c08000d30a8f00801e081d5a90000fc801e08005b30080588038418f4800ee093114009c0805a67008514801a1d2a9000129f712c00960829bcd0000808018080489701c6d0804c08000c108000df017b6900366b78dc01040801aff00400c8106080009503bd18825805347801dc08009430027b0801c080a72d000b58802cb17e4000160f19a4001a,
  0x1f108001608044bf012ce480024858d8000a024c3c0024080000d2b61dcc03c0800bcb00cef4805a0800ce509e7f0808a0866ce50000fc802c3b88d4006008012fd15ddb4800a0327f0002a030cb400207fe6d400100806c59012dd4801e1210e000480532500054080085100b77880300f7f3800240802737026940801a04d3ec001c5e827c0024024e94001e08081af000bd08056080028d0800335006a0d000a080014b1271708008a24a000084081f0690001a8802e080016f19fa6480541000047d1925c81ac6a457c031841de9c005e039ff0003e09ddc2b000014806602a24804b08436980016080052f2849f48062080ff9d0002d880104877580002081155500125c8022080c12b002e50801e08049b500117c80386cb0ec000406c054001e1902c0002408003130067988014829970000c0800dd3001ac8800c0800515002e608022,
  0xb9fd80070c49848035408285bf00033081987ba3e000440da1c8006001a1e8001206026c00120802e25005b90801e08009050097f4800c08007e10a1534803a081df8001403b42000720805d4f00cc648004080044902cae48018080153d00566480c8229114009605dc58030a08000df014d0c8048124a7c00d21eb580005602456c01120800f6b053370824604694400c290b7a000541eb82800062b5eec0010025104006e09e2051000010800608031910006a4804606f6a80096094b24002a0805a11001ea8800608fed4001408000c704a084801808041b7000464802803a314003e08006ad005d28809c755ad00076080d76b001a64801a19e71000460801ec70a307480240cd9ec00ea080263f000e58811606209c007e505a8004140275180102080dd5300321480b408086b3002bfc82b2,
  0x8adf2d000028817e080997d0049ec814c08006a1c96014807c08058f100063c800208080cb011378801c0801df5019710802acfdc44004e1c7b20002a08003cb00927c804e08046d502c1308114097b78005616c72c0108203a4400100801a8700666c8008080108700142c802a05ebc8001c35907000740800a9900c898813e0801b0500187c825e0800cb5502810807c22348800ec2ac52000040800115024a088062081f1bf0002bc800a0800a6f0657c080900802419006120805a08009e31c59b480066b8e60005c0804cf100284881ae7882bc0312082df590005b8801a01d6540028080031300660c80140343040024185e34001813e2bc00100800d8b0e649c808a0b787000505d3370001608a1ec01bc0801bbf000e6481140800095090024803e242ac8007866aa78006c080b61b001220807c4c6b78001a40ee6c00128cb390003c,
  0x1ac7300006363e64002a357a5000501ef7d000e80802405003cc0810208055070029f48044127da4003608002cf01a948804c080009505ab108024b31978006e080074b0ca27c80060800e9b07c880808a2760c4013296668801e48de7c0002a1d8a94005401a544000804bae4000608046a900a6888028080da770021a88048148ae800a4080023b01ca0080d008000473d8de08294094196700001880d433521000301751f002500813e0d000bd0800615750c0036080d289001668801a1f11d4003a08077e100a830802c03fc38003408007138690d08122638b6c00cc27d74401801dcaec004608034130016c880140801a2108fae080160a2037f00000c80680d8f5c004008696b5000234809c0365dc000e08054350179908028080856f0030008056080071f005b1c802a080055192b30080b8080cedd006c30816808001eb02acc08074,
  0x8139310003c0800c0873f1b00019880da085d4190002448066080e73d00015880780dc648003c0b7dc00006080cdd900011c81540800a7b00674480420801a05005418800817e71800120802fcf00850c800c884524008a0804f91021b3880d677ea7c02900d0dcc001c0803ebd000624805ca54cf4001e08000170ed670c0160855add00008480b6080b49d001f588088080703900877881ce7718c4032c0802353003b8c805e0803cd10006488060cb1888008c080df990001008054100378003c87982000182ceff0003408007c3a2718880268401f4003a058ae8003008012df0013c8809c972690000e29eeac00de314098011876e91800fea9e6dc009a0801343036348804808061c90003488002022c0c013216ebc0000c08040eb003bd8804e081e90d00092c800a082b4800a41b5ab000c40800a49001788840a08004190b096c8082,
  0x117ac800500800e75020498808a080037709fa0c813c08002b3070f2c800e3b28d000100dcb30000c08002d74b9948803e08003c7080042d0071e5001208013570446d8807c1a46c000c627870c00500804855002054801e07ff780060082b95100068880241e509003640801d3900b538854c08e0ad7000030800c0800db70037c8802c15c50000b80802593056730800c0808df700ca088020560d58002e080009d080019115a4c5003801ab64000409e42400480421440050081b551001edc80123fae10001818c820002408045f5002a88800a1e44c4000e02bd980024345d60007e05386c004c0800f476516fc8048080011908002090571ed00f059d5640134080098500d44480fa08008151a694080fc4cde38005c0261d000822bb47400560800e71075ee080480812a2d0033d080340803b7100d60881760800043077abc829e10000470a02c08006096da7900000c80ba,
  0x8069830055ac801e08011a70074f0806c08784db000068823808006cd0a9c688080080166d01b8a8804c08026050024f080f0080004908000836b1d51045c080009d0760988020080440b046b58804c038ac000020807bb30099ac801c08cd18300005480aa07ba9000420800cf1025ab4803a0803aeb0015a8813e0444e4013e0314400018059130005013a710000caa3de80006080179b10a0a4801c01ba74008c0800eb900a4cc8060043aec006c79cd6c00060800b8d01e478800c02b340001208271a30002ec80c4080508300081c8008085b2cd00004480ac0800f7f0d8084803c2d59940038080007f070544801808005db004a54834808005173078bc813c0b8d1c00e0048e6c00c60805a3b0188c0805a081cd4d000394804690e100004e080003d080025103cbf50054081f0e700045c804408001a34969648016080f42b00082880180801aa703dcf88036062f6401e8658e34000402298c001e,
  0x8157e50000e480a43cfeb402a0371414038e08000d30134708018080238f001200801208000252b862480020801df900b9a8806c08000c1028900802e098121f00000c803c080139106f594803208001992973c8800408000df0690c080420800a394389e48098081012f00358480220809fb300abd880380800f530039588052c97e9c0074080bc3b000ddc800a7cf428001a08019a900a9dc80180806155002d348004080013d02a984806e081af8d000590804c08000ad080020b02599901e608024a100d1ac818009f94d100000c8096080016f0114608342178b0c02640800e170082a480140807f610014ec8036080065b954a00802a0800133011594801e323cf0001e11227c00480800f950427648012080033508004cf00488100280800059080011902b6b100260865a190002148048871a2c000a16bfc0001408002a5005e88803608009ef048af4801e337ff00024082ab5f000208800c0802b4f0412f0801640dcac0086510698000401b0900002,
  0x1f20000420807b37006e648068030d24004c08324d100021c80507829a4001602ecc800c80419780102774c14019204f9f000240800bc3145598808e080026b08006a300dfd50018080872f0018cc800e865960002a0802c23024bbc808e0803c1f064fb08048896a6000420801d2301fcd481560800af301377080aa019eac01904071240272d5bf180016080205100092480181bda7c000608006a10087f08062080629b017d4c802208da909000048805c080611b0003b08006080162508c794812a03c39000aa2780fc011a080a3ff000cf880e40801a11004a8080c01fbd0000120801b311019e48042ca2c380078169088000408005a71256a08018034bf0009e0811c3f0029a4803a080a11100d08080060801c9904eec48006080026908004450066a9001e0800287040d9480300c53ac001e0820b9f0003f0800c0800293143778803001fff8011408016d9004050810e,
  0x278480022033384004463a844001e0844dd70002808018080ffa90004308028080aa47000300800e0809167000db4802e0801181020088800608019a30023dc8036080254f01ff50800e082179d000484800c08017c90025e4804608004d500a9b080da080e84b0052ac802408001a597d8b48006080fa9d001ec880160800f252cae4c8008067da4007009954c00de9a57b007a43e48880020080042501ed18804c08013d50b265080d43add3800540800827003e00801c105df8001e08073df00284480086a930c0034082839f000714804e5877a8000e10144c001e0803307012460802e0800233080033b00b07d00ea08030d1000cf08026299234001e0823c2d000068806408065ad00042080500800e1d001000800a0fdbcc000203d5f8000608005e7007c4c80527b9e28001a03ef2c00be08003ada0c638814602af3400ae1be7e0004653337c033e3ed298004c,
  0x4b29400180811abb00192c80260e4920007064c5c00012480fcc000206f718003008001f310d5e8806c08000b50150e080480803979007ff0802e30b25c000c08645bf00003c802608000a70a5ad08006080572301a7f4808808005ab014064808c080351d000a3c80ac02f40c004408001d308001fd0089bd06a605e2f0003821cd40000c2756c80046067494000e08006a101ee00801008004bd05ece0805a0800b3f582744801e05bef00078080021d06900080bc0ab1e3700000881540662a00014068668002e0447fc0024a1fe14001447791c004e100006d0ff250805a0801733001fb4803401be7c000278d1300034258588003c084b2b30002108036080c499000174802c0802b6f00f524806408000b508000d30658bd003e8a18b8008a081351d00162482a44e54b401b0080401b002ae4822a080222b0027f8839408003590188d080140259180030,
  0x8276f10008b880b00a7c3bb000008801e085222300014c80240c5474001c0808015000ad4801208089b9011aa880860803d3f011354802e02a8a00032051644006c08009a909ca2481ce1e1c4803cc081a95d00017081b0044cb000401b3e70000c0800871428628802a080142f008ba48060080e9e700024c800c14823c000cc1bbf4004e345dc8001831a1a800aa08c9e4006a080026b52044080680801b7300227080b402e9b8001c08008bd0b073080d4915c28000a03192c000e08012b51b13d88016080017b35e22480260800199a23680802e08012b316e17480626912e0000a021b0400aa0813987000218801008020ff002778802a080002908001af12b8bd003201b9e0008e0806cc70006248296268df8059251c2dc019e08044450012a88030a92df8002608007c3027d1c8064080026928c83c8054080201d0149ac8038044264001818a9c40010,
  0x3d5ad4015008001750d866c807208863800440a726f90000108538080201100c6008006035db4001a01acc00028080063d005190804402ee58000ac288e4001a08008e9017ce0806002a3a0005403b8b8001808000c508db6880240800aab076b4080040803635002e38805a0c4a1c00021d1a00006401ace8002003baf8006645f44c005e024330003808002931d270080640820cd7000588800802234800602006c8009c33d910021c08000670228c8800408000b317c7f0800208c2a7d00001480ca0802a2f00628880aab9a6d4000a67dc1000920bf307100000480280806ff100915c862408001c908004270119f500320800b110de170802208004cf02ae4c80060800059080007f6f888100080661f0000a08033f10006e480060801f1b00aa10800608002f5025b84800c5eca340042081244b00244880240800167099120800608003b3013e0c805c0818d1f0020b4800a,
  0xf9948050a08022e5000924801808a871f0000848014083c8c001c100003572a20c8026080123703a4f8801801c148001808000e3080075701a8790022080011508001c900d65d00c8080024b08002570062bd000a0800ed1013bc0810a454f7c001e21a5100010080046905d5d0802c1816a800060815d570011fc805a08c8d800d6080223100225c823415566400c0100007114cd848030455c94000804b6a4000c08005657360b4800c1873ac0046bb9fc802cc30002000a8080018508002b3018911020e0807c67001adc80bc0800fd915a0dc80a8035174001e08001a503eb708034023928002408004cf0054c08042cbef2c0008039fd400060801f490540a0804008000d30157e0801a10e5ec00360801dc505a98080100945600072080e8330059948012080132719ca588086022c94001e099350001c69a608001a021ac40024080253100765481fc08008f5779db48174,
  0x3916c0016d2a920006211436400100800b5719d6ac801e1054800054dd85a800120808777000b04805c04ad8c00106495cc001a08005cb0241b8842c08042d300a21080160b880c0036080026501a2f8801808007ed343a58802a02af9c002608094690067288070173f58004a033f6403c435dc3c012c748224001e3e88a8009215ffec0024080075100310c801008000257b9774803c08002a501b33c802c083611f0000a4803008000a70c6ecc801225e1580004080031d0c15f0807e05786400121ce0900050080009d021a3080520802225010464803258eb98011a0803cf70035ec804214905000042164f8003008001cf01cf988078105798003e0c2164f0000048084027c5c00ba2863600198078fb00022029f64008080c47401c62c3220006032b860000c38abb800a8,
  0x8000c702b200803e091f10b00003480243adc14001608008dd0296d08020080e7c5000430801e0523f400160801bf7018fa8801a05b874000c291f8c009c08180cb00031c80f601ce280238d68a38000c080100f008a30801e49362c003c0823aad0000cc81a04c40b40048319fc4000c0800d8506aa24800608c724d000028809408012af01f020817c0486280342080021d01d2fc80e4058f8400520801253009eb880060c83dc000c080152504c0a48078080030501737c803e08018b30452c8800a0800db702dbdc800608001f302b488801808001bb0800259009799001a08006ad88d32480ca087e71f0000f080de080652f00b934800c0800e2102c70c80120800dab0018188024080207d01b9308072080051700636c808a080130700142880140205d00034028a58016a0802f1100096480640800593119ebc80140800a9901d9148004cf396c001e0810a2d000cc080ec2a2bb8001c089d6f90000908032,
  0x5c2640090119b0401860803e2900d268805208a624000e08005ad00bd68802e08004cf01f7ac808a0ae258002a080828100684c801e0aa6b8000e4b734c003a127788002a08006fb00306c8024080084100585c810e0800f670020d080a42ffd88006c02b3d002e27aabfc000a24da8800081abdf80022080076100b91c802458ca94003e080470f0069a0801c1f7dd8007807f7e8003e0800623003ebc80280800301006b1c807208002a50853988060081ef89000078802c0802d6500bcb0802808008cb3e0e208054aad0180048045a38003622404c002c085e56b0000948010080ae130002f48014019f7c002e08006c50250808078080025f0476d0815c09dec3d000018803c080159108292081a00e24e0001007e900009808002e7058790815c08011a1080db8839a0b1564014a04839000300800d0300b6d08032080121d0045ec8046,
  0x80042d023d048022983088006801c1680028c6877800481a764800da080855d000e6c81c00800dc95edf1c8170086542b00002c803408018770f86c4811c6169ac0046080022d065fe8802456adb000260c248c000c7daa3c001c25794c002c384a7c000a24a008004209fffc003e080179f000cf880e4081a0230002e08042080becf0002fc82e8080004727ebe482340800d010082348010d8bed4000c0803b39000ce480500888bd100008c80186b859400300802867006b24801c0801d4b0033cc802abd4f50001ad0de0c0010b129dc00186fcb1c003c0211bc00b40382bc00c808036530009ac805e0801a0502a000802a2e5fe400ba036ee800440800a6312cbb080d20bded4b00000485a601ab400004085053100004880024f0e5c003a04494000067da684003c17ec14001808107fb000d2c8074,
  0x83394004203a8c000360800e7511b5b4800c07148400060800a49020a30800c0252480048080690100079880c66c2f1c000862be3400540a1d040090617bac0018081d4af000e8c804c2e061400de020b2000480801fff14f010803e08012fd06de948064b97f3c001245826800240e3520000c08024790007f880da07cfcc0010041dcc004e17adc8007e0a140c000e0802bbd001340803c0806ccb0002c8804808ba0af00005880ae080ff4d00203c82d011ad7c00780802c4100c55c80600803b5f00ab948262080035500ab788042219d140012080002f0886208036021744006e06624800f00e82b8002a0cb4139000004803a0800829034dd0807a02626c00825d04c800266210f4003c2db71401b0020a4c0046080320903d63880420809f37000474800c08148d5002b2c80120800359006c48800e,
  0x80010108001eb15d6010036080032902fa14825c0802e8500153c81dc08566890000ec8090081ce05001ad48040080bfdd0030cc806208003a103f5c0801202404c00700816f6f0001a480908282c4008c095078b00002c804608006c52578c880a809bc17f00001881fa080824500c08c800a08000c5040aa0805cd03a68001e06e21c00126aebd8000408000a708001bb04c98100240800e573ec598807e0800455152ba4803808002937e6724818408005cf00f8c480fc87297c000e57a9100510089263b000050800c842488000a08cd49b00006c80120800af30daac080120344dc003e6135a00004027618004486d1f0007008004d50837f080060800c73453a4481260219d8001408009ef4f92d080648de95800300df848000808002dd00d9a880300806b3900215880f4a26450021807130003ba0801c5507fb2c80300804a4100044c800a08007cf2dade8800808d35d7000038801e087f74d00004c8004,
  0x5e6d18000408013df1611c08048080037788b3f0800214ef0c000a0c43f8001208003ad1e099c803c223c740008985f540036067a00004601bedc00620800359007490802a08002b31c450c804e35c8c0001e01e67c001c0fcf24003e084ced9000050804804ff4000a808012b5024c70800a08007ed6dff74800e043fc0004e08028030078ec807808030a90004f482a608007790022d882c808006df154818800808007d3002698800a086c7c00540972a7700000c800e163ab000ca089358100003c805c080827b002aa4802808000e3011064801a081741d0001a0813c4516f8003008008dd06d9c8806e080acaf00032c803a02b5480020084d1fb0002c8806c0803c2905e420800a0809f7d0008ac8044228e0c004c0725dc01a4beaafc0018080276b00060c81c201ad30000c04eb88000204598c000c08008cb04f44480360816c390006108048,
  0x803d33022414800c081147100020c802e02ccb8002c0735400042025f9400040501b4009c080caed00012c800e08ea9ad000020800a081eaf70000e4806c058434002073fa7400c40804e19000744803608005ad00f6c0801e047b5c001a08008e9011e90800a080022d02a954801e080003508002dd08ac0100140805fc50060b8801c154b60000249c94c003401c17c0116080159b00b8d8809a091121d000054801801f68c005a0811d250017d0801808000d30be440805c7774b80054080010703b3608034080355100061880200803119004c4881660802f0b006aa4806c080ed550008c4805a044e20002a494e2c001803a35c03060668d0018c08001377bc5588014a904f002c22b1574005c020b6400781bd24c006c081161700017c800a08036e900b388804a1123fc002402993c003c02fbfc0072548cc000102972a0002c,
  0x8001e79a443c806206be40021c08008212941b88220056ad800301baf98010e1ada1400621cbc68001c026730003c2e672800380814ae90000f880420800da30057bc80360801b370037188054081cf2b0000d0800608e4eed00004c802e0803a5b002aa8801e0806fbf000d5c802601d8a0006a01bec4001808014cb02a84c813256b068002c32fc2004d40801c4500402880f609022c00b219aec8007e08a675100006c802c02297c002a080312107030080a00272400014080266500165880be078c6c00a807686c014408040a90038348030142d640048080006523ccdc8014080006b0a2334801208132ad0000c8800408003d1d9a1008012a0a4fc000ca81af4000808033c1073b8c804208017cb000a30804632b9a4000c023ba40014080144d01e1f480d20247c0017a06f124025e0800239560ad0829808007d30133e0822a,
  0x8008c3383c2080ea0e2bf4000405d1a4004808070c7000264800e025988001008155c3000138801a6378c400480800ef90ace8c800c054afc003a0333480026083fc070000dc801e08000b3020da080b80802acd009090803c0801b3104d98880ae0802c870028ec80f21a65a800403e6088005008f675b0000688072057664004008000ad05886c809e022768031e08008f50465c481180592ec000608005bf016740806017ca0000800815edb001300807c081c48d000888801408001c13d0be0802808319000240803143000828808628d81c00d008be0c002a08082df000d08801a04f604007e08eff93000058801e08085b7012a3c804e08023c910fdc0803008026b301e6e0800c039358003c080223900ab50832208007eb004d7c804208002f5080e0880a2080012548a524800279a1400082076c44007e080008b08005770210c1005a08000f1080010104806d0020cdd3740064,
  0x81a53f000a388024044f7000540800f294199888008c561c8004609b5d5900000c80960800191801780801408076b7000cc88190082f11700049881ce90a14c001808002230f2004801401d7ec00100806a7b0028bc801e0803d03005a488050080458f015e48808a02adac00ca08011fb1034a080d2080500300fc248236ae4f7000720802ed30020ec801e0220d000f64fb3d4000a08208790004b0802a08113bd001dac80322716480070a4acd8006e0818dcd00012480720801c2b001148803420eef0004e0511740038080540d00865480d80a4ccc003c613e4c0028081116d00030c8104032f8c01540cab0c00e60800fe913bd70801808006b900cb80800408001eb064518801a080008308000e306010d00100b8c2c002a127950001e080f4030057fc84a40805b67000fb4817608830cb00002080ee08802ab00017480b0ac435c000c081d34100017c801c0b7774001a,
  0x672540032767cf000700474f0000261e62c006c654104002acaf24000244a89480042028004002208006070b9b5080140899c800c0070508005218201c001a08020e7080810804c81cca800aa08001cd010304803a01d19001c408002330415b881bc08061b500083080d608018b3002304801e7e68b8000c0800db7155bb080620804c1b001ce480167f866000260371740082080245f096d50812e37fc4c0022082296d000ab080380f7480002208000b30ec46c824804055c0262847908008ccf03b0003408020ab00cfd8803c0800a3900165080060878c1d00003c8012080141b009540805c86049800b40802875000e6080dc08000a31ba87880cc08007e1842c70813208039bb0018248008089e64b0000ac800c08007bb067c64803001dbcc0054081e6e30000f4803a08000e308000e50f27d9006e08b9279000014803c0803ebd002e54805e,
  0x3da7cc00ce0ebaf800ba080018d30427480e40557b401b40806c19003c5480d807bcb40030080002b0ec724801a15b50000640805585008268803026f1a8002604d774005e36ced003f00f2070002008025f70006508028082d7cd000420800e080018502ae5c80780bdb38900000480a60801741004a5880b008001d300e4e8803a0844c5300009c80201eea4c003a0802831019680804a24f494000cbe6714004208011c50023f080be292d7c00440b120c020e052d700162080096b00e36480180847ca500009c8008c1f534000a080211300ef88800208c84c007808064930027d4801204a60000e439aa48021406da1003b008020b9000ad0800408000430800377149a49000c080330706dfb0806e080648501016c804805cdc4006608b5580010080a3a50083b8803e02da1c00120834955000118803a08853c00560d7c980022,
  0x80249b0021ec803a08002415f2c9880140800397013730800a08003b90069e4804208010e70045488072080e9170000fc81161b20d80126445c6c01de08002655da0e0833e08315c000608006fb111568808e05678400720201d80018082735b000c48804a0d7f0c001008024790046a48024c427d4007e637ef0000e08008711f180c805e0800151024fd8806608004ff13b3848230c3869c000a2b1cb8004495c8900054026c480034021780014008004c102bd0080780802867003590802eabeab400023a5f10000c080011b044258803ad88f9400241cdf1c006608023f3011df080200821d1500007080120791e4010c86069401040d1b840426080013d08003d101d741004e080031d00947c80063a2748001e08005a70394e480460800e95721c50807201ea44000c11c8bc000c0851d6d00036c803ca26f3c000c08096e500024c8054,
  0x99f14009c08014d502545480823e8398000c035a6000b40312a8003822c708002a08019cf191c5c803608016ed00611880b2086a181000114806c864ffc000c100013d03cb9480420800b8900ec70804808082930009608002028ed4000c08045c7031b1c8040084e58f000144808608002bd034c2880280344e8005a0805efd00032480146437cc0156080007102e3a0802808000670736b08006085a84700012c806c08008270046ec807a61460803f6033ca4000a0814bd30001f880301c9bd8005a0b178c0224378a34016c0800d8b1b9f6c8030172b24002008080f5001f84804e08044bf0012b88064213780004409690b500002880520804d5102cc348024092cdc00aa08005d507be48807c13e240001e3c075c00122b7be000f00813b2500078080540860c95000048813a1504fc00540800c9d28ed54800abd04680012a82ab4002c,
  0x2c819402be1a8c68000e080002f08000c1057d6d001c08033d3003bf480501d981c00f6c995680006080b8bd005abc805808178f100015c8062080023303c4d880a85f661800f647540c021a0d3f08000c085e8c50000608018100000d3f6a508018080abfb00018080380968733000010802a071ee4004608003730af5f0805001e23000de03dfdc000a1770c00264096f1801500224e801740801a35011970808a080008902ecd480081899f400a20803cf7005f78800c2a01f0002808004819ce520802a0808365000f6c801e0800e350048f0801e16f0ec008601d558002e0814a1700033c80500f83e4014a081cba70005a8807e08000fb142f1c802a026f1800340800bfb8dcd80800e0764d400a608009f703b2f88092062cb40046080335f026958803208013bb0019b48604081dda10001a4803c08005f32e5c84802a08cad8d0000908032080024101a1dc800c,
  0x803f6701c34080540805707008498802208004a9005ff4801e080067f28f78880384b56f8002e15c26400f8080069d09f8ec826e080326301ef0080a805ea70001a15a53401f80f6cf40070080473503726c8098a1eff400520dfd2800a408002230280908048080357d01f90082380808d4100021080321085a400180802f5100079c80780803cc7000544803a08004cd004998800c080078b1156808006080268f0947ac801e084353d0001c8800608b3a4100009c8006081a7fd001c20800e100004323bf9c8006080050b003ae8811a22dbf400a6d151b800980d2c08023401eda0024acc4aac018810ff840010080148d00a2b4803e08000bf016c60801208126050000c48018080169311b1e48046080013d0507c0803c08009f5004cc88012080159b0299dc801e398b68003008067e5000408800e89c78c002808041ab000624802008023f3003d2482200801d71001e0c80360800a8b005a3080f6,
  0x8071ef00348c802608000359e6cb0800a03beec01227d5868002a01f2740012cc1cc000120de2240004031eb40024026214004822080c000207df68001c0804b250030008038080159b0035b0831808121cd000be0810c1013b800c24943ec0006080064702b32880180e18d8004e080007f030e44803c0800a6f004d4480a00800b57251a0c804a0808bdb0008e0802e27a43400a44f5cc4006a0800ce500ceb8803c08000ef080058f0347110030080016103f99080ba080062f00cc6c8056080007108006fd021f71012634168c00e4080b1310009ac80a60820cb7000210807e080005308001192a5d0d0024088989d00003c800c40c26c004208001bb080042702a2d100680997b0900002080944220e8003e12fdac051c0cf134001c080421f000aec80720803215002bc88014400000208000c58c0cc94052cae2c40032132d180010080540d00043880360815bd10013d4801a0255f8003c,
  0x7494400c008017c915d99c801c2d53040020033c7c0010080b37d00210c800c13560c0060084347b0000fc800294dc98000408001cf08001fd0158710060080ab0d0004b0805a04ceb4014a08184150017e8802a4fe68400325ba1b00006080253d00284c8042080246b00c5c0810803c6d002141958e8000c1a76300006cdb5dc001e08118810000d8801a3ae7fc007808038e300319480b838fb5c01440803d8500bf4c80ec08019a90622fc81f80305bc004c083709300015c8002087ddd30000c8805aae572c000c28627c00160808f69001350803808000f1dc8ac080342e6ab800060800b3f09813c802a84f55800540978f000300800b7b004b3080800800301535250801e05cfbc02ce03610801ee08002a500d454808208000610aed988014299f90002e08002694210ec805a080012500e280802a080024b009b6482ac21ac2c003c,
  0x34b3c004208006a165a4b080cc0802285018ac8806e0802077005c74801c0800e590015cc80aa08043ed024d1087a816a3a00030bcaf00002c1df528000603491c0004081b2ed000d14801e0800c950099a8802a0bf93400140803001000f7c801e080e5cf0001a0801808022e5003590807008092ad001b30800e0801d7d0078d480188e74a4002a0b9d7000b80815b69001f8080e4080f60d0019f8805008002ab2ce32882080800047172ab880de08001f708005b300e4b50026890000001ece3144003c02e81c008808013d538325c80d808334c100006c804e1e549003260800b8901626480a0065ed400f2037780001e0f751c006c08190bb00182c801e08033f102423080280bc820000205f80c001e08026f500c9e0802808000670834f0801e080634f00198c813a0814b5b0007a0805e080283f01fefc80180801237081d148026020d2800127ab51c003c0559040360,
  0x817581000150802a08040310054fc80062000003a92630802a0800a7b00672c803008008ad001cd4808c04d51c031603f40804280804a0f00549880f00800f43016c18800a0802d65058a948008168bfc0034080261502cebc8036bb8d5000145e0e88002e0dc3bc0012214a88000c08002ef045f30808a0817f510000fc80144e26840006081210f0000f8811a081da0500071c800a08004b1009ba08126068124001e08017a51eb7a880080809a75002c18809408013190041a080360347dc0186c94ae80564b642a00018378a500056058ccc0054080045d5f01ec8090055b4c00120814fe7002b48805a0c7a9c004e080292300f9c880820801ee30443ac800e2000007200b18800c02c8f000f0080152501bdd080360ca84c300000480240800e4b01a07480882e3434002c083a00d000044803a01c5600006365e7400143b100400340714e40048,
  0x800469005424802a0950b8002002240800544fb61000460e91e40500037ae400ac24fe6400b40800b5d01188c80660242b8029a081195f002ebc802c10ba24003c080e903000a848006026eb8007e080501d00299c804608002f500e040803c1bfc480014063460002e08002c500693c800884977c00060802267004eb8800637670c001e5271a0003a3c3d7400683476d40016081f54700021080260801f670032e4803c05122400340310d400360801087003d0880aa0800fa10035cc8016080392f000528803c08000d309b0a080020841963000314809c029abc082c048fe400e61ba580003608004630ec294801040be4c0012080118148d110802008047290009b080460802d710b64cc800e080094d1d3758800404fe600018080016721bbb08032659d8c00de04a110007e65c3cc004e083e6810000688004,
  0x80289f0008c48234089045100009c8002080044f0041b0801c082d0f7000b5880080802987002828802a080619300221c80120800c9d20b610803c1b3fc80018082bf0d0000688010492348003e080040900d16c819008000c50d69bc80c01cae74003c35f97c00860ead48002a080474d00d19c80040804253005fac801a0817b87000e3880120815f350007b480960803925023818800c01d0b000125c17840016080004322f56080200800bfb01f1e083a808002ef013b108040030e1003d2080025f08091c802c07ca6c00120a6a50002e0800e4b00b4cc803c08016552a1b5480360800805468330804408005a700543880049b892000141be9a800220f5934002008004eb15b2c48058028bb4000608000530786d880cc08029a70079208002090b77f000014821a4aea5800029c0c5c0018080fef3001654801208038b7000b50800a082984f0004bc80501346a40030080016100e0248028,
  0x3f28bc003608004bdc60a80800e080007f02f3d4804c0a368c0006113ac000b002c1a000120800ae700461c805e20568000140299080010058cf8000c0807de90009608062080669b00b834806408001990180fc80868e72e8004808004091a442880220806d0d00237c805a080048100ed00805a071bbc007206e29800740807883000880802202f43c00260253f001380827793000080807e303424001008008691431fc86a408530170001c480400806fcb00417c806020f9dc001e0837823000060803001c140002a08001eb0800287019c15004208017f5063498803e391e5c012008003df0800989003e45000a167cb800660298bc001a08001f35b8398801603555c0002138ef8001008005d509f8b8800e0bbb14003a0803ba500ba188032080694f0018c4803a08000e55ffca0807e0805cf9001d3480560801709064ac880648c7b7001b008018b9057930838a,
  0x3247ec0032241db0003008007d30023f0830c0639e8000c0800e0907310080d00cc7e001a6031e8c007e0802a130c059880b80844ced000048802a08022730275f48072080302301c53080e008005db029e70800c080e507003e7880580b5c38000608005b30217a480061b24f0002cb84be800520497640072080d117000810820687c3f403cc08025f9003134807e2fb7500012086804003408026830c61ec800c028dc40006ae9ae000540b7018000c053d60008a0801db3005acc804e060bd00050080da770005508016bc62bc00960e5d28003c08009fd001d40803c1c8378001a08148d300019c80241737f4004c03d0a400da0800259048b80800a0feab40036080009d0fea00800c0815c310014e881b82056a8048408001511806f082a2116bfc005e08000f10695708020ae6d70001e56dbb40004,
  0x261968006c2ae18000ae081c4770001b480b808038dd001d948284355f2400060809ba7005360800608092870034fc8010080002b82bdec80540813a6b0003b480720800dbd0073f8808408005650b7de08120da0b2001a015a8a000be0804b3b012f3c81e6080c719001338800c080065b005d00806e57c1fc003c255ed4000c0a384c00180636a400541313b40028096126d00000c80b04f86dc005a08933fd000058804608008cb00867c8054080001d080ae4801437fa9c00d802935400f60798a00190080006b04e9c0803c0801cf30a18988234078f6000682b1c30004c0810fa3000a38808438211000260ab97c0042080001718ac60809c1e8228001e0806b0f00e36c8106c007e0001e032f1c005a0802ce10019b0803e08005bf01082c822c07a2ec009001bdbc001808116db00072c803608007f707a220806208351770000648034,
  0xc47eb000500803acd017f5080488b5380002a29ec7c001608031db001b0080080803d2d001d30807608002e70050dc80a8080b5df005f9483021275b0002807aa60000639254400b021a2dc0084080ff5b0001248016239ac0003c081e99b00088880146805a0004c08015c106cc788008080028100b3f88004081bd01000210801207b8f400500801fa50046dc80e408018d700840481a40807e0501666c8264080083f005564800a08013910b7fc0803c080055d0033188002bad21c001208004e12fdaa0809008010510c6e0080240688580052b1996c005605b73803a607e65400060801543001470803c08001b7203bf8800c08000b5176880800852b910004c0800119080040f014e69004e0801159034c148006522c3000540802a1d00b3e8803e0808fc90001ac811e08001fd00e010807ab0699c000c086bf0900002c805808000290800161073b9d012c081f0c000801db3c002a,
  0x808c17000388802803904800440802051001ee080160800815207d74805a0800eb7316a40802606512c00eec7396803ba0804dd700101480307f898401e2a29a00003c0c0dd8003c0999987000010806008015370302f0801e080ba7f00107c8012057a90000404213800140805bfd000a408034080560b00190881ee0800eed04927c810601a31000080bf42000060800a21019954803a0316e000380801d71000e30801008533bf0001b080363dbe64001e08002b302aa68819408037f1002380811e46eda4052a085b89b000050800a06aeb40002073288001216c9ac00182f0464002e0860bb9000168804e8ac2f4000208077e9006a1880281044d8002c194320004c0800e09020d7880080805ebb0038a8800a08016e500507c8014083231500004c80700d64ac003208007e1110288803c07d3c000700800ad94081e08038328a3000a0,
  0x8020ff0056b8805a08152a50003fc80720807415000750805008057e50007108120345a700006080bc45004e1c805e0802c41000af8802ab43ccc019817952c000caad33c00aa08588800280463c800560333c4008401e9dc002e0800fa70b620880f202c434018401dfac01e24c22780064080063d24ebe081e276be2c002a66fe38000408007bb05358080485ff55000445695b8005a272a94004608001c9af5b58801408029c3005c0081b40800083080016f06c3d900260b713c004e08f4d00142507e3400ce08004630051d080b81a88600078080295d03b0d080080326e0002801d01000da279ed4014a082fb1900062882a008e805500002880a01d38c80026084165700046c80220801c2b0e35388084082ef43000630802408af48002c04f8b0005a080163902194c805a080276b045ba880404e22380038,
  0x86d228002a08023dd096a14800c1dffac001e0800b9b005fd080420fef7c002a062ef80054080028d0152d08030080015b00b37080020a2a7c0018081187f0001dc802a067b38005201cb54004e092478000c08007d300a77080487be7000006080a91b000564808a0802a9d0008a08032080044f013cc48334b61dbc023608045ef004ca88024080065b00bae0803076d00000481c01b0005e2b55c4002608002dd01fef880a00801445353808800608003a90a49f4804a080063d01668880b208090b9007314803c0800679003cb48122890288019c06033000562a1abc007c051b34001a1653b8003c0802f7502bd60808e082d6f700021c805c0801619009cbc804806b7a400d208062db000298807c08802000aa02f0a401ea0800239080051700dd890266089437300001c803a082ba8f000078800245fe8c000a080059300516080560803eb9007e348106,
  0x1359ec00b23455700032d3fe34001e1642d0001c080006508000c1c607c9005a08006fd01908c80080872217000164805e1b6eb8005c1b1d8000780801d4107ab308018080020b4633a08082041b1400d408081df00b98c829e0800b89014e3882e408001a50c3af0812008095bd00295081540800281030c48800608005a700531c80ba0841b7b000078800203e914001c3119c400482c52e4007408020e301f454805e0222a8001a082345f000cf480060801505005e588118b42838001e9026dc00240810a4b0001a4809e053c180016081cc5100012c80360570f0002602663c00060800a13301b08806604022c005e0c411000920802e0702013481c208011fb007fa882ac08016db0464908096080034701e4dc80ba080ac630009b081446107f800ae0800eef41e3c48222080017f0097d8801c01b6f0000c0b6d4800420e199c004402efc4000a,
  0x27f18001801cff8000e34610c001275dbb800360854fad0000bc8054080518f0024d485140800283040be4801809bdb8300000c80302db52c005cd4b99c0064080c0d7001d648024080a28900c93c80863f3988003c0804e0b00089080a008002dd0b3d908002178e340082c7d71802060a68a4006a392a1800140800f0d0101208024812468006a0610bc0014d0da7c003a0800593010d28800612cb6400920828f1f0002088018a9b638005a085eac003a1dcee00048080065b0ca4108104a240a8054a0ac447500000c805408031d50004d483c29f4d98001019a9880002083f27500007480b20801afb010a4080020812125004b34801c082e4450003fc8044082bf81000374801e1f79c00034080854f00241880e60b7e44001c09fb94002a0800115074400803614583c0008098104001e076ee8002a,
  0x1435a000cc36d8f8002801da48000c0225600054021cd8000e0483ec000408005ad00ab2480b60802851000e9880960800fd30037848108a7446c000647882000dc0570d8003c272190008a1b20dc0024080052f9ad0ac8164080098f00f1b481a222b1c80096080091d026bbc801e0800cfb1ae560806e8c1f34014a2924b002ee024ddc002e52cff800a24f08e4000811d97c0016206a4800140897100016082b937000054802a02c370001a08058c101d7a48028080cd63001c5c80e40a6aac003e0801b410bdcb880160800175080024105130d00500bfb0401980800b3f021c148078080118d0011e480400800d2100b424803808301250002bc8064080014b080034700ae9d00120804a0f00cb4080420800d8d001704802408001c90fa10480120800f29001110802a0800443237594806c1ac69400900260040060be29240006,
  0x156c2c000c097a73d00001480280819dd70009248002dbd570010c0800503006c48802a02d0e40006d52da800cc3147c00084080b9a700427880680c0cb800d80804de100068880240730f005be02f5e4003c08a7dc7000064801c0803853000684801e16c6f80002a43ddc00220e1cc0003c05c0b80012080098900540c80786cfccc006c0aca1c0050037ce40016080002508001e7516151000608014e3001e0c800e081b27d000c38804c0808d01000570800e04aa5c001683b2a8000608ea9d100003c80860807a9b0017f080060802b3d0144ec803c080546b028d0c80340800fb500252c803003e97c0068107fec004c2b5b4c002a0803db50140b88258080026b01d29881400800dd5001988814208032770009e481dc080184d1a606c825054653400aa08418e7000458805a023b94005808001cd06a554803069bcc40074082f7a7000314801e,
  0x8020fb005e408034080025f014cb8801a080a397001964806604f058006417f790048650c4cc0062080052f01f9c08048080003d080065508b6f10048080065300ba20806c9a1ca800182602d8012008031db0178888184080057704cb308002175f4c00820800115227028803c1a6f700066080992900044480600803079000a8c81100c847c00160622f800320805b790008ec802892d42c000e082085100095880240802291000d60801c275b980024080009d08003470982e10014081363f003dd88024047f500018203cc0016e0ad6e404200800d21044494821608b389f000088801c08000b5080016104a94100c684aa94009008057b501463480440801ff3002734800a7b4e78001255b9b40086d56f080012080012501460c80d0080007102aa44809e08005110800773003d5900722cbf240016193a58005a0800b3f001b24800678a39800300fdc6800247ca4f0004a,
  0x801ba70052088014090e2000ae04a5dc00a008013ff22b5c481b808001bb00ce14827c081bc5f00024481da247e280006177794005e080017f019860802c083af6d000058809a085b53500018c805a0397200056080011b04b4ac80de0800abd0096c881c63be464004e0800329080e50801e0e019c0006080058f03c6788018080006d08005110248b90012af3674006c08000598b7844801e0801d7d0830a0800215ffa400361a79b0001008183650000f0802cc4c108007604c77c005c02f05401140803f8b0058ac81b6080045d1ba40082042d6c2802401d7e7803cc08008e10b79a08016072bc4003c0a7a0c000608001cd0cd2308012080170f1b9894802408023f9075f0c8030c3edcc000604cd5800320801bd7034aa480220802f0902589080120e4e1c006e028e100004080029508003050135a9006c031770001a08021410072a4808e0800fe90034808020,
  0x80856d007cec8018080224b018864805a082bab900006080a8080152b01da30826008012c1023b9082b203a12400ae092f11900001080227e81fc006608019511c9f8080020257bc002a4e57980120080683f00063880104ca14800180801e490420a8803845d3b80016080a00100279c80441dc104002e0800a13023568803c01ede0005459371800240800ef9062a30807e08057af0294b4801802b7f400600800e1d004a4c80bc0800923009a9480340f69b400022557a0000a73b69c006608061c9020a008036081093d0000fc800609bdfa3000018801204e234030808096e500f4cc835e081e3ef001428802008001757cbce880280816997000468807e08001b705741480740800fe920723c80c402216400c608056230007b080de0815f850000b4800c08010a500993c802662e0d0002225320c00320803a87002938804008041e70064f8807a9111bc001e080083f05e1c88028,
  0x8002cf52fce081860acf140434082132b0001ac804e080055701015080120817eff00026c805414681c006c080565d00559480160de78000128748fc001a080013d1f8568801002ffb8007e73c0bc003e13e370002408001f72c4118802a137414002808046c700056480360804d29003fa880600800d2d00a93880bc0802b4b0a4c00802a1bb9bc005408023270007848036080221b0eb38880641ce87001d605831c018a286a7000305bee10003618eba4002c021cbc004608009e3002d6080184435b002420801d5300341c84d8027aec000208002f9414638800c08172f10000e08018112550005ed3d76c001407ad3400102fa21c005608058c700250080041ed1280092311e0400f0080066546e9f48096080047f0e177881b60803a15001394802e07fb00000c4300f8000c06381000061b0b9400c0,
  0x6a6760014e54f12c006c08007cd0b216480020802afb0033f880a803d0a8010c11d78001f4034a0802380801693116b688036080549d001e24801a170248000a4cde44002404a25c003803686c000a08012970044e880020802653000a2480822a03600008080033501577080541223d8001203f4cc01ae08006df030af880200807019017f688150951a2804d21596840036080a27d00103880141b2cf00006088cb7b00011c801c09111c007e080280700aa1080182a8e200002080cc2b00047c80a6081027d0002d0801e08cfdc00200801229069cf480241bdffc0052399888004a0861f1500016c809a256aa0002c0803fe9001348803a116b740072080016f018e1080320477f4002209eece1000018809614e0a400420293e8005a022224006c158acc017c04046c01d808301810001bc8162,
  0x82975900028c806a080038b99e718805a06d17c007208001cd6f7680803e0806a9100b2ac8144080025917408c8100084738f00003c819e0808617015e4080780800935005e5080960f4644002c6951c400340855a1b0000b4802c1adf5c002e18a470002c0801fff011038801c0800e1d5a17a0808c60603800300800cc7002788801e4afe0c002a051ef8005208007cf00582c830808001b70397248016724c98001a08011a104747c801e08116f5000548800603616c00060452900048081391900076080a008769c7000120814a08128cb00017482a608009ef494d008216af9284000e023f9800340800377017d90804808001338f5140803e0cf55400181b728c004203b230002e08250970005dc8026080098f006da8800440da600014080022d04aac8802ead26ec0020081278b00134c804e080151f002d80800608089fb000574806c082cbcf0000d4821c080079d0044a48102,
  0x1fe8400de08080a50052f88036190944001a78f118005a0693340016499518000c0372c0001808ac741000030805a0a7e8b500000c8002080062f0800773002649000479ab50001ed4352c0012080010d080011b0223b100384fc1000066080020b02a6ac80d0025b24006e08ca655000068802208014750af0d480120991b00020096b96d00001081de0804e95008a0c815cc2c13c0276720570001847e980013e08002090303cc828208000f149fe0080020478f4006014f21c00045045f4002c083137f00007c803608047dd0038f08052046c74000e0e6db0000c020558008a08019a302f11c80a2092540000c0239c800420805a4d00f4e4802e0f0c48001e08011e705efa480c2024e18019e84a894000c4959a4009a0810345000600807a0800fad0020e48022080594b022a28804e4ece64013e0800053080049d046b910062,
  0x8024df064cf080e20800ddb106a4c80060800305a791008030080933d000360805a080009d080016f071cad0084051c24000ecab50800240829f57000080806c080733d002a3880f0080138100131880fa02dffc007a08006f705a52080b80fa0b0028abf598403de17ede0000c08b9e910000288004153a800018080a2230002708020080052900e470800a08002ab00a3d48072080037107909880800803d3f00bf3880be67f20c002a01c608003c08000950392d0801a0808d9b008444800c1b41840034080110b000ffc808608390c5000070802808946bd0000c0803208010400421295c8001c08023c50184e0804801d2b0000608003a919206c8018080006b06f9cc802403d374005a08002a100cbe88086080044309987484e00800469009a3484260800edb0bfbc0800a0830c7700009c80120b91a8000c08022db012510802c084c10500003880040803e77029490801a080040f588e2c8046080016f0800251010231001e,
  0x8009ad57a2e4802c08a6ac0088aaef8c00b634e928003008305530000f880e8080006ba4b2a881e8696da800180ff53800460806d7f000f54806206a6a8002a22ec2c000618a8b800f604406c0024181ec400280eb26c0084080144d0178448030841d0402c62a445003be53085c002008001af20db2c8004081dd5b0014c48024080008b182e1480020807a05002360801e071a040064080a5fb00018c802a080293f0273188018080062b017238808608062d50051dc80b2080287508d6a8802009d3b8016604b7bc00260802ce9002d10804c0801a170c05b8810a084c50700015480c00801ae3036a1c802e0805d95009dc8803c08089630070b080380801ad7056f2080123a53c400106aec24000c0b21c4046a554fb0021c08085090041c880760800d8514fb5c8050080128f039ed4802208002511df0b8803808000e901b9e880160801669009b64803e,
  0x9c9df90000148036080009d31f79880040831f0003621c4bc003008116f30007bc802008008533a98ac834e0d9f7805a0057688001607b2dc00360800d2d00213080c608000e301c89c8060080353b078054805a80f0d0000c08002ef1c0818804483a5b0009c08000e9080026b05fcc9004c08008dd04a4c08008050090000c0800493005bb8803a3e4dd40042080015b00a92080080636d0000a080913300078c801e0818c710000c0801a177c74002a5fdea8000408125d7002790801a08352e500006480700801613000c3c80560800a991c4f508010080007f02f430803c0801b830b55a881a0080fe7b0001b8812c01f04000b841d090001408008152b32888178080b5af002e6886480898d83000018800c03ec10003e0800d4f0ca5ac802a0800f4700cdc08018d4b3f00024adadd8000408000ad08001c1047341000c69caf8001208be001000024801a080191b0781f0800a097651b0000248090,
  0x8010f30b77f88026080c28f008da480040801639083c7c80143c5944002e0805c09009d80801241028c00aa08006f701829881900801625031ff882ae04051c004227fbc8001c08135cd00051080380800dcd00e260807e080017f3c026c802211b4a00042511b840020172d2c00700800241011e44807e080020b3f9a8080020814dcb00313c803013b85c004008019b5163f7480445db1340064086ec050000848080084a7df000244805e12b190002602e6b40030080013708002f50334b5001c0800d8d008724828e08014b1000e708462080017508002ef053c1d020420e20c006e0823d91000488800c0800199080022d0466d100420800d3f005a94802a080017580fb8880b206c60c009808011d101421c800c074ddc000c1f3804005802706c0002082e21d000980800408407930003a88060080552b0055688060440ef8000208000b50b5b64802403a18c0070080004f0d1c04800e81c4900006,
  0x8029d500186c81f407dcb400b464d744024408004ff008ab48018082e9bd0001d480141dae6c001c278ea4000c03752400080750440040080428900419480120800e2f004f208074080091d0068a8800a08047dd00132c8002083222d0000a0807608008cb00e3ac802a0e9520008c2c5df8006402ea40012e0feaf4003c746ffc01560806b89020cc0805e0833715000894812809d49c01fc0798e400ec0bead4000a0ad97000540802fdd0032e8826c08216af000e30803456e2d8005440bfc0001a0b161c0018086afff000074804c39e9f400ae19a7d800020800f430216c4801c080444500087c801408955d900002c80280523bc00247e24840122080b0470002d8804c133170005a01a7fc004e3f5dc0004a3b698c00840800dab01e61c813c2b8dec00200a02c4002e0802be705a9f0839c,
  0x800b99013b08801e0953fc00040809793000f2480020800ac11d94d080160805a0d008cc4805608033b900a888800408002232472308030080025f052e90800c0483480020530eb8002208003b30067148042166cb000901897b0006008143210001b0807e0860eab0000b4800c032d24004409a2f4004605a078001e08aeeab0000b480b60800d0301c900831c0404580462083d4ed00003c808a0803f3b003090807e085b613000054800e080019901ee98801801eff8003008167ad0001b8805e0800223025b5480aed7f0d0001a01d494002e0802e010005a080bc080130d064f488006080a0790004cc8010b36424002601a1700042081ab4b00019c803a0820af500049880620800059054efc803001de54004c575b7401ac21f7f4005a44ce70007063c0f0001a081f4150002448004080001712269480964ef64800380d518801380808d910045c8815a,
  0x44f778000862d788004c08c4c000800800fbb0023c080960805c87000bb4805a08e41f9000020802e0802c59007f5c805408002a10756248012203c5800481466e8004e08002b301eb048122074e2803480364e8042602b81c000608042970066a0801008007e1003b40807e94f2b4002c085d3c004c0901aef00003c805c092b3db00001c8088080051b024ccc803c0800b934e2c04802a08000531ea8c08026080ad0500d07c804607e8e800140803143020a4080460813dc900375c80029e97100022175344002c03455c0022081895b000750801a0801f0f025ebc807868c6140004080023b02b35c801208004190267008044080041b0097d8800a1a98bc00240bc244000e0825f3d000200801608045ad03816c815e0800665029e78803a10884c01040c7d23900000484920803e5700ce08827c080008907208080d283438c01aa01a248000c5ed0f0000c,
  0x8002a10297b080dc3a933801820802a1d00a6b481aa080aee500346080040800025112c38805a0ae1a4000c6c1d94001e042630006c08d408007204433400960373f8000608118c70032ac805a313db8008404d3a0002a034ac4001a0801b3b0176f881320800cf78d4b4c800a8e4a60000808028750557b080101e39f000380800eb1001100804208001eb4534cc808a0802eb7010f78801e08007cd8036cc801009760ef00000c80860801c27001a008006062d9400c40806f4d0007bc806c08000ad03cd8c80540b9c7c0168080434f01b00c8030086618100003c86ec7059140138080004928c04c80100924b4003c085a12b00003c803c08008290158c4800e0801fe105dc988004080101f454140800e73e8740010080044900d68c802a0801e1705c0d0807a08007cf06c61c801c080d46300021c801401b1fc006c0601b4004608008f902c6b8800e056d64003a,
  0x37220001c080af9900688880860808f1500495480cc08002cf24950c811809671401b208010c1003c70802e08008dd00de3c803201d4d0003402b098001808007c9177678801e045e04005008010a3003bd480221dca78006e0800d8b04464480360bed90003a0807075000924808a213a08001e0800481017f1c802a080107b000d988036080041b220ddc80420800e1702785880c2080070933f04c8022026be000389dca90006a08023c50068c4800801ef04003408007eb00954c80a405975c027a6b0c58018c08003710045f080bc0ef9f802a6087258100006480c61fe1c0009608146b900040c80520801693007170805a035c64002a01ccf8000208055a90019c480283e823c007856c97c0012080080f12288080120804a0302727c805448ea84001a01d3800028034530009e08049d302bf2480420800f1700457082ce0a5cfc0032,
  0x4dd348009615e1cc0078080030500873c835c080410b00319c8036080518f009098803008008f916ad58806a08023b10006e48002813a300004080348b08c8688012b31b4c002408002570a5b4c8006d92210004a3bed0c005a15b798000c08000ad014ff080345c2e1800140800c2500bd4080940806485000348804a08015410e25ec80402a6b6400b4080b755000eac800e080280701328082a011114001c80471d0021008008210672b081ce08000c108000d3013ed5012c0805d0b00dffc804609f510000c810f48001e0800493679c5c80060812eb3001290805a04080c001e08003df074ac0807803f69000e0308cf00028080006d08000c507e6c10006080a9b100087c802ab5806000081c82b0002ab77d5c001c01effc00680370e4006a32ca6000241e64080078086e1610000a8806008a7aa900007882fc08127010002f081aa0804937001b1c80de,
  0x9310f4011e080122b34e000810a36ea3400ee08009fd001cb080605c5d7000547c3db800140800a630a1f80800610f28c000a0800bf50df62080121a649c0020bcdca4002e080003d08000654f93e1000e0802db301054480100800047080025703be5d0134084cd030000ec8006161f9000d20800665010f4c8006084fd930001408076025a4c0018114a8c02a008002b301e1d48716083098005a08384fd000074803c2a7e7c00168797e00002080112d0045d4801c10863c001e05ef38001e0821da500038480120805c29000288803c0820407000c90805a7d646c000c0ae6b400022e00c0004e08014b7076444801808510a70002ec808a066e20006c77c2e8003604975400123bca08000c0800dc70284e0803c0800fa3000f38800a080011b247ac480540800287043e6c802a08007e101cea880980802ac50027088460080686b000a088020080571f000db88100,
  0x800e4b007e8c80220800449019f20813843689000020800df301806480100a9d34005004763c001e0807b3b001af080840d8bf800ae0800d8d00211c80d2dcf538001e0801e2501117c801208004a30376e8801c129d500086614ec4013e080067965d11882380800053a2c49880fc1151a0003e080055101384c80a808948c00663ec8d800f4a2372000ea08007f7d27734800208001a3aa82e880820829a530005ac800808012bf052384803a080037103624082100800f4707c020814c0bc22800180805dad000538802885db6800061db3d4005a0800e2f271938800e080094311f99c80280802c690007ec8050089592900004480303adb540006906610001e305fe40042080741b0010708028080038f0900c080140800dfd7caac881720420b401e809230c036c03ffbc000a080028300cd68800c0553200048094b9000443c76e800c6,
  0x2c3518015a0767dc02102889b40006080cfc500181880060801541000b04806208034c9063a58802a08042cb00896c83180d1c5c001e531d48001c0805e49000c3080500861a89000190807808005f3053840801e08081bb0001f4807246a72001480802c09002d9080422ec4dc000e783fb000160877da10000e480260801a93000da88042080bc99003554801058890c005601f018028008001e700c468802a080245f004944801a0800a130134e080c408688730000a8804201e474004a07700000c408000bf07582880d2075684016a03be00002415f69800d67c668c026a45706801080800a930028688014298d000018080083301e110801e0800c833856f48036124f7800160810e7f0003cc805a08013271fbf48805a0802ea303e6dc801a0808ba900d16080720d621c0046080062f002f10815c080010f080094300fd6900f00800f290c4a2880080801f4b01d0388072,
  0xa0dc000700808189005520802008003cb8513e0807808043eb00af70802e0ae894000c08011c5000f9c800212f0b8004e36502c0012d1f998005402785000181249600082053b44001e080faed002d6080ae08002dd0423548014090f3ed00004c8016175a10001e0803b03043e0c803216b770005e08008e10064d4807a5a24e000f0080146f0c2b0080ac0f835800a828291801020800bc300296485a608482810000a8815cb8971000080805873001040807808008bf040f10806ca29e38004606a32c00420844d4d0001388014082fb73000ac0800608001e7080067900913d002a0ba3e0001e080009502261c8030083bb6700024480400a865400240803b2100120c801e120fc000020828ac50000ac80a641655001ec080051100bce8805a08018d9001eb4805c08002f500cbbc804e08000c7adf110802208bad2d000024801408a5b4005e07b8280038,
  0x2bc61400060804fbb0039a8800208faf5b00001c8034027c0c004208007db05c9b880080bdce800343553e0000e0800a1359cfb4804e0829ed5000ad8801e08014e3085aa480b201c278000e94edfc004e08406b70004308058436b6000bc08001f70355a8807c24c8d000260807969002e7c8856142fc80026401674001008082fd0001ec805a21a968000208445400640be014001492273c001601f36800560816e4100226480c05cef04009a02df18002c0800c0b910b80802a080026b08004cf00f58d000c4ce31c006a082db650006c080189438f0001205a03c00260293e0000c0e7658001808014cb005888801e081c8fd00034c805a0804333000da8800a083d7ff00005480145ae564004c080a86d003bc481ce0800a9f002f288002126b4405fa01cf000010080c293002b208032080b201000a6480120fe9f8000c,
  0x189ba000140dad38001e0808c3b00208c804806d4d400a0089e5ab0000b4801e080e16d000690801e0409d4005008016c30b390c804608005030cf0a8800c2141d00038a5e3000048082ca13000050801c0efbf8024e08071690009f4832a081fbe5000178822802ba98000a08004274145c48002100002f1fd4a080521982ac01283bdc74011a083391f0001e8807e3844e4008801a79c00600801675298074803608007790022808030080068308c5e0801e0805f110004a4800208085d50099e0801c08b9c800240224a0001e083046d0000cc803c02103c002a080001f08000657621690032aaf92400c00f320c0102b71010018a080022300f15c809208041e705025880ea08c052d00004c85aa08024fb007f5080181f692000746f3fb8001c08016af1058408012080474b002724800e080006d0800241025b810040080e831005100802a080125f2f10fc8090080089f53f01c803c,
  0x1f8ea000063b9e44003008008f5013b6c8066080246b00c82880962aeff401d6085ced500005084360801139357fe480600803e41003324801a080016f091e108028080b1e5001c20800e08006bb0280ac8004088deb700006c803c08948400b6097ca49000028800c2d08800024032b48002404dd7000120b588c000a0800fa708f418803c0795c000321beda4001e0805beb002a20803c1b1fb8001e08a439b00005c806a08050fb005598803208037df00ffd4801e6b5838004841a5c800401a86080024080754d001fe0805c080a913000428801e023b24002808006f100a50c80300795540026034190005e0801d751c24d48320080137b01459c809c0846aad0004ac8036082c3a500007081d208a931b00009c8158080ec69000cdc82f8082101d000fcc80a2059c2800180800e6b01c878800c02d3c000020805e0700031480063d8df000100801d9509cc308018,
  0x8017f30056f8808e3039b400840b1c3c003208016bd061eb0800a20f6c40024384ccc000c19925400c008002a50968dc801201c4580020499bb8002e1b6ccc0032080194506cc388070080074b0026e881160551fc00423bd838006408009ad0177608092088a2c00cc0815b4016c0803bb7003a14808c08047cb00a5ec81f67938a800320352b40034476a9c001e080562f0006c0801e0427bc001290eca0007a08004c101d53c83ae080564d00485081982007e0005a08040a9008bdc80340802947000d74803002e0bc0024049c44005aad10780024080085914d360801808006bb6ede7080060808015009e94808c08048e5006bcc8036086d4530000e0803c524918000c08045bb026ed0801608072e300b84480bc0c94b400b41c5304027a080213502a330801806d6e0003e0f161c001c67de740006,
  0x940740042585c600014019e98000c49f8e00034081434b0003788006080240b003b7c80242a8994001a16d0f000c601fa8c000409af8c005015a15c020a04421801e408007db1a322080c805cb90000602babc0004039bf4001e0808fb70009c08048080001f08007610dd13100660805fc50035dc80080961f4001cb8e48c005c09653c00a213a4a0003a1297ec022a0801459007858815a08004451bde24800e080120d184498805877eb48001ebdacbc0020c67d24004e080019100ed40805a08736910000d48028080006b080009544222500264c7890001e0997219000014802208d4a590000308056402fa400e408965cb00003480100803ae50036b48036131790004808036cd06a860813802b29004c40b2bfab00000880de088b83d0000f4800a080154105c7a8802c0800e271126c080727c508c001c44eb0c0026,
  0x2bd4b4001e08000fb08004cd01b289002c0800925004fa0808a080758b000664802876e6540092085b463000218801e0800dc700493c8054080763d00031c83fa08007570155408066080064700428484ac0c2914002416766c00d80801b590a083480120d7b0000104cfb60005408004c700fb288018080122b3d20d8808c1b51b0001636d32c0012032e20002a7adad40006080afbb0038408008479810001e0800cc700196c802a0b68a000166d9e9c000c04794c008c08006df0b419c80060b61e8004008010b10244388036da61540074080010d0735f4802e0803d3f013f3880840e4300010a0801ab1000d4c80de080028112a7508340080025f0f3f908020be29500046bff9f400300800067080007109fcfd004208008e93c3300800608432400d21a1270000e050894007c0755f401c43716d401ea145da000bc47feb80082,
  0x80100f002790805008045ef000c50802a080210d04ce8c800c080307102af8c810002928c038608004ff00962884260802b6d09a414800c17a65c00280881ee70000fc801e080c1e70010388008281678002408002bd00521080180b9c60000c08000a70478288024330a40005e0803ee100bafc80128e07a000200b8160001208004690c5324803a01f2480098c1c9a800580817ab90019c8800e5bb9dc00461b34800042080024101d3948048080014b00b154801e08028ed01e930800684cd14005a039e7000de0800059060b1c830208045e30171b082926ef6c4019a080700f0110188010080c019002868809e1503ac004c0803a510020f4801a073330003aad715c004e0207600020088ad5d0000e0803408008e104d89880920802fb300f1cc80462172a8005403b16000aa59a80c002418bb040016081e7070001088008080501b002cd8800a,
  0xd5e7c003c336eac000c0804393000e4c802a01caa0009c0366d80050023248000669a7ec004008008516cab84806808019fd09dec4806407a3ac001a057e3000360801d89000b44801203a8e0005e44c2ec00184c81d4005a20538000020807267001b1c801810864c001808043cf000bfc80721b06b800667c98ac00a80815c190001c4826808018671aa3cc8126080566b000600804e08003c700486c805c0be20400ee20571000fe78e7dc03d808392690000d4802e071e680038080004710b7d8804608001cdc9129c80360802e37029160801e6b0f4c0014080d71100049480360807e430029b08016080091d00a884802acf8c10002475b5f8002404cc8000c80c13f000421b407c00d60800653003e4080600804c8d002d0080203a75c0004c422ec800022598740022080048b2a01e08018,
  0xf43500006043134000e0802a1301fd98801c10b15000062f87c4006e81d958008e0800b9301c49481341bf55c007c080019100ae0c807e161af005e82e82400054379158000805843800480801f8508e588801c08025190219c0801a080314b037a44800613528000464ae1f40026354388003c0803feb000530801008257b1000090802c080375d005ba8806646a6b40040080357b00183c802c802a6c005a509d200070080017b24408080140ad1f800240868ee5000050802223e55400560804c4b0004608012055d74001602dc3000020809ebd004b5c80880ca704002c2fa9d4001208045c70026c0804805ad30009c66c2f8002488bbf000826e556c004405119c002a8618f00196080041b04a4fc80ea1350f0062c0dd0c8001008078950006188030c9dcc8005a,
  0x1ea6a400180809f0500cd5c80240b5284000808002930743b4800c080020b35c80c8052231588003c35b320000c04c81800320800ac100f79c802e0808369000ac8807a080048b01f44480fc08006fd0547848396294df0002e080035508005b3004555000622e2b8006208036370005fc801608008cb268de88018165c7800500a8d20d000008809a080008b1b113480920824a4b0004f0837e9e0014000a0800cb501e12080420802b3f068ebc8006042990001e3a8684000e0800935437b5880480502a80004080021d022260802408019b10bad38802081020800240a74d00022080127900e28c8044204ff400280800e7d1d031c800cd3839c0080080079f100ff48058080922f0087e4805418afa40096080011b013ba8805a0800df30820ec810a77dd90005e0815dfd00015c801a080a44d00062080360803cdd0004dc8124c0e27400c82ca7c400421a09780004,
  0x802be70241f8802006c7d8003a080a699000bf480262b01080010afd808007e080a6c100567c8012084f901000048811c1036c000469158dc003806bbc4005e08001910fe0e8808a080b11f00030c8266080d9430001d8808a0287d4003008298730003ac814e095fd1b000018801e36fe7c004e0800ceb10c140805608363b90000ac819e0800e9b00de3882d015c248003a0d0c1400260800445739e6880285bbca8003c08030bf07e0f08032080227f025754804627b7c00020080032b143c0080ca080055d08006ad0054cd009208143470012f883583a8ac8000608605050000b4803c080195b003264800803f6bc005e08001c9080050b01f219005008112a9000e68800a083634d00084c8012080006508005090548d1001808005ab0b6040800608006414f9df48012080031d024c90804879d880001e0802b27003f8480200c6844005808000b5080035f06534d002a08003df022200808078050004f80800ffd031850803a,
  0x6d8cc005c0803413000f1c80181021dc002e349320004e6b420400060242b8000e0c3906f000004803a0804a0f02c71880022188f400122a2b00006c028588003c3a6730007e028c540060254c84001608005d505080880f0080677901e73881560800abd00287480080800aab0029448006080daf5001be080241dfdb8008a08007cf07642c81385fcf3c021a0800c89026b2081ca080795d0008848036037660002e080beb7009d44806202020000d208058a3030ddc8010080085300345c804a08460800240805efd0016a080100800133012840802a08000e901f68c818808016e501636c80406a5ec4004a6ea538000608086d70062ec802e0dcfe0000eb200cc0096080158300546880464d366400060800c255efc80803c080cee70009a880380805ba300f93884e60800511a68ff4809a08002ab23c898815e367d5c002808035e7008c04802a,
  0x8074e100053080040800b9b00b328801e10adfc000c08002ef08002f5009bdd00361157580008c7a518000624f59c00ba080069d00df8880361724840048080010708006a3010cad03225bc758009e03ad5400be5850c001560800dbd1a388c805c1d6174044a080024b01f8b8801c028410001821396000089e3750003a05ef74005006c7b400120803a030134f880181db7480010080afcf004f68801a3a39340012080493702ef70800a0829a89000174802a08c9d63000048800e2bcf04000409795c001208015cd0c15c080620800e570d3c7c805e0e694001ec080060d0b5c6880146ba04003d003336000660800907002ff48014461d640042d59c68002a085dbf30001cc80700891e2f0000e48020080335f07c91c804e08028db03ff2880160813b610001748062068398027409f9c001260801433001134801a08000ad033f40808e,
  0x309c8001c0e85300032481e1c002808001f708af8480a423f0bc008a083e0770004a0807e2dcbe4001e024308004c09aef0002408013bb141c48803c0800259643c5080bc08017c9001c78837c080adcb000960802603694401300800b657cafdc83aa082f5910000a0801e08005a707001c8034119c94001208001391208b8800c0fdc80000c080010108004250288a9004a08004cd028b8c800a0800f53156b40801408284b70004e8801e080481300045480101418f40044080ebab001f94807e6cfa180064134490001a0806193004924810201ff88008408106d90018d0833a080263f000654808a0801d8701852882120808f5900c20c8222080bb6d0004c08030080092f0038608016080006506528c8024224c64000c080012500c54c8042080017f01515080560824415000e3c804008b50c002a19f9b00002080187d0034c480120800a3d047ba8800a08003b3417b3480ae1de4b80014,
  0xfa03c00e4219574025e45423800040803e0501ab5080180802903001d40803c427b7800020803d2d056f74802e08005294e26b88048241cf80030db8418006c084cea700006080144a02a800be080048b0106a48084086037300012c808a3a1ee0005a080b1110004d481260801021002160817c081949f000388803a080120d17e314821c080645d0049d480bcc40844000c080050b0b7f5c801e08049e10014f0800c080094959493880060805e2101a89480462361c00024080491f01744880187ff9f8000c3466b0006e080013d022984805408011d10eecac81e0032f9c0292080383300a21880260800a6301924480820801655001d88801e08008a543be1c800e06d720007c08052c9000b28809604031404a6068710008e0800a31006504800208029110005b08030046a500022c42e4c003c01bc0c00082a3b44000a080148d016470800c08012470a9fc88008,
  0x800233bc397c81e801b88c0094080091d0086948042057450002ca0a27804a20400bc002c022d3c00280800cc700a50c800e08015c1011410801e0802ea50749fc81420800f59010d7080c83cd1e0006a08008c31d3e2c802009c73c006456cb4400380805aa3008c9c80ac0805ad302e5cc80300807bb300054c8036080219501e1b0803008009d90017708008081a9950001c0800a58b42c0014080179b011e4c802e081fdd10000d8800e080b7d10019c481780e2d7c012874b63400fa033c48004456acd000280800577765f00802c1b6ab801540821c0b000c0082000803d3f018800824c080254b01cce88066080095999eda4804c092d0f700003c803007ccbc003c211a640096080041b02100080183ea9f0000687a7ac009608008ef00367880200800419090998801e080066500a5dc819e0801da70045208036085f491000164804c0800aab02fb148042080014b33b7d8806e,
  0xe0988001e0800c31016d94817c21566c02c208014cb019fb082ee375abc01260807d4d0005e880183110b8001e0828907000144800841b504003c0a1843d000014804817d08c00108f2fd4000e08001155c160880de0805f1100a3e4801e08052ff01d03080041aaa08000e0820c6300013c80842c891c00720800f4f009d6080ae032444009430ff0c003c03b6dc00020806c5f003c20804608003d108007f7004d4d005c1558fc009c04381402a00801c550237c4832808036e9001eb4802608000c50121788222080b80f00925c803c47566400180804511022ec4804008003f1004dc48012080215b0036d8802a01b354006e080ba7f001408800a080239506654c805a100007f4d51408078085ec5b000030801e08080a500039c80746a6f7c00223587b800060801525029c1c80180800e7d0a236c800608072a3000ae080060802c2301c8e4809c37be640032080e90f0006688016,
  0x800455039e988034080099b240a20805ac928bc00740810e1d0015f4800c077134000c02b694001c05bc2c00084acdc4000a084c38700007881e8be2cc8007e080028100840480180801f5112cddc81620800b2d19427881ce39fb9c015a04b9d801a601c8c400c4080146f020e8c803e0800c0b007d78809a08223d9000084801e0800c11017f28803808004cf006b088028080017b00ac0880440f6da0004208715a30000ac80460803173000630810408314db0002c880a8119be80016082cc350002f4801a088cce700002880760800a630d55f4801821c90c003023355c03980a59ec013603930000440b41880202080031305154c804e080002f0a4cb8803eb59c04008e0212400006080025f0e3d3c800e03050800a605625c00320802b6d0110f8802808013df08b8a88030080083f01732880240800dab31311080089f66a00042080d4f900047c800a,
  0x37bfc0090081e0f100158480c808024a100315481d4080067fbf6b0c80ac08003ad00552c8114066e4c00382d16dc00063d236800a0685308006208039bb005174806403941400180d0ddc02460353100126173454002c08031f70009ac80a20837f8d0000588036084fb6700037c80401fd1cc003e080003b08001c90e1401006a08068690088a481580805d19008d4c8226080a6b5001f50803c0294d800e6059b04017a08000a7021e18801243815400160801fa508eab8800801ab58005a080511100033480840800ad90054348058046dac000c50019c0078158eec003c08001eb080052900d70500140815893000afc801008039e500474c80fe087bd802e60833b690001748008080051b082a4480962c3320002a0391dc0004080842300063c80540802ba502451c80060864391000030803c20aa68013836aa8802a61000013975ec4803c08089db0003b4800e,
  0x2d2dd4003a0800f6705af0080080bc0f0000c0807835015dd8800a0800d2108e38c80500e32c400223769e0004a0ae8a400220249180294080006702442081100835aa1000440816c03fa08006e0859c9b00005c80280298bc000208037f30013d88048080013d71e5e88084080cbd700016080a8080020b0800335011e1100a80801d23004d8080e80a06b000dab347640046080d3fd0062708098080f971001c40801c08004bd035b3880020a152400280800d13064314804808001070254dc8026028d780076080015108002650123cd0140080199700094c81180803a6d00083483f6080112d00543080141a6128003008003fd00d8f88064080006d5e6e00805a03e5740008154dd40036040070001eb01e0c00940f540c008a0800a130271c880080b40f800ca08001eb035e44824c080071301c3bc801a2566b800063e0fbc000a08027e303cac8803e08278590004948010,
  0x82aa57000658801c1000007080017bc9243100141bb5480034080b4c1000180802a05d60c0050086e5210000448022071da8015008524800180801543032d18807208022390006b4806e06b3a800ee08006bb773bd48116d4c2100084080077300f89880d0080c941003b5882180800da3003e1880400803127000b288006080017b00b99480120d8fd8005065a23800ac08004a32ec41080180807e0500090082ea080041b0132ac806484693c02700800c6d05475c80240f069c001a0800463b5e0288022080457700141c800811f59c00128551100054080028707364880820aabed300000c80621c3a60001208095b100a9c4800408000ad2b1bd48036080017b080064100b3b900cc081c41d001bf080080815805000460804608012b902745c811008002f5027e2c802e3d21f8002a8e0224001208020ff08cee080360a278b100000c8102aac2b0001408016d31e3fe880120744940006080247d0bb6888012,
  0x1f662c00180800347010cbc800608022750055e0806008002b302fb20800e080364d00557c8006080120d00219880580801f990584e8801808000b308001f30c6949002a080004705ff94805413b9fc007e19cce000064d637c000c080295d00579c802a08001a523c2088018247f38005008388ed0006e8803608008bd02a67c8010901ecc002408002a108004ff00ef350006080472900052880fc063f000014072a5800580800419006e2880124559f4005a0800133052bf08086080177b003f7c804c08106010040448054080214f004b9c8020080387d00a60c80180804a870020a4800404b354003c08012af02046c80500819f6d0004f480160874c21000048807e0801faf002db4802ab340a800ba020a0c0162085d8c30000c0805604ba1c001808006a1080071f002f15002e030eb800600b19480086ddd6f401da08005fbb7c338818c193f30000a1a91840038088e41500002c800a1098180008,
  0x5d1aec00c005122c00484321e4002408034970035fc80b2080067f1a57588020090e92b000028800a0800241d6d184802a2e59300044311b1800700804e05002a48809608002f506dfbc800c096e67d00000c80080d507c004e0801b3100b248800a080c133000e4c80180800089080033b03c7150012410f10008c3e8768004c08001d30cbd6080781122300528080006508002dd0f49e102ac3397380020951808009002c9f8003c0262100018080068334660080b4085747f00005880063fe6a4002208022630038e8801e0807ce5015da4800c0806871000f5480380806a7b01fbbc80180833b6300050c80a6083ebbd0000788002080ed79002b7c80d804190c001604d6e8002a080554f00fbc480242492dc00660800139017340803e1d236c017a080801d004150864801c54000223eb3d400445225240016083d4800de0a4e44005429496c0024,
  0x8043cf004490804e14da94008408125d10001fc801808032cb00571480fc1c32ac005801f2b400360800eb1018a68804408001b1034b2080220806d3f0031148044080358f000aac800c0801bf70016dc8006080023900a730805201fefc002408000a70292bc802c0800d8d006f74800a0e3a180014087b5710000b08034020f280120080060d36b928870a08044fb000a54819802da6c001e0b66f25000008803010a018000c08001250d0870805a0818d9d0000ac801c0802f6f02e82480325f50000022080cc8b002f34804236e778002c173620001c0813c150005e88026080dc7500085c80660805117002c30808208004eb08005a70075b500020801df5004a48802e08052ff00a4c480120517f80060153a9800240e97000032080013d223cc4803a0804be500433880f2595b8c00529890a0000201d5b4005e0800c071fcce087dc1492180046047d9c000839401c000c,
  0x5b855800560801163229ad480ac1f97040164080899b0001fc84ecb17b1c002203231000321504cc002a08005d5196c88801c06d8c0004270f8240006080245f126a5080060802e79001a7c802a0806b890006f0802a0e913c00c6080649f003450806e03197c000c080169300a78480720806ebf00047880100551880062b7de2c002e0809311001fc8802c08020110c938080a20875e40028080712100036c80c260c608003c081c2a10000b080360819f7b000c0480163deb8800140ae41000767f0734002a081dc4b0000908072080d433002964802c3585bc010608003b30884e8809c0801a17007e9083900958b0007ece6cdc001e0800443003798801e080274d005f348056080013d082db080062dd0fc000c668414001c7e32f400a4021c1c01d2029568013e08013af01a6dc805a0800565849fa88038083cf4d000128803c,
  0x316c80030082ca43000468800e97e8cc003c086831b0001b4806c080092505d37c8016358fb0003ebb2adc0028bd1374000822c6c40082080002b080003d05f85100c8187760010201e94c000402892c001e2e327800180800043080008911bf39001e03117c00360800a9f053580808c090a6a700003880e2080048b8bc95c814608946c30000988024080045d0036b080fc08062a50197188372031f6c010c080570b000a5c800c0801c81000c24803008008e119209c8030080db43006edc8054be14cc003008028610171b4807e08016db1b3600803808000e901f73080460bf424002638e0a8000c0806c67005de0802208039ef00ea3c802a0260e80080086f5110000588004080028d005d0080d43e93a800ba088a5ad00006480ac08020ab00555c8038080adf3001ab48004372e6400ce02004800161d793c0134bb336c0088a71d7400081741540016,
  0x25a87400780de36c0012080010180c86880120800a67480a44802a0801147017b50803cb4d30800560817edb0007348016111fc0003c01fe7800180800d03016ed880307ec5b8006208151c300107c800c027ecc004608009eb0064b0800c02a798001e0c78b400081845f4003a3cf2580026080016700a91c8018080052915389c804e080296900532081ae0809d01000b04850a06c930029405ce680018021528006808011a50247a88010ca132800ce08151cd0003d4805a3baad800121551d4001008065a500a3a4801208005ab03d890800865e0a00018080259d093d308040080edf7003db080422acd2c00320c5278004e0320cc006608015cd0103a080400805d190004208104041c48039a0818c1700012c816a080048b04b1d08052080004f04a97c8270081ceb90009e4803e0445700012080f7d30017cc804211d1580010,
  0x23a8d8001c7c8db00080080346308ef30800a0800259140d84808c03e95400d6081235b000138806c0800551a9d88080380bc5f0000447b728014c193910002e080263b031b3c8054925c14000653142000080802033003370802a9a9c64012408019a900180c804208019c7017fd08230094b50015008012df00b410804608006df11f85c801e0861fff0001f880a4080d99f008120807e080682d0195948252080085f08708080340801a2d01e52880140361f000967ca9fc000a080042508008590051910014080227500db88803401b5a0006208003d77117f48052081087d004e78801e08016eb03fe64800c080451100132c809684805800921e02e4028808032cf007d54829a09d5a6900001080f6029914004e080014b080076d00cfc9006a0bfc7c00122a10b000620351c4002209fa9800120883b6d000024802402f304002a0ddb08002a17e344000c,
  0x80215f001e348034080052f018bac8072080448301b70883ae0800f17003f0c82ee080011b6e9100802a0803e33000aec800252449800040801c4500a920802423ca180008080013311aab880580801f85008b3880b6098d5c00a20801b41002ae8801807f53800ba0c1c0a1000004802408008db4d867c808a080164f008f0880400840a3b00031881ac83743000121b451c0028084dae30000fc80ae071f400008080abf1000230803c16172800400800b5175f618803c36c9c0001a08004097dc0e4801808001df81ba3480048298fc00ea112680003203094c0024d4aadc00060a9888000a0801223001c8c8068067204013007556400b031093c04da519730005e03a4ac02064af55800ba5a3dc400362d4a78000a082a0f700024c801e08077b9000948809608b9ec00840708cc001808003d70041f480421c3a100014,
  0x80003b088ba0801c3b33b800f22376a400240801b830a067c800c0810cff002f8c80480a6d84002e08156bb00061880aec78d5c001e5c74e0001a3b395400b801e8c401040810df5004bbc80941488e4003e2a593000364b00d400c0080010d013a74800c2851dc01240800841005d5480d81a29bc004e1d6778002008000e30fbc488004080158f049590807208028d500cf2480200804fdb01adc480160800259080026b0176a1005c03dfd8003a080071300357c81dc080704f00af54810690939004860863f8b00009c80322d1fc0000c50eb280036080e37d000494804c0801d7d057b34800c08046a90276fc80480813e01000c3c801a3c3868003c08006cd01121080400801b73002310806802078000a20801cb500599c802208167cf0029e8800e0801af31a957c80aeba848000100840f69000060805608004a900a88c801e08111b300027880780800b654955a88102,
  0x1a51ac002a08008f5061140810208123730003cc803e08002ab08005090098c102045cab4801081fea18000608008bf7a605c801608024f70645308014200d38003c34a590003a08014a103726c800c08016db00750c8042080284900084080249a0578000e08007cd3be484800c0800c3114cc7480a2080009d063200814818ed900348080022305b4a081a4129dc8009006a4b800080800fbb0070b8804c08005c90062108018080065b008ee08002080692900a2dc805a085494100005880ba0800665009ed480ca6bc0a0001a021a3c002e13df1000620801835015884800a0800f2500631881a408055390003f080560f1a6c00240802a0100558480963ad5700024034288001e080152b0069648034085942b00015c801a0800f43001af0804810f9a0007008184c9000180800602b10402a0080017b08001af015c0d0032080056507d4b083460a4e43100000c80020802ce9015f40802a0525040066,
  0x6b778003808030a900e9f8800c0311f0001e0810f3f000104804624e7a80014082f8150000a0807202572c004e080463d0069e0801e110674003cb52964005208007c9005ad880da080446501ba84813c08c0cf500009c82d607b150016e080c43700030c83840801b47016bfc802c12360400586d3b5400021d3e000030040d2000100801f1b100f80802440c84800680816a1b0009f880105ec0f800441bf4c0001e03c29c003028364c000a08009ef001d10803208040bd00431c801852483c0012080017b58ddb88030080060701a60880b213fa94002c088d5c008e080049300bca0801a0800eef12a37c801c0801a6b0f74dc802c02d0a400c0191bac00ae0bde80012c082b79300006884780800f0d02a948800c040b600018282630004808017e90bf5e08012080475d01977c8032084a725000428801008072ef0002e88012,
  0xd857c003c080b3e10060cc80500801b7f03a6c48046080139f099570845808010514e1dc0804208030790009a480040814917000c0c801e210108003e54e1f402e808bf54b00004481c808de0e500003480225cefc8000c0549c0002a08487c000608015c5002460803c0805ddd013788802401eae000604720200002330424002808798400560b85a0005496bd08006008007d3058c48802408238090000b0822c026688005c0800101bcd160808e0461c40006022d58005008001cd2712588064576ed00002122c8c004208006cd04998880360519c4002e080046900ef40803608f69530000548614080ba79005d048010081222f0024fc80c62f6400002608003a100454c801608006b95eebe880080a8f9800460809031001a7c800c084195d0002c480ce19ac6800280801fd3062478816406fda000c40807a1b00ddb880209c491800a0,
  0x8010bb0019dc815408035bf04752c824608070630028b08092080094d07b0948024080015108be948004087e16900017480020805fd5019348809407e3f0008403b178003e025324002e0800095080026905f01100500a218df00001080520802029055cbc800e080016706e4d080f00388d0042c061c58001c0800b5d03e7608002ba808c000a3ec2f8003c047070003e04307c002e1b019800b40802a4f00ad7082d20810f0700088c81e0080141b0049c480460800ec30022e0803008034f100078080121f81bc000c08279cb00012c8032080da1d0003208036581a2c00464d33b8003801ef28001c080ac9d001ec08066081cc5b0001a4803608003cb019f0880e4080048b008040806208079ab00024480123eaad80028080085300b628800c080078d00825080202aa150004e08001bb0643fc8030174dfc005e1ac1a8004e2aa0bc00bc717fc4002ec396d800ba,
  0x88f08006202fecc001c2b0d94001e0800d8576857080363626040032080134f03308080640801619166998813882d38800086d1fd80024080074f0050b081fe022cac014e1210c801e6c7a36400744adab4009c0332d4005401fb5c0010080158f00227480200bb054005a080011b0cfeb0801c5a61f800200800b1b691a08809c081dcb900040080ea83fa5c0100080025900d43480aa029e4800103773b8006c08019cf0011a080b4aea1b80138080071f5481a880140430a000102dce40002a0800c2f9287dc807808d6b4058a082c72b0003e88046080049d149664801408008ddd78dcc80b80244bc00320806e9f004660801e42919c00042f7a2c00480800971008f3480140800ad97d71ac80160d6578002408000c5080044502ddb1006e082a9470000bc8048080031dc297648030096134004208038ff0017e0807e,
  0x8188830004d880c6080207d0aaa7c801e04987000420800be9048bcc800401b8ac006004728c001a08000470800139308db1015408007ed169248820c080036d17fa10801c08022e500121880320a5a0c00420804a890009508078514ea000240803eef016838804c29cac000302ac720002c6876e8000c08033790327508010083607f0000f0800c08003130f9918800201ac74001e08004ff01a908807e08002930b5874800a196ba8002a080094f3c9e1c807a08002bd0287e0806c080083f074ac8806606422c00540808b5d0011ec800c04f22c007008018df06a88480924b431800ba080051b004b5c804c03e814006e0811087001e50805e0ce0ac002c01ae54006408001374ff9bc8104080009705306c80ac3655ec01580c80a1b00000480222812e000b411a25800140801d21001c10805e0800d1f01529480029a3150008a069fec0274080142104536c8066,
  0x800dc9029d4880d80800a1f634ab8800609069c00120800c77132828801a029f4400ae111008001c0800283066e40806c030858000c0801ec5050190802abf2314000808a3b4f0000dc8028086842300003c800c34d0f40032080015b08003f104676100640374280002080176305e57c807608131cb000c18800808001f7080020b039e69003a6183cc00b00f40f400ee0806e9500a42881ec080026b0333908074047d3801f60b77bc03e4507f2400c004b4ec00a229655000140ad714700000880240b3900000c030cc8000c0817b4f001b70804808009a3221fc0804cc876480002081348300383c804e03c848000c0804b590379f0801c3013080030065b38005c08729770000a080a8080035f07c7508016080122b008bec8032081aec1000140808a6a036c0130045bf400d808003b90653ac80c8080b98d002df4801801ea0c00060896e930000d0800c,
  0xa3e18002a08086b300a1f480120811b0d000540804808003f10ffff08044080006502f2e8805e4d8854009c0821ae5000804811a0800e8f0241808188527db00142080aac500135c859408f72df000054801208168cb001860801408067310013888046080223900ffb480300806b0f000fcc8050080697100394c803c080062300eb1c802e08001013401b880260982b40012031948002a041494002ad00600003621a474014e080127320d64880380351e8000c333a10001c082ed9f0000a88072080cea500081c80ce17d148001608008591fa7fc8036080008308000a3c5c5e10008080011900d0d0800c0807741000878809a3614f400020bd740003a08007bb24f77481888bc8c4005e080011b01de8080f8092bced000010818408020fb05e9988062080045d0fb2e482042af43c01c608010f10306908248cf622000120805ae50022c480122eecc8009a0800de70f2844800808000ef0e18848016,
  0x81c97f00009480060829093000248802446e970001c05551800140a2fe4f00001080780808c17002d20805a080b11f00313481ba2edcb8053a0318540248082bd0500040c810c0800133080024b072f9d0020210524001c08004550295a4802a0801c3d18bdf0801a080b5010035bc80180573f4003a0811173000ac8804a09389c0040080028708002930537cd00660800ad9001f688014080033b057350801e01aaa4000408016bd00150c80120815db100019880440801565001540801c08010e70019088006073b2400260804eb5017f30803408186250003d8803808108c70032c880d245851c064e03d1c800ee84ac2c00ec0bd67d5000004800a080047f3a88d0800208000953a1eac800c24472400ba160540001608012df030354802a064740003c08004bd00517880201b756800a815a718001c0800aab018600800c01fd5800080800265017138800c0815dff0004c080580c12f0006c,
  0x1407100102084f07f00010480040802ce3000d2c8014080040f0b4b5c80ba08058f900075880a0049ae8002c0ddf300028bcf46000121180a40002a7ba7800061e14b400720808eb10001e880780800b030309b8802808097d9008748809c0803517008610814a0801e3d003624803e1518400066024a6c00228c04300074ac6e98000a0802173017364802c0800223080028102d165000cb8f4d40012cef3e000b408105f50000e8803418399000a80801bf7075780823003f0e000820420b4001a08002dd73a7b8800acd7ba4000e03263800540477b0008a0bc9440016019e9003980b6d2002a60805d950017d480dcdb72fc002c08099af00028c8022080044900600080320b89a010000048006075fb0001c0800b5d112608803c080444502e1a0802a08008a51f56fc801e0800581006d50804a08043e1002af480160802ab90190508026,
  0x803cd10003d082c40804bcb0025a8821402f70000500801e2b04d0e0807e080238300625480100800529034a34801874945400384a4e24000408008330bd7ec802a0840a41000168804a080061f004774801c07e5dc00080800ae70210d48070bab8ec001208172f1000258800e0803d850039148010080017b0a05b48008563134006619e0b0001c08000d301120880fc08436450001e0813a08000a30800259023165014a6d6af802ee9fa1d4028808004c716a03c81920b662e30000088040045a08002008030670455d8802a03354400120800049046af0801e089384d000064809a080023901a4608054082f7ef00028880361871ac003c26f52c004201a550001e18657c000c0800509019bcc803c39c6b4001e08001af0c505880d2080013d05f67c8012514380007a151d14000a06cc78002a080332501c55480780800a7b00bd8481200483b4011a08000952850c082a8,
  0x8000df0180e4800608046390048a88032080065baac7ec80f00762dc003a08004e13de600814a080ab73009d5c822a080016f02ae9880dc0ba1e0018606366c00d4300be400040801acf0538d4801a0805d67001510811e080157f0a90ec80080800ddb01ca2480600802e7f000a1c80ea2e6eb001243579d80080080193310eab8807008026c3071b38806e0800529039fbc8096080733d00032080340297d8006e080015b080016722cf1d0034080295d00762c807411ac4c001c080009502451c806e0eb1a8004008128890006a88102080a3550044ac82b208007cd1e5550806e29e5dc003004033c01549d6f74004a08055b70149a88070081bacd0001f880121c33d401a40804c790006b480c60800b2d019c8080081a5ab000060800a7f0075dc8078025e44003ab5e600007a08040450019548058c5748c009e08462000408303a0007407dde8003408000bf27df508050,
  0x8571d50000b4800808443b90004b4800a0800e9b026a78800e1d0e4c000a3e6268005c080109d0febc0801e08085cd006e0c81200e230400f04d28a40028022a040096080004943bd98804408004090074e082280802a8301cf108348080178d009200806c0800eb128d638804e080cab500032c8052081c17500043880121504bc000c08000e908003f101b2c5006c0814dcb0004d480060800da3002838805608003f58a3a5481487b91bc017436009c004808011c506bab4801208001150314708008080f65b00152080880a2810004a083e7610003c480100adb440026257b3000c408964ff000018800c7019d000f811ec40016c0800d551eabd88056c0a0dc008e329a60000ec4063c0046410ef8002606c31c007e080096b0e2f10802ea0374c0038077984003a08027ef048ff0821808638a10000408018a42070000c0802acd00359880120802e3900160c8088,
  0x802e970563a8807c081ff2b00021080cc07d59800120800481051f54802618f958000627094c00d80251fc00460d14c004b0080135700276081b80802665004790803608011150285ac80060850be1000208802252f914003218b4d0016e24485c0036100001308000976b1e1900300800a6f0044c88012080025f03d66c800a158010005c08043c7047be880ac0800371010920805608168890020e48004080741b0002dc80ae0c0e10002cc4c898004c080118303f5a0800608584d7000174806eda26e80040ca4e38001e08006fb09c71480609b06c40008582e540076081d03b001680804e1d403c02900859f3f0000d482161fcf8800820a6f7c500000c8096031de803b00823f5d000a1880281aa2b8001a0801445003d94801042e5bc004230ba60006636b64c000c284f3400066ae0f0003c08000a30208c880321ae8340064,
  0xdc4c400120803d9d0003a8801a0405a4001e082293d0009e88018026258010e50256400780800511031d3c80721494b80028115cc800123a18bc003688c2a8024808005cb315db8807270c87c0030080058101555480040bfa6c007e08002f5376680805a0560f4000e0800233011230801e08026c307278480300732ac0222080371b00049084000800175080022d06a5f100200812017003530802408045af00c0088046083b97b00012c800e0800d21001660803c9b8d0800100800d8d0118c880a408005f3129a40802e830d9c000e0809ba70022e880820801537091a4c804e080a8b50076c88062080411500071c803608007eb13e268802e1b53dc002608005cf0190308016080094d01f5cc804e08005c94e7f0880420801591197fc4808c08015d7002c2c800608568130000a0802a42634c00d00ac29c003608000250b460080602c8440003c62cf2800d40801709000ca0800c,
  0x80008908000ad3436a50032082149f00011881609236b8005c0800bb92ada6081a408084610005188268037ed800900807879004398800e0804aef0009bc80220800455101c58807806aae800060801da700c5c480de41bd100002080303b002b04802e0313b000066c974400560809161000a2880c0263878010c0808785003de08188080139f0028d0803408000ad019a888086045cdc00e8080017f037adc8020080340f06328c8076bb1ca0001e080095501a964802cb99b0400280b6d9c00c64419f0015c080007f1bebf880080802c9f0a8338802402132000221434fc002008018eb01787c801c2c6034005c08130450001cc80160804d270006c0800808173ed00041080367b13cc00640813a2d0009b4841401f70403de08000b5080036d02d1f900480800137028de880140801505004f60804e08009eb0a80ec802e01e4080032081f9b10003f4802408043ed04784c8018080160900c4fc8010,
  0x4ac7e80030087f0bd000098800412f72000064ed104006e0716f800820816f1b000fcc81b208322c3000130800c08148d3000128852804c2080088080049300886880180800751006b88801e0801a690016a4805602af80000a0803e57000c6c8012c6e6b8004208046cf01ca948056ad6a38007208cbe4001c0806607015654803802512c004820d9c4001c1eb40c000608002690180a8805008057770004b88006081d9b70004c480224cc1e800064fe87c0014080003b08000f104f27d00700ed1ec006008002dd01b75c8054080007f2e7e1480c0082701d000d44803806520c00c604d7d0026e95112c002a71ec200026084408f00008c80b80bfed4000e20c64801a407a3800118080bd710071d0801e0841d910001ec8002080038f16acb080761228a4001a099670004268e37c00ee0c1e90000c2415a8001e,
  0x810aff0042fc801e080015100a9f88006028464000c0816abf000564805a08023d50177008066080164504f2e4802a3ade20002c084333f00012880461764540336080026900fc3080e46224e8004829e578008601cb640024080187f1f6b5c801825a69c012a64b4e0004e080041b0277a48002aaaa40006c053ae80030083998f0001788042080030108004fd011cb5002808199bb0008c480323139d000820801a930018cc8348080486d00de548006080e37d0031b08044081c45f0017d880ba08025cf001444801805336c007e08004eb0347c880580b8ea800080b44d8001e080010d0226b4802a2b6b58012c08026cb0647e0800c08048f7005cc880364ee79400780800ce30014bc805e50f61000ec0800071023a0882447e92100002080a4930003ac804e747bf0004c0802f5100fa6880aa10bc8c001c08062ff00fbac800c08023530009fc801e081f46f0000a88038,
  0x80049d004ed4800c0800071080014b02d705001c08001c908003f500da35005017b57400481aa5e4013c08000a70800503015a45000e08000b513d638805808000352c02688008bc0e78006468a2a00716080fa3f00052480fa080010108001c9013441001e14e374000c1bb6dc00060805c51014460803009ac8000060805fe700e814804a1548e0003c080c51d0091b88082080010d022794807a202b50003008153000040800a13005d1880c80804c0f0005688076080028104c464800c0801a2308658c801a1d7c400064081e76f000738803e08001914d69e4807808009a983845c803a477c4800020275ec000a03e580002a080092b0082448134208a8c006c083942b00018482460b21600084dc4fc800167134cc002485e68400b64d387803fc080010f293a80802a2bd294002e0800137082d70807208006790e4bac800e885a100004080032903fbe88012bf83440048,
  0x8007eb048344800a08cf700036378774000201b400000480ffb800240805003000ed080ea0800137102fe4804208008ad09a788818c080060d1d04c0808c08021c7000e38858c0800cb9280b90803c43c1280002080166d08515c801604ab38006c1f5ab000b0086c37f0001d080220807c07002064802a0ec088000e08840bf00002c8028086244005083cdec007208001c1008de8804e02f9a4000c25a89c00a008365f3000084801402b3fc003c08136130004948028100004f0bb25480083d787c00ee0803aeb01fd28803e08090c50051f480301833ac034c082c30900039c84c20801337000d20802a60395400440800133080025702a0bd008a5d00b0002406cd28005a0802beb00298c806a0801471006ae0803e082add50004fc804c0800fef003dd480540807e71010f14801e05cdd800067ceaec004a04d03800126236e400480807fb5001f3c806c,
  0x32998800722159f400300803775048d14801e080003d862248837404fee0001208071c900022480600800b5d01153480464fabb000360800e7d0096e48032080024b0095e080664935bc001c9797040528070764000c08058b500fd448008081930900038c80300801afb00fbcc803c08009435242348004080955700dddc80180809a7500018c801a080080f04f120800a080059505df24801a0801079000de8800c0410c0000608018070034f4803401fbe4003e0800fd146bd3080420816a770000c4805e08002ab080041b005b51013808017cb0085e0802608013ff008b64804808026dd00068c80be08003590158e881200800313036978836e4b73dc00640802f110111848014094da31000014804e0800097029d2080544a08180082594dbc008021e74c0040080457d00114c801443700c00c6504a40000c0de3f8004208882a300008c801828655c0072be777000541190c80132,
  0x811e930006c08038080ff9d004570828c137ce801e0080004f15cd6880b4489090002c0843aab0004288012080755f00686c80060800abd147338802a1cbc2c00127dd910000a4dd48c00200800223007c24804801a8ac003401c014001e08012b90bc628801e0339fc00321166a80078031be800dc0800b9b117e40811c06bf6801aa080b983002bb482266218b800142b15c0006008008f9006e00801e08011a100dbec812a08003970049b080180a47c000426411cc00660800139011fd0807808000b502df0080aa08000df080018504d6d5015c0380fc00a04bdc2c00180807621002acc80020800295518780805e080052f003384805603a35802b820a9680246080dcd3001544801c04293c006e082955b0002f8801c080050b003150805c08092c500d138802208041bd00150c80421ae41000720804e2b000cfc805408006a1017fdc801a085391b0003108004,
  0x80854b0006d8800e080055d218e248028080657d00059480960837b11000240800820747000cc08124ab000a58809c354da0006c08000b503d2888024079940000a0801cf900381c80180ab15c003e487d80001608000530800061167fdd405a0801da70de660802a0805107000504804e1fca100012257c0400266028c0061c0800a7b005e68801211952c002c05651c002e607c5000aa02830c00400801e890009cc80065679300054080044504cf38804208001bb009f24801812105c001208002a100bbb080d408001250782688184080042708008bf004021001a08060d900180480241cd774004208029c3011c60801c38ba28008c252890002a264cec001e080682d000dc080040800727044568809e12f7f4008e0801d69106860801a0800de7002864801e080f87b000190801e08026d5014f3c805e15d248012c02a1e00074080312700def88280080014b08003fb03af9900fc,
  0x801237001a58809c870d20002a07a964004e1c179002240801163030a1880b8080045d4de78881c821f49804740808159002280806e4ca474002a08000fb1a3dd0805a08016f9000b548018080ee730008bc80100804f85020634805c08014a1001b2c80280803af300c99c803c2edf34005a04a7d800e408000c7080040f02fc110018081a7d3001f20801201cc2c0026080241701ab30802a113af4002408000f14e206c8066081b9370001b880301cce580048cf0f58007808036f7002008806c0818be300011080e2086d8730000e4822e32f9d0054c102078000c08008db9b67c080020827ae10007c4802a080ccd1000188803008005650038d8800608020e30030448004962dcc001e037ea8005c06f500002e090c5400c6080f8770001c880020801b73010b44803c096d30900001480a20800191a7edc883e4046670002a08bd5d1000014800a6d7ce80090498f780018,
  0x81127f00016c80127a24c0001c08003fd511188803801f3b80042080006d022b14806c3c04cc000408004ff011b2c829cc8d50c023801f7c400249a4844001e0ae9a8003c080062bbc433080a404c078000c080130d0023f08022034644004434571c001c084c06100003c800eb6d2900054418f1800280405a800182477e80096082b73b00036c800617d21000b60803029000f6480a008002d701296c812e073e0801560803b53000c04801802814400ae100003d4a50f0801c08003b9010ba8804e080033d00c72c810e0809881008400831238b6bc00f80805dc1000f4c810e02f590006006edb0000601f29400040a27bc0054080eec000208024f700e7b08028080000746e00080d24f8294001e0cfd2000ce10237c002808008e90323ac8014080078d00b66c800c119a94007e1379180010,
  0x6a18c8004a12aff4001e01ade8010c05c190011a08b950700002482a80800e6b071e848082080161900b68880140801357134240813c08005ab058458823c08011c3009af0801e5caefc00340800773014fac804408034d3008a7c80a6835d5800b004a9a801200246680030235528000a1203cc00360801aff001c688012bd8fdc001a080251903cd008004080ecf5000108808a0801d63000a1480860e6ab803f6b9690c000a09b34bb000018813a0800b2306fac48006080326b001d788066080047f00e984801209e7b801d8080006b08001612621b90084091d61f0000308042080356500399c80cc02b1ac00f208157a50005b0802208003d78399ac80cc080011b080028701689d001a080064100baa0800c0803d85007828800408001bb047880801e0817d0b000954801a0800dd35744f0801e0802add0052e4800a08000fb080016f0e31c1002a07fe9c0012082d905000078806e08013430078dc8004080144d0057cc8440,
  0x800859a4a4d4804808000670280d4800c0933bdd00000c801e0801df91156e0808c080833300081880300801c2d0269c8802808008e15419f8802a04a8d4001808001fd01f854802a0800133cfa440809e08016af0031948040d0de2c00c8084c87f000074823204ef9000b02273b0003a034a4c002a0800a6f10cdb880360805cc9000b1c802c3e3c8c002a8f98f00052c9266401100252a4000a070188000e08dc8c00180800641034114805a06f9b8004208012310043ac80d22dec50027005b3900102093c7400040819e91001254801e0814f95001728801a92840c00ac083ebc00122e5a68008c080048100dca08004080010100e118834e22cc5c009e0803199073d00800408030c7000c7880120801b3b0014dc807a0800a6308c0e0801e224af400102be8f400382e09f4007e0cf7d8005e0800139080016f0a4155003c0804e8500144c8006,
  0x8002e72e7eec801e0800aab96a92080842b35d800320803d91000524803a1f9440002407e678003c080156b000a8080b417d168002c037ac000d04a4660006e084d957000064801e03ba8800720801867032da4805a01d630000626f53402281b0c94007008de94010a025ee0016608000ad080074b017d6d02ae086928300012880601a5f1800f40801931006b108012080556f004ecc80242095ec00b40808c6f00105c811c04b734000a03f21000300800c07139e30800e080aced0010b4800a0cc960001a0ea2cc00940800ac15735048032080059908006550058610004080007f1cee58808c152b40003407f1b80030d2e4a801ac08003b905366081ce084bffd0000c480a808012fd00204480f0430b34003c01ae3c049c01a61c0018178a34004e17dbb800420802ddf00543c800e0842109000058801e0809095002324801c,
  0x800af1007d3480181bca14002a080001f08000250fd459000208004691503dc80fc080059589695c8036080293f001570800c08003d7016af8808208036350005dc801e16fa58021e4f44ac00480802239011264813e724670004e081195300088485da2d9e40002408003fd0c89b880680801c990007d88022083e58100045c80300800623095d6c80080885ca300005c80100800d3d3f49d4808a0554400014815f98000608017bf00191c801e28e770002e0800283080036d007d1d0086080b01b006218800a080354100054c8020050974002208000b308001a301c29100320808c270059d48010083410f00012c802a0802ff900e4a8809c0804b13000540800e0802b9900509c822807577c031c08018d908837481800803457085f2c803204fc5800060885027000064804e0571100064232fc800322d90f4017e08002ef0986e8819408089d10004c0804008004bd11ed408014080079f064a4880280787680002089ada10001048034,
  0x8031c70094148038082f2ed00049c802a0804705003388801606dcec0006080055d17acf0800808284b10002608022068304002008012d1001f9c800403faa40018710514006008006fb37b3cc800c0802e250318e48096080003508000610da52100a801b0f000380804223010de080220800295198bf48002080031d004948803a08002dd00b55c80180803e770196d481fa0ff100034e0b696c01000801edd000744829c080b0ed000cf4803c04fe1c004c09da640054080011904c0bc802a080017500ae60804e0ab00c00860801b4700191880100f4cc8004a05b28c002e08039290026b880480800f0705e5d8801e087a6ab0000b4800c08071fb00bf94802408006bb0172bc8024417b4c001a0800059080030507ef41005e080326b01e36c800808005db047cec808a080009508003fd01a0e1025624d20c006008085b700b2748012080151700183080500637f0001c044a4800780800a2100403880260800ffd0016cc8010,
  0x43444003c16692400220244e000180805e2d008790809808008bd008ec080ea0814f5d0001c4800402bcec009608d2d7900004880080801a691d198880520f30240006058698003224482c002e0800fa10cef58808c082ac190008608352080038f00417c85a004d574002408001df03924c80260350f800040800bb900eb2080080801ec70126b0803a08003712ab4cc805008002ab066664800408015830612fc801e080124102656880205c7688006a080046904f4348014315074001608027c505d450805a067f740102082c97d00007880027dc3bc002a0716c0005a192e440030094dfc000c0375ac005a0800de53783a08024080059500dd68801c4d3b200020080019908005a700bc210066ab44e4000c0e6efc003a080020b1719d881520908e40288080e13100019c80f608906470000b88060024b0805b2048424003408002330160bc8018,
  0x888024003208007d3590f388012080346d064874801e080068502976880ac61f80000540807079002898818e0818271000484800cc8e7840022a4802000b4080fd0f000288809808000a302af5883527da4ec027008031ff01c79480320802e93003e2080ae0809d5b001624802205814000800801b250008c080280800287008f7080da080c11900442c8022080011b010e488060080014b080018d05b789008408010fd001b30802c0803cc7000ef8801e2deee40054162c9400460a1688001a08006470046e4807804a3fc003a4eb190001e062c1c0152c3f7d0000c0801c2b01bec8800c0828e0d0001c0801c08001750119888080098be804ce080433702a01c825608011f50054c080180800925327150802a1bfc84000608002a5111750806e080fd5100125c805e08010510a60f88024080001f08000470c61b100020802c5700268c801008018b302dccc8014080046300f41c80d202492000100802e1901aac08032,
  0x805d1900235c8018080146f0ae2148028080591700195c81140800f07024d1480140cef5c001009122400420805aa900456080300800e59003300802405257800680800d214b70b880f01ffef800160b1fe4003c080575f008d548032052300003c03bd08000c0801591007a508024074228002a0c4aa4000a28cbc000d4035068017a0ad96c00d208060bb00898080ee0806e95000aa48722b7a360005a080029314cdac8018080023930d9cc800408069b301f254803c080890b000684805c218d8c00460c1248000e1bda0c0010080079f0ab56480186a326c001e080179b010530800c0800fa700151880300abd68000608002950c2c6480aa1feef8002e10e21c002608002f906181080520800a75092f7c804a0973280030201848002e0b577c00022e86c80004080004708002a11764910012080184d000b4c80260803f7d0105e08082,
  0x80146b002d3c800e044bd00040036090004a3d7c6c002e391aa00020080139f004e20805a0bf11c001e0863127000050800c3f2f18002a08003ad03d31c80820807d450039c0804a080035f826ed4800c02bcdc0028289ca4000e0818df1001d18805a06bfb4004c0808e25000744809808008e93becac81600800d8502633485f60800a8b0a8e8080d2080041b76c12c8004080e73d00114c802c023e64000a7245a8000c330630003ea6180c004c01a7e4002008006230606bc8046232530005a080cc4d001194806e08004e1004420811a081f1390001ac80c002dcdc00240802507026e94804e0818307001178802208001f700ce3480380811a250010348088b1e6340018080010f01b1a4802a080323500b400800c080aef5009e288012044b7400360f86b8009c0800053080044902dd2101f2080005308008e102afcd026c0872ebf0000ec82a408063d900033c8012080490d0014888092,
  0x180cc000261775bc004e080463d001bf880540210b000100804c7301b030806644658c00120295e0003e08009ef05cf3c801e08000a708002d702b0d90064bc4f60009e080564d01140480540a2af4008817729401400b552c05a012b6b402e80825bdd0000c4805e0803173001aa08002141b6c00400a3e3c00240801a7b0835a480120804de1001a7080180251400066080088300fd8c8026281a28001e14bc64000a0819ec5001d58800c0801a2d0138c080080804553000650800a080028d01bdec8056253c10000c0e2bf8004808031b10096e880100955f800d408002b39ee5808034903d98004e08010211166c480a40822d09000494804627f1980060080254f0215e88264080011b080051102f6a10224080019903dc48832203c354002a08006470e00408050180000ba3d6e0c0244cbe680030022d680018084d473000098809c799c100052,
  0x374a900006080004308002ef04b505001a02701000160acc14000608000670800293034db9002460d5f000260507740070080013d42b694805a05a5d0000808004c1283580802808212e7000cf080020470bc009c03166400c00826dc10000bc801085326c00380253c400a6080085f890d78804ada282c003a080086900d650802615269c03be08090df000408802a0806a670008ac85760807087001e48802c0802add00a610800a0802a9d01fb248032043388001c181c80001e0b9c94000215604000120319fc001e0801843008de080040800a8b020748802c0be58000040801afb01b5e8807a2128cc001c0e2d940012082e3ed000ac88002051934000c080183b0048c4801008011a10311648008081267d001f1c80400828bb900006c801a0b2e3e5000008801802dd78005abdca340060080bcb700172c80d8021af40006248ee80004,
  0x8000172d20bc808208013811b1098803e03c52c00ac0818883000ccc80300a8384010a080014b01c03080180f9be0016e2b97d40028080750701bcb480540800d8d009d5c805037c3ac0016660d8000440cfcb8001c0801145033540801408140530020a880120802ba50072bc80060808ce900284880464ffee400140806785022c0c80be8ceba80032026eac02ac080136d0020cc801005034c01b6927f9001220800bfb033f5c80281be9ac0056080042d141c1080b82adbc000da110e7c008208012790116e880800800c5b006e18808208002f50c9e4c80ba08002a500f9f0800e0930ac0004080358f005c34805a94b2880024adfe50000e08007b55113fc800c0800b479a0a54804e083fa150003e0804e0802e57000fdc800a080018530327080ea08000bf023184811608000e3020bd0803a080067901b9cc85cc08145630000f4800408043af000cb4807e0800d2b001da08018,
  0x83a685000668801e1e96140004080245f017814803c08000ef0a5edc80680805a1702b75c802e6063900056dbc87400221033e00018080394d0721b080b408071050009a880028629640004080066502598c805608051b900523080820995ac03b0085f6110000f4821017716c02462a1b800018081174f001cd0801609798c00620df22000180801b4100f3508016080009d0518f4802c029e040040083a9a9000714804e0d51b000360800e6b5c1474801a07e310001c273d380050080049d0189288010080452b001fc8803c08016d3010f80807e56fbbc00120805189030ae0800c058818001808000c5030858803c0800a7b0028e0805008001a504910080362d1a2400640800dcd0079bc806008022ed02055c804e0f261000120801fb5056784804809afd4005608003472d67f0805e080303700a5e484ec0801bd9001f4480c6080009d1124708062080151100a9848048,
  0x829c530003788014156460008e080280704608c8014080004f0991248012031a0800540803bd7001b70804806da80001008000a3024ea080361f2d74000e322df8004c08024a10192c0801a0622640028100008b4d0364809e08002651b6380819208002dd00f9ec800c581624004e08000b33ce4e8800a0805e730016bc80260801ea105fe28807208145b700016c809c05ba5c000a08a80fb0000d880980800ce300a7088046087b0c100003c80145ae68c00340800c950024e4801a0201b8027c0800dd30279a0831e020a74003a08081050087f080aa4deb94004608000890b3d3080660806c77004c4480120e6820000c025938002a0803b890066fc803c08010c9001bfc8036082d8330003f080902e3710018209f974004c4e94bc01161c92f8000c08cf6ad0000708004100000d08000d3ac76e900c2041d040028080127d00599480480803dc900053480180800c41032e2c803e,
  0x844da30003f0808402faa8004408000df080023b06ca01000a51e97c002a08000b309094880140800101080023303dbd10016080042501620c801a08005fb007ab080240675b80040946848004261c5fc000e02e9e800040800151181620802a09a71c006c0a5297300000c803e020e7800400430380014922b50000c0fa20800841491d003180fce000324a7f5d80096c4360c005e08000bf056910800605b4ac0024393b4c000616f530003e080125300c7ac8078ac0ed4006c250b5c0192026c08001c080e84b0004b0801804fda000b0406dc0003002bee0006a603dec00301c1d24001a8539b80040078828007e7f907400140854f590002cc80701b6cb4000c0822045000084801231f7b800083f5eb8002e06aa4c01800800859067cec829a0804d2f003ac882e8,
  0x8001a303a854803e0805227005c90805208006c50026948012086d3a90000a88056080236b0c1dbc8018393cac0028080099b016ac48014080026b00a31c806a03bdc0002a080535d006e64802a253a58000808002bd0de788804808757b70000b88142080686b01c5e48032080011908002570328f10196080016f02e73481bc0488c40320085634b0000d4814e299970005a08083ed00c444806008071c30002f4801ad49f18002a593edc001e083590f0006588046080025f008c1c80b6080009706b060801016f440003604ee4c00421c719000260413240022080496d018540806e0d8f94002e01e108000c080327b005eb080080204a0004c08383d10000d8801a155824012c08f9d1b000014800a080276d01aec8808008002690489c8801e08d79c0034080010108001af061a1d03c04c1634042e3156280040088a88008608003379e38f4800a08990c70000188014081cc5b0006a08028,
  0x8295e00010343680009e04675c000a0825900038080013903a4c080360866d39000044804c080001d0f9e1c8036060ed0008a0801afb034cec805408fc11300005480e609d79a1000008806c0b6fb00048093525700002081120205d401380e64240258beb414036e01b2c0000408015bb007c08801e08000e520b71c8032080eac5000478802419ed1000241a0df800760800209035f94801a07347800180802fe7006668801c053e80003008001c10afda0801408030d1001e08802208004cd0e5d34806c076584003c080060d8b770c807a4d9110007e7a33ec007c08079c90001d480149b3a640064925f44000609ca800452286d0c057410200c00080801d09001634803c080341b00bc2c8010081fe590001748018080c3170054cc800208085a9002dc8800a0804bcb00290480020801741029500801e08001990ef98c8046082cb330003d880c6,
  0x3ed108004401e6d000100801091358e9080780800db728ec6080740807bd30003f882eecf64fc00940801c2b000b94828804ae5c0014080116f010e14800c080285b030e5c80280812b81000354805acceee0001a20d0ac01bc0800175027aac81960804f85003d3880240522c000620803a31018e5480ca080008311e3088006080025900b3c4804e080034700e04080060802b9900b10c801408003b92bd8e4801e848830000608291c70000dc800a107bb000a808004553dbd2080d208d60f3000054806808043cf000df4806608706a30001608058080004708000530336f10002b9f8c4006008008bf006cd480b40808a4f00556486ea08ebea9000050803a0807d3b001b2480420d4fb8004e23bd340012d7fc58006608012bf0022d480020cc698007808000c10bff08806c278de00070080fcc500204080500b3aa0005a08007c99c661c80a0080040f009144804e35c9d00014164c780024,
  0x80a1a5002b8c8008094bcf3000014805acd39a800fa0803a63002814804e0563e8003e0ca06c033c08045f70004dc84c80809bcb00031480c4080137b02cae4803681873000420801fbb003f3c8072081a47f000c78800c9828f0003008000357adb108008080009760a7c080220801981005a848042aaeb780020080228501fd48801c080128f023a008026080543502c8cc808435d2fc005201a4180002854fcc004e0809749002f78803a06237c000e080040f080c18801c080434f000de0804e080478901e294800e08012bf39fab8803c7af4d0000a2730fc01500825c6300065485c00815f9700074c802e08279050000608060080012508002ab02a2a1012850aeb0010e0800e351c657480342a384c0020080a12f000b8c806c082bdcb0002cc803a2b1c40000223132c0042462ea800426bb6fc001e080011b0141588022292cd4003c080ae05000174803c088efab0000548006,
  0x8002390095a4800604541000541478a80102029f5400fa08000c502cb50808a02163c02c03e1c04003c08000e5137ef4828033249c02780801e13022594805408450df00019c80280803d1b028554808c2a118c00100803347003b1c807815b3c4000e01cd9800522782ec001408002411c14d4805e68fa90003c37e558001a0a867400120804d51026ea08022080082924611480020800943001c5880640e8e30003c536a1800269b17e400d20229a800d8050ba800460bd8c400780800683b2a70c81940802a6d00647c83720800329128170832e0800a6f02d81c802a0800011080001d13b001005008007730060e08018464c3000785ea140000a082c0a700014480189a88f4002a04ec7800320800167080023906160d00520917a00002241d5c000408653710000848014080149f00f28c802e1df250006c0800641434ad8801e,
  0xb03a3c00560800f0704946080d01fd94000560801f85002ce481e008008530782d48022080061f97479080665a7944002437878c001808001f33326dc80125f4f48006602582401ca1cfb9803a00801087009a3880f201ca1400463afc98000245ac3400a607d898000c9a935000200814d5300349080240802c09025cd88004080007f080016107a461001e1a4edc006c0a1804700000c80200414140012080015d00b1b8801618c29402fc1001d4000602cd68007e0804e1900035c801c08523f700018c801e1a4a680032080031d08004d5004b95004c18677400ae03855003621af16401fc0802f05001014808a08045ad0036608036565b2400065b6ff80048080ee0f000378807ab683cc001e082dafd00006880040855c6f000060802a2b70640008080357d0008a48006032fb0004c0804bf1000ac880140800779080390802a,
  0x2bf1d000020f4ff40088082b3190000b4805c2ac4cc00d2080568300c6e081ba080015b03723c80780800d5508f724803202b6780364080ebed0014d08012080262900d0d4803045b7cc0002cb9558002808006490085988026080009d01e98c805a0ae229f000008801008012fd00cc7882c41979d0000626937c003c247b540032316e68005218ea84004a080065b0062f0803048d27000121b3cbc006408002a100585c80149f950c00ee2915a000200800fb3233020800c08075d100051880788a416800160801f0d00d2fc810a01a51801fe09785fd00001482e24992b8003c080201d15c2e080340800be90211388086023a7c02e20808b57005f08801c04e1b00030080078d004cb08002080006d0800115026b9d0066545140004601edbc006c08020fb067aac802608182b1002750801008160b1000750803c44d318001208002096ba21c8024,
  0x2f00d0050a080010f574554804a041a880046027e1c000e022720006008011d10029208018132970003c0802eb1016a7880700499f8002047a778005a1e20b4004203286000220243e40024147cfc00240806e9f000444803808012bf377f448028080044314bd4c800e080253d093cd08006080a18d0001f4807606895800680800a9700ee78831801d7c803d008026530073c880cc080150b2e53c08056080224f00097480042d36b4003002877c00740e341c007208022250264a0805a082e94004c0588b400a27ef630001411663800ac30aef000240871d7f0000a8802c08045af0003b08034022368001e081dfed00063c80181b60cc00024906d8001e0841ac001c080035f5fbbfc82b4836d1400f408007f7926fac802408052270146f480080809e3b0002148066048e90001c0800f9501e5e88054,
  0xbba1c008a08002391c7c888018181e18002a08209a70002dc80260448d8008a39a33c001801db940082080011b656400802c084dae50002c88010080064701f398813ec93954036608001370800175038941001aa6bc94002a08015290012988066080307905d9dc805a0806d2500c178803a080019913c5cc814a029310000e050c5c034eb42b48008a08005cf050674803cbce64c000a080052907cbd880a408148d5001df08024585cb8000408001670315c0805a0800a57421f7480120800955001d88800c0800b1b0c0a508008080083f0080c080a00800119080030501ef01000208003cb00f394804208001517100388024619f1000607fd41000160804c93001b0c80c808174bb00036480701221fc00bc08789c000ad65eb800b008006530254c8805a69c7e40016080067f01051881760807441003bcc81e40dda0c001e1c1a180132080170f00246c8036080071398da08800c,
  0x800595060d2480761d5110003c08003c70048d8811a6b682c041408008e103b7fc818037f23c02821b9f180020889da8009c08000ad08002d70855a100780800871181850800427cbb800500327680010193608004208523750001d48032080090500878080060964c400120cf410000c080e4c70001188004137f10008c158eb8001808007090190188028080c42d009d6880900892c800aa021974008e06ccd8000808004eb00948880120801525008854803aa816e00416080359b00fe3c802822af6402c60801ddb0277e881e608064090024f4801816964c00241934bc003c08006119cebcc802808004eb08640c803cc1785c006c02a30c000c080020b00a1048012080004f0800061a005c1007e081052f004bcc80300805e8500d5cc800c0655740008066f7c00240816cc70006148042080098f1af15080cc080175d00f5188190d771f80246,
  0xda30a00614080009508001eb06b3990022080fbc500093c802a509e20006809ca03300001080280800f25000fc0802c03b43800481f96b800dc080032b0800623009061009e165c2c01f6080058f03f7c8804434433000180800a93045940801c08029750007088008087b5630000f8802206f3fc001e0800409009ca88008749d9800040832e3100006080380226f0000a082d43900012c807a080010f08001f305c7e900340840985000480805608000490688e4800cc79564001e08000950711808012,
]

theorem S0 : RSFrame.seg 52999832000000 52999832998996 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004011515001154415555510114544514154515545554414515515551544555555515155555515145515555555555155554555555551554155555554555555155454555555545510555554515155555515155555555515554155555155555555515555155555555555555155555555505555555555555545551515555555555555555515155555555155515555155555555555555515455544555155555555555515555555555555555555555555554555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999831991808 0x0 D0 7573 = true := by decide +kernel

theorem F : RSFrame.finOK 52999832000000 52999833000000 52999832998996 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004011515001154415555510114544514154515545554414515515551544555555515155555515145515555555555155554555555551554155555554555555155454555555545510555554515155555515155555555515554155555155555555515555155555555555555155555555505555555555555545551515555555555555555515155555555155515555155555555555555515455544555155555555555515555555555555555555555555554555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999832 * 1000000 ≤ n → n < 52999833 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999832000000 52999831991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999832 <= b) (hhi : b < 52999833) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999832 52999833 RSData.cov b hb hlo hhi
