-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999834
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:06:18.170566+00:00
-- url     : https://prove2.me/submissions/bfaf6011-76e0-4571-bfb2-08f64dc24cae

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999834. Every even n in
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
  0x800137080023b0361d500b066004c00480e29b400183659e400580609e4000815bb3400223d66500008083292300086080580800cfb3644d080900800dff10e57087ce042b640030047a54002608000f108000fb2e57190018085b56b000088801008001c9010f08804a0804d8300038c804c151c5c012801ff3c0022080010f00e23880183e98f800380935dcd0000388028568f68002408003130c54c08008143b900042083cb330005ec80a00800b650029c4800e08005c90674908012080008302173c803008095ad00022c80b808002cf07f014801205a7f80044bc767000fc0940d5f000028806606c6bc004c02aaec012806ebc4000608012b9000c588022091cc93000024802c086c8c003c02a7ac000c088e8c008a0e5b38004208010af011fd4801e3d60b800040800fb5123930804808024c501ed2080500810967002bc080b43f2cf815f0,
  0x22e3780008100001140b1b8801c080bdcd0007208098080006708001f70e2bd1013e0857aff0000c480340824d6300012c804e0800fbb004350800608016d903f0b4806c0c65c401dc08077030004fc85221a461000a8069dc000f40dc27800566880e4002808000c50c141c800e0800c9500b240800a080364d002574803608043eb01d940803812247000420800df306d22c802808028df0048e48012090a5a3000018805c05672000ae659b64003c28b73c0154081623500048c801208013430f570080020c262c00280803ba5000ccc8054080128f2cdc0c800602239800625b04bc000a08000c508003b9017d61007e7e281405f60800455011c48802e1b28bc004e080ae130078c08006182844001419e07c001e035050006c096148009c084129d000040800c081a863001018803408000df080026b0984c100d8b8d730003e11957c00b208000530b97908002144b3c00ac,
  0x800f0d18087080240800e8f00cf18804a080e97b0014cc800a080013900ed6081880800ab5418ed0800a0803f7d00d32c80502c30bc002a86af08001008008e90cc618806e0d094c000602ca800018080161b0010308220027570002a080181309c65484283a829c00b82816c40006080150502f910808c08002dd008f68804c3549c000900836da5000120802011576000340804087001698805c591c40004c0807c730171d8800e0800fa300154480102b21a4007a33c6b80030140fc8008a027fac0006080035b00759880c401e690062a0800373025254805c09e14c008241c3a000860810a0f00011c8144d1ff3c004608029c301d340803c0800bc3001db8803608156a7000d8c80204c091c0012409268004e0806871000c1c801803d10c003a0da478009e1895d4001608045a3000930806c19660800082dadf80040,
  0x80648d0062988048081210f0031b88006055544008e08002832132708138399c600254092ae800640813a41001e308038080022d8bc9c080105c0ee000020803d73033f4c801e1d9720006a2dcedc001a1ce38800360b4d1c00183b85640124080ae4f00018c8132023550021208021e5041cbc812c08032c01baca8ba0007e529aac001a027af0001045c090008a08001bb0136d4800208001b7057d7880b808004fd0159a882fc1f8e900018080321505102080460800d3f0772ec801a080d3b1000a60801062b5c0000e1083ec000c2ba584003608cf20007c11ea880054080011516a400808a9b2b84000e087a20d0000b080280806f9b008580849a189134022e080049300b090807008016ed007bf080500800e35001790800625dbac001e0802f0b02f51880c4080005308008e1034561007e08000a716a79c804416a1140046,
  0x3926400320800f0b41d760804c9154f80074080049d0046a080280800053054e7082ba08077cf01856c80160800d13612c90800808114c50000e08064033588009c0805455000720804e4fc71c001a080303b0006d0803419d77800321e2ecc0054868234001c02e7dc000c1ddd5c0036080013d15972080540e1888007808006ad00da58806208027c10053fc82a6121708011e0890ac00fe15b00000060800cf702ac7c80040800061080007149aba5003c08011c300384c803e080356f001ce8807264b22400d80824c170008d480400806f7d00032480800800371041e0c80b202c88000c008009050b5800803e08479030000a480e408048ef03e744801608059ff020790800e08038cf0016b48046080134f24ed7880960bd56400540a40ccb00000c80b405b29c02f4d2717c007a06c6b0000a03d3ec0120096ccc024608001850494d0800e19cd2c0006,
  0x8016390044208054080eb07004c48804e082fc0f0006648070082374300125480860809f7300337080840a3e0802bc26ff70013862364000b408006cd06cbe8801a0c08e400480814917000514800c080016708001b100db5d00125b9258006c080f463004c0080100801ec509a260803c0803b81021bb8834408005bf14a460801272ce24009c508d5c0076081909300022880301c8888004e08194210000e4800608008bd0092d0809c08003fb0a4628805404d370002c087a1c700005880420802b7b014714814a041d4000400801a69000cc0805c9fc8d8004e17e84400360800511005e00805a0806ae1005b24802e01e99000bad09c14001808027d105f4cc803e080074b020b70802808084f700078080cc2942e8004e08005e7003b1c825a0805ddd001e38810208066470016cc803c13ee5c001c081ded300021c80a2080115f058620809c286e18002408041f3013aa0803808000611208908076,
  0x193198001e080269b0097b4803c08019fd0388548028080738d00930c802c08008295b141c8016080a52b002880801e08184df000444801a0da1b0001e02130400125ea2d000183d208000421cb94400f6188bf00010080cfb3000a508284229a08003c07d15002022cfcc4000632cfa000b0046f0001202665c001ce080050b00736480fc080021d16ed64806c0800fa704b9748034175e24002404fc140038097e97f00001c80300b59940076066eb8000c0308100092250fcc0016080002907a58080021cc8f400163783f0009608028810696fc84144f6c2c005c040f2400460a86d8006c6b0a60001802103004800800773090750803009a890000808000357bb240802a08003c7656a04802a03aa38000408003730c8b50805a08005bf0c0d74801e08041350329a080143a49a8000c,
  0x803bc3000fb081d2080e717001be4802a083f63b0001f8801208010f304266c8002084cd93000290800c0416f8009c0801bc500212080766d5474032a080ba070025208006080cd810094748038080cd5700319c802a08021730033d08034080041b17e81880da1ed874009642bf48015408008410118208050080020b06a600808e080008b02cdfc802407b96c003e01f0a0015c2bc5c8000a1c11b4000c08008337ee274805c56f384007608001f7009af88002080410b00e8f4803008069c5001f6c802474233401b02c176c003c02c77c0022072db0005401ec1800180804dcf0051d8802001eec8006a046dac00200c15dd5000004804e08028070103d88046080094dc07e0c804e0ca6e005d208151bd00133c80b80800011080002f66d32d00060801369004d4080368c3c340024026634000c08001cd080029500cf6d028820949c002a95f010001838f820002c,
  0x802635000a2c802c4a738c006a080786d003e88805c2aad0000220808c7b00183c80cc08e8009000024800208016f9009ce081fc08005d501bdf8818c0d38f000300c339000a8080033d00bd6080080c4e70010803a04000060811ec90002748078b232f400ba08012b9007f70801c079ed8000808b3e9f000028804e0802eb10230248016151bc00008409010004008002870074d080bc0803509001a18800c08aa911000020820480b7780060141548005a080061f03cb7480d608002d7111168801e1f335c00143b983c006a080969d000240801208024c50291fc80260c25100052080fb4d005b1480262a2ce002a00808333015160822c0801387000d38803c8a32d000b407b67800420800293011e74815c0502d4001a08032d100d7f8804252782401f00836b470000b4805a0807f310010e08026090dfc000c03929c001e3d8ec00018,
  0x1079d800ee083fdc003e0802803095980808808010a5003cf080321049ec00640800db70032648008080103d059ef480880816073001f74807e0800665003d68804e173a9c002a0801073005f288050194c68001c0808fe1010020805c50b79801180800283076ea881f40802f270564508486080309500c94c8064080133705595c803805dc7c003c0801c190015ac802e037de8003c080005308001079ab001004808032c9037cb0804e2e1094000e0e2e68002299ba0c001e0800503903948805a082c9fb0004bc801a08026270f3490802408002ab00c5088004055b00001248930c0024080572300f5c4802c1f729c003c1b2dc4011e080ed11000798800c08068b101cc50804e444e94005a7770600032603f8c00520820063000078806c080a59700dbc081e2080a56d0003ac80280800397047f7c8302080016f03c2a8812408001994f7a6080140810c03000698802808001390130688042,
  0x2fed8006408008e105a990800c052548001e1cd04c0018a8f6e400fe6fb87004b65f25ac00f40801003009954800608005cf0111908024031db8001e8043240038627c94001809ad2c001c03fc6c00aa071bc0008a0800281013b64803c08012af015fa4804695ab28002037703801681381d8010c080035f585c00800c02c6b8001e7bb2bc00481230e4001408187390002ec804208000ad016fd080761d7984000e054d78017e0830e2d00033c81be01bc100346080a6e7001c1480b408001370f0144804a08659db00003880ba080777101b9d480221a703000aa080631700081480762bf890002a816804004405b1e4000a080016f1c4580805401f4e80024053d90005c98dc680154100000d4ec75080083ec920002a0d9fcc0064081048d000f6c80aabf515001ec,
  0x80590300cc6480a208000e5030f70800a08001d36e07e480020813553000f38801c49d5e0000e083341300004c802446607c00340800e9b020ebc803208033a100ebd0803a080100f0139d4802c0800557013f548036052b08001676b18c008608007c90086008022131304000e080b82d005360800a25e0fc005001be6c0042080142f05ada8807291b13400ba1538b0002262357400263d6a8000360fc0a40096051cc8007e01bb8400760800be112f600807e0804aef0011ac8114082d2a1000294800e0df64000a808001b100ddf0807e0c040c046c080063d006aa4804808179fb0012cc800808001510136dc805401c3e4001008005270106bc800208003d784ca30808a081b39500097480580800d8d0d478480780699e4001e2cff40005c080003d17211880580800295495a0880b6022c7c0198034cf401ba08002d730d6f8808469b1c00014,
  0x30b60000a08004a3bfd63c807208017b90011b8815061807800e40805d6702c580800202e52c0018080463d000f0480540800527002c2c8028751884006e080c7a500014880064aaa3c006408005031a06dc829c01db9401b052034c024a778ff8005c08003b94e01c0802469806801300805f27000a088014d864d00016529b24009608001a5d10928805008047bf0082e8812611fb24003c08064ab001534802808028db021c84801a0813b8b000f70801864df8000b4080e525004348804208abd40022080df2b003c90803c01c1b800020802f4b0067fc80160828b7f00010880c80800d870686a8814a0494cc0066080064703bfa8803a019f5c000c08017cb0099e4805a066078008c11efa000780f1790002808004d500c9608036acaa3c003e08006f7b1a05880546ee9d000100801ea1030b10851608019ed0017dc82fa8d1770000e,
  0xea470000c47d6f8001208005cf0960dc80480800e5d206c2c80060aa1c8005435acb000642782c80060080364d01b79880fea54e64000c0800e270b82d4819e080078d00425882b808014bd016bf88036080027708002f90096d5000638443000400cfc900068080080f0034408016080359b04a37c803c0a06140014080132d001564803a03a80000c808030c70159b0801c31783802f0026428001c080011b045f6080120fecdc00201671dc00280800a6725f1ac804e080d5ef0005708038080075141af208028d13190005a0231b400902cd9b4000624477000803364f0000a08069470039fc840812ecac00320801ae3024e68806c0804b770042d08024081297d0003c8809c58a650000608046d3009a9c801c0f552c001a08010850ee1488006050bcc00b22e846800f641adec00ae088b571000060801a01b4e40006,
  0xbcfdc001e080172701aa00804e16953c009c2be63c001e08022db014f108036096f6c900000c800c05d15c00600800125017ebc802c08005ad026b648004083d6e70003cc800c0801d1b011c4c84460804ac50008c880b2080161b146ab480500802b6f00819480f60802f450009f8809608002698b75dc800c5e7be4007008010a3043fd4802a08007ed0138c080445a501800460aa3f4000808f23c008435498c003a0802e3f07d46080d2080038f00d41c804e16eba0002a08003b3cac59c84580306ac002a0800a670325d88082038d0c0012045a2002640865c8015c08006a3024420807e083703d0000548042466b600072080055d01590c802c081b419000524803a5f3070004408009770764d8802808145e7000be88002253ec4005a08009eb0181a0803c24371800540800827004e80800607cc04008a153aa0000c08004456ce1988022054624001a,
  0x6a4ae8005a413f3c00821ed95000c89c3c20001e08018d1004f3480283c2f3400180800e4b0017f480961d3ce801880ca88805c8060618004e16c9bc001a0839433000058805408004a3003760806008005570dd620802a0804e0500f0648022080004f365e388026080175d0034cc8012080bc33002e18805e080085901f92c8108299964000e1bc67000700800d69008af0800626226c000c080046912918c805a0915a8001217b344003221da9000466c780c001e08025f70601f880508f5f4800180800d8506eb288078080bc3b00038880404dc0b80392084993100005c813208005cb0239e081b00800b6520a440803062d0a000040d74780062099ee400e405af04008408006d909e6ec80a008cba40020080076104d7dc80e40801ead0c18a480700804e170271ec80420a7d4800560800409068b0c80be0712b0005a,
  0x8043c700e87c83000852afb000044802e080ca930002a0807a52952c003a208b480098125c78000408087710073808006080032904025480681bfd4c00600814473000104805a080c8030009108468080092311362081544151e800206ecfa80016080cbd1005c04805a0db468001e080016f00ad64800808011fb04720c8028036114000c08004190089dc8014023ecc006c0228bc0090083d6d9000044800a18d050000e2ade4400467bf978001e0800463003b64802c08099cd010064801608010213d99f880081a8b58010202b0ac0016389148069c468e7000360380c4002c083314b00007c800c080392500835c804208003b9059fb0801c15f4f80014080121d001970807202255c00160800eb712c60080740800bb901cef8808e08007c9007d1c8002080060d0ab6c8801c08001c90096c0802408001b10305b8800cd3bc60008c1adbc80030,
  0x8003133dfe9880f40802e930005d081460800b1b00208c8028080097703098480320210b00016207a7400300e711400202e93fc00546e5edc0012080d4950086a8804280d3040018080580d00041c804832f1c4000a08004eb019fe08092080090500a21c801c030c24002a0801543009330813e1354ec002402c814000e08e0a2b000010800401dc580056081d9510002d480660802b5501dbf084b0050050010e080021d75d47480ee08000b510cd5880b00808cad0025788042030ee400120800b5d0367708024081531d000638812c08004cf005ed0801c08000172fb99880480883c80080080014b92f9a8815408000e308622080080800ffd0b4d708064080c8e3000348800c049cb0000213ea4c0010080102512e0948018037944002408055390152ac805a08006bb01da6080021f775c004803b5340094080023905bb3c80120800043320a00804a0802c5900803c8078,
  0x876ce4001208e608003e2fa73c003a0918fe500001880e63842ec004c1fb804002a08002a108003b300f00100020800b9ba17f1c80780800239491744803a0223f8004a0800923031b948024080189d10b29c80a8083560300089c81c81f9abc02263321f001b60548dc0006080009d080027701fc69002a0f1644003c01c23c00d228a7a800ae09f3d7500000c80f849fe5c000c0edca4002e8dfa68001808006cd3bb5a880380933015000028800a0e5c2c006e08036d1034378808a0749bc005208000c5080015d069d2100b608147bf0001dc802a4c8820001202ee5c007e01a8c000220eccf4002606d010022802236001de08000a3031bb48266a5f928003a02148c0006080f86f0021a8800608001cd06210c800608002230594c080361f0614002c08183430003a4814e0802635000ea081741bb538000e7fcf0400d2,
  0x19d44400340801993034cbc805c057c2c0088080139310631480500770ec0046081c3c90002d0801e080009d0867548002080ea85000a10802e08005770842348006093ee800ea36a82401b81c2f4c03880800eb700348c804e08001a34d9bf8802c01d720003a60455400260800281080055d00e7e10058d5aad0005025ae70002a08009e3028294803c021c8c002809c84c0036080c04700130880aa0893d5d00002c814a80f720009cd59b48005a08005a700319c806c25e68c0132080046901211880284b4518004e11d81c00241e3d1400022d5b4000640803ebf041b6880c60800ef9593b2c8168dd7bac0036087c403000030802450e5780006ad3394000608030cb0186f0807801b8a0001e043c7400801c699c00240be494f000004842008004e10f562c800c0836ccd00040c80580f93e4007808016ed000dd480cc,
  0xa6bac002808006f11877948012080e69500225080080a9ba000d008346e7000240803801e1f0016608009d9002ed4816408120830039748150b251b4009c08002cf01564482520800fa35622408022087e92f00002480420802c7703caf88024080013308001e70168f101b808004ff293240801801a2100276080a9a300838c80040800f0d001efc800c105054001e08005fb5c4a688014080026b150c2080482335d000060d223c000a1587f000c817b3a0002a027e0c001c08161fb00018c80180802b27000d8c800c0800a99033dd4809e08004630265108016087efaf0000248006080016f167268800c0800ceb00a680806008001f32a2f40803c08041f900076880240809ded0018008158553df005c4081bb1d0000b880048ce140000c07519800120d3344001e2199a8004a0801f85000844801c080018500aadc8066082735b000150802a08696370000fc801210000f101d95880080bd4e8001e,
  0x80378d00751880080806b05000748801e087ffff0000a480fa0285a800020c443d3000004803a04ad00004243c194005c1c31bc00406627fc00f61000059143b3882ca027a8c00244ce5dc0054049314000e0802c9f002e28864c0800b7b00e2e0805c08046b1013c488012080018508001cd07a315001e3e276800ea0435d4001004257c000e080a2d700e188801808063f5000778801e36067c005a08007c3026968800a080f5b100024c804818d6d4001208022390009f0801a0802ea3007c0c8006034c1000300801cf90020b0801e0800e9b02cd8c800624479800420b705c000c328c1c005208009ad85e3a8801eb6bca4001402bd3c000408007db00ae3c807447abec007c083945b0000cc8002d80068004e05aff4001e0800337146440807cb723b800241a95800020082b3eb000140801c08b1e8003c072ed00056,
  0x8000e907618c80c4a28c4c0038081261900058480ee080016777dbd0812210a204004e080067f002b708048115100008e08178ed00059482662f40880324080a0790043708034b0a828003807fa08001210944400060807d3f0001d880580800281236f5880c00800c5f001c68800e081fce7000224801608149b10002d080c6080045d00fa2c802002fe04001c080064d092ebc80ae08003c700c450809608635b90000cc800801c6c4002808017bf15228c806860f82c0004080080534449c80e0617c6c0100082502d0002c48252080008b03ac9880aa8ee71c002a0c5380003c0817a1f000aa88028080ab110001f8808a311dcc01c4080035b005a2c82ac0803d0d000b0c802e139008000e0814d71001ce4800c080025f00f33480c633aa7800104a1dc80018080004f080035f06f379001a04ee14001807a08400100801b65029b5c806e023f98003a0305940066,
  0x4fba800188500680048080276b055b18806c080254f02ad20802a13734c002c03365c007c0f0894006005e23c001ac0c268003c08013af1823b081a20617ac02b20c34c8013208001c101a10c8056081215d0003e8800a0800ceb009eac803608004190ae97880242cd7b004740800c83558b88805a08022db00470480080ec92c0018080eea3001444802408012b3000e54800cdde924004e08016d30009e8800643b69400060800167387520804e08128050003f480040802f09024b64802087281c00122718580012080364f0054c483280800ce5192ccc81c8080155f0117b480ea08000650ccc008014581078000c14834000363f76fc004ed158c8000a082e5bf0000cc802008044a500287c801e08003c732a0f8800601a504001608086990008d0804808004691f4e208012080314501c1f48062081098b0024b8801838c82800124f3aa400f0,
  0x103e60017c0801ab90020c88048080189d001e9880180800871002218805e0804c930090fc853a080042d0a9c6880a4080872b000b3080181c07c00024344a5800d00800935016038805008018d70786f8808a184034001c0d30d4001e081a7010001508006080259f03f60c8054171714009007a2bc0002080715100678880d249d7a400ba080042704d4408034081c39100085880304bf8e8000e7c4e64002854af440090262f74000e081fd21000e3080240800df35a3538800a9e8bfc00c836c35c01320800d2d3e61808054024c5805c49f18d00064186fd8001a0817ae9000b2c801608003fd038e988044386da0004003ea60005a34dcc40006086670d0001e08008081ee4d0003d080640803f410079f8805c08cf3970000508016084db5d00005480060826fdb000288800c0304800026080028111263480666748780034080003b54d2008084,
  0x943f8000208001d303efb4803c0f099400100800a818128ec80320bb0a8000c2c5930001608026d50035f48008052054001ea1829800528b94f400060800049698598808c08eb700018d1cd40001008009250569a08098080131903ff508006080e08f002254800ca6ec94000a19228800020819051001bc4800c083507100086c8012104918004e080127100319c80362fb5100022081714d000174802c0c2414009c2d2a04000c0802221011fe4801c0caefc00020800d3d09e45881c002fe9801080802bf9003348803206a2a4012c08262c100014c816002d39c02f40800d5517505c8044b87a14002a0800fa7450308802808006cd0b8b788210080097100469880020800167797b24801881c484001c057cfc0056082f4470006d08024080c7fd003418800a1137fc009c084ea310000b4800e08001512adf40801c26209800b4,
  0x80014b0800281031525002a080094325bca8800c356d0000245eb8e800149da3500036086bd070000ac803c0ec72c00820805e2b0005b8800808003ad00a318801c08004c70f8520801e0808eeb005d8480120800e5d009000805408100ab000768811a0865ee70000cc8074044e94012008000d3110a74805295e818002024bf7800760805eaf002094803c086cf730000b481980813d0500015c811a082396b0000f081f208137cf0006e48036a3c200001a501b9c005a080102559d1d880e8bbf1e800202809180300086099d0001b88016080025f025fec80240801297002a548018221f4c0032987400009608003b906a39480d0080040900d674802c080296f033e4480b20800f4f050d18802008002e30833c8801c030900001e08001df00894c8056080094904d90880420849e110000c4801c08469bd000054800605d030003e080076d00afb4819c05fa6c01ce08001eb094e0080148d54580508,
  0x7107000320800827001dec801cb8be1c005c0f2044003608008335401108004048f48000608009250044c4800e5a8440001e1bb74400480816bcb0000dc808a08410ab0000e0800cd149f8001e151bac003c173d4c00f4080110500162c80a4080bcb900130c80c009de8f1000014803a03f810001425175800823b0a6c003c08029ab01c194825208004bd00cc7882dc08012cd017370801a0a48e4001e081da95001180808a081ba7f001bdc80900800dbd0022348016084575d000420803c0e0ce800060808f59002bd480b40800623078f3c808a080008314ec2080201a69e00012080019908002230144a5001e086a6b100008080be0b77d400a40809e51000464815008037490354ec81080809f95005aac80c6080f6ad0002808094ba9768002036c6f8019297060c002a0373a003480800ec3027250807641c1e4008a425e5000840800287025668804e,
  0x8502db0000a08070080184d16704080140801763012008804e0759f4005208001fd080020b0acab9007e08118cf0001d4813a08000654cd9d8801c65cf70000e080214f0612d480220800bdd1a2cb0802a0dc79400020803e410082a880480825ae300008881868decec051cc3f19400122a620000222ca84c005a0800269160ed880600800329004e4880023ccb3c00600815d45001094802ec55d58000e08018df0042d481863dc000009c080007f79c2588046080015b080030106a74d0068080017b00a2748018042c64001c2800005c79af4801e08001c100e53880320802231001234802808acc5d0000b4801e0800463034e18802008006fd0de5d8802e08009ad0e68bc800608874f90000308036144fb4001e0808fb3001f3880d249d01c011a081500b00069080f00cd5f0008a085c5c00ea0804b31025ed8833008008c300a8a8809230b44c00942239ec001e2c1900008008052c90028008028,
  0x19294800bc047990001208000b30b624c802a0805deb0066988006080443b02ec1c800607cca00036081e0490006d48004080028708002dd00c3e5003808294970009bc8010080050b09cce48072080ce210001c88038037f4800420333c401cc054bdc01701f9f7c056e080a5e3000450802001bfd0005a0d244c000c020ce40028080444b0024fc800c160b54000ea0666000820c129c002c08246b50002a4800c0ee01c00040bdf540038047804011e13e4080008080b9d10009e8802217697c0012029040003608008a501aa0c804407b3d400a008003cb020004801e080059300633080bc01e84800340fb9d00008088720001275c01c00a00963f0100000c8038085ccd500007486220885141000138803806a888002a1ca5e400702f8854007e08024f500c288808c2804b0005801bea00020,
  0x959e400880c3504008c0ec8dc00720800419007a508010080273700ce10802c0800bcb90c208800c080378d02c9208004080010108001c9013ed9004201b2c400e008003d72eeb3c8064072a5c01260800065451440818c01be28044a0801a7b00336c808a080028709f60081c20397ec000e080b7350011e080106983400002034cfc00580812d19001464800801e194002e080046354e820800e2c27bc0022b2344000560806f53003d0c8024080312d002b2480120a9e8800586ff5b8001208000bf0188dc802c01a15c007e080006b128f808018ba7eb0003c04956800060a2d24000cce6a1c006624f0c804540800dfd00ce4082c40880f4500004880320807c07002bc4801e0803299001d78800403baf0000208065c50130e480220263e8001a08065930004dc8036080463d00c3588010080048106c1688018168a98003212e3e400a6,
  0x8006c50063f88114049150024408028d9006df8824e0805395000d9480cc1018540148115a9400021a71c00030080bbf900032080400766e0003208005fb05cb3c800608014b73485f0800402ca18003c53aab000fe080177b00e2c480480801ff300e2cc801628042800080802395007a08817218089400480ce544002a071b20001a27e8cc0004081ec3b00129c800e08029e900e6a8806a080010d08001df00ee45001402a8fc000a0807d5900e388800603000c00780802c59000924808c09e6a7b000014801617aee801ac2c132003ca0800b2d02f094801808061870002f4801e085217b000060803608000a34fb8648042060e70000e080b64002a04b50002e606906c00c60807721004308800809be58002208d328500006c80e6084902d0004588096080553900437c809c0d5c4c00040cb0dc006608016130577508038080004908003b30455610012,
  0x581bc001c0800bcf2a1e8480060a2a6800240804577002370800e08017c916aaac8034158de4003234442800180299380072bb23f400160802e57000e888002080096b004d2c804c3c921c005c08093a70119cc803cd9f5bc0016080569b02fe508020080175d126af08022213384003c08150730001bc801408b03c002a0222680070080009509703882ee0800265080026b01329d00ce0803c97018080806608003fb048ae480040829a830002f4801a32a93801c604c3bc02660c82600016bd1974003c08003553e2efc80140800641033e1480160590b80030259ba8003608160970017dc802c1c8c64002e0806faf01ba38804e080c3c700149480c008013d93270b4800e080095f002290802a0800607789574807008047230358bc804208008051e838880ce0a6ea400780e882c00c40804e4f03744c803c0800a6f4cd13c8032080052f0b5018803c076bb0000c,
  0x53bc30001808051e30004a080843a6328002e0828fc00da0842fb500003880640801ca30009c080600800025080002f07038101f40807a9b00dd48804e0286c404ba0310c8001408014751c2560802a08003b30378948024046c1c000a080460100753080540800cb500163880180800fa141164880600800f1707e498802c4d8f40007808043c702a1308034080005908002930eb939011c6b61d0001808002d710b700802e098171100000c80923ccf8000d0080009508003c703996100d408018b90293d882ee326b9400041ce834001e02cc880008081e00b000b4880160801d7501a724804405977400281a328c001e08024410027788012080661d001374802a080062f00585080960a91ac007408036e9005624803603e090007808224710001a0806a08008dd158604814c76e40402c80800b5d025e0c80380c2f0c00d208055850003108100087c28f000030825208142e10019d4808406c4bc0194,
  0x80065b3110c480cc094e8403686a4bcc02e8080302309f404804c10467c000e760f30010c080010115c198802088535801020809c9d000a948070080cc590008f4804a080059500cbe08018050ed0001008003f145891080360a104c004e08120df0004388002080011500fa34800c0803167000f94804e0800dfd001210801607e56400307345bc003c0837d090007a4801e080012506b550809808000df0a6fa0803608005d50112dc824a1d0fa007200800161068ee080200800b2991df2080286ec2b00026080c719000134801e0a85c800100912d8002408036ad0005a0804e081906300051c8018080020901bc6c801e0d5c180006080094d98c1848122144328000c1ef730001e0a24b2b000014808202dc30002008008510083b080061210ac000c081fe490002448046080004f08001a51037410014124be8000a3b1ce400440808a4f0009ac80640539340032,
  0x81ab9f000088800a7840a40038b06294001208016f70019c08016194f7c001e08324590004c880421020fc005a080028118bfa0802c3104c8001c032b50000c0caf380044080049d40c9908016780d4400560802d71007af8811279cd940018080009701a3f4803834fcfc000a086198d0000c080d801ea50011a081300f0009b48236083990004c027af800441636f005801394d0002c06f178000609411ab000014808445569c0058c4a34c0066022068002a0801e7101a124800e80fcd8005a0800551156994802208015d70013808026029f2c003a080033b00d740805a080662900188481a01ed6e400101f782c004403011c00241cc9f40010080129701caac80440652b4003457716400442852cc000a0321f000189da10000621b998c0082866a7800ae,
  0xb7b3e0002a0d8c440024b49f4c009a080035b0de750806801f780006408013d90126488014080026b0119f08006023b9c00600802429015b6c80c0057d7c0012080017f42aea080121ff9040084080d6a50004c4850808ae4c00de0806ee30030488020080276b0060e88010080df5b000a6880364570d4008c01a2cc006c078064003402bfa40042b7348000200ebdc000360800761075a24805e2872f80072081d81300108c80020800101080042702009100a80585a00034084e77b0001f88018bc47f800380de1180018080051701cac880040a986000d208018df05eeb4803e0800853007480800405e278000e0800d0f019bbc80942fb9bc0194b5c89400c408005e7003f84864822179c01820279d00006080900d0033a4804808078590004e4803a869520005079964000040802fa50813d8803c08308a10006c0802c,
  0x37fb94001c5bdd6c00020803b5f013d688028080003d081078801e476ebc002a08002231aaaf8801e08000b52be0fc8032080963b000688800a0410ac001208016930cf54080240800655005568803208052ff00523c818002282c01500bb89f7000004809a080c3b5000e408006080058100ad64803e0800ac10345088034059730001e08000c1101b8c800c08343c1000684800808253c700025c802e0b523000321a924c01360809cbb00354081380800c9105979084e00800035620670801e0800049250a7c802004793c00182f9684004608006fd0054a88044092a0e700001080300802e39003070801808002090800251023541007ed161f400360800481173fd8801008023dd00c19880500802f05000898803c080454103782080040803ea100547880420800f4f05607c80260802737000e488024024a00005a0804e37017b1c80ee080014b01d61080c6a01acc00d208000617029c080720800b3f02c07c808c80443c0012,
  0x2670801380803a6d008e5880347dbf80007408105bb003a28809a14afe4009210000b31933c080720806c9b00278c80160c1f500030085431f000030800cb96ef800080806c5f00189880580848b41000348807208257db00006c8038b4800c0040c346bc00541ddf8400380800a6f0049248046087542b00018080420802d610123cc812e080017b0390a080c00a042000ee080021d0186e481dc04e5ec00461eb100001e0800407007944811c080042d1cd04480160804b0d00d0e080561b9d24021a0800065080014b08e38100debd987c003208007eb049ca080460802f11015dec8086080cc23004a78804c9588f000e00801d990179f080060813e8f0008d4807c08005290034d4803001bdd40014080cad90043548012471bc00028080086900483082160d74cc01a0086053500010480840806f1f009cc48006423070001008009e301d910803c080159b108a088176080085d3a1b7c839c,
  0x96a86c0092b2ae58000a08001a503726c80200805e4900050c808a0273d00012122b3c002402269c0024080007f0800137062fd50066254290002e08027e3006c9c80021436b0003a0801bbf0024b4806008006070aebac80ba0815d63001e78806c0902d51000030800208026b300b37480360803dab000760804201b8b40064080010186c16c8020a5d7d4003423f19c005408000653815c48038246784016ed7df98017e423c2401b675657000a803078001d60813fed0016c4815a5345a0005008052b1019d8080d604a2d4001e08041bf0231a880fe02382400061ab570004608003b92829e480740476a400120819513000158801c08443870003c08002082f9e900019c804608001330df29080b40828ed90006a8800c16005001340a2178001cc2d3f0003208033b9000a3c801e08003a900a2d0801e01c8a400ee02c6b80500,
  0x800a130437f0807e0823c5f00044c805408224e900007c80040e253c00fc0801c190dd16c8294080019901bc2480320812ce500064080228045f4005008267e3000de4802e080b7a900528080321d2bbc008e0801ad7007e00809e0803b3900f1f48040192da400083f4804002408015bb00951480420800e2f1a9948806c0322f0001c0800049288b88837208010250703a481aa04f9e0000e31c28c001208a0b230000a08048021130008a080484700152c80540804645000ee4803608044a1002728802a081112b0002bc801208220df0001f080a201f48c00120842a4b000068800a1d67fc009008265eb000204812208f65000d01021b0001e087518d0000b4800c082d94003e080137b0e16a08036a3d314000611c1080150080016700c5a880160219cc001e0800f530a476080600710a000b603f8a4002a080059f01e22082ec08306f7000078830008021b508eed88006,
  0xcde51c001a09a1f0000c08be20b000038801008187390001c88038079d080036080006d028bc4802a080050902078880224b1794008608020fb060358803c080d5c700616080fc02f91800780800fef01b4b880168934b4002008003d1011f9c8210032b2400700b76b4004e08037f300849080120802f830043bc80020802a2f013568802808009fd002d188056080d567000cec8046080005902c7c0803c130cc800740809299000ee0800a081d63f000d2c80320800f4d4afb5882520802aeb0021dc80b808201a100009c815e080097702a9888118080020908003df016c090014080037104a8c081d808000c11a0250804215dca4004893327c02060800e59001e5080464e852c001e08063d90009d8800e081146100055c80120801e8f0048e88048080038b10b478805e18fce4000e0813fdb00020080100800bcf38322080d809a1d0005a93480c001a093b980012080a5fb0045f4804c08179e300087c824e,
  0x807af90019d082105647f000e808350450003608006080202d000a1480540818875001344810408003fd006574801808000ad11bc0c80229f3db0000c0805d050193c880182d085800fc0804273000690813436b4980028080149f31b6d8800219f3fc000a08067c1003a208030080438b0493808020b6ddc000fa0802c2f00b8ec81ce585d5003500883591000050801e1116740066080474b003e988024081d2430002c080ae046eac00d0080738101c49480f0080004908002ef0ecd9d000208000ef04fbe080060939e9d000034803c08099d7001a8c80280800cb350fd3c803c0808d9b002bbc800208003a1066e908012126cd4000a080577d00181880248d1bf0006c0803d7b0049088150080283d000eb88444080640900e970810e0804ab1017afc8080080856d00122c800a08003290e59e0807855b93001861c44b4001a041db0007207eba4000c3f69d4000c0800f1707d9fc800c08034a500073c80a0,
  0x802fdb005bf0803c0800277080033b00a0b9001c080031d026520802031a120006c086535f0000c8804e08012cd10147480182406ec00780942d1100001c80300391fc001c0804ce7006ad4803e08006f108e738807c082be190006008018080048bbe545083e00800af30e6c30800a30b9ac00181000025bdabfc804e222d50002408012370596588020088f6c3000028803c0803b59067b1080ae0d7f54006a0800d0f005a0081040881a7f000118814e0800a67001adc8332062d08000c092d2000180807f6d000d30803c16ba5800360831b0b0009f4802e10c410001808011a725eb408048080016102f3d0801808005db012d808014080147512b24880d260c92c0262081de1300045080f20897183000104804e04b4f00004063228002608018fd01230480400da76c000e0800d79159580814a086f73300018480160837f250003c080180840e770001b080380537a00016025944003c08003f1195d4480b6,
  0x800a3101110c80f0080034701386c80080800bcb019e2c803c01dd640018080137b151dd4804c01ee9400028860a800a06aa92800080a758800700807d3b000618801408022ed000b90801e044f0c0090080144d0b8f8480547b66d4004205c76800ee0800f67002a5485ac2bec0c005008096a10067e4806c03d4bc002808007b50f3684801a08010a50c54f8803608008a5bdc9d48010199c8c0002085a48000a1d98a4001e080038f0787f8800e080010f08001372c521d00b4080020901dbf480186e723c000c082d66700017c805e080003d08000670eb831002c0800377027cf88042080364d0083d480ee0800ac10f2d1881b008000ef08004cf019f0900080824d610008c880240802f29000ce0802a08024af00067c80360b8d20003a0801f7b0022a48092ae216800101ce2b8016208392090005c4803e082988004e082da40160080007108120483560e5d60007c179448002c,
  0xeec080006320fdc001408009490d788481a2080033d009720807408040a3000ab88736044b74000e08053b9032530804c302988001808004bd004e18801a0854f4d0001cc802808001850e5074801208035ef01fd40800e080064d0be97c80060894a4b000058802a5745f4001808005d5006c1c807c01a454000611e29000260816bf100046480a8029c84001801c7e4004e20a3f8000a08207590005c480a208003f524dd1080380800649b1526080185b7b70000608006a300571c8016080013d028e7880bc0804fa902ad0080482a0310002a081f2770001dc8054080083302546c8196063ca802d008004e14d5a8885940809e95004680809e4dc45c002a083ca6f0001708012081d37d00094c800402c4240060abfcfc003208002e70195a0801208003cb01a764800a0800dcd0120a880a4082694d0004a0800a29fb8c00029db06800220803a2b03cc2480321cb1600052,
  0x81039100139880180806f1f00a8788038a443580004497d0000389b76500058080052908006550031e100bc081b1c90000c88028080008b06fe28807a0803c85033974802a086c2f9000070804c08841a900007880903906a8006801fa48001ed8173c001808107510004b48096040370008808024f500132080c808004c7002ff0802408008a50034d88040049068016202eb3c053a080ed650000f08008080028376b4008084083d9990000c8801e08004251ce38c808e1006e0001e0f06b4000801a75c0012080051b3f3170804235b244009c2e6cc4004e21b618007e02e49c000a08016a902d49880380801f750632688012083a67f00061480780de304000c098e939000014800c083bf3b0000d480120802335028550801808005cf215cc0804008186d90027c0803808003a91d2ab0801808000c50800191026721004604d604000242af90003c0dbf88002208001d300a4f4801e,
  0x8008dd02cd308068080398b077140809a05250c005408007bb660c0c80060807cf700aba8800e0e9ecc00286205a400781b74940170080095f01070c805208000a708002f90c9d09014003a01800960800d3d03df6480e811e44c00360806fe901ee7081d6af1bc4038808000bf08001b1018ffd00381e1a3c00340ae20400321a8ad800b208057d1000ccc802a08009e33ace60802c7eae9800240800ce3217dc0807808026d5026cf080468f988c00540d0cd4000e08004c1394880805a9c9e0c000408008e9592e9c8006040db800680800fb507824880ee0818ebf001eb48012096297d00001880d408036310049c080d00800e1700e3a0802a25f3140134da7c8c0024082624500034c8010083311500021c80d4080832100b53c81ae119b6800421360a4000cb9e704001e2648a0005a0800cfb00201c803c08003010092f4838c0800e710023fc81067c4f700054,
  0x806b570003e4801408017bf006434801608001cf07bc0080de0800c110049148002093533d00004080121b7c0c00a20800af30721b8839c023ce000100819c8d000180809c0451c8008408135cd0000c0801a08008e91bb7948040080325901710c8012080009d614658801e0801db700099c80269cd3a0000c15f7e80040b5cc38020c0805cf9014e3081f019c1d0010a08081df001b44801c0808ddf007cd4800c083cfd300003c802a0800989045918800c080118d022c80801e0801079030edc803c080236b0077348038032a6400700800151a14f9c8012080032b00d098804801fe4800d401cee0005e567e04027608002c5a589b8815e91ff24000608d4d0009c5c1818002aa1a4e4000a080006162b2f0800202c80c00580bf034001208353d500043880682908a8007e0c12dc00d24be58804500b2288000408004bd309de0800c080235109ffd8803c,
  0x32e608004208041b700d2fc803031af340008931b740082311910013a08017ff0010e4811e9944400018d20390003008001e7037e30801e0bc6dc009219b070005a08005ab111e2c85c406df640012080144d00a7908030080a74500145080540a50d0300000880e435b1e000968b3eec000a080007f7ea9e0803c0879cc1000108800660308400360806c2b01bb10801e08005152263bc8060080017f08001d3017e750072071cd0001e081755100039c80440803191001f0480227b6f7800060805dfd000dd4804a080a5cb006e08818a080022303318c802c058c0c01240401c4000e085bd4500021880464507ec009803bb6401180d706400021404f8048a29262c000e8d5708003408000e508001d30e6af10044080009d7f544880181188580082081fab7000c548020034f5400c4a3256400020fd1a801000800b1b0017b8805a,
  0x80040f224c1480482a050c00f0805f6400b20800d0304fc688030405f48003e080346d044b9c819e082c897000a908168045b80006402bc9800960833a8d00024c808a0800e1d001b4880f086557800bc0802fab0abc208058200910030c0804e4f00b958807e08005fb005c64800e08008a501894080180801b05009710803a080366b041244814c85396c001c04ea5c002a022bd8001a08080d700439c802a100028702b430804e26ca04002e32bc38001e01bb1c004a0803b2d00e4b8801e0fad9c00d2080009507d64880de17d5cc04620804b0d0021388084085dc000881da150005409829ef0000188060087fddd000168804e2e2e4c000609906000b00800125080013903fd410064cd732800a4085bd5900011080967fe9d4001208002f928eb60808408001a300f8a88028080021d080023b03ca99003046894800200846b85000098802e09531c0012,
  0x8006cd00c67080360801b3108506c800a5eb3300026080351700257c8078089d54f00004480100800df3093e3480060804c99005f5883020800359010e1c809a080184d000c90801e06105c000208000c70340d0804e06e284003436a43400686828040012081a94500015880b408ce56f00007081860333f4028c3b172c00ec0801c811639c4809a10a3a00024082f7df00025880da0817e390003f480be08001d31587d880c0081005d001518801419fdc000280801f970ce4f0800e08013d5307b8c803608002a50195e880286d0f0800200b6dc800520802d4909ba8480240962ebf00000c8050090dff900004482e002e104002608006470028c080ee080047f74af54809e08006ad09f8d880e8350958034208009071512e481620482d0000e41114c00120807f15011350808a080032b00515c800a0801aff0019988048bb285800020804729004564800c079bd4000a08009fd127d588056,
  0x80b21f005db480060800c9d00772880327bfc94015491551c03b6085e05500004080100c75600012667584000c08002dd01ae1480800c4e5c007c29295c01ce080023308003370066910018084202b000420803c08007e10b5ea8800208003b376348c80480b21b4002805735400441edfac031e0812d2d000200806a414d740012343728004408000df016580801274e024000a08027d1001038802c08e979700007080283172e0004e080191b034fbc804e0800577012d3880a4399be0011aa3c26400720800373009b1884b00805d410049888022080cca30004bc8042082e1b9000060800c0821e75000168802c08007b503851080407e68100020028eb0003425eb280012032ba400120800071128a00806e0801b73007a74802e0800557023058801a08001510565f480460800af30103388054bb05600036080062f029d548036a51758017a024e640122,
  0xd800240246080013908001f300bd61000e081564d0000ac801c0aaae400ec81276400906ef234003c03be940070083409d00011480061ed8900018080298700d800808c080dbcd003aa880041e222000d40802da9015608803008007ed0048c88022080125f039b94807e0804f25000a3881400838fdd00026883900802be701682880780801b3700f118812008000c109e678805e080021d007fa4808c0803749000b4480300801ec1087d84807c856f5c0026080206500e690804608001cd08009fd0082ed004808018490058bc803c08071330004d48060755454005a0800a9903a36880140446600082080091d81ff9c803008005090932ac801408045e3024224801608002572f857880661534ec00c0080c86b001494803c084b03b0000e4800e10c898000a1adc6c000609523c3000018806c02bb90000c08004ff0221e8808a02601c00080ab0a40022082142d00009080080802597003b00808e080490d035d6c8090,
  0x80207d00c088806a080124108778c8002080014b0d7690805e0800bc3002a9c800e08001f7009898800c08008bf019b40800a08003a90057e48086037ae000a6081135700012c804a080019101804081868be4ac00220801a23113250800e088a76700002c81ec3bfb34019e08001df0800251073c4100160794dc008a08000250792008068080083f0067908300bb2a10000408005090800727002f89001412fb00002208005cb05ac3c804878468c00140801a0305dc6480162b915800420260c400480800b5d017c648018082956900078c80423ccf30008408004e1343b48804e08004ff080069d00666d009608019fd00bf408050080cb87000e6081ce0a046c002e08077ef000378808c0801ff3001150829a0800c830d57ac80280803c71002f4c8014080189d01418c800608029a7002788809a9f5dcc00740804cfd00350c800a080010d1f8a3880482ed238006008001a308002ef00ffa90018083df0700046880203e7fe8023808007cd111df88006,
  0xdd63000340800e09009eb880a80862c3500007881b008009f526fe38812849e0680004080131907824080623de8d400340801997000e048066080668b018d3880bc0801b3b03829080de083acab00018480b803f5dc00207c23ec0072082ee2f000100826a10349c003008000d3080010743501d000c28fb1c00060b40013000008807811bce80010080137b012678802408005f30b7b108066b4ae5400ba01fbf000562a10240058080064d7f764c8014204494002808011d1095dcc803008018a723fd8480801d39ec0088080363500231c81aa083adb7000438802a08008ad057aec86b00802513000e44801208000ad0709a08012080e3c50001f4803a0800e57004ff880140997185000020802251fe3400141da05c00460ece080014310940001c0800af10080e880e41b14400024a91ad8000e080240b00ec5c801808001af01b6a4800a0810d93004ed880421da69c0086,
  0x29cf7000120809521009e1c800c0800a6f00549c8050096fb9b0000148040080ba0d0002c48006039af80008080cd570040e880240800713017c30801c0802285004a28800c085e600062080013300be7c80100800137022104801e08067ab01ee40800c2c42280018025308000606b10c006c7577dc002a080010d028140801284db6c0090080529d001224800808001bb08005b300977d003a289d280066103e0c00120bdb5800200806f8300917880180804771002bd8803a08005cf26f5a48134080033500fc9480f00801d690c2614812c080229d0a4efc80fc08000fb017c548094cc333c01f8056eec02b8086db8b00003c8174087e0970000cc803eb7e7a00030422bc000280805d190028b0800c08101c900037880120800f47004ecc801a04be80001803edb000423ae08c000408002bd00b8a4800208020ab0b6b4080280800edb01323080140800de51d8b588136775fbc0056,
  0x801d5d009010800a080045d08006a1003e1d00200804b310005ec803009fabdb000014801608010911c70108026069f8c0288080015b027bfc80340800871007cec80669edba0001a5ad3640046113ee0007a040a240034a5c00c00f20edd6005dc01a5a80004b92320000c08060e90014288018080015109a2d880362475b400020800469300b38800c02ea50002808001b108002c5017c41010a17db540010271224007208001af01390880600813e970001088054040d40000c44e1e8002a1684a4005a080017b00f660802a0afa040026080011900cb80801e1335d400120800c911ade20801cbb1d7800563d333c002e08129610005a080e60925e8100001480400800a2105739c8050086962f00010c82040800305062b4c831e04aa5003de1ad38c008819a3940038115fe4000406fbf4002c0800b994dae24801008004fd0078cc8042,
  0x35248015c176a50003aae458400300806faf001bfc800c080179f00272480540801a0300e5d4810a08005fb0e4bd8809408002e300c1e080020804bb501214c800c3d6654002408018c717a6f48052080060d6a2048800e13ba6c0018805bdc0022082eb13000a0880d2080021d0b358c8038088cbed0000bc802e0803b1102eea880d8080128f0471a8805008016191a024880165dd94400260800a570081b0804e53afbc0022080024b08c9708042026754037e08000f112b07082cc0a6688b000008837668ebb4001a080007f050528801e090869d0000148046080015101fef0803208084f7002c24800a081fb0b000078800e0801db708050480420806c0500f398800408d0f5d000030800e08020b10823cc800c080dbaf00085c800cc0f734007e0805c39006ef881240803a4b01068080a80403b0000c0800bcf2d43088008084ef35000088802403a4c000a0117480002608010c1020974800c0403cc0006,
  0x800f171d2f00802a084888900022480100800bcb01d934808a080e339000a08802a45d224004819e69c02361488f8001e0802c77004d14806a0800347029d18801808016d30b8368823a153954000238b670002808033b9006ea0801e29160c00260803e650058888066075bfc003ab404c8002c0800469018400800c08001510f63b8800a08019b5015bdc805640fad8001c0800107391bf0800203cadc001e0800b89002f30819c08024a10e764884ec091b600026044c8c005e0384d8000808090310088d8804e080338300105481021b25b800480322a80004080c07d0008d0802c080a8550009b8805e042e04000c083252b0000848008161a7400a8104fb400fc08012b3031f7c80ee08001b10800337014af1003c080067f0390a88084080a223000210802002183000280215a0001a01ddbc00340803e63001c2c801408002f50055e4801e0aade004bc,
  0x350eb00032ca5694001e08017c90731508004087125d000108804454c5e00142080015100e304805c0878f3d00004c80a030a65c008608068e1000d2880fc0800d85001220806604eb5c00a20a443b50000108010080305904dc10805405b00800ec02f7b001f802ccc00022080743f000b1c801e0b7240000c01b918001e16740c008a9a900805180807f190002c8800a08005d5006024806c0756fc0054099f70f00000c801e080095f0031c8800e2ed1c4000c08184c700044c807608003c71b313880502b5ec800f015c9e80022080139d00635480140805c29000b24807605fbe00068084577b0002908096149b540088169e3c002c08042230004ac8010080bcd500137480900326940150080025909278480f008048f700dd04805c08005770067dc8042082ab6f000080807c080bbdb0001f8802a050bd4000608002e3508728804a512bb4044a,
  0x3c780000206c79c004c08069bb00156c805c0949c4b00001480220800c77010f9880541a8d40002c10abe8001608039250030248008080006108003710c6d65002a0807fcd00375880586ea5580032379f84010208001b1077740812c07d1680004447c600044080835d000338808e0800b230b2d9480620323780276080352d00055c8064080042d07ae1480120800065032fa080a808005cb1c5bd080540fb08800780802afb07c518803c0e1240003233844c00a00809343002acc818808163db0000ec823804f0a4000808006a3014e4c805808051c10047ac801e081a5ed0001208014080fc6500227880281f59a8002a0800557037e9c801e0803d3f0167888036b792f40090292704003608026b3000660800810f6d00036080110b2923e4805801f854004409c2b710000148072025958038218741c002421e124001408192b5000094800408028d9004044807e,
  0x8001f7085f1c805a76a1e8010e0807a9b00376c801e235ee000160969f0300000c80740807faf00044c80c6080103f002c0081ce1beb6c00160609d800300800be10a3ae88018d5421800600faed800020800bb700d3dc802a08003d702dbf08028080005908004fd0672c1004e346e3c001a0800dff003fd08216a31fcc0184229fd402d8045ee400520800c410ba01880180800511005fe88012080059301302c805a13a5e00020087728500002080221d2bfc000c383934001401f39c0054080dd89000994804260d1f000160805a1f017bd4804e0801e4903496880c6080f9e9000714805c688a6c0096040ad8003c19ce40005208009eb1aa7bc803810528c01ba0800f170a4da8801802995800c808001b7064b2881a20803cc70004a4823048d43c031803cdb400d638caa8006621e904005a0db2b800320801ab100175c800a,
  0x80026b006af8808a31ecb401c42dd544006017f48c000a4703280006082b3750000848024081c93d00030c807a080f95f00044080462e96440042080224b00363080180800067024000806e0802485001bdc804c0816f6f0007ec806092b58400ae3e505000f608217130000fc81520357e0020e08012710ef4cc8050084c96300005c802a080c4910009b0801220dcc400100693e401200594b4013208003734e81188032080bfcf0001e4802e0803571006cd880443e7be0000608028c1067b6480f6080325d0958e8805a080018d0313fc824a1b35a000aa20443c004e0e0f50001008046cf0011708078b25ae0003259bbd40040084999700018c8092027fc8001c082292d000de0818617c01c03fc080001d67ecb480120800b5705e7b88062080025108005d1008b1d003401f46400441de03c006408010f100357c8020082a70f0006a4803601d0900012,
  0x80151115afec80062e5c30008c08507a7000088802208124090018b4800e08138ef000238801008000a7235b48800e080353b014ccc80063dd3900048080044503d90080b491aa2802ac021bc004325ac494007e080229d026960803014ae800024080199903c8188082080017b05901c801e0800f0b058ab880deb8da6c00180805273009aa4801e9c87f0001e68d9e4000ebf71b8002e081d20f0001448014080276b003f2c8010194844006c0801a1100570c8158084f27f0000348010080071f1a8adc800c11f8140036080020901339881040d936000e4081293100018881f00826825000138800c0bee6000320980f9100001480282675dc0008030d9c003408000f1017e44813a2e96c00222ca3654012618ba1001da04ba94001084c24c000608008ef003570803c080285b00679880320218cc00b80826f3300009c80120c88e000b4,
  0x8000d303fe1c822408008410cfb6c8370080033726b50c801a08142270000d0802408001af034f58801603d22400140800fb512fb5c8046b712d8003e08010c104af6c806a0805213007b48800808000ef080038f06a689002eb10e4c00722309580036980cdc00c608079390084308036050cc400e608083690006088010049548003e08801bb0000ac83460811d770000f0804a54a71400460807a65001fb08018022080000208002774152448052080042508004a9007759001a0800c0b0074b4808899decc033007a1fc03b007b35c000adb594000180808587011190802c08031b1000d58803c0807385000a40800a05718c003e284570002e080236b000a14804e500058000ec5bc1c004208001079ff328803612b0a40010080adf3006804802a0805a29000348801208003fb010df48068080bfa10004ac801005d12c0020080016708003b9010b9500342d5874005a63f8e800f6,
  0x801091030a9480060807e01002900804c169338011a080095f01ce8480eca28954004608001f30227d0800608002090800577008dfd0018082036500171c80200800265029e3c8022038f70001a0800a9f1635dc80480801a0304861480520801d7d006d9880620800107d73c2c806480a81c006208019930248d8801e083c47b000064811a0807121003328803c3aab9003823930b4003e080abfd00b870804c080013d11e27880200800e87237ff88022084c4570001bc81b8080020b00bfec82220800065049de080d2080099b4f5f4c80220aec7800080816ef1000608802408003a10067a0808804dbb0000e0802849000b3c80640a36ac100000c8006080038f61fce080e40fa518000609fc48300000c801808051e30009b4802ad20fa800180804d270002e8803e12d5f400b41d2c34004608010a300d728815e251d7c00c03bbea401380ce8047000004801c0951fc004248fd8000060801645005cf48114,
  0x5848a4001208012710319508026080169f01afcc800482a91c0026081b991000110803a9d3e9c007a08034bb001bc88042d9aa5c0018082a2630004fc8052085b1db000030804e080055d080071f004f45002a080032b02d240804e194afc002402d2dc0042027528001e1fe81c00ae0591c000cc0910b0f00001884c40810200006a552040034164e8c00980c35d4002a08007c90b5318809a08000c107a5ec80923723b0018608006d90044bc8042968fc0003a05b4040002080d523000398800c5b1090002808004550c6060800c080049300475880301995780006080041b00426c803c190ddc002a0805107026250800208172450025fc801c2c5b3c008c08005f300526c8046080002b0800313298651005408000bf1d4d38809c0802f4501077080ae08035810079d482de04db580060083c2ef0002d8833a0c3bf4002004721c008e06f768000e,
  0x8008219070d0802a0803e1100d264800c084703500022c80947c73c4000c080df550017dc80f608078ad0006788050080048b01d518802e08c449500006c802608006df6fb6b0806c080092b0133a88052080015b08005bf00d10502dc0d01640060031c2c037e08101ed0039c0808c081053d000188801e2038e40126041c200024072818003001d2d8002e550b3c001836d764001a414e68001008011a100a3f8803c080035f08005a7008e21000e99881c00fc08000e5036a24800c080020ba3e5ec800c044ef4006c080035b1d089c805a0802f41003470801e3d762c002e08011a70015d8800e0805cdd00070c801e68ed200058080062f210390800c08001cd291d9880020803661006f8c8010050424003608006c5006438807403bf6005b808001f3a6ba1081fe6c9a3c01a80469d4000e081156300326880060d9b1c000a08006d903a2a8805a32322c004240cf50001e,
  0xcc47700006082b2650000b480a25c5b00000608236030008c48032080141b000df0805408040430033c880826b8074005c69278c00723b31c800c408394b10000c0825e080024b00f99c805001a0a4007608132af0000d880361170b403fc08631e70000548002020810001c0800c5f017a7880806382d800540806037000490801808000c1014900804608002230a4a84801808000fb013b0c809e02d2f80036087844900007480c6322bb000de022154001e080089f06869880040837193000330806808019310bc8c080300829101000320801208009d901040c80460805e3100117080740803dc10154e880402b2108001e0802a970771cc800c08010a500d14c800c5ac93c00a2084086d000048801801e3d8017446230001b00806d0d000360841c04cee8002201a0c4001a022250001e9c599c01005860ec007a0248c0002e080028301af9480aa,
  0x8011d100a70880362cbdb4001008000f107bda4802a08010850015d8802a08090df00474c80369f73c800840802fe700078080786cf390004424c358014e0800dbd02bf2c82a60800a6312d4a081b6080321508bb24800608002d70ee4b8801a08023c505a7948018054d6400783b8d8400062a8668006c4c16b0000c080011b08001cd0275d9000a11072400841488fc004e0806b9f000d20802c08007b5004c88802e0c786c000c083e17900018c80260a4d08048008041bd0015588024080207d001240801608005fbcb47ec80180809f23000204801a0807835001810801e08006f70049fc81f20809c2f000bb08042447b6c02f40803e0f002bac809a08160a90006f08036b4915c00d20800581027660803e036fc400640804483000744800208048190008f880280611880062085f7f7000064801c0d4cdc0020096604000a081411f000438802a03117c00140bddc40016,
  0x85a4b1000054800206a5b00058080033b074e80803e0826c81000184801e08001511d70988004071c40001e080029308005b301143d0006080281f00a998806052e108000e02bea4005808000fb044f7c807a08551e300005880240803571000730807c09e860500001880085c98e8001c08003b316cdd080d2026994013e72c750020a0806e29002814812008002570391a4808c02044c00340e5fec004a08039bb0167a880760a638c010a7ba34800be08636400020842ecb0001b8802a5f397400280800185313e24804408005db5ee8548070080028d22aa3c800c080079d003234801a08017e1028690801c4082b800c202a5fc001e0ab8f8f00000882a44354b0000e0b98623000004803c5a476c02bc056244001408042c500133c8064080032900e9f4803e0a70c800d6080043f6288e4828482d33c006609226b1000038800a08004ff009b1c800e140bd800c0,
  0x3fd1001cea5452c003a0800e5900ada0804e080014b295644803c08027a700d0d4801e080037100a230803201dbdc0028080017f23b5cc804ec962400048080003d08000710eff1100308c805000a208001d3020184801e08003c7004dd0801208000ef0e610c80663f6f6000f8033e3002ee0800b1100f43c80060b51017000008804c0807c1b0002d0802a64be9400200830a0d00004c8012039268001c0800305030c00803e080c7fd0077cc802808022f7001d04805c080052f1be174804652f2900018034d400092038224003c080dd230005e4804c031ac400726995b800141a6380005e0809a8b00045c805008028df001c6c80c408151e5000ef4807236d638001a3347ec000a08030fb011610803007eb70008408013810bad9882a6080014b02f5ec80560816ee3002c5085400810975000610809c0a7b359000008802808a2c3b00001880380813b2500053880600802e370696688052,
  0x3145c8007a0800a61001dcc803a08008050068a0801a081f66d000fd4806608a160003008003ad008c8080ae9693740024080b735000ae4800408010af00228c801e0806d3f01dc8880380347f8011225ea8c057e253ad800ac819ed0004808002b3043860802a0809a7f00036c800e174230003603da140078080006d08000c71a7395004e08018c10ddc98800c4d5de0008a08020b102ff448004083d61900006c8006bee85800320c100c00180801c3d01292c80540801f670445dc802e08000f10580e0801e080806501268480e617c60800f41782f000540800b5d002ec88006080188500471c803208568e5000298810604b5dc001811c52c00da08032ad024208838a04e4ac01fe0805beb00acb8802206decc00240800a67005afc80600804859009a2c801a0800355013ad88052085aeb9000054806c080e749000fb480303bf5a400202860cc003608001c100ff708030,
  0x800b99047c94802c08aa7d9000034804e08000ef021c50805e2f2734019a0a720000220800161020f3480ae6c0060004e08279ad00021c80bc080276d00353c8060080ec29002f84815a10001f702d70881fe03087c026a1aa07801380800313005b68806c01e840000208002570a5e74801c0800209054fe48074080e8eb0003f480123047680030149e4800782fd208006c080315d008330807c0840fc70001088050080033b005518805215e63400060800e5d061f08800e050f2c0024af524400408cb41c00a40866e4008e080327b000b40804808007f74f40d0809e153c0400660800b1526f1f8819640751405cc0800ef914298481cc715b3c0008080642700044c801c0807bb3001074806005bfd4000e0812605000a5880240800989006b6080103a23c000120801b7300096c809809fe0c00181720c4000608032c9001090802221012c0012,
  0x2d770004608000ef5d476480120804e3d001c20806c0816547000c188038024058006c080014b056b40814208026c902f34c800e08446000042adc68003c0802ec10008a080080257b0004004a850002408031ff0018d8807a25e32c00340808bf700de5480380802519000794804e08001fd602360800408035b700ad28803008010790270d8800808024f5005d58800a11094c006e29e46800641b6ff0014609551c057c080085100851c80f0081f6070010ac8010a1d2640030080562f021eac803c020a0c0048080188f00642c804e052ed800da080db550079048016495a380008185128001608183a9001d34806c0800a9f0497dc8030080115f034bb4801a08009a34584a0803a08004cd07b8348032081d86f0001a88106670794003008031c3005b4481040800fbb0011a480a208008830434b08006091bcfd0000148022080625300084080540801b9d001038801e0809fe5002664803c,
  0x64cc440014080033702f0b48022080fc4f002c708018096480006008004b1b841c08068086e90001c080ce510001688098be9748003cb6d3d00012080067f0d7ce4819e1da8b0019008190bb000090800e2a287c001008002770365dc809e08028210ec618817a08974c00160811a13000df8800601b69c0032728bd80010080b345000888800608003d10e86d4805a0801271091fc8802c08079b70004d0812601f774019634ae9800e42c9010010a0407240252080618b02010881480807d09007d28802a08295030003248056652238000a08009eb08bcd48038083c967000134800485cbe400780801fa50007ec80200b73f400340823623000a7480145463c4000a08389801100801b6505484880224645bc0056082fdc7000818801e08089fb0001e4800a0f94f80080080161b1702b8804c46db5000ec08026150033c884ccd38f0001b8,
  0x29a48000608282d90008f48090348ef400260801a170260c08058080035f013ad0807a0801ddb01b364801608011fb02523080140804ffd01976880300802d650050c880ee121ddc00480805c47005b2c83680800b1108cb4c802a061838000408081050038708018080477d00312080f87166f0005208002ab012ccc807ec89a9003200810349004af0803c4149880010aba5780038080004f047a6880ac086c161000030800c08005574583888044a12cd00066034984019e1931f800160800d2b0012848026071d50000a135ad400063b1f900080080e14f000470822201a6fc00de08069710106d08118021c00000c080020b09b7d880ba080150514fd2480361953a8006c08002f902409080980800acf1d4800842408055b7030dc88012080160720eb6c803e081ca69001b38803c11f020001c0803f6700e9e880d20800d4f03e8148008046b44002a0800ae72255608022,
  0x6cf14c00820802c17010d10800203c674003a080848b0154c880440ed1d000f6217e1400300a3e5c00520804be90080a08036080079d6fe364803e080648500d5e8801c18f3000042a4163c001e2e8fc000441de108003a087add100003c801208000fb0aa520800c06a5180018134e3800301e7218003007744801043e9950005e1353b40036296868003608018ad0012cc801403cfa4008a08009e301004080161fa4cc0030080457d000564824e08008339445a88246080035f086df480943d278c005008123d300024480d608006a100661880060807b3500b87480080265dc000a08004491e1b48801e08075890003cc80243e5cbc00e410ef2400f6080044f14da5080020cdd5c000c26d73c004605e3c800200800641003448801c08005f30331b080063b61e40074080020900df64801c89d3b40096,
  0x8011a500422c805a081806b001f4080340800ef9053448802a08096e50003b4808c0804c2100e57c81120b4e28028a12cfec00de080024b080051700bd39004608003b906b274802008000c1041624803402037c008a080008905bdd08006058e540018087f240030080319f03de3c80685a6bec00ae140f38000a08136bd0029ac800610243800302bca880020080aa710015e880e417a0a002e674d56400140800373024c94808a090bf8038a0693440156080d4e70003e880be0800859a3c9ec805c080af99000f3480120800c6d10acc080220d8dd4002408005819505ec801e04c9c80098080cb05003fc88016032f7c008a25bbb8003c08000ef0252908026721564002208003e501bd8080180803dc1002bb080b00805399028bd0808808007b501266080780a90b00086080b213007c6482703f0d24041a085210004c0801ec5001c68801815dbd8007a,
  0x59610000e07c16c00d20801c4f03e4508054b3ca38007808036e306d6d880e40480d0003c0803835033c988028080007f08cd488050566cd8001269263c0054080988700019480163ab750000e0802a6d004ffc80a012b004010e0800f7f007de880e00802923004618818c223000001e0800c250016848028ac43f4000608051c10003a880180869ae50001c8802c080aaab002060806c0a7eb8007602775c0066080538700195080440840787000178826eddd7a400a2080500303a938801444c980004e08001e774ff54803a0800251080052f0157b100960c945c004208004491a37c0804a141c74000c18bc44005208029ed0018908020080dcc7000dd080d0080040f96d47083bc0825dbd0001e8800c0800067101800804e89473c001e080491f01ef98804608029a10057b4801e122e200014653be800226a7dfc003202f570000a05fbbc0044,
  0x4425b8011a0801b2300b494805808e75b900006c808a0800061104eb0800808030fd00ade0800a08009a9014cac8018080be5b0005348012080016162e788801808008839f63d8804a08009ad905e4c8018ddb114000c0800125080017f00f4050004026c1c0078c595140048080b65f0001a4801203cd8000e6085e7b10000d4842a6ecd60000608001850560f4801802a0540042080634f014fa080500800059875500803c080009d47759880720d80c403240800469122be481600803209009e3480200fbaac000a08e908002408001b722c800803c080076157f8e8807a753104001809f9c4001007e7d4001203e0a0000e030bd4015a1773300086067f54002a080006702da70803c0800f17011b88802e0802b7b00120c84be08032e90018a08006080602300d64c80040816b4900075c80300800a99001f148024026d6c012610a688021c0800277a6bd20801404e8d80034,
  0x730780126cf5434008208cc53500001881d4b482b002ee5cbf44008c08225c5000494800608014bd3261b08042080048b00980c808a0803ca70237e88024094e7000a208229790001cc80f408007cf4326fc8018027a44000e236d28002808182a500022880b4080023b21000080b608002f5009a64800408002574eed9c8020080035b5907f4805e080cef500459080620f61640058086290500021c803e080469d04702082ce080ceed0001a481bc0818f400a4082b4570001c4802a087ad6b0000508036087732f00005c806c08010c902ac94801208004cd009268806c08026dd0044b0804c0262680006080019928431c8098030c5c002e387a8000489c6f3001d0080003b08003df13a21102081c8b4000360b1bc4005a082a7250004208018080059300b5b0800859b460003601a74c001c1397f4004e08026c300ea608020080033b045be08078080069d01cf1080c60313e4049e,
  0x772c34001c1480bc003208eaf0002207a994000608007090089a0805008000c1080049d022dc1004c0800a7f0029e8801e0805a77001e0c80120810d270007688012437d6c000c08161830000e4804e0822df50000f0804e080244302c1cc801a08002f9063c2080100800295041a00804408001f30086c880161ac7b4000c0b0484000604b55800720c5cdc002ad89ab000bcbee428017801ad48007a07448c004037e9b400a42654b4008e6e73f0046e1c58dc01aa080015d0800185097681000207df84002408005bf004e1480a2080016708001a3198a71008e080460100b13c801e01f2a800320329140070080013d31a6ac80746db94c00120245d800180ccc5800249575500078081a8a5001160801e0407d4004608378ef000048805408000a701c35080440d67680046253d34004e3768c000540da9880008,
  0x80016f01350c80300815cf1000924812208001b701c138800c5e60c0006009b680000c1048480004080128f00c7208062126ebc0150083d53700030483f608165bf0006b080340801c3d075a3880145ec4800010080b0bf00aaa080720785f400440d420400a80846fb100008c800a08005a7004470801808010f3000de08012088dead000084805603d2d0018a04296c0006080802100d290805402e938000808013d500abb880460759cc002a0ae5b8001e081082300015c806e0800fb5002140807e080e275000d04804608008bd0055f880b6613f64000c08445e50000ac802a0801b3105b8208040230220000c080b5a3000708801e08004cd04e69c8020080a1ed000c2c85ac04ae4c02ee08008bf008b58806c08022850246408006080970f00935c8010083659b00057c8068022e64000a045210003e32e45c005208e5f0001e080079f0021e4803806392c000c,
  0x4329c8008e0800f310042548050082766b00008c80ca0bab2802a80e0dc8030c08017331fe6b080300808909001450800c08003558067c8803c080b50d00baa0801e080260b0012f48066145f58006c08034af0098c080160b5794009608000713760c8803c0810c3d004ad080547caa18004803a278000e0ba5240046218fd0001205388c0044025a6c00460800a3d018b28805429a0f000300460b00062080623b000d34815408040a900434480680ac09c0166081e9a9000f1880560a9c24009a03e5380276080358f01596c8044080163900cf4482140800a75009c8481ec080033d2d4014801a0b84c0001208000b50614248072080014b00e6d8800a0800eb10ffc3c8020080134911359480120b9840001c0801a35002058801e08003b30051cc801e082b82f000690800e1b5af4008a081057f004d608016080188500531c80bc08000b30a6114804c9b45dc0054,
  0x800ceb7283bc801e08005cb08005e700517100300800b2900ac30810c08d37801260800be9282144845208000b308002b30454d9011a0829d7700049c800c080107b06c34c801c0800d796439bc805008004fd09914c8012080094f05bfc0800a38105400068077e0001a080026b75bd04805a9b5a78003008073bd003a8880820f0c9c002c080063d206dd480460805fd500063081d656a43400ba0810133000df0804008006cd00c330810e4a91fc00020957391000010801c4686a8004e0800107080023b09072d014a02b098015218bcd4028e0833dc3000058808808007bb0131b8814608001df00d654806c0800371028c548028080a0790025ec8042080003b080007f4f0a41000c0819169001608800e08001bb2dda2c804201ddf8005a08087c00126a3e5000040800025063b5880841bd3e0014a08002416a356c812608003470e01c08014082b1bd000418802e5075c40086364510000609e4c400100e68d4009e,
  0x80364f000c5880a85613f800540800b9300eb40800c0803e4104fdc880106a8df80012080195b1965e48056293e18003a0801fb50224c4800c08017ff0abd44800e08024dd00f770803408002a15fb518802a52dd9c006e034108004c08004cd0b0ca0807808213f1000330806608037d5000bf4800e0800b5d003f088078080067f13f19882160801ea1002504834c08066cd0041ac83f888fd540034a6665c003608150b9000570801a080fc6100035c80a201cda8001c081183d0001e0801408004eb080051b006b09002808000ad0f5e3880149c11c00028080004943d730801e0fc3b40012082b4c3000b10803e2d8c3c00400805bc900066c80064c9488003247ae8c0018293134000a08d4e99000060801a084010b0003d480280493a40048080085900d4f4803e0801223002db082740808fad000fd8804866fd08001208038e10011c480120d33b0005a0e8a1c0020080d7830021c48078,
  0x8deb2d000020806a33ae3c002693874000520808c6f002ae480020800dd30085b880661aa23c01a80800e2f02deac80d808130c1000aa48008cdd81c0030080118100efecc04e70b440001e03a48c003608001c123a058803a08000891c947c803c08006530b44ec80c801f75c02440804751020e2c80480800c310064a4800247c80000060800c730c3b5480121be7b000786b2ae0010e0801a6b003f1c80d6081a7f10005b880020805c4d00216481180800277008844817608006790148d88070084bc7d000438807a01bd9c002e84b5380104a3b1400090200ce0000c080149f01f3a880a0a8e028009c0802a2f0d5390802a09b574000c083f6a7000414803249f3c001eabfedf401c8da16b40012080121d0da268800e2eb39400960801115029c50829a08001df06772c82088399dc001a8416280022080f60b0006fc801a080032b0d2b808024,
  0x8015110ac81881400249b8009a1c10040044080204d002d8c8004bc6a6c000e2a5548006a0ab0e4004407eddc002e024840001e03f99c01580800e1d0ae044843e0803c85003ff8802e37c9ec004e031aa0000c08011c5007e788104080024b018dc080066713bc0004080064700507c803c070a7c012003bf04004808001370466bc80182a6edc00201880bc00181a569c00cc33f934005aa6b758000a080009d024bf480240201240030046cd40044080b93b004b6481561e648800e249635c002c0217fc008214d8580078080074501f5d88026072ac4003408001f708002f504839d0006afc818002404b990004e080043f2b6c4480088fdc5c01a812006c023a080159b012f008330080007fb75160802c0800be1001e088022103b6c002a0d89f0005a080004921960c800e,
  0x80010f170e2c80020800c9500f4b8804e0802e79000fec80060431e000042b89a8004267acac00c8080014b01317480d20806b410007a081001000049745560c092080f8710005b4806408009ef0043448012047bb0005c080059f00386880c608004431622d4801e08000e9080022303b9910066080577d0103248016bd7c08000608182350025ec80740862ba500010c801c080064900c9b480062adce0001a082b055000c5c80180805273000e448042081695b0009f881aa08019a3004d6c80d60aaf5801944afc3003d00801b4f0840f08014080700f009f6880180801fb50b6b7880be21768c002a08000e3080043f02f9b9000c0809f95000810807a080243d001394806c23b4fc008e08011f500a6c880080805e450157288016080002f0800061210e050036083ad750004e0803608216b90007d4803c08039910006e480fc0800151013bfc80e6486488004229e67c014e08002e3056fe88026077e9c00a80800bf511f33c807608016ed0431d0803c,
  0x80343700062c806408156d700099c8068083be450000ec803608002f50d4420801e08040a3019bdc801844822c0042288d10002a1cd93c00945f3ba4001a08724a9000040801c045d380002042c8c001e0808231001b98801c080f21d001fb080b608001610185cc803c0802027001844809004870c00ca02e42804dc0261400030b751e000480800dc9006790807c068fe800020826a130001f4804611c268000e744e5c00768f6f40002601b7240012cc1070002a080f043004cf48046080a3af00d6b080181800007d30d40c05408008e10232688122976e9400d60800955a08c4880920803d03001b4c811415fb24001c0802659000a5c804408009a3048a1c80043a3e6c003804d65c00280801eef0042cc809664c0f800360802615001c2c8056140c30003c08034f100539882b60833e99000144838a01c458003e186e540028,
  0x8057e500163c804608176ad0013e0802a17397c000e0805d3102ad7080dc0800089029f58804808008bd8b9bd8800264e56c000a0800e8f01c230801a08003f500674c801009eab4000602f0d000140804e37000488803c0ceb30004e0c694c000a2d08a00018080019908001c90d4071000c0ca7e800960800e0902aa748012080db550001f8800c60acb000060809b1d001fa480fc080008b0800095096055006c08006470122648014082f4bf0000dc8058080011903ccfc80f601dbb000260801ef700a96c801c2062140030080119b00801c809244b298003a0801915001ddc801208018fd00c03080ae211b9c001204c0b001140800443625b1880480802d61068178802c6b30e000a80887fa7000070815a080cdc10006248228022efc04da080f87b001a288038041a88001034261800180cd188002008000e903428880f006fba8004658d70c00cc08008690616148038,
  0x234a340438081246d0004e481060804e2b001848803008072d90106c8800c08206e1000090806209064400240c91941000004803c080042dd4d52c80040809df10036fc80320e6e400034080b867001188802408000710a8750803008001334dbfb08090038850001e300000390d52cc0625b48700012080357d022264800a2467c8003c03bee00086080002f1c039c80ee08024dd00a75880aa080018506fa5486f4089ba3100003c801e0800119184200808c0803bc3006338802a0801471004ae4804c080891b00036c80b60453d0008a1223a4000602ddd0002e08001f30408e4800808002235740ac802e076d8800300912a7700001880025527fc0010084b1af0001a4801208013df021000801a09a7b400240a0f153000014803a07c530002019771000040800a210038e88032080023b01103c80c404985400c006f26400621808f8012c080008309614085221d32cc0288,
  0x15eb38001e02ad740090094a06700000c8002457e28000408000c157a1a0804208154d900198c8026080010f23083080640802597012078802c0d5fb000163bd5dc0026080062301802880301e093800e4080065b0420b082c208037df00087c8080080299b01196c8052085518002408377290001e0801208019a300c5f48006080214f0078908054080a1750004f8800201a66c0030c3bf6c004608009350037f880200808ba900336883ca084055f00030c820608007d308a2d8801e7056ec002a080010f01560880125461b400540800185080035f00a095000a08001cf01603880240cc6c0009213037c005a080199702b438802802dee8005a08002d702f0c4804e08390f10002b88026099aadf00001480340808d41002de480e40800751007c7480120e23680006040f440008080337f01e13c80660800d79005cc080060b5f7c00341583f400f20802f0901742881320634fc01b0,
  0x481d5c01cc0802f0b02421c80360ece6800240804307005c408038234610016e080cab50007e48046081365b0013388090080018d1aeea8815208006a338521480e20850bc9000060848e0811197001b2c802406f5cc001602af900048080080f18384080140815d73001178800608005f33b0aec802847ba94003008076730035dc8054249d2c008008031ff00346c8130020d54001e09c02d9000018801a08099af0002bc800a080015101185080149c5018002a08004eb003b8c80100866c4100009c802408016ed00183c800601bc60000202f5c400820801237156d088084080c8f90005d0802c04db78002208176cb002a9c8038081e96700025c80d6080078d08ca488152b8e28c02f81d372400e437739400560800fa30035f080542dcea800244f4920000408cdf43000018802c0800dcd0176c0802e2315ac038004382c016c08067e50012cc801e080032b0719708024,
  0x80165500124880180a06c8006c080003d0800283363001400608002e7170a9c801808029a7030aa480fc034b9c008c080264b005374864e9e3588000a080ac1b0002f4801808004931806e480240a1619700000c803e10003c700703080220fc1bc0012333528001a23134400603edcec004089be2400020727900052080116f00cb6480320b2fb80016080041900a8b4805a0800af100aa88804e0809b9500018c80308f1b6400a808b04400c22d80f801180801039184a88813e08008f900c6fc805a080028700b5688036080007f08000971e1705003c0801c33000fcc803c0800191074f64801802fb74006e0801cf30778f0800c3c20f800960802a97004844803008077d500df1c807c0328a4050a024f00007808268ed000510805c081f0b5000b4880129d762c000608000d31efc38801e0800b93050fa4805408004690bab848030035764001e7aa238002808001cf0208c88026,
  0x6434f80022327e64000e0a63a80028038f88001a1b79dc001ccef5bc004e0a5d20005a0800c8302010c803053144400380e0abc00461f43d00054103a2800061ad5ac0024080260b010d4c80e002ea5c0028accc74001e435b88005408001b7076e60844c35127803ba080283f006a6c80640801499114d2c803c036f5400620800de700203080de080015108006ad013a5d001008008330dfa648060080012508001a3022015001a08008e9012ac0803aadb38c0006080004f08001991c8e4100320800a210019cc800a395658009c0856b0004a020f0c0012081adc70000b8800a080058f1415c480380809d2d0001c480420801567063950804619173c001808119230000cc80061223280018080055d009e2880900806601000d08804408001b70c0530801c0819117000138802a05f24400c608002390800611006df900060dcbe40006080244d000780803c,
  0x80082738b29c80480807f3100462c801a0e7af0004c0ff5e8001a3fb894002208001eb12c180802409efe8056c165be0000406b2080012080003d080011521933d005a4a3580023408009fd0de528800802793800283311880008056e78002a0803e11000824802e08008510161b8806e8c413400d60d0590002008420070002b0807c426df8000c08019970010e08002080eec9001e34803408016c30d1db48054081c47d00098480aa080683b00c8d8801601aa54008409819c002a080020908008dd008af1001a082874d00071c80040801c1312ea9c8008082988b000344801e2a9c6800060800f670015448084998b1c021603188804aa0dd50c00ae080316d001b6882d0080b11f0001a8801608055a900248480065852a0004e2d9f0c001807de1400240876315000054801e080135d067530801808007db001da0802008043c7000fe0801845d550000c,
  0xf52dc001601c54800260800a7f004ea4802808002a1008bd480680800b030025ac814210558802ee0e454c006e08a399300008080180806e77004030802a080469d01e76c80220397980030131838004e0801b310097a4800e081cb730002e0801e080069d00c6f480040808ac700402c8014080f65b002e348018080a2070009dc802a3bfdb0001810138000c422d0e8008a08004fd3083dc808a0f78f00068023c00001808070ab0007708046049af40290080275f02f8f4833c06b0ec024c0804c0100094c80660800c9164226880300803acd00a8e880220824a4b00096c8008b9ffcc002e07f998003c080009d080015d0351c10054747168000c0db0000060080016705d840800c6798d80020080afa30022e8808804bd9800201a0bd8000a080215900093c8006119c58001eac53cc00241b5e74001211fcd0006205c92c00dc,
  0x47bd401a0080006702b30480340804f6700147c806e2299d8001c08001ebb501d0800c5f1948001a03b06c0040400b5400021de1c0001c08080f5005628807e080744100105c8006a24380007e3c4bb40032082af190000a080a21e1d1401a208001af012b888032080044501deac802a0802d71006b2085c40803865059f4880fc19b5e0017433cab8002e19d10c003c08fd24000c3f20dc001e0800029080013d0e3a31000c551088003e5e709c001c080a76b000204802408084f7006e048006081e3590001b0802c0808c6f001988800aa161cc000c2d08ac012c0801e6d00585c800808000df0800233021225007c0809271004c8c809e046cd000b89a2ba0001e095e52100000c800e0998a8000c080dac30016d0807033e7f0004e0802b4b0069b480680a6fac01c602206802220796ec000e37a33800a2080538301f48c8030,
  0x80092500846c803608041bf000c78801a6aa5cc006408209b70001a4806c405fcc0032050450000c080008b08000d35df2c9007c08059bd0017a0805008028df0021808054081da670000f88010020ad8003608006470084548240a34c0403d2081f5d90001988042d1e104001827374400320a2830004e1037a4003408005030075cc8038babfec00060cff7000541c8fe8000408128cb003f6080840321d8000e022dd4003608000d305f210800c080828500d67880c60d9e1c0030084a5090000dc802a0804b6d0004b880d21b0f4c00120800871b229b0801801c600004008008591af280801a11b9f4003a083672b0000a8815c0800017928920806808010030089508036031b1c002ac73a30001e0800449007f94804001d37c001a08011a50da2a0801e0800265d1ecb4804008003f104014c81e8080235100066483c6083328d00008880d8aeb6080046,
  0x85b76f0000f0803698f0c4004408051f500223c80062842f0000608005fb20d1fc80d608003550e38f880de080004905dd2c802011fedc001cd3854c003202ff8000e80fb1f0007a08003a9082c0c82040daa5c00de14b828017808013670182e8803c080017500c8d0803e06af5400a208004b1005630808802ff40003c94f218009242515c002e0802afb007788820615484400181fd38c0006080040f00bf8080e206c384007e0800053080014b0dd7c1003c024888000e08268eb0001b4801c089ab8b00008481f2080150b01a13082b402f03800880806f17004398801408006f701ee908004080038f098c28804210fd94000608f051d0000188044080dfb7006f508064084978002a08075d900c1bc80440f1ccc004c084f54006e0804bdd00c0b88048421238000a08021b3006e64812e08545230000688016080050b016d3480960800623012d208006,
  0x81d59f0014b48112082b3d90000d8809ccb8fe00078026610000c08093950013f8833c0800191043da08026c4881400245a826c001201fad8003025b81800a2076db4002835a984007e08021af03dff880ec0800d811ae66080d88ae53001180800199046c808054081136b000918804206c26402a804e12400180810f510010c480040a2873100000c80240891cd9000054800e0801f9d0220e8809008075f5000458800c515e70002808003a10407a0800608003cb010c5c803e086cb03000068802a0800be125e994805808003131803fc80381f063402da087b42d000030802c09d8589000008804c0803703007a40807254c72c002a080083f8321288038080001f08000430b4669003408012790a413082ea08002837a728c801e080020901e260800408009c706fe5880140802275001990800c022ec800d6079e0c0014080115f00c89c8016080010f18b2f880c009f6a8008c0804a5d0013c08238,
  0x9a00e00062087309300008c8408080195100187c82e00802c3500ab8480140800445b3168c800608010bb003e48805e3a7454000608134290006f0804208002e317be84802601be80019208001eb040b64808a8ee2d80040028428000c080a2d10009f0803c09430800260802a73000ddc8064080078d220ddc804e08116dd003b8880f20817ffb001b4c801e6834f8001080cfe8003e080089f005f8c8054048b4400a60800af30163c88174119c1000300761100030051e1000506613d0029e06b2bc0042080012514d4b0805a0801369006e3480240816a0b0001a4806c11478c0002a8c5780022069f9c00e608017090d836880060e8f9400280801f7b00e40c812208015c516b098803a0805aef00abb480b6579ec8001206919c004608000839dcde8818608001eb05ae94811c01c1140102a1fbd000180358c0001c080ddcf0001088026,
  0x868f8003005dbb802460ff7440288080032905e67480c87184bc00240270a400dc080b58700017481ca4d24a80006029c1400a003533400ec027f8c00600802bf902cac480348530d4003808035b70069bc804c8f8d9400603e3244005aac4c700026023fec00284542e4001a080094d0a7780800608001154c39ac800a021a20008408001c900811880d203cf6c009ec7b488004808001df00825882d6080020901ab0c81aa080280300e288805ed54884003e080bc3b000b90814808003c7021c6080aa459ed4000c080062301336c803a8d03c000ec0800e710165e8803a605a0c0012080078b5840d080021213cc00160802353007920807205de7c01b00828751000294802008000c7079d6c804e20c380001c16093800180800d8d073458809827456800b406d7800004061ba800cc,
  0x8f304c056c08005ad003c8c80187e856400041e4cec00840803fe9001a0480020800337005080800a08029ab01c1ac803003168c016208214d30004c8800e0849f6f00010c80d20800b4713bc6880ae08077810004f4808e0806e750003f080560884467000064805e0df428001ea5eb74001a0800727003778801e12aa0c00460800017125430802a080004710ee3481282631d4000a080011508002e301bca9002a0800ae50339b480d408007cd004034806608005113c6c1083127521dc018421c6e401a008077e90013548054080c19700037c8118020b2c0054027aa4001e080021d03046880140b2420002a2a6fbc0046bae1c000b008000ef0150e08058080023b02d8108084080015d8671f880960779ac000c08ac9ff0000248038080197900460c805a08002b303db40804c0abfd800f6bb88ac000208011470012f880060800a67003ba48078621b6c011a08006d3044d688028,
  0x8008412f76fc801e39c708003c75b9100038c29f20002a872894006a33bc28001e0737f4005a0800fa1003018800c1800005b53a10803c54dd280036080028104776c804e08fc523000030802008047ed001250801e080094905a0bc80580820831000504802a2c4c9000741623f800401004e80056596014001208001eb0800293012e9902680800a75004458811408082fd0007808096418b9c00d208001df121650806e0801b6b001aa4803a08002e7080033d02f5e1003218eb1c0022098d8e3000018800c0800067033d20805008001990175008046171b7c003008024d703545480da37df200070080010f01ff8080080800043089210804836e5a000a20b233c01e40800727001f74801a0bb1e0002e07551c0062081550300148080220802921008724801e080006502ca00808008008416a2700800c04cd98003c0800c77004030803a080334707b87c80bc080127313097c80f4,
  0x1846ec0012082192f000090806e040bac004c0802e0300225c805a08000610323588012303c9c001208026d5042ae0804e0801051002ba4801813e93c01ca08006850a2800801208166af0011ec8072c49d0800283a75980026053b2400b208001f304fff880360a58f4001a0800dab00dfd88016080711500dc8c80780800cfb003cb4808a0801a930012d8801a080c7e100019c8030c4a80c003435ab34009c0800b5d0baedc80020803f37000790804602235c013201e30003da2a274c002e0a83900062cd64cc000a08008050020e8800c080005308005c90744010068080d433001af0840e04835c002408013bb03248c803408012b50290048032037a0000480246b0004e0391340004081374700213c80780800bfb0019bc801a68cd38001e7e50a400460a0aa0003608b536d000024805409d27ef00000c80ec081504300055c82ec096264000c,
  0x1bc384000eaa8588005408001df0137f080100480f0002a3dd6dc00124de848003608005150683f480c0081384300078c839e34c8d0005e0800ceb0187d4802c08073ab000a9c8066a24db002701bc110018a0869bb70000fc800e0803b8101c5408030d1ede0002a04460c004671aa800104080042703b608804608009eb05241c808403330c004a08002f917eb1080222f1bf4003c082c6cf0000cc80260826bb70004d8803608001990a48fc800403c90c003e080028d0ae088801c0760e0002a039774001e0806f9b0159f0801e08052db000b7c80a4080e9a10055ac814a03cba800c608444e300043480300549ac007c080017f03e31c801e0956b8d00001881403b415805ee9e87a400420801d95036ce88028080bbf7006378800202c3e40004080018d22a0648018d3da6c003208001fd04df9880360af36c0076080026b171e70801e,
  0x838ba500030c806208023dd0a16008018080096b006410808e18912c00060896e8019e081180d00024c830062fc7c0354c9612c0068058c84001608758fb00007880864d035c0054080157d03554c801801e824003004987c003caf0a14006608000b534e74080760806f7d0061bc8014102994003a0802e190406f8806630e88c002608010c9015620804c0259f8000608023bf000744803e090580001629fc9400f608032ed07771880504f4548006c0802629000710800408027af006048800c080008b08001cd0529b1006e0b8e0670000048024049ad4009608006fb033b8080ea41fcec06ae1bdc90005e11282400020800d8b015a90804609d1ac006608000e908001751e10c90020082f9ed00063880123c0e6c01c2025430001008002d7028c50800608000b50800653028ddd0012080e8190003008012080af8b00120c803c0a05b400140b51bc0004,
  0x800f070061f080060329bc0060080af750056b4802e4202e8002608017b3001b34802e080a5530010808018604ef000de08095170025bc80f224a490016e5fd53c02f408260630000ec805e0412b00060099270005a50102400260793d003540807f15000b988006043bd4002808021af0040ec8026083be8d0000e0800c03be480004081c8710006008054061068009c0824ead000120801a08001b701106c802822a6dc006e0815d45000140801608006a1004944800606cb2800f25e52a4025002073c010408f70400e2023c880186080402504c104801e07f0500018251640003e5956cc00240800dc700ba2c80700804c01004824809e080007f74f4a08066232f34002409a21ed00001c80606e3234009c055c1c012a035b80000c029748001803f798001acd32dc00960801ca300a028800a,
  0x8031a90018e4806607bd3801fe0810661002b2c8450069bac005c9bd85400361aa98800782250b80040080dcd30021d880020802f1100071c801c08026c903297c804a3cc1a8030a0926940008922cfc004209f93f9000010803c08014bd06ff288012039a540046d46bf800300800a21001f68808008003cb286768800c08000b52995f0800a1aac0c008008080470025f480460671d0003e0815b57000104804034d844000e8dc1180022080023900ba6c8008468c8c020a080056508006650069b1000ab49bc4001a0805a010014d8802208005cb007fd48096080715f0069a88084080062b26ef508062b8855400ba04f46803ac0800287006c60800e08025f900142c8016038fe800061df0c4008098e96c001e08072d9001790807008001332fb6b080360800e352e4304807208042d30016e080200899e000d00b1f0000a20800c910024cc80b6,
  0x64d400018080144d00147081280800f25037e40805a0800a9309a4a480a2080b43d00287881804ebe28002e044bec00321b72680028080008b20e42880c616fcd4002a080006d02479880800800d3d1476f8810e1304b4027a0800c07002fe8800c12dbf00092080ffc7001054801e0800a31008930806c02ce78000a189384002a080001f24ab30801e080009d03bc7c805406105c0036053640009008000430c6ea0802422e0d8002a0580d40066080016100ee388066080344500200482720800cc707956880120350bc00e8162204000c5e7c7c001e08003f100e640814087a8400012080016f2d7a6c802208e89a500001880500808af1000c68806008086b7014708807c111180005a080fbb700018c802601a080000c0ce1e8002e080012508005fb00f7450002086c14f000068800a0806b390016a4803e0823e4300014880880801675250ff8804408007d303df60805e,
  0x8171df000940804e080002b08001f30c063500be6c3798000e08035770292548058080015d08002810294cd0002084487b00008881da080050300524c80d2080735b001d008114080015b08001f70372390028081d741000858805408006fb064f2081c80c5eb001e8080008904f4808114911e8800844253b0005a080059308008ad003995007008009c728bf0c803c4dd354001202d5a0005cd46528002e08029e9050b8c80c0080007f0c4c5c802662f3c00018024010008821bd000024080244d0141488014080d7570007f0804015dd70002a69c0e40012072648011c8cab2000a6081a7af00015c80aa01d0c000b808043b500051080387730e0017e0801db30317f4835a0800e17006a5081aa0264cc007408415310002e48018047dac006a0800e2702a3f0800208024af002c5480b4636e14002a228890002808017f3001320800601aff40026082c1a7000428800c08002e7007c108058,
  0xb8e340022080090503c1b0803214704c0072085eb0d0002488276080023301e554805208004c10061f8822a083675500025c80c60803979000b9880107c2228001a080035900d484803c080353b0025c4809608328b5000380801c080122b007d588006d4c58c000c80b2cc000c08003ad0074348042087eddf0000488138024c4800c224b75c003604fc280010080d50d0001f8803c08084410003308026080109302328480341733340078080335b0027cc839608079b7001d4080480802a1d004ad0802c0805cd700041880167bc30c001409f8a4b0000148072080043f03a5e08024087f0ff000028801c080020b4063e0807e01f4f4037a08006a110169080040801e0b0010f8804a0801ad70020b480a807b37c00300859d0b00011c80241706fc001808000ad1c759c801608006470837c080720ac090500000c80a81fe45c006c080033505b6bc800829088400240800a570d3484804c08008e9004bb48002,
  0x80006702bf9880320293ec000a08000a702553080ae0808c1d00159c803c0801ab100ff54803821c2bc007808b72c000a080025108004250093a90018085ed7d000108806218a16c001c0532140086a0bf10002821cd80009c08aad7700007881f408052c3000460800c08000c1080010f025e09004808008ad026758809c080422f051b8080522951c400020810c1f001fd882380800e21251ce8801498734000161c7f1c004211fc10003218f524018a080de41004ab8833c080a8c70021608026080e42b0052948012080a351000c108040266df0006e04b74c001c080003d08001d304da6d0048080473901ec0c8030068de4007a085ce80058080a9c10007f8805c08018d9064d30807e081857b0010e480540800185014404809c080300105085480d808005cb1a0024806a178ef000481be0a0001a025dd40022330cd8008c0800509008f30807608000e508002d70283d5019ab35330001e,
  0x1e33c00a2080156b285c18808c12839000400800cb30066f080540812b570025988002080015d00c80c8018085877100014c80704e6204000ec15ba800042588d0001a16d18c001e02b180003003206000300801f850436c0803a0803055075534800e149cb0000c08012710ea8c8807e0803bad000bcc81e073fc6c02da197418000cad3f1000740e1f58012402ca600122080032b7681e4801c08006cd00660c803c1caacc0086146d2000fc080267b002608810c080124711727080b608102370001dc803008017f5096e0c802a68c150004c08004190073c8803008099f10005b8800c08001a300fd208098080e129003bf0800c0c0ef800120800443080046900ca2500465cbc08001eaec654006c0848a9d0001a48068cce84c01180800aa900339c80b003b4d402e608002cf1414688074080064118f20081802513000006080483101649c8016,
  0x804289000ca88008c90f2800100843a5f0002b880301475b8000218fc3400120838b73000400810c06ed48000c37cc50004e2b2834004e08bcaef000018810a08ba14009a0802b6d04c4d08020080177702f99080d00a911000380b0500006c0a66b8025049930800bc0343d004660800df3030744802008000b5080028303bca5000a080dc7b0011d08036127fec003208009250020e080420203b40036094ffbf0000108058a23d80001e391644000c064df40024a031c4004808b8b4003208035b70298d0815a08032c9000d14806012cd44001a08006a1007cd8803c0801b370011308054bab3f8006a07f9a401020800be9005bb0821e10456401c60808e7301273880960cbde4004204c248004e08003fd18eacc80023f36f8000c01d4a000246d1ee800b808002bd38ed58808c41da300352,
  0x80815300c908806408008f90d5bd081b00acad000146dac6800180a21acb00000880720800115073db480e80a0d34008698b928014e08005db6a362c800c080005908001cf20e6bd001e0858235000078802a07dd54004490e264001e080121d250850803a05b0d4003801fc04006c0801b9106d24c806c0800b2d27caf481fc080014b4fe8948240080017b03b12480561fb7d800369de3640018080366b002eb481c60803b7b0484b0806e084bc5b000034801018fcfc01320879f0000803a1e0008a08014b10f28b480e803272400f608001610aa430801a081dc8d0003bc80100800b65653394802010c33c003a084be8002c09c0a2700001080180801ec100920080240800ac10017c8800688ec1c001e70765001720804f3f003f84803c08028d9010eb481b20aa2900216069d7c029a99eff00030080014b01def0800a08027d10170dc80067bc330000c,
  0x803dc90503b0800c08019a3001478808e5e433400d2447b2800067c4bd40108082736d00045c804208008590ef98881883de118000a08001b702a95480c20337d000a0c19e30006c0dd6b80146080c919000a34805a0800257043bc880460803ec3057b1c800e0dfc7000300801f75005b90814a080332f002abc82280801d5d006c8c80d20801c8b0019d8804c04b45000240802f83001bd88024074b800008080615b00323080d6253a1c00140807e2900fcf480fc0219d400ea081cf3d0002b0803c08373870000b8800476f1d000260999940106080babf001a888030080baf1001158808002589800be063bac00de08001e7080073700e2e1000e029a7400c607184801961e590403f6062820001413c4a8002a081395d0023ec802408001dfd6b49c800a080007108002570cc589002a0801613124014803237baf00076080163d000dd48032ab554000e4,
  0x80547100071080580800463735780800c3679f80048489d0800560801127015374809a0da6e800181bb17800063a83b4004208005c9256f98803c2a9cc0019e0805e2100044480c6613bd800620803821000ba480b20816411001c508038080136d176f208006080bc9900049c805208008bd0e5110856a08008c32eb1bc800208078590122c8801c01c260000e16357400240800989039c44805a3b9de8005a022a1400060803d9d003f68806a080068500639c80080c1a2bd0000048052080003da242c0815e08034d30087dc80120ccda0000c0800e2f068768802a083f67100007c806a0803923000420802c080b213005908802e08202c002405a4d400ec01ee74004e0801d9f00e7b08060080431f0108d080420807baf00409c807008038cf00105c8132080234510e3788284080366d004b2080840431a80178080ae2b009a38802a5ae6f4003c08049d30024b48038084a9d5000274801e,
  0x1628b801bc080011b0167a080600805f33000ae08098763270002a080c3d100041c800609d130000c08023f900bf6880120800665005f74800a08003d11e8400802a0407f4005a080078b00cdc8809808003470051f8800602b1e4002e0b6460002c08f976100005881c8080c15b002cf8802408002f500c6708028047d60000c01b9a8002a08f5ec0042304710005008b961100005083ea0c892c006001d734004c080010101260c814a08005110800517007411005a1c56e40018294204005001a62400240801afb0a7554805e08003f500e7a8800e080051b013064801c08385730001a4802c08033a10051c4809a082a23f00013880600803611002d48808a080016f14a3e4808a080002f08002ef0e7cc101b80807fc90005f080369ee784012c2829c402ca03a53801aa215e24008a080033701ce50804c09377f5000018801808016e5001e188032080145908f9fc800c01a9a4004e,
  0x8004eb035a84808c080399b0071fc828e3fe8b8007e08003cb4c69cc82dc081626b000224801608029050164e8808a0801543003a74803c08007ebdd385c8012080010d03bda8802008006234b19b8801ead0ca4004808fa78900002c81e405e644004a1826e0005292f7cc001208004930ca60881a0080004317f518800a080c2030001bc8042081e2f50000c080680802c870076f080be2323d401b808005570073f482283355cc0070345f54000c080043f00ea3c803208a5329000068800a4c676400081a6c14006c01aedc02a0052234004e080004308000c508660100b803e250001a156314001602ecb0001e242f4c005a1329c0002a08000c5632a9c80960681c0013e5fecec018c080aced003c9c801808017230856a4801a409528002a0821419001004803008008339cf88c80240408f4001e080013901033080400802dc7010110803808037c9000b2083c4,
  0x80a649001cc8802a0800d3d00adac8002c76b70000a0ac797f00000c8012080069d019a288014080060725b7f0800a809184007a080015d0461a8806a113ea4005c08003d1023b7c803c080a1c3000e24808408009eb032aac8006080125f04ff7080100858f000360757bc002006d98400a2080014b0b5ac0804208001cd08003fb00ac65000a4171c800500806109004078800c05f4b0001c678be805de6a43fc002808005990b3a9c8032080011506e34880540807885002ce0805e0824a2d0001d48020080430f007bac80305dc59c00fc08012c10155a481e4093cb0500000c801208001330f9360803c0800425044c5880080801e0b00930880280800bdd010ab8801808014e30050e8806808e0ef3000058805a0801537007c0c80c408001a31460948014087f7c0022917a60002c080008316967880fc1a281000ee083ab4005a08002bd08003f5006c0100d4080055d6e9a288012080189d0561ac808219ebd00012,
  0x8000c1080020b090471001c0bbc68002a02c40c0032080484700b7208028080016f08001cf00c7b1004e08101bf003ccc80060d73b80008267448001609f923700000c801e08001eb9a8810801408035bf00e0f88258061538001c20ffa006a403a8f8001208000a708000e33019fd007093dd7c002a08001c1080026900ad41000608093e5000e4c8036064f6800188051e8000608079930112148042080160f032208800e08049e700734c80244ada6c001e054128001c08000c13ffe70806808082f10045e0800a08043930006e4803008001eb08001f301cb9d015616bb4000020803551005ca4803040840c00287cc14c00260804fcf0008c080480800e71080590807e0800713080924801801c9ac053e0a9cf800061908fc044608007db023db0803648cbd4002808012df07437c803c081706300048c8056048c500004080ca25000198809c07e750002c0824ff10010d8801009b2680018,
  0x8000b50641308070080107b00fcf0811ccc1dc802b216375c00c0841d2c0012080389901f5b0809044df70000a03477c00206a4efc000608009250ce4508094a92fa80042be509c007408084ef006554827008002dd1120b480109e802c00300802ccf0181a4803208224f50000e8801618801c002a226f6800060815eb300045c800c35e65c000c21501c003c080048b13e3248044a7e2ac00dc8da6bc000208020e7015ac0809c17db98005205373c00de08081af00088882760818a4300024c81e6345c30007e0805deb0203348024080351d0024cc800e080401b003230800a0806c2b0036cc80a40804a4500034c8006080a8fd0004488042080006b09158c803c0801af30010cc802a0803a5103407880420803f0d02fe3c806a075d80022a080267b011af4807207c3e800240800a9304ae0080340800071080008906394900e60801b2f01087481981925ec0066,
  0x85cd470001a88004025410005a06f96c00020f04880022042f3c01260510d803d48c8280000a08002a515cd44801e078150000c07b6d800200800dcd72c45880420355dc002808017d501751480369e602800e6d8e5ac001c08008a500560480260800199016df882d0035938004208002ef75a4b48028080265900e8a4803c0b9b74002608092e7000a1080d823dfa0005208096cb0003fc80361e4410001a0800d2d17ea44807c082bf690008c480320823cfb0005c0802208053fb00087c803e08002e738680081b00803577005720800a0507cc004486d22401482c14d4003205d49000ca08004e11e8c6480a833c48c000e08018ad051610800a1dc7b40020080293f002a7c805e28ad000024080033d0130988078073b48003008019a900a30880e428e420013821573000140807a7d00038880280b49180104,
  0x4fe82c01ba080028d08002a1028ec1003c080bdd1004f68809c03f990001808004fd048ba0801212dcd4006e080e75300302080b204e6e4014a03772800f070bd98002a080042d00bacc8032142850000c081c8801ce083096d000394801c0879d7700018c801e02b0680102080052912f5ac801289688000f24dc95c000c03bd740024080195105626c801808003d100be24807818d2f400168794b0006202d07c003a080004322e8b8800e08012371a8d9c806c08219a10005a480f001f214004208024bb00c86085be8cee1c00060804a7d00f3c8803c08090df010960800408004810e662880364357d4005a09bc91d0000188092b70cc400540890d8b0000f481009811bc00060a2060000608026c30265d480b64098980028080744101c608800604e2ac004808006df00981c801e205440000c02bf68005c0800935042670803c,
  0x33df4039a08012fd01d8f8815c080903b0007e0816221162c001e036de0017408144350001f8806c3886e00080a8bba000480800bfb082750800c03e13800820249240032063d1000100800bcb016170804812d6200020093920004c068e9800bc0802669003fb08048080004f0a4b00800a5b05cc0044082a17b000124802804d034003e63e04800040811ca50002708014247478014e21a17c029608002515ebaa0808427b9c8002a07a614004292b940002a02df4402d6080061f006ac08084080120d00b5b880400818c7d000738807208a66c000e080069d9424188012080015d032b7c80be0800727083dd88018081ad710002288042080095f00657c80120801fe710cec08066080009703a23c800237b2500010a1a210007e562a4c00141c72cc00541e913400d20800071080009502c6210034080008308001c90367690122,
  0x10ed3c00880805bc900dc14805a08001f716000880bc0800607008ec0800c0800cf700e678804e039dc40006080009d24b6008012085326f000034800c49f70c005e0802329000f188092080042500366480580aa535300000c80383c42dc0016081120d000168801e080194500a08c80204f9a74004c08004d50056ac801a080006b08001b103c2f10018080077902cb6080220801145019e0c80980c3fac00c408027c1016a9482520fb880003008276df00042080ba0805579002a848032020cf8045608003710ea0ac80424b954800100800e9500b658801408802b500005080222c943c000613f38000120818e4500060c801a081d951000098805a0804859007bf480100800c0b215994800e55952800ae0a4fd400280e868c00240800fd31cb8dc803c1637640044080309100575c804683f268003e080006b080007f205ebd007208009e300a5f8805208061b5022bb480300800b990f2a3c802c0762f400d8,
  0x282bc000c32203c005202ff28000e08002ef00e0fc801831b7cc00124b1d380048ad954800ac08011c50f52e0800e0ec81c000c082635f000244803a08001a30447a8803e080085f00a244803a02bd8800024ff754010e27c06803964ece8c0028080035b23cfac800c3dda2400da15d520000ac9279c001a08006f70170a8815405ecb000c80f7a60021a080151f1e9ef48084048444001a08062d70009b0800c081357d000268801c080047f0d2d20800271006c002e080045d04068080fc46d8680020080283d000c9880b21a6094004a0a02223000010816c08022a300079882d00817ab90004c880020801093000dfc801616567800140887c7f000080803a08040450003fc80440372ac007008003c7ddcdcc8018080002524abfc80500848f650002d4800a08141ad002ac080c20802e010896a4800a08013d9034de880fe3db2e40318,
  0x4fcc1c009a37ec780050531658001c08005bf50c580802c081ee1d0002d8802e319c8c002a05d9480014080658f0083f080d208000bf017254800a1fffc8000c0800f251165808050080023301b4a080461e0e340054083777700005480d8b476ec0276086b0450000308164081da190002f88288615538023ec5ef4400500803a6700359c80d8073e7c005a080078b0cd5e88004080443b0360f080120addcc003008000e501671c80200803a15000a64801e080078d7a8730801e0800dff010054802a08015431abae08064080395b004cf880240830a91000150800e0800161059144803c080023302e5d4800a0800529008fb880420803dab000e0480503518d4001602fc8800b608001677139cc8052086db9d00004880560851ea700008c821408110e100039c819204a73000ba9d67640480080080f2e8c6c809203dc78004608123df0005c4803c08000670853d4801a0800745002d408006,
  0x1cc44000608064a301d700800e0401e4006408019b1003cfc802a0800a990945788006080038b1e297c80c00800db700599480ce0801c3d0279a081aa0be6c4002469cecc001808018d90025b4804e080125f0025d8801c100002563420080127796f40060082e0bb00051c80120654180012a6a70c005c080061f010e5c806a08062a5016488800608008290a515c801808121c100024c80420802209060e88800e0fe71401360800049080006d0558010090086a91b000120809e080f75500150480c006a85c012a68c130002a08077030021b480121341d8000233938c001c3db954005c05adf4015a080254304acd080f00981900366080610f00ab6c80140800dd50ca76c800cb14d24012c03c67c000c0684bc01aa08004630065008022080689f001ac4800803445400960800d210b6080802a13f39c00ac0dc20c00080800e8f0e338480580864fc0044,
  0x807e3500b654806002a5b400360832d9700015880e4024c70002a0801625005aac8006080050b0261d0803408011590a714880fc0801df90157b080801092d0047e08001a308008bf00bbbd0018080018d3c92648008205004001008099e500bd848002075710001208004b1005fbc8006080118104322080180805cdd00e570800a0b1a2c000e102b00000a0804633014cac804e08000e9080011b0fcb710020106130008808005650d9b0080320573f4000c080df850008d4802a52f730006008012b30098f08006342cbc007c080475d000c2480560800ffb003f40844801bf30003e5e6aec00060800e210034d8801006bb6800360801c4b00336c8018080015d00d1ac802a0818d9d0000a88006089f94000e44a9500018098ec0011808024af013e90810a09047c03960812aff00167080060808dc500c8d48046044238002a01d2a40044081603d00055c802a0800071056798817e,
  0x32e19c00760808b1300717080300812ce5002cd08024097d5fb0000188014021a600024080130d014578801c082fd89000120803817995001da0802e39002da482b60800f6b01413080020a6b6400d01e7d34009625194000060814ee5000bc4809808058970027c480220dfa40003808002a50acfd080a20800713037f84803408036f700098481dc0800ec30024a481540801a230654b480a808390550001bc80020804c4b000910801c239a78000c41172000180b94f0002c0800bfb00249880fa0800b65017d9c801a080035900c19082160814e9d0017bc80a6361158016e080b40b008ebc819a06bbe800be0806d27005154801208002f902b7b8805c8ba330003040c9d000040801c81005bc880320800989034234800a08007db00279080c80800b8d04d2a080b21f7034003e0804b0b00c040802a1bdcdc005805693402d008e86c00e4bc2bcc0090080a5c50002648008,
  0x80afab005fd080e40800dd3423ee8800867541800a6080019909cfb4808c2204a400227f137000f008c2b002b403db58022601c9bc004812a89c001a1164380022080075501c044801204263000020bd4d7700000480603f538c011a0b15f8002807159801680807655014e38806803a9880006080095f550d5c80fc0c8354006c0800595005b54813812151c000a08007c9002e9880e6512104000a083213700004880660802a5500417c800804078400a60323a00054080025108005d500b8c900209df9a8000a719d24001e08001f7080022d009799002c1cc27000400801d0906b9d081820801607026b6c821408015970150cc81040b3a74000c0805e390007648100080485502b0bc807a080cc91007fd0804808003c7004b80803a0800935001be4800c082c92100006c8020c117d4009408019cf00a614801408013bb000bd4832208089570007208062,
  0x80076108008db002465003c11cad4002808026f500e8748024053394000e0c2660000c522b68003008000f1019418858841a598001e080011919eecc800a08000e504dfe880540804e85006de080080853441000370800a080033508003b30122dd0026093a7000040811fe30005588062144efc008408006cd00a714817a026c7800de136a9c001608003a1007ec0801e0220a4009008065b9001d64800e78c9f8005a1842d4001026b14c0048098db40078d3188c0062080585b014cf0802e08001eb59465480380dcc1c0094083dabf00008480360866d0000681cc24009c1e4f140018080020997dfdc81081209840006080d0130033c0805a08002e31b7e24804208042730010388038080043f01b78880f408016d9001410813a080d23b00079c828e0800af306422080102b7400004a089381d00002c802e08005fb00a5908038134260001836c5f00040,
  0x80103900156c803c080e6530000fc801208015d70b5b908008400000292c3c2c0540801505014948809008002ab00f9f8811a081dcb900035c80280705e40062031d500060042f7000820800bc302a3fc80e6130360073e0253ac005208000a709bdc080200815691000200803401a35800140805455006a30800a080280d07a4b480120801343091c98800629b104000681ba6000082442b0002e039564002a086822d0001e0806c08009350058f8802c08b0e07000070801008006533bacf0802c56e9e8001608003d1023cdc801408004cda01584801008006fd4cc4948054085263100011480c2111f58016e12233c01783567cc000e08002ef01c4908018240a000004080975d002ec8804208003015fda2c803c0801f750cb6dc800e29eae0003a062e4400200802c170232cc801620f400005a13fd4c00a805f28c0150080de4f000bc480062c37300062,
  0x8002512cbe0480b817e41c006e0b50d8000a0800c736d6674801a3de61000fa0800e2100d68c82000805fd501b5bc80640802e9d0a4f4c8008023914007c80ec14003003bd6c0002030ff8000a19200c006c0800acf05da5c809062b6bc0032080d9810039b88018459f5800220800b8d82f37482580802b3d0038348296080004304e308803c0804a57001b70801e1193b400221a535000b008026530011b080060844c170000dc803003ff4c009c080035905e85c80b208063e9000408800808007c3a3d108800a021d2c002608df080034080139d03b1f080129169a4001808095e9002a24804e08010f1001c20806e08175d5001c34811203ac2003a2049a94022e0b20800212338fb4004202fc6800040803637004d70807e5bd724002c080a64b0052c4802e03f96000680801981099a30801e03227c001094566c0024,
  0x4ad7000364343b400160800a97048918803008003ad080048b00ca3900202ca8a8007c0801aff00150080120413f400f80808621000604804852d4f4004e1f964000220b6a3c001808129d9001ecc8048080045d02dd5c809e08011fb001280800a0817a53000e1c800c08002418634cc806803fd24004e080f6df0028d880300a593800840800119015880806a08005d500e70c802a0806b930127c8824c03b7c000022ad58c000a081bfa7000ac880360802b6900063c801a037f7800480802bcd001228804235e0c4041e08009ef007d5880bc080bc450017c080581d883000740800107080052f023f190012080daf50001b48042082d00004803c410002a08d29c001608007d302e4708006080010d077844800c11982c003001c85401f43a50ac00640801645000fb483e0081dce10004ac8024080122b00443c800a08002bd01eba0800e17656c00243df37c003c,
  0x670b8000a0804c1b0005f480380822340078089b849000094801002904c001a081b4ff0008208036cbfc2c003a0b610000080800095080048102b93100040489a8001a7cd7ec00b4080092f571304801e0a0eb0003071353000ae8743b4004613e4c801740826c29000060805008063430029c082560803ee702e4f480140c21a4060a08007b5001fc8801408010c1005ed08060af111000060801c4f000bcc800c080749b0177ac803048c5ec0046b113e000200aa9200006080044308b92480700800e870752c4800c01e42c0048080034700644480140807de900068c80122b94c0002408018850071d8802e08002f531c56c801a080098504e958814a08c04ff000064801c08006df0074dc800608040430152d0802c0800139037e0880a62250b4000608001fd0b63a080e00800bfb08b960800a2f073c002c245a9400a60800e8f002568866ccb169000b0,
  0x80bf6b000c84801e08001f7080048b009841001460b728001c0834b770001e0804e080028d0c3e94801a0805615019ab08054be24a800ac080006d02b2f080b40800ddb2ed26880fcc5a63000206c4ed00076080020b080024103288d01f208132410001e082a808002ab0055f081e408000d3080015b156d3900cedba11400c617cea00096080625f000284801027a9a40012b733f0003008625a30000f0801e0800053d332cc805008145b70015f4802a0800a310018a0800a27c18c0014c0372400783aa6440042081aa29000a9081180803229018a8080a20defe400c002f93400240801db30014ac802c3428fc002a080ce510006888028080024100d2a880540800acf00d5f081220713440136042060010e080011b01f16481920800347afafa081f2080187d01afdc803808006b90303ec801808003d7003ab4804803f6ec00840830bff0002ec803c08002091f8e8c80300803373000d3480461c8720005c,
  0xb5a78c006a0800329018e4081ee0801d95000bb4837608063170007c880561b8bcc00ea30596802c408010f30b55b08006021acc001608041150142f880120802b2700c29480420800b2900183080382fa260004808021fb00ddf080a8080098f02684080040801e0b0021a8804e01acc4000808047cb001b9480161e8a6000620801b73000a3c807608005d1004e90801826448000200802d4305d740802808000a30752d0801e41537400180800059945054801e081b953000a98801e395c6400024e4288008209360c002a080089b01be10801208003ad0d2b7c803c080041b07029c8048056f64001a080043f022b10813c73846804e2080e1890019cc80583645b4007e080095969f4f880842800003b79c60800808030a900347080540801241244ec8808a0a2544003a039ba000f201dc2c005e0800c9d019f808050054220008808000c7043e9080200807621007810800a,
  0x12bd3c00c8080799300029c8264080074f00202c80f606bf30005207b09c00b4080165501a91c808c060f64001c080023b736554803c03a76400208bf12c00160bca3000560779d40016230ce8002a0a101c001a12ab1000900800ac1877730804e03cc6400c4081fba7000234817470a45401802a582c035a047730009865434000a8080092502281080240809f530004a8803c0800cb90022f0802403bf68008a09fe1400460813d9b0000d880080778a800220871e9300009c80560801da50036388040ad503800320800af10cd4148024c9f3ec01022016c8001608032590022748050033cac00be080060725b1b081040584f801241d9b80007a0bcf9c004603d80000064c647c0062080a24d0003d0801e08000a313bbec80663755c80022083bfb10000cc801809786c0050,
  0x8018fd0bdc6c80020b5035300000880424ae71400548ab6e4005e0800a970531c08014886028002808009e30026b880a4067100001008c716f000060800e0839b590000ac801e08052c90135f880a6023b1400741122dc0096060448000625f2ec00180801993000b4480128a31e800be0577a4004e0802ba900f0f081fe0800f5339a7c485ee02551800d8154ff80018043428004a02ab6c000a31ad900038371da00016284a9c001422e05c00704cd46c0008080010106a0f4805e083797300006080680941c970000108036475bec0042043e2000240810d11002ab8806c631100000c059008001c2800003b9e090c0e60800abd14b1748042080008b08002ab088c610004464b9800320803701001e948012080385f000910801c9d2e2800480802e37009ee8813a080006b21c4cc80ee080792500e568803208089c30001fc8190,
  0x80011b080067f01bded006008172c002002492c003c40038400ca038dc00044080016f08001751aea190048080492b002f1880120801f49000824801e080076101644880960800c070016dc80100629c40042113538004e10f74c001208006830046c8803c080066500b7c080500801951008a2080580346b000840802a13002f588104019fa00118378cf001f808000a3029ac08356080abfb004ea48048480274004005279400680e0a5c001e08006bb20da88804808055f3008a988076049e0c004a080001f089b18806608016db10a23c80060a69f0001cc020b8000e0804d0501612480760852f000780800727134520801e08000470428c480142bd5040036080018d04da70806a0804a6b0133bc804412cc34000a08024dd0706e080b60800b2d03729481240442a404ee09fb1a3000010802408024f501aba88076052d1c000c080b0e900164480020845fe9000040800a,
  0x95a600018082bd4d0003f08030164f70003802e2e000427bad5c0028080033b00e6ac809608038c900132080aa2dbbf4001c09636c000c7b45240006081c85b0002d08044033028000c0808b090023f08048080551b02c840838e080003d08001610a5edd00d4080048b02f93c80100efc04005030bac400580815aab0002ac828e08002810074d0809204a35c00a08fab040194080049300555480480c17a2d000004801e072728007e081e7af00008c800a080d7bd000ca88072080055700a0d4803808002d700eac4808208003fb02eb308008088ae5100002080405897a000320830b41000094808a0803c01002a08801608028c105a08480780801faf135bc48066080092545474080f6080ebfd005424800806754c01aa0b22b003fa08003b9006d8c81be0800a49181e808046080166f1d18f4802c2cd3ac0006261a9000540800fb3001c78800c080cf6d0013f0803c08214750004288046,
  0x8025130017ac802a01a9d00060084ff87000030800e080016700a5c48082080224f0100b08188260b0000f6080052f080096b0030ad008a33aa0000040804a8f004668800c08041090253e080600800199448fe0802c080023b15455880ae6714ec0250876edc037409574c000408052db001c44800e044b40007008194bd0001208008044d50001601e804004448e59400240800bcf3688e4805e0e4618001408003df00ee3080123ef59400280770c400ea01e4980008d41f08001609a862b00000c805a28c668001e0800af3007194801a0804bb500426880220800029072804810a2bb830001c02ef38002408000ef45a2308096080026b005c348054141f3c00c884dda402caadb2580262d70acc001e0803cf1000f1880501e2408006cb9e10000a2080881f013f0c8232084a5e100004880382325f8002a0891e55000044803a,
  0xd8e9800940803cdf006540805408007e102b3f88074088de6b000050803448e14800741417a0019e47008c007e13b7d800f00802e57023a088016080051b05454c8036080017f10ba508060c794d000122cb65c0066023280004a1757ec05bc0a1317900000c80560800fe9152e28800c0800e17002210802208012b90031a4806c080016f08001af013df500e608010910019588034080b213001aa08024601f08001e0800a3900461480480806343000984801a0806d5d000ba8800699665c005e080052904d310804808004c10300c0802661d954006613d9180054080023903b5008046080011b828aec808a08024170b106080620205e402be4725a00010303f00012e080009d08000e90284ed00647187ac0090081533b0009fc8060080236b00812481580811f7500073c807608000bf08001e708fee102f0045280001c024c7800020800db702776c805a9ec1b0009054dc300016,
  0x80146f00bb74802a0801499004a708306080230302ee6c800c080017f043a1c80720800059046ea880800802383000ae88012080365301c19c802a9b97d0000c3b95d8001808012b529cb48802a08006412b8d24800a111c00001208000290fe3c4806608000e502c3d0804408009eb0299f8803667750c0058cf08dc0068559afc009008006530a780481fe0803d9d0027808222080025906353c81720800bfb23ac78803c0801b3b09d860801a080b10700071c80520803bad006be88012080040f03f17480da0e33b000f608009ef2794cc812044a6d4006a09ce7000182064000012093fe400200817ef9000e0c80d8087ccf70000348016d6bb400008083f3000160800a81001b6c80120800eb9015de0802a08003e501ec6c805c080035f080059900c89d01d2080202711e5f0803c047b6802a801ad58001e03e36c007e10000532e7b908058080183b093f00803008086a500c120805a511fbc0002,
  0x295344013897271400020802acd0006b0800601bd040036080d83700045881742e46f0020e14ca6c00a40800101069214803c0b3444009a13a6400002080a97f008854800411b44c00300800cbb0052a4807a066e2001480800d8736207080b08fb7f00010080314505661080ce080eab90001f480a00437c4008a026e2000ea08016d3002cdc805608016db002d2080040800b3f00d848806e14389c0034080a83b0005348056134b8801fc08053b9028bf082cc6a8c38001008016e105eb7880320800301004e34801c748974002a080030501a0b880260800b112e69ac803c0800097080010f05c9b500640811cb300027c8002091ca710000288054099e90004208002ef00e52480283c9d4400fe18dcc0024402704801e601bb340062084e49d0000988018398d68000c080ce7d00016080400800557208c20802a08005650aa424808008041f901a03c8004,
  0x4da94003a412488002a08000ef012ad480180800827db5c4c8012084773b000060801408b241b00005880103ad2080032d524a4007808018eb018a8480040801f67000774804e121ce000900800ae706de00803808001150135108028c914400122da45440004094b3c0012080025f0145b0826a08148310005dc83721c8e5803de119a84001a027c58000c21ccd0001c08dd68004abc60fc001e0800edb001948804e08019cf001f04802206103800260821a8b000134804602a93000140802479009478800c4c375000180814225001b2080062b7c2c000a449040001211532c0026081006f0025d0809a08016c301b7d4801a081396f00011880520a3afbf00000c8062042680007c08007bb1963f88012126054006208000e5016b208018080486b00ec50801808017a501574080d20804c2100a52c806a08158b1000f18805a06960c01f8,
  0x5688bc004e080084104bfe0802a080bce100080c802880daa400a40d5af40118104acc00420800241631c80805c080130d004888800ab041740014020c5400829f1c380056395df4008e08000670396c0828a08046790030d4836aa2fc48010405711000040807f790096a880180808f6500220880060803ebf00179481c22dc948006e080e3690007f48040037734003c08016d92586b4803864b4f40016082fc8002605a98c005a08137c9002e788004080c0bb0015f08008080b3e1000280804614a03c007a080189d05b70080460800241007efc80500805dfd00095c813606ceb8000c0802e790010b080c6080d021000174806608001a5ddcdd8802615f4f4008434af3c077e082d175000318802608006f702a6ac804608010690089d0800c771e280008081b99b0003e880042b64a0004a0800287011c0c800c080392300222480360c71480006,
  0x7b05001ce08039b30006048052022170003008058ff0202b08014b027c8004e08018f51093e4801008004a30a2b948026255880001c173dd8000c08014e308c5b0804808069a3007e60801208211b10014948024080534b0030e480200803a2700562c80280804aef00a2e48096100000d289f38804e02549400b409bc98b00000c800c084c240050,
]

theorem S0 : RSFrame.seg 52999834000000 52999834997036 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410510104404414104500055554110411555551510515554111551555415555551555515455515555555554515551555555455555555555555555555455555550455555555555555555555555555555555555555551555555555551455555555555555555551555555555555555455555555555555551455455555555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999833991808 0x0 D0 7566 = true := by decide +kernel

theorem F : RSFrame.finOK 52999834000000 52999835000000 52999834997036 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410510104404414104500055554110411555551510515554111551555415555551555515455515555555554515551555555455555555555555555555455555550455555555555555555555555555555555555555551555555555551455555555555555555551555555555555555455555555555555551455455555555455555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999834 * 1000000 ≤ n → n < 52999835 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999834000000 52999833991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999834 <= b) (hhi : b < 52999835) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999834 52999835 RSData.cov b hb hlo hhi
