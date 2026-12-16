-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_34_b52999851
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:41.238767+00:00
-- url     : https://prove2.me/submissions/17b60ddb-1cdf-463b-b159-b19fb80c16c0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999851. Every even n in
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
  0x8079f30003fc8030b08aac04280c0fd3b00000480e4080049da7335c803c08002cf00a5648022080a1c50009a880320800d3f001624801806080c000c0c2f2400280802531079644803e08081b300026080e2083b55700009c800c0800257009f9c808c047dc40096128a400040b09c40005408007c902b3c880140983c55000010802250e38c006e080060d03ac90803a08000a7018894805a0803a6d0008e886de027e64009c08002091c58ac801208015d7014d90805c8b7bd8006426aab0002642ecb4007803973400240e6e04001608002774b10e0804e091f9410000248018173a84006e04ae880076b17e0c000c08001a50800611008cf5007a081d7bb0001c080180828b970009d0801076e4b0000e0802f0b0026bc801e082b06d0004288018072458002e080401b0006e480020c6e0800362667d400420d4198001608024c500408c809208c916f00005895e8,
  0x80010f08003a10437e5004c08498470000cc80ec08690fd00017c8030080be750002fc81302227a4045e08069c1002af880be0807dcb0008ac8018080336700599480746fd7cc003008098f50002cc801008080e100feac801e08231b5001308802c304c40000a080136d0fbd848006080008b04faa080140398a8002eaba82400680803401003ca4806c080028d02599c8048180ee4004c18513c0068086267700004480be080074f1b4c8081bc5bbbb801e00800b23c6925882de084273700004c804801a5b401720819b17000228802404c95000180abc60008a080c3ad00186c801208000ad080010d6f0a69002c0800233035530805a075c7c006c08011470055c4802894cb6c006208007b55276f08064125b38004a080009d080017f01f64d000608011051539e8807c080c1150001508044d9df38001c08002bd007e90801243fd04006e6e867000100801bbf045ff080c2080cedd000284803462730c021c,
  0xa53d40012080a597005720800c56ca98003008010f100fd58809a0800d8d00a89c80500800b3f00214480120800655278cb0801207166c000c18725c001210b770009c05ce78004613de5c01283b9e9400fa08003715212c880260805f9501b644807e080001f09f400805a2eaf0c013c08000f106e3ac801e01cae80050080e2fd000fc880b86926b80030081f2a10013c880bc66f170003a0803605000f6c802c080107b0071b4816e02d86800180807aed001768801c080001708000efbdf42100487e9090000c08b627b0000a880140800727032ef0828e8ff11401da24110000b208756fd00003c807a0801a030d664880ca01ad3c0012028170002a08000fb080011b0292bd003c24f294001801f1340042082ccc900009080240800d790f0348804a080101f0245248040080a91b00093c801809adac00f2081e38f000200813c080007f081a3880666b7b040074,
  0xb3198403ce08020ff002fd88018080044303c6f8803a673374002602e5c8001002ed2800420803457052b0c805a0301b000720259ec000804047400060800503007430802e080411500045c8024080003d4a5d1c807ad30cd80030c4722800580802ac502b518805c0800dc901e5f080ea08002f500f0bc82e2080ebfd002018830ad4c5ec0054080d19500879c80360c4a70005c0800be90fcd7880047cfd700038080076113dbc080c6113efc001e08138c7001d68802208048b900036c80120800293006f90800c0800a610ee8d8805c36884000360800923016f7c8046050e9800060800f170030b480b00800265010144818a3880f800cc0826ff9000150802a9c642c015c1a3ea400d802df0c000e08066610212d8800c1dfec0000c0800b8d10388880fc059b7000f41308d800600807ba1002b08832408009550036c0800608001c108002ef02fb2d0038,
  0x2171000963d1c6c00040800095073074800c08002b313ee7c803207b380001c080468b0009a8802004c9e80012080028310252c8028d8c51c0006080001721208880b008019ed0194188040083272f0006a8812c08006d307aa908296cc039400b2080001f080028709a2c1019e080006b04395c80b408006854a4ce4800606fd50004a099db4500001c843608000a75b21b0802c583528002e87eb8c002608063f5000e90802a0d765400160801b4f0b71508008024b80001e82783c005a08007d316733080462d4ac40032198f200018530530000a080078b191184800e1360c0001e0800c2f00151c80108bd9ac004a022ed0000c16a46800547b5e1000cc0800b150037b8809c080008308004070509c1013201a73402c808018550010d4802631858000b264bbc4001e08e9d730000608006080079f10fe24805a0802be7003360805413cb780042,
  0xcc3cc006208004430d98508076081a2310000e4808403429c000815afb400ea080dae700072883c62a3a040100080062f00aa1c813a3536d8000c0806a930002808018077c3000220826bc7000cfc805aab8688002a04644c004e0813bc1000138803e088672300006482b008005d501ccd48014080059927ea74800c08083ed000f1480160802c17048a208008080144d001db0804602a6fc0020084d2a3000254800c08005b30061ac80820b6d4800060202740050080012508002b3048ea5007c61089c005608002392f1368801608021c100318c807e08017bf27df50801e0801f510022d4803c0804193000d8c80542e0a6402541f144403220801837039648800e061a2400420800f4700abb8801e0808a230003ac801659c7600114021b58002a068754000c08059ff015534801a080013303d26880660800bcf4ffcf4800a084b29f00007880022694ec00300801b550056cc8012,
  0x800ae7001b70800687218c007e0c729800220800bcf0f0ef4802c01a4d400060800191016660816c0802417070e7880ec08006a36704908208080011b08001c10247e1001ea02f9c0014080082900697c80480801d09004f4c80548f875400a62af28800020675dc00300266740016080016191fb7880440803a63001720802808009050561308110080223109f11080b4080008908000b301d5a9002a107d8c0012089ed0004808017e1000bc0800401d1d800c8080107b0110c880d208cb19b00001c808e4f6fc8006c7f7bb0000602ed7c00680803f5901eb44813c09f1a404b608010a300fe10800c088c3800020aec8c0012ce195000c0080bd35001c30802401b698001c11c91000fe080016103422c804e0803e330012e8803a019e540194080064d38f1ec807e080f7bd0005208004080055728369880440801669002cb080040802abb00067880800800fbb003b78800a,
  0xd088d800180806ca9000418805e0804c1b00a524800c12096c0044086f7c90000ec806a0803841000cd8801e1a5f5c001e38f4900042082bf8100030c8062080055d17e1088448056808023604eee400120802159002588800a0800a2100f3b4800c080a6910003fc801ea2cd8000081f46b0003606328c00700800c950d1a0c80301cf8e4007e0802d610006a881500811a230001988062085aee30001fc803409753c00420815995000618803208003b308003f50169cd00723fe050003c0838b430001d88010080004939a788803208004551eb5cc808a096ec65000020809a0803f3702976c813e0496b0015c2fe5d8007403001000e408108d90001e8803022d28800ae01af14000a142d580206080831b001c1c81de080050300a5f08096080064d0c581481da4c0d70000808003fd0a6880800650a2fc00060354c8001c8587500012082355b00030c803e,
  0x2021000041c732800d808016cf069ac88018080005308000830bb5d94006080226301ed5c803608228c7000450800608004d5004ac480320823b15000500800a08442610000b4806201bbf80040080187d0538c8800c080ca8d001bf080320814473000a04801c0804d950183b4802408004fd053db4805aab7e4800b0589138000408005fb07791080d4072f38001c0836bab000210807808005b3526140800c08001370284888008080052f0039988078087f0800e2c43e54015839cd54002a0851aab0000a08012211d8c000413aba40030080085949553480780800713002364802a02d9300024080ad8001e08029d502f64c80de082b0330000f08246b095bc014002980c006004e5cc01a8082dac10001ec80380349940016080032b0d3068801208015650a8684800e080ecc90002388042080009d050eac81aa08003a900ce0082e008005c95d3540800e080194902792c807c2989bc0002,
  0xb34b0007e080a17500016c803a080222104a760832008760e50001a0800a080f8b70002f4803c02b1dc007a080021d14f9e080dc08d7bf3000018813e0803b39056634808a08c83f5000078802c587d4000060841945000244801c080358d0261e480c8080010f2e8104807e08031b100b1508096137d3401de06da2800b6080082700243480129ede9800a6a4f99400380cdffc0058080772d0085ec80120ee278002c08047fb000d10809c08087f70007a8801c91b7e0000e0867ced00013480ac0800a49b1147c800827de64008ecb1180004402da88005a081d0f900136481209667fc008e2e3398008a09e3f4000803bcd40106080007f08000ef1dfcb900e00545f8006ca821a000700800acf0090c0801a08005a7002cec803c53717c0052080058113a9d0804808089110056a080600bfd60017c080013901470882ac0a5109b0000108040080137b0059708200,
  0x4cf9e400280801ebb001b84801ecf7c80000e08069e5008eb48016080076d4041d8800c08010510044a0803c0801c7300088880120800e7503c1a480088e52bc005a08007cd00464080340ac78800440800dfd0017f08112190e3c02a80808f7100055c803a08090af000618801832cb0800aa0800af100ad2480060804e53016738804603e6ac001408002f967f78c801e081239d0001188064080016f2ea5e080c622c95c009c099a7400c208063e900056880420800ec3067a7481860800f2501436882b008000590800097055c3900020b04a400241bc31c001c2ceecc0006081c549000af88018093d75500001880b001bdb800420ec84c01b0be893400ac074ae4005608054110046a0813008000d3020a008194080281f00360880040842277000210801e0800925004b0c8026020a580004080094d0867c0806229de7400340754ec004e0800c730644e88066080006513ad0c800e,
  0x255d400164a12b8004a08054a9000e44803408029ab005ab48026167ea0009c08015f7001cb8807e0850e0d0003348180083589d00031c80be0800fb32d41108018080015b014ac0801eb6d3e4003808017a511f57c802808001cd00c1ec801208016a9001320807e046f440068080439300551c8024081e54025209c513f000008803a080e401000bf4801e080075100796880d20801c3d039bac824859fe1c01b661fcb8003c0801b65001160801c080227f06637880180802d1f0484f8801e0d0344002625dc90000c0800053132538804c0800101080033708f701000c3395b8000c212b50000e3e48e4001008007c302fcdc8012c5fd300024080003b051288811a61bd2c019408000c102824c81b6020420006a9e6f1c0032080303b00f0f8801e080159106b12c802208211e10002b88014587680003a0808fb9003bc480d2047dd8004a084da050002cc83dc3849840188,
  0x2d3840096080026b2554688018080045d006c7880680800b570441f8825c080035b322c208006080016703b424800c03834c003e12614000120286f4000a10d08800e408193df000540803808023090381508004080083fa2ea48808c0605b0004208164f500032c802e080013d01653081a67d5f6c00ac0821d5b0001d480780808d2900054c82040dac64000eb96de8003c023ae000ae080071f013f84801e0802543001d188010082261b000be8801e0800679d4fc9483440801e25006f0480460279480050080016101515880040801c4b00111080145ddb680012021adc006c02281c00120806343007b388004024960002a02d57c002c0802e1f006e2c80f017eda4002208005a78d26d080ce080b70d000ddc804001acdc00ce0803383003c58802201bd5c007a01fb20016e05693c00fa15801000e0081c19b0002b081c00800b2d7ad1b0815e,
  0x135410008a08017c900f6a481366ff090015c172158006e0804505001774834c01b66c00da1166b0000a082f7d90000b4800e9fba4000a6080002508005d5083b45004e0809b270001c8800c0756c0002c08167cf000f58800601ee9c00300885e65000044807e0800c5b0d910080240c4b5800700441a802720800dc900613c806008004ff00730c804608023f300286880540a650000720800c9500a50c801e0d04a00312080cf3700014481760803d2d027050805210026c006805804c0010051774000808063d9000e8c801c045d4400c808001eb017d7c802a093294f000010800c0a426e300000880280800a61008298800602b14c004e080002f08001c92d48010084100014b010608800808008f91deaa880100477a8005608006bb052db480fa041b6801f40800943634fc081f602793c0008080177b0030d48040c056dc01b208da069000020801e0801d8700182c8070,
  0x800133080014b079e91002682eb74004c0803bc30031bc80140b634400220cbf4000440802969005e8881bc0918ed10000408030081f7f3000760853a0827cd3000cbc803a080085d015b28802a08039e500954c801808037610016148018027684002a73aeb0000e08153c0058253554002a080010d02d8d080141a92d8019e086ce400be78135000f00808dd30017d0803208064270007fc806008002ef005434803a08143d70001f880301bb7780098083138001c08008a50098d0801e0802be709027c803623e3c8004208420230004ec80fe080050b0d2c28803a08001bb1d285485000f6b5c000a095580003210817c00880a0116d00000c80689eeb1c000c08039ef00331480060d851800ca080014b068694801e08005033049c8801a0801d2300f184800603a4c800100819d65000bb8805a04b21c000e0800b8d0b814880780ae7d8005e080d2610019a4800e,
  0x11ea9000a20813b9500246484f20221f8001e082f9170000c4805408002510d03ac8076490278000e080030101d4bc802e08052bb002940803c0eeea800180d9fc800720801813000ffc80b60807385010c48801e0629bc003a0803229000be8800c0800139027600800e07cc6c003ac3cbd0000c1612f8009c0802bcd001fe080200805a8500052081ba0e151c005008021e50dadd4804e0802d6502239080be08004bd006eac81980a9e840216080d82f00691881c804d5f8002c0800ce5001390809c080083f007b98801808066e3001258807208015cd0336c4802a080013701b170808208757750000b48086080055702adc0801c0819a80078080c325005a18805008004d50063f8800c18886000581a99700044626858004608001074b524480ae0800905004a4080a81296f0003008008cbbac7508008c6970000ac080629f000f78803c76de50005a08047fb03a41c8036,
  0x800419007e6081c204887c01b008590d700003c803e0d9040003008003970d1ce0805e125e14002408009d9577e0c805c0801393013f7c800c0802983000f4c8012080152b009788800c080622100769080a8080184d009a00806c02e7480004131a60001478c748000a080019908003550097d500605661fc001e0809bdd0007f8805c0800313077e30804e0800a8b00292c80e8a34e4401dc08021f5002e84804884b9e4022805dadc004c093072900000c805a081dd25000420804202283c00361c89300098080f02b00014082e8385150005a863ee4006a02bcc8004a08050c90024ac800a897e400060080006d03fc00801e0f5c1c0002aa5840002e085724100006c80360804e0b036288800c1fc1a000ea77ca0c0078076c7400560801a890017b08042180b8c004608055510203a08026080bb4300018480c408000fb08006d300e425004e08012293bb4d08260,
  0x8002931e363080240803b8900b748804475bae0009c022dc800468e31ac00600802c9f015c0c8066080275300e67080c808003015c2e40811e04a3ac001e08003a93340f8800608453400081e430400480e2abc0024080064100894480760804751000b58802abf8f74002a0711c0008a08010bb19062c806c29bf5c02c608030a300fa888100033a38003005b398002408073610002a080ae0800a3d0054848030080069d032154800c0ea9cc00e408015c50049d4802002eb640030080018d08af5c8144033cc4029a071a9800340849dfb0000c080440804d8d000e388012036b0c007008006f10039e481980808bbb00b19c800e080aaef000158800608001cf82d7ac8006406d9000100800a7587be508030083ed47000090800c0803bf5000e888090080023b0ab7c8801260a074007e0801f3900139880b01eeb880370c532c800740800ad90292708058,
  0x8002e31e0ea0806c084ba7500013881e0789c48010a080064900425c8004237054003c1cfd4c00480d491c00320800049080009504dfc10028552510003008094690019b080020301cc005e032670006e7ecd840028080280707406480560800c777ac24880600800e0905408880820802bfd01046481200b3f34002408087b3000a7480443fc3dc006c28966400be2a2f10011c080033500d7a880640806f8500075080f63dfc5c0044083b0ff00058480100801ef70054e4808c296eac00d0080025700fffc800801e3d4004002e7f40018080011508001850385d5006e08013f303c9b88066080123100f44c858e05038000ca0b9e14003008004fd07e99c80260802501008fc0802202166c0030080363b003f3c800608000a3080015b0642f1002a08190bb001cd4802c50ee14007808001152b8f5c800a0356a0000e022b5c002e0800647048ee88026a65b840016,
  0x17457800360804e4f000ecc804c080028704139480a4080094300352c8006034de00010080002b080010d0a9f8100180805e21000ed08048080115924054080d210edd4000208294c7000d5880100809d2d000f48803623f97c00840fe76c00140888dc006a0800049169428806864ea18000408005cb006210806e0841f6f0001dc804c21cc3c003608000c709507080b603e2240034080024b00db84804808002ab00f7ec800e228d100130036a50009eb98ebc020a08002e72f0b60803008107db00014081420805903002fac801a08096a700720883240535400204a338f8000467b57000080802a89003520801c01f4e800060ca41c0042040998000e130e0400220801f970013c88024080871d00bbb080503091d0001c01f1b80012025a1c000cb4e64c001208004190067988072a0416c002c08a22c002415cfec000a,
  0xcc4b90001463f6f8003c080024b08005c9007e71009608000ef0800269010295000a0356d000a84e9960001a080015103f8fc803608005650f3500808ad7d8cc00a8084dfdd0001dc801822dbdc003c174fd4000a080244d00102080d20800c890024b4807e083820900024080f6078f840050092996100001c801802b6f40024122144002208002cf021f78804a08023590046c480960800977c9da98869601c6dc001601c020003263cf04001c0924c99000024803874003c000a0802e97000540804a080877700d2d4805e02e050003c123348000808118610002a880040a30e0004e08038330006fc801e0592c8003808001610d24788016051cfc006e080178d0497f0800c031ef800a808021e9022178800c1aa890003083801002a6021d64006a08051a30036f0853a08005bf007a648006082a8b7000090800608128050003b4808033a55c0006,
  0x800bb900467080100800ffd0494d0807209b6bcb00000c80cc080201d012c24814a1a508000364a22e40030378084004e080040fbbc278801e349adc0050a97b04000c68ff74003a2856f000180801c1906678081a63b56c403300800a7504bc1c8084080232f01a9e4803c022bbc0034080220f004eb480921401680052082cd110000548096c0cc7800060ebbb400200806ff1004664803c08011050011e48018416df401fe86ba98004e08753170000ec821a24c138004e0814d73000a7480200f94fc000a990228006c02ff1000360807a9f00063c802a080184303ad10801a080d5df00058c80640bb56c03de080004903c8e880661a703c003e08026cb0166f080d80804a0f026200807608086c500149480380e805400180804165008474801e083cb0b00036880102f560800da0822bbf0005ec805a08001610189108024030208004c,
  0x9fffc000849df84003c08006a1042db480580801b23001b6c80bc08017a500117480ae18fc70006a490be401d0093a86300001c8384080a2b3006cf480488cafbc007808033ad03717480281cc1c400b00801021008764803408013bb06f684816e0800b2d0015c0802c0817375000868800c090f8170000108024080246b0009388012080222b00df948004a91364002a039a6800240434400044047588008e04b5dc0072338a78011408001a5112a1080680841f53000040800a080013d08001510106d50038080258d0eb42480660c4ed000d00800de703ac5080e4080244102bd288126418a4c0302080107b0035a88348155d2800660800b1b00997c8006081cd23000730800408001910123a8806847bc18004c08010a301eba0803611889c001e0800c830015488024082784d000270804a701fb4005e0807ced00036080200801b9d0021e0800a08012bf05f46c804a14ebf80204,
  0x8000e30f8b2081100800101018880808e06d53c005a076ef000600800ad91c1850801a083cd6f0003ec80541684b400b8080030100eebc804403a3cc00c02b0a7400700587c400aa08046a900a7c88144080320900eea0807e0a0bac023a0800823002470802e5fcc4c000c08004270086348080081176700283c803c14b414001c081bee7001e24800c031254007808007e103915c806608013370015d8811a069c9c012808019b100607c81a8080107b1e318c80505f5c4c01026ae80000de08009c70043dc821c0fe1bc001c4b7b6c0032941cb000a008014a1000b70803004ba50001e080ac270007bc803c0800f0d02b23c80b6080175d1b1db0801e0c37147000004800a08008f9004c20805a0804111016df4807a080c03b0010788060bc0f980124081d8570001b0815c3be63800c00800d2b0016c8803c0800161665400806634e9fc0026033cb80016,
  0x267ca800da080084101fc1c813205af8000400800c61042000807206752400266f1a300064080085f017e0880c6097d06500000c807a01dc18007c2ccdf0024c1c4da80060080ade700928880383e9fa8007e080124100d7b480b87f337400aa04b308003cc2a4d00018093920000c06ab58005e0804b3100048c809008027d1002d9c828e01cbf000fc027b88004a155dbc000c08001df00efec801208066d100141880820ba8dc00de07ed38004e082abdb000a5c80660800d693867608080080041b006ee080d8b226b0038a11b4bc00c008001c100f7b4802e0810ad70008408014303da8000c081bd7b00028080300800c6d3df0a080ac08b51ab00007881700800ddb18e678800608008838760dc805802af0c005c269714005e080081519d32880540926700024025ba8002c0800a9900259080d00800ed50017708198,
  0x8136e500025880620800c112754a482fa0800d130cd4b082c408066890129c8802202409c0048d024bc006208004490800515003ad1002a0ab92c00220333180024080240b002af08054080e01d0005588048056bf8003c08083e90012c08030080003b0f76e081b825f910002a01d54c008e082a3bb00060080260807d1b0003d4800a0800cb901266080660883b390000fc80b60800eb1132898800433f66000e0022ca000c4cf724800140800565326c90804808017d50213e0807c03fcd802e208023950006fc806c080095900812481040800b650022c482e20800265041c0081c808008a50b3590803c0805f950016488054686e700052133bfc000e0800e09009af0801031bff00018100007f1206c080380df4300058080682d00036080a208000a7081114807222d718001a1eca940016b8beb800240801c8d084a50802a080011b076d7c803008045e300dcec808c08002d709258481f6,
  0x80922f001bd88008080d50b000608806a08004d5040dc480020802627059f60800a0595740048080009508000d31801bd0012501b5800a2082384f00072c802a261cc00008142f90004c080259d03aba880321b3d6400542dd2a4008a1088a8007c080008301b900818c08000ad02857882c40859c390000608068080080f005270800a0800ec300d8e483de08027af002dc08168bc4e7000200800df300ad50805e46da54003235bfd0004216396c001e08005a70210b08012081cafb000a1c8034080109d046a948006133e1800140806fe3000b908018080a27d0002e0804e26752c00fa0809d550005d0806008004fd00867080200800a856cc910800c080193301b0b8801608037f101740c80080998dab00001c8012032d980022674cac000e357368004208004939e32f480120801e7102c3b0801208001a304525480180806f3d00ac24801e08174fb0028c0803008002ef25d7e0801008059ff0006c0800c,
  0x80be9f0057a8809603b48400200808a5b00566c80240ea8540006244c88003008078d300767880a20800277006b9c808a080187d0057508016087c21700008480149d4ad400183db16c00480801727007c4c80b8055a7c006008006f70069b48044080052712743c802a08000350c8050816008185170002108008080010f32cbc085b80800097087010801c080102b1cf2d8800c080090704c080802606626c003a080001d0c33c0802c93f72800100496380050032848005e62b38c00500358340022047e08005c08000f127f83080300801d35003dd08054080281b0030f880284e85f8001409ee01d000010802808000590800061087d810146081d86f000dc4806a083648d00036080d804e93000680800107017fe082f408010e702069885200fb958001450fef00058080d1710001e080320800419080044900fbcd000a080035b00afc880200da348001286d40400361b1a080028,
  0x80038f01db38806608108170001a4801e0800a8138946080fe103724006a08007db004bf0804e6fbbbc006e08204bb0005388046350d84007e0807d6300315080064396bc002008001e70091cc80600800e75120fa4806402cc4c002a08003f15a8778802c0806ffd005110801208034ff0072a480700809fe5000cb48206081a96b0007c0849e0820c7d0008ec806a0800d2d6009f080200801475000bf080f6080008304a864809c3c9cc401027d1bc8009c159fb0003408001070108d8801e02a7740030080801d0039cc805026599c0022080c6cb006d08800657429c00241bbde400060800269136578803c01d9700032081097500157c8004080016f15f90c805640c2980064029c7002a008003292895f082a002763000780801d7500558081da6d93d4006804f2d400460c35d0005c057e38002206cec400360715380002afd384002e,
  0xdc5400150980920000a3afbfc001e080018d820290808c080457d00888881681234d802be7daf6403fc0851fcd0000dc80045a51e400120e24b8001401a120004c0a4b980006080016100d7ac804210b468004e08007b50167f480200801f490018c480640802333007b84805a50b0e00012072c9c0018080064900a194808a08dcb89000078801208034630322ec8054080001f0800071092e5d002a08069f700073880140803995048890802e0df2b40014c4da740054036a1c0010041f640032087006f000140808a08004691ebfb480060800a6702246081da036a3c0018400c3c07b00862ff300017c800a08005bf085ea8802cb66c90009662057c002408072a30003348046026d90000c0803299002a48801e08028bb0114b480420dec48002a169eb4000808121750000ec800a08002f500b6a0801a080830b0012748010127adc0012,
  0x8021850022f882be08972400322ae068001808008410224088054cf80e0000a07c494001a0eae0800b808142330001c88020080011b00d4f88052080011910959c806e130078004808009250025d88006180ca4000a3cef880044080010f00f11080280812e1b0029a0800208000ef08001f70844f5000c1f2cf4001c115314005408009d904abbc80540816f5100048c805401b30c001e92185800980800a8103764880400c33d802340801105011c4081a024b18000782f98d004120800035080046314e34500b60804a4100d00080a8080055703c4108058080006108000df1ab201011c080006723d238801208066c5000334804009353c700000c802c08006a3002894801e08001df030490804021ed30002609865f30000148018b2d23c002e080247900c73880180817ea9000108801e1f736400440abe44005836234c009008006d93dfa4c801408006df0021bc805e0f84900068,
  0x80e18900287881fc080014b080040900c81100b608007552f8eec81840801537013b54801e08047fb00fe4080b008013af009da0814408000d305c678800434b030002a08012c123ed7c807e0800b6f1b2100800e081e4450005ec80280836863000054801a0800cbb02eae0800c029668003a0240cc00324959d0000a5f7d8c000e08057e500a24080120804c5700ca548100a589340038081143d0001e4804008019b500a3a480720800e3b0037688186080cbdd000324823c56701c02344d3b0c020a026b88002a0801b6b006bec80160800f5b002fb8806c08009a3145bf080e443519800322d47cc0016022788000608025d90765b48032544888000402e920003ed90bbc006a7fe63000a4061ca8004c0804799000870807808026c300ff008054080043f03cb588014080109100137080040800cf71e0cd880540b5380044408021d70175c880260803dc900046c804608000970241208204,
  0x8080d7002dfc80a2080100305e800800e139f7c009aa0cbf00030080013914aa5080840800b99121f98800608019cf16b0b480500afc2400540810b79000364800a0e9e2000745d61a800a0081bfd90005b8826c080260f03d8e08010058bc0008c08005bf004468806a0800ed10512348078080008905e0748014082a03d00006480a80de77c009a08050ed0006d8803e080195b008024805a087da8015a08025010f666c8066057048026a265df40036082a5db0003a88038da64980106080296500174c806e080139d00305080121e26840016065760000808f45130000508030029290009a080003d08a1bc802409a82400aa081a5cd0001a082e0080064d854a60801a082664b00062c8052083fd370000488006094b33700000c800e080096b0141a0801e0800bcb238b2c80960803f37002098802e08007cdb4bf4c80020615f8002a0804adb00226c803411c16c000e024100000c,
  0x3800003c95a00801408039830285588078080025f021ff88198073f280094080692f001e3080020587b4013e2d4630000c0892aaf00002882dc266cc00046080009508000df03aeb500380c1964000401eaa4000c14336400b408000e304ad548108080430f0092c4813aa91b2800640915ed700003080203f3350001c0bd1080078080063d0278e8800c03c5d0000e459d9c001e495508001604dc4c0048080574d000a2c8092080062b0532b882800bbd88001a01f38400ba20d190022e080f6790005bc8232266790011012edd0002e03a044007e04b2e8001403f490000494b8b800200825949000118805211edac007e08322b5000378807411542000280800bcb850a1080365ae8d4009008007738c42948056080143b000d78801082db680008080085d05411880d0080040f6c3018800c081880b0002108096,
  0x29ec4001e08016ed0f843880780585c8006408fb2eb00006082060eb684014a06268000340804955003f7880682486380048080098f23a75880ae08000592d1e2c806a08008a520ccb880d202952c00ea4dd1b0027c08029bf003408800c08002f53f54008084080d4e10003a8806eaea1bc000a080af7f000c788006080110501d4fc80200814917001514801208034af0007a88084392ff000420801159004bbc805e0800737035790800608000ad080028d01cf8d005c2215dc02da0808e1500313881b60803cb5019aac802c75625400b47732540016097080001a062624004e09b33d7000010802a01c37c000c35c3e40088ce6664004a7996a000100821383000180804201e93c002602203001840800095080042d02785900f25c18e4001202c060008a0800fa15b709c805a081578007228f994004c06f51c0060080655300af2c804e,
  0x80e96300366c803608004cd0052b081081a9b80026a08007790f7a1c801208080db000a68803ec6154c0016080011b08001610aeae1004e08001a523042480aa08074e1000af0805a08188cf00035c80040815c1f000ffc814a08000fb0387608008080238f004390801008008531d4a5081381ed20000de080227f0e1fe4808c08018490ee8ec800a081b98f00097880140800713a33eb0802a27780400a80800ceb133f4c801008004bd0030cc808608028df040b2081920803023006b248004080018d04613480020808c5d004150801e080010d0731cc803a2850c0009208008a500239c804e146c8001e00443c002e00800be935310080543e48b8005608006cd0163ac804008028c102b014803008e7d8b00003c808c3dda7400b402f24c00a20803581000db880640801147000fc080149e3b48000c0800359007a0080220801de1000c0c8048080101f5eead4803265637801060802a9d00057c80480afcec008a0809d610002b88002,
  0x85b29100009c80722ea7000006080214f05595c808a080c197001e60827e0801f990011bc8274080dcb5000954821205fcc8008e29b5e4002008178df000274800c08007c900b26c803008008ad0b587c801617b00800960895c4b000054808c080004372e0a480042acd8c001408000ad080015b04780d00d23d7bc0007ec86c54003abc607000c60827be30001a480180800fa10091748072620130001a08003c7dda0ac804c081ac69000474801e15e898008a02fb74000e080181308279881200800971002eb880a8080a34900ac8880c408001390ca02080240802ddf0b6e688078080bc8300061880020805fe300499c816e080312700a68882fe05495400562deba0000402e0380014074a1000180800e5d02a14080900800aa9100c6080d20377ec01ae0bb6e000620800da3071ffc80280801df516f4f4801e08009071396b0806e03bf9c001e204ce8005208279b5000324800c,
  0x8019ab1109188082080000d660ef4803e1ed74800240800493894940802801fad001380801607122a0080e01ce040029e09f48c00ea08000890817b080020853d5500017c82c445dfcc0262080099b00afe0803810163000540a4b480004080025734fa40802a06e574000808001a50ad164803caa293c006c0800167ad02b4802a62ee080058089784f0000788036080af13000e1c803008004c101da6c807e0800a31001bc0800e31f054006c05729c017a372cc802aa0810c9f000a8c8020622d6c002808031ed0276fc805008154d50022fc80a2707950013203ab4c004601a9a000c601c7f4000e08e6180096080018d011ee4801c080042728c74c802a1299c0001e08039af017754800c1a74d4001a08ee6800700800067023838803c97692002041abc080038080445300305880060803dbb049354802a0802ec303c0588052,
  0x80ab0500050480b004ce9402ca741e98008a080420700436c801612a5d8002a0ba834003008063c1000bdc808c7e8534004e080010718e7a08028080e48f001950804808009a95a4c8082baa28924014e0807f5b008850801e080085f168f0c801a0800c9d0f7d00800a08000831864748008241bec000408057e500702c801408096fd00ef2c802a0e4e48002e50fdfc005a080427d023a78801e080637f00468c80540443ac0072080637d003d808050080b04b000fe08126080577d00aedc8364080026b005e748036082b3d50000608068080040748de7080fa0ea774010a0800dbd00a3d8800a0fb1fc0008021b0c0030080267b03fb248072080028d034160814eccb75400420800edb03960080e60253f400762a0168000808004ff003728801e08001af10d81c800a05c328006cba7770003eb10c4c00161000035c942488014a880c0008e080090707d7cc80ce,
  0x801565020450801208016bd12302c804e08002231c2290800c0800355572d088052537e94005a0800511003cc08038095890003608000ef03824c803c07e6a4001c0801b91003354816a0e212000be08909c10000e48008627d0c00ae4b5d58001e08002d706b96c80a6080036da9b69080840803fcd038a788212080783500ddec801c222054001e0800e27028d708008100002f24e74080ae43fc3c0052080a8fd00054080ce01d6b4001247ca80000a0e82cc00380818b590002fc836a7d30b801d626ffb4003c29a634000a08000e561347080180801625001740802408229790000a88096088168f00017480180817627001074801469e624004c3e35bc00b4080087100276c802c4d30d4004e07d50000ae080046300de048238080067f05d414800c08004695adca4802c1626a4000408175910012cc80780346bc005022a0e4000608052970005208112,
  0x82be5f00096c801e05c82000020254a40034b50674006608000e30fd6f880620800bb90ae72480520805c4b000840800808a8b0000c080161306f4a880060d456c005408018b9000c34820e080069d0034f8827e6fb2b40064080031d4e4c2c80ec0800de700617c804e080275504f130803401d3b8004e2a63fc001e08004430485108212a0ad640120021a0c000a07ce48001208006cd0069e480360ab708001e82ba4400300802fc3002724801402402c00ac0acbb4001207ea68004a05e9dc005a08003010b0140807c0803d1b005418806e079a4400ac08097b70067d48156bcbfc800080800c070a3318801608052c90119dc805611f500004808373b700037080ca085a08500009c80d81632b40126852c6000c0080065b031aa0838408001a5131f58804408018a71b6e50801c080004f08002d7146479003c0806f1101a5e0808c08003f5026f98800c,
  0xd0960002e51a46400021f0700002a0800e090386cc8076597240001a53e664002820d05400b4080281300195c803e08040f9011a58803408004d505cc70800606267c000c080032b0068c4802c02ac2c0022080078b002070801aa10e940004089d69f0000fc80380800aed03f5cc803a0801741000ed080380803a0302eca0801008047390013808072080c95f00399c8092025e880006084c495000064805e4ec93000c208023c50ec6fc800408000a33a95fc80ba0303f00728080110504e3e0803a01c1ac000e28a810002a34ed1c00221a1e58002001d12800180800f671b7ce8805a080029305878480945e6134006608041590004e080780800eef0259b080066bfbd40002035120004608008150a3f44804208252b9000150802c0800a85007298804e0cd03c00580800419af27448068081aa9b000b1480b4080026900b7ec8042080096b01e530800a,
  0x80055100562c80ac08003b306ab54812e126850000a093602500000c803c080094d001ddc8060080008b08000df260125011c08017ff21ef2c8012080052f003358805231c0bc00aa080023300fcb0810e019f54002e08011ef0237a8802001b428001c1f3ce0003020040000687b6e90005802b98000120885d1b00002480544d1684012c081a7d700011480ce02b240009a0800e7d01203c81b8080d7ad000c34807ea610200052035afc01260800a9708217080420804e350010a4800208047bf02f2e8801c0861f0004808004690419a080f01000011da22008014ac60d800660800f6b0a04bc809c080220300b39c808208006bb008f7081ac2842d8000a12bf0400240800e4b0012cc804208a6d800800842481000098802e0801025007d1c801450aa0c002420991400585b893c0084576ffc00323fb0b006760980dc700000c801e0b68f80014,
  0x3a778040e0ca87400960b74c0001008000610413a08006269ea4005a080380500d0208090047dc0001a084471300026c804820e19c00c6042c7000360802c8700269c8018971aec0082036630004808000c508000f10a6a410018080119b000d5080720898ca7000054807e080045d00abf080061f953c00089b2cac000c906ba40058080cb03000b64807e15ba900008416140003a08001d30409d48066728b80010e08794f900009c839608000b508e878802c0800f590ea820807c080007102182880549ae54001e0080013901878080083ee13000d208051f500170c82080813c7f0004ec804a08002a10f5fd8800608012290058ac80300a948c00640815503002ebc802c7650dc00287babfc000c0804fcf0005c4801a08000d3080028d01ea01001876829000b88531a00084ab2b38000e08067df01248481de01f08001a01ff24001ce,
  0x2d2e4004604846800321a809c007c080009d08001f314b52500567eacc0005408014bd0010a88108083a95b00012882522936ec026a3de910004e0800565036bec800c04decc000a0a2558006c079890002406bc58003c0801c09002610805a59d8ac0272080000d4077e880361000013b9dae4801e08000710218f08018499fc0000c0804ab1005168800408000c1128ca0805a0961b55000024801808251db00008480b007b5a40004080150503a4dc803608003cb03f91880a88a892800e4080095f8802f085d808000a30221208022080085dbb98e4805001ce6400240bef399000004801008d353700003c80021000017080006d9af9d1007002c0d00006080f233004524800c08026050888e4801408592eb000124804e46c378002808009770056b880900812dd300010880060851c29000384806808015290189c48078207c6401a208006fd02e4588008301df8004e05bbf4002a,
  0x58c01c002e0c7c9800362b25c400560806c05003100801e0803517000544800a0505b000440802b130018688024155560007e0804bbf004c9481ea080109d026df0807e08065ad0003fc800e08019b5033d7880542ecbd001083b4440037c2ea118008a0803ab7008b448006dad67800180db55800620800d210029548066043b580094035340017601bbec001808006b920fa2c8064cc51fc0050080065300e4ec80600800355012a548058151ca400380600bc007e2d89e0016e3dee24005e08013270266e8801804225801580800971007fb8800a939bdc00140802bbd00424c803c4ccedc010c05913c0020080153702d74c803a1986d800300800edb0058f8818c080011b2a0bd0807e0818eb700083481c2080006b02a7b080f008000b5075f3080c603c9e4001a08092c5001ed08018080175d003fe080184c3450004e,
  0x8039a106b9c0802a08007bb616cb48016096cc0001e0800f07009f0c800c9c7d34001a0af078000a0805dc70010a4800e08012530df808801067ced8004a06cb54005a1fc0a0000408002cf5b5c18809007eac8005a080045500f3e4801242306000d258fc14006808322f700007480d608005cb00a2008042080944b003ec4804e0800713179820801208008e903e1848036080b0cf001cb0804e419ff4010a02a8e000702a864001ecc7573800307212a80084135480002a08004eb01c77c803019a88c032c0258f4002e08002ab1074a88008157ce8000608053ff000ddc8042080061110a2e8807808006c5024428801e167e8400160802c590799e0803008006a300654080a2080387d007d4c805c08003b90040dc804215964002260803ec50108248116081076500378880481559780096080028d03d07c81d80801337006354804e08019a90155408026,
  0x80977f00097c811e14b2000018930090001a080020900e1ac803408001d300d23c8078080010100e40c800c080481300314482940802acd02f8ec83ae1ddc48013208008ad84d17c80984f25d4001208009ad006590800a080229f00506480d2179238000ed19c2400460cab30001a08002a5290734804e4d95c0000c01e7a8000c093a72f0000108012080015b30111480361ffc000024080413303068880120800e272e09cc8028080136d03d95c802c5d390400be080003506f0f08030268ef000fed456cc01120808b0d0027f084fa080139f00536c8186024bb0001c04b258001810c4e80012437c9400020800859006520803036d700006a080049300764480060803d3700042080dab2eb7400c64c5fe0000a060cfc002c150344002207e570009c08000c50292f88012078b34001208000652c385080c253491c0036,
  0x4c6118000c08015430b7700800a3c981c0012ab6a38001e08196f30002ac80ba0805d47003e88802487ba900002080073709d46c8016080b663001ce080ec080bbdb000208805a0805ea500599c8022090ff0001e18a98c008a08001a50094808012080300d00e754805a2c71f8008a080e13100027c824e3fdfd80016b81064001412d324000404bedc009008034f100c5dc8002040678007008005db005b98808024204803f6083bc69000374810c028a4c025a0808db50013a08030048c80006a7a24c400242c820c004e0800313016458801a081d64001e08018550a41388046a02834000602e5c00036080475d0281dc8038057e5c007808006bb00410c801c02121c000604a7f0001e5b66a400207b6a2400820800ddb3f6510802a080188f028ca4801a21fe48000c1f9370000408050c90032888026,
  0xdc61e8006208002f5010b64800a1218c000b40801ae318a66880e603a09c01fc0802beb0284c4813e0809f23000f4882460ce7fc02a01c5414004474e0dc003409e48400201037e4001e080b0b10018208010081ad4f0003c080120800be9005184800e4ae580001204027c00961d2db0003417260800440800d2d00d34080540d5ab80024081bdc1000190801e5bc534005208010390c4d7080b4080a63d0002888030be69c800440800ab50f57e0800c026908003a01c86c000208d3915000050803408b7aa5000018800240849c0004beaa0c009608001f322b6f080a40801529001498803c2b4510002a06e37401fe08ac2fd000020844a080d2bf0014bc81860ca7c00042080011b00ee3c8034080094900666c80082c04c4000a0800e571316d0801808280c7000c008024bfc29800200828e3b000118801c080001708000e9a58f410014,
  0x11fe9c00de0800dab028e38836008046c901d8b88196062bec00449ef3440240080ebc100047c801c695844004808003fd9398dc809c0805f65005514803e09c6183000008810608b08f9000024805004c654008a080e575001538801c772d10001804e1e0000e082452f0000bc802208577870000c0803c080c7d5000d3880e4080007102d7808014080058f0072888058062b08000c08057a9003ed080020802d1f001154808aa66eb800220828f610001d4807e080017502b54883aa0801d1b0010ac8244080406d000c5481b24b71c8001204d9a40022092274d00003080b4080862100c9d8805a0800dc700cb948036254d18003c080122b006c30800218892c005808005db3d7a6c8002087186700002880e4080047f017b70800a080023303399c800627c2d0001a0995b8f0000148036098c5000188216200004081341d000c78800c0800cb900cf00804a0803ff10015d48004080518900ae6c8066,
  0x8002bd2521f8800c1dd9c00008081f8cd0001308030066a30002a0869f5b00007c806408002570201e48006b8276800060803e0905a15c80140804e5f0055e4801e206248001c0981000044049958006c5e3fa0003c186fb8001008003a150ea28804a08004454525848010080028d0bb704800e0801fe700a49880b40327b0000a04eabc001411c50c000c080d4e1007db48036a50c700058097e600092080015d01ae6c809c01e40c00d86f809c05aa0800059080016f1e9601003c080019901fab880622430ac0010081e7c0006080003b0d3608809e269554000a5728c8004a0800c5f00502c8046053b68002608001df01cafc806c04804c003c08004cf0d8d548082080006508005fb0477d9003c0802e3300fe70803808007c30053e080d802f030009051f7d0008208006ad02e74c800e09b6f0000a0800d2b16818c800e080025f1017808006,
  0x65b42c000c057acc000c74bab4000408135070000fc8014b17b7c0004896c1c002a8413c80024080001f1198b0803208df7c004e05b510003608016f7000a0c800c026a64002e1ac61000625fa304004c08010f3000eac801202a330002a0fe6ac00084a7074004e0802da1000b9080760807d590022a48042080020b0aa040834404f448017a026b3c002808006473774fc802003ccbc0016042618002a080002f080011507ebf50032080708d0003d080280801b2f012d8080180801e2b0018f080aa0814fe700187c8004080012501314c801a13aa40005a02ebc40064080296500060c80320800ef931a3608028080045d09357081920801a2303da048020019f9c001e1715900028080064903a26080080801a17047630802808015c10d854080e409d0c80176080364f0006d4806601da4005b00800043080013704dee100180803b39067bf0806c,
  0x80004f05b4d0807e08002b3016f2c801a6d82e0003c0810a110043e8805e080ed790004a480240800d8b0f603c801a080a2290072b0806c6d5d2802f808cb81500001881dc782150001008019c7000e10800e08019150c4cdc800a0898e000b42020c80044770c30016628cfbc004ac69730005e08000c108000d3025a650020c99a64004eba1168000c081c933001720803a7ffc8c008408000970800199076675002a1a83b00008a62700007625968c0020080016108002410b33450028080015b03c6cc80200835adf0005d4816e0815a57002018805a08094a500029c80040800cb902991c8042080012551dcc880023d3f9c083885c9a40044080089b0383d480120800949002af8803406f66000f008000fb0161408008080044501081080160828eef00081c8002623a80001c080078b054a08802a080c7730086f4800608006ad008598805a07998c000c0801ac9000e948012080015101f6f88032,
  0x8015bb001a3c80240c8674002e0a5dc80056086efc00d20c8d980040082707f0002e8804208006a3080094f002635000e0d74c8064008023350027a88024080017f3ed4b0800e27797c005e03f28800503ad84800223e70cc000608000d30189a880322979dc000c01a5f4002a08003fd007f28802a0bb34d3000004801c0801a17004974808c0805125001d3c8034080246b0009fc80360800869019e00801a083dc79000434801208022910069f880d00802d1f030138812e0d97e40076080062f0030c0824e08002dd0058ac800c111794000608000b308001bb048401000a08016c31666bc801a6adfa8009ad2339c00060800f53002cb8804a0804253002824802a0bb2b0026a024eec00040821be1000fe48030040f74002c6421e40076149fd00032080010f0444c4804c122874007e08056ff002ce880786400f802300802b8d01208880121873ac000a,
  0x51441c00205b123c00240b2a0c007608001c9171f908500174610000408001e700de78805a080038f01eedc80060e1858001a0b3fcc005a1aee800090081c8530018208024041338006c08006110061408024080064d1688788018060f2800c40800043080005992db41003608002e30c68dc8008076d2c0090080127d00118482521e1000003c08052430016288052027bdc005a0803ff1003750800208033730025fc80100802b7b0040a480420801a9300eb68804204bec4003c0802d65000924810e30d590042cdd7258019e8b029c00600802e1900ccfc801e0305a0001a08007090044ec801c0a7f79900000c803e08017f507ad688018080455500474880160375b4005c03568c003c65a314003008007e134849c80045bb99c009e080e675004b5880100800fd90076388068080033b5a32d8800c1f7a400126087563b00002c80820862de900015080c2,
  0x6eb200000c08005939ad23880500800905022da88076080119b2c604c8144109d4c00d20cf09000381472c000160800313152034802c26c84c00064c5c70003075d3d0003c5bcaa8005408ebb000242d90980006086368900011c800a0814add000378802c08143270005b0802e080ab070003b4807e064938005c087237300002080a80801c45010c70808a0803a6700d22c815008012d10072a48076083307d0000908024080e42300031880240211e00086081ccc700056c81001431b4026a4e7380004e9e0034002c080045d144044828005919c01582f02fc00100800745012f24801a08069830003988034c0c36000200c22600040080a2430020a0800202489c0036084ef000120b8864000a3c79c8002a08012b90132b481624703a0002008000830510e080f4080177b0643688182080e84b00150480dc3934ec000c,
  0x36eaf0000c0b9e38004a082513f0002b480040eee3c005aa594f80032081e413000a0c801007823400325b18c0004c0801f750ffac8800208035e706d6fc80767268e8001208279d100095480180800043080035f0429cd00120800425616d4080080747100010080065300cab0801208003590200f4805a0ddb980002080018d00ecbc804caffa640078089856900003c802a4cba9800780907c8009c08010510ee77081fe080082735bfa4814a03846003800801945058a608130080006b0fe3408014081a2eb0000f8804808026dd01fbf8800a043fbc00180800b03036624800e0800b150399f8802e080028701c13480c231b99800240805bf102518080280800517005d9080a40813d1d00042880040841e000aa22474c005aa7c0a8002801c2a8002408008e10dfa40800c08000c508002a102b369000c0800209013ef0801a0cc3d6f0000048084488cbc00b40804df90281cc8436,
  0x3ed78011c04b80000ba0488b400a28a97b80132080023b4f09948024095554000a08b524f000018801e422e7400600a2d8c001e0800e21001590800c0272e80032485794000a59c6400024400488030e09059c009408007cf06095480425689500012080127d00e964801a042c08000a08002413802bc80aa6c17b002620b6fac00fca0eb64004a089d3970000e080361800011149cfc8052081800d0000f0805c0f8578003a2e3bb4000e08001cd0227a880d00800f7f001db880421c716c001e081c693000a08802a0802b3d02754c800e29d66800640953100068080021d0800301015be1005a081eb23000124807205b2080078612d1802443f89100050080644f0049f083a8080059500dea0820a9a9714016217ef2800040800df302cd00800e080013d00ce24801c08037f3003a5c8030080478701080c801e,
  0xb9244026a45a1b80162a9b63c000c0800851336414803809273400180860eb70000bc806008c6eb300001480182c80ac005a06431800120800eb9008cec800c035c74002208006f700cca88006086135b0000cc80380815d490001cc803c08004cd16f2ec80360ccc3800a803467800100809cc10002b881bc019f2002fac8528400f008055070031d482d608a2a0001409edb8001808015d70021b8804e08003b900ed748084244e14000604d4b80048080738d0010d8806c08dcc0100005080a208bbebb000044800a080018d9f03d8806208284b7000dac805408003a1009194800a2bcf9800065da50c000801cd4400221098a8000808003d730e91880186c2ab8008213337400560b033800640813adb001a4081e208021c102ba8c815c0801eef00e5c480960800a751c3ec88264099af0004e01d72c003a0805db90183c08084,
  0x8000c708001b703616100580470100042080080502061c86aa1a9e58023831d4780030736068004408324e3000100802a38541400300827c9b0006dc800408085cd00372c803274cba0001e0831a390003048028dc08e4003c2793b400f608114610039f080360800fb31e9a14804e08016e5006018803208048790171ec801e0800aed5e22988004080078d00f0c0805a080c5410048fc802c03fcd400780802ab9001d5480180c10b4001c08001a300ea2480320750f8003c0800013173e00800401e7380078632cb801aa0802285021e9480442fb77401240802cad045024819808000bf08000e5041f7d026408012af00128480140800161235fdc807208a38250000208018080159700365080189e2180001cc24138000e0871bb100002c80040803c1f025bb48056080146b00fe7880060803a2b006c34802a01b2f8002408006cd002330804208024dd001b04801c0802f0b07fd34808003b59c00dc,
  0x804e3d006098801c6dfda0003c0804bb5004b488066ab0ad40006058e30000208704c001c22194c004e086af4b000138802c080107b011fe08070519480003c154728001e085796100018c8060579aa4002a1a5218001a0808d5f003814808e080003b062868800c057750003c083d5610003a8802608021b300b234848a090b7190000188410314a08001c0265200012081c17500072c8042080028d35a5888006098724000208017cb001d18802a022b4c00580800df3013c5c800601eb280018088f2a3000048802609cf7c00360824e710000708076080103d005fac801a186f7000541f2a28001622a1fc004a0810c67000158806a08005ab41ca84801e319d28002c0fae800028118470000c4c1058005408002ab04329080306fd3b00024080f3d7001788801e081e151001224800e0815e3b001790803a1b51fc000e,
  0x35ddfc00041965fc003224b56001b00802ea3006f40800a82134c0642080dc9d00031880080e1f28003c08078790003208082080005308003770bb135003e0802429035da0800c0802a6d0027c8801208d9d5d00001c801c09117c00500800abd003f5c809406d74c000e08072cd0008a8801008005954a551880240822f5d0007e080380801d870424f080fa8233a40066090949300003080080800923a1e820805e080d1bd00183c80ba0801fe10cd05080f2080a223007de480300fcbd4000401e8f400300ab8ac00b0080040f01a59c87e608036f70007588004080047f0065d080180800e59170220810a028e7c000a081b09d0002e8802408002a5007ad0800e019e64002407835c000a080015d080046901ed99001414e150001808000ad3b822080582e7310002409485af000018803c03027000380802cb7001340805808369b3000210802437fc68009208002e70740748180036b740006,
  0x672cc018c161bbc00180c519c01ec0a3281100000c800e080634f00cd70802a0800a6100265c812a0811f8026408009ad001e0081ce0800d2d0e21dc8078a14c540020090bc9500001c800608c09df000028809025b748004008008c301acb880023c8624003c02cca4001e08000ef01c250805a41666c001802e7a4001804ae1c006a040368005608001610ef2cc80120800b030021b88034080024162e17080c2080012504e8ec800a03da5800aa5fed1400280802821009b34800657f3780068a90f2808320801ef702da2c812c0800b8d27c71480980803fd300190c800419542c0054080006d046bfc800606f930001475c2a8000408007eb007740802a3bb254001408008bf002284802208000bf3f4e0080180800f0d02943080bc08e82eb000028800c08d64000604ea180000a08000c506c27c80660801d7b003a2080442422480006,
  0xc458040090080080f01289480666f5388000c117a8000446e273800de3570bc00ca3736680012081085f0028bc803c044f7c00022667080018025df8002a435ddc00463f3978005c046e40000a08009f5170d248044081643900071c81c208013c3040ba0807806fe500022028b0c001a03e4680018171d180078080283d00d5088036082d41900010c80b8119d8401d60801a0301477083fc0800a49002548802a0806b890002b48040c545ac001a08007d300b6b0809413e7980024a87860000c0894619000078800c0804f81002370806c1621c8006cae354000ba080e1b500051c8134107cec00060803a87004b5880a24aee94005e75a248001410000115a4390802877f3a00006086605900003c805cd6684c004e609a00007006012000b6ac6dd4004e080dd530020388136,
  0x4a71cc000a7b2fd0001a0c148c000a080a80500a0388050081ecc70012c88004080052900c7e08012086c22700003c80c0090c8400242e314c0042080475d002970805001fb70005801b360002404b018003208008330187b48016088518008408002e701188080b008005990085608018080dcdf0028d080340fd0f80030080226700b208804e0800161013d94858e04bcf00132640584000e0874a470001d080a6033bc4002a929370006206b8ac005208000e3097248801208003c700633c8006679c6800140d5830003a0801d23000d2c804866f27c001a08001d300be78800c08008690050c0806a02b434003208001cd026a5880480801e0b0020a880300800a39003038802808010e73353288014058be0007208081a700c4b4802a86c948006008da53300002880de080108500481480420594c801bc182bf0059e08004490bbb848018,
  0x80045d00bce8807208009490032f4842008008f500279c802c081012d005b1c807c83657400cc080028700b19c827e0bbb7000180802f05000860804c081b389000168802c16ac30005a081d6b7000c2c806a02f6e8000236542c00164f4a780042070404002a0803ebd0004e0810208056b100f564800233e188000c08005cf0fac40805e14de7c000208003d11a1d00801c08007eb4ddee880aaaab3ac010e0d7ab8076e08006ad00814c8016080085900d530801431d6f800062076ec002209f91800480802d6500eaa8805a0802849000d8c801809375c002408004b1827c1c8012b8b978007808ea0d7000018804e0805a8502a06c80260873a0000c080103f027da8802a08015c52861cc801e080eef10024288034080b98d000270801e3e79240062080009708000c7037511001c6179e8000226dd6c02c40801f0106e44c84606463740188348fac012c,
  0x801c4f060694852c08000e3c0ff0c815e080049d7d9c80801029df6000180802e570126908036323e2c0048081cd4d00030c80320800511378e308018080268104cbe080b2080201d144e4c801e08009e30ab600800608050c900117c80720802ed3001cb080380804229002b6080045de808000204c244008a08009c717ff80806c080416500390880943a938000e60803bcb0017b482b23d42f004f001d6700030080023b1c2ff0806620ec14001a0800e95002a70800a081efe50002ac80b008006fd0115c4803a05f5380008080033b860a388022082701300027c809008009ef0953348092026990006a08017092d5ba4801ed4f580001e04329c003e7400a8004e080aac900ae748004655254001408001f308002b301cf1d004e183be000a601dab40024082cbcf0007d480740800a8b167204805a080037308005d5005c310084617e1800b49605c000642db5c800080f69c80028,
  0x85327900002c801e08018f50a40c880a81489a8007208004c10088dc82da08000fb114690802c08410f90004e88082082a5770000cc801ed4b878003c08005650042c08018080336b0072908014097468004c08018d9006c90800e08023bf006e5480240802a55002fa480ae08022b7050bd0801209b12c000483a6cc00ea2c5530030603380402586d8d4400380b807ef00000480180f8954003008000c710a7ac803008014990020fc80ae0801c8b00d838808a0493f4003a08027c5046890800c2acc180054199e9000f00800c7780f130807416442801740a846000061bd5bc005a0265a0000c0800e3b011a08800a25a8140020080041900f93480c40805815001ca4807e0800c5f00f3f0806c0801567004a58804e0800071080085902ea7d00620802dc709843880880940080008376c88000a0f1ee4004408018b30118648066a2d790001c0c18180032,
  0x80022306978c80ae0c1cf80098037ad802fe0800cfb00da34808413514401a00e31bc0052446b50013e01ffbc005c0802a8906c0348018080fc010002148046036780003c0802467002c588014095f10f000020801208005950e60cc80e4261d6c00340803c1706761480f8045c04009a0de0d801265563bc002c0aef7c00765747e800c0027168010a02e264003c08005030f2ad480a00831a5700066c803e2cb550003c080585b022808804e084ecc50001dc8196080ce15000150817a4cfecc015e0828aa10000e08052030c6c0062067718001c0223800062084903300003480460809395008a30802c375598000a08018e50f8604807a081bacf0000b08018744560004808ed30100005080cc24dbf80064083c661000150805a24162c00ea080804b000a9880cc14f13001a0024890008810b2400026,
  0x80121d0011f4806808039eb0005bc8006080059f01d200804e3468bc004c1c9df40762080006708003fd0258d901da0a2c540096080146f35dbb880249edde0000609820f300000c8050086556f00005c803c346de4005a0886b330000988010080055191def88008080158f0072e8802a0804b43001964800c479b4c002e08063ef0042f0800e0801025008be4803c6f7c54001c05e614001e0858d39000078800e031b5c002408001010c01fc800a08000430566d0800e25124c004002c2ec00e6080317f006bc8831243170403760568380186109e2401440800337012dbc801a2129b0004608001671c104c802026dc64000c1e3fc40058039edc00080800e2f0b7fd480580af2fc003208005cb03c09880100800b03011598809204e91c002a080156b002f0080820a5660300000c800808093b5000d8480d20800eb905e358802a01e8bc004c0470c4003c,
  0x503c4008c08085fd001ba480240804c0d0006f480220802a550168c0804e27b9dc0032080032b005fc0808a5c0cec024603f86000be080540d00390c80085e3954003008003470800a670043dd004654f10800500800d850945388064081538b000840802a2439fc000208277d90005d880d0080233306a8d880260e3dbc0016080366b0004b0804e08475ff0002f483380800301015a8480d803c93402aa277a40013a9918c4008208b5180012080236306ddc4801e03ee98001e080634f00780c806052fd7c0054080380b00f06c803c08003ad4553dc805a08011050030a880bc0824b6b0000a080160db4ec00128a1fb000440802e250030c88084080efb3002e4080e808099910018f08006db93e4003e2e6378002808709970000788080177068002a05f974001208087470041e0802808006556eb4d0802c0203f8002808020a1003d08800c0bbdd0005a,
  0x800c9100585882f40811be1001240807c08005bf003078809208007bb016b4480ee1615f801520800161010bbc80128832800046053ba4002419d3940014080a85f0032fc805e1325e8014a8f358c0114083c0670001ec801a08003f11c4e18800a08085d50004748008080539f010a448042841510003633eb0c00044da9b4007a08107c300056880a008006f70b32f882720800115099a348336080793f0034d8801c03cf00002009a540000c0718780004080ef6300072080200801115038ea080222ba43c001243df5800d202a7d4006c0802029001af481164a6ab0000a080cc1900023480500800b3f007cb4809055bf1c00240807af9000214816c088406100005480c00510fc004a034448007c4cda900116078794001c0b9d3c008408004ff02cfc48012099cc000740805363000338833c080056505c360809408011f501042880ea,
  0x80e1250006cc802a08006b9979ba880bc0801f9700e560805401fee800c405541000c82e4d2001803b82e0002e7c5e3400360800fd10019988018025e48009008000ef037a8881a0288ec80048080112d036ad880b84a4588008a0568d400ba0820831001740804a081d3110005bc807814d3ec000a08000fb0208088002ca1a14006a0802359013dd0804ed4b7f4006608003cb017778806806e638006a080147100407482120800761002da082be027904000608040bd0040b880d60a4004003e08332330000d0807805da000058080151100813081524ad1ac0070838584005a03bd480006080047f00a5248054083848b0004d480480696240026047b48009c0800709009950802a0801de1004f2480a20804541001b68803c0b764000340454c8002435f070006e07637c001c146ebc0018488cdc0092,
  0x803821006588805607693400060802eb10ac7908012080159705b594802e0209d0007208006c5015d2c8092a52108005408966a70000208052080a6990007ec800638883000c816cf600034522fa800d20805e0d017f4c8074080299b004694805a03ae38000602aeec009c07770401300800a61010ecc80900800359014de482b40800b89081cf48072080dfd500440880ae085a529000184816203c9e80012080269f0bc05c800a08282eb0000f080f80878b6b00002080160802069001be4801e0803ad50039a8800c0801e71096720802a08015b5002e44807e08000bf51e73081b80800a9f32d8e080a2028994002e0803db50006c0805a080071f27d68c804201d11800e699a75c002409bedbb0000148058097e2fd00000c807a026890017208018c7006f54805c03908c022e5aabb802100800089080024b0252590018032248001e080663b004a2c80160e2aa000b4027a680006,
  0x4c111c00760800dd30019e080f80a325000ea0804f91000e84804232bd38001e080084103c53c803408015f71231ec800608240970001c8802401a76000aa080f0d90002a480be0fad100260080021d4310b083e808054fd000600807808091d90004508060080035f0250b08032c19e34000c08005d116baac8028080079d006dec80020802c8705408080e208083d7000534801e08038e300108080a408004e100d058806405e3b000c02d6b70003c08014e300616880360f77ac003209c898002a0802c8105af14804e081f16f000c3880422314ac005e08007b501bd0880ae0800d5500978c807a0de6f8001e082cba300067480060c0ee00040080010f0860a080c20ae9640006da24f0003627080c00f0080033b005cec806a0800c6d010230829a0810da700038482fc08042c50177ec80580800107042654801408027d1000cf4809c080a4e1001f0c802e08002090381d880366d6b0c0072,
  0x80fc790002cc80580809f9500030c8032083945b0001b8806c083555d0000e08042080f4ed00686c8046176c100012080015b0d503c800c042da4001a08001bb01bda0805a1c258c001c08000df4ff0a4808c080375d00054480240ba9a400243dad74001e1cbfb0005e080135d00500480120801c130280b0809808001b70bc60080d80867adb000050801e07759c000c08199070006c480240a1434002208143e1000db0814c0801ec702dc888100089846b00007880720dbe6400da08035bd07894084300801f91056ca08050c91f40001c08002cf080038f028db900260d811c001cb06b8c00541e716400b00807d9f000a9c804808018b900e4348082080047f00ab1881200801cb701756880360800f471a2b6c800804c57c000cd56c4c000608058ff00f3c88004080003d080004749800100bc081f75d00039880780aecb800642854b0009608909ef00003c80f208a06af00004080de080cc23000de4803c,
  0x13867802be0800b2302cf34805a080143b3ad358830c080006b080008311d39101c2d3455c00e0026e2400241e67cc000a080010708002cf072b71004463c778006c03fd900012080ef2f0003f4800a080074b01144880200802e37005578804e080652f000904801008096cb004c74805a080004307ccc88042081d59f0000b4800eae1a08001e08480290000a4805a0814651000158804c0801297053700800c1b94980098080a8370005a8801002adc8002a0815e9f0000fc8212081e3ad000f2080d8059530001601a1e4000c0800e0900a254802402ffc4003e0802cad02186880900f78e8001280d5fc004808124750001b480ee01f72800960440f400a810000137f95cc80783cd7640012080006508000c1141af9001a04cb74000402ba7c002c4e1444007e080294700d798858808f6980298080348b00c7688006080070900294c801a02ff08001e0802287003f5c8048,
  0x800115080044f021341003a080071302fa248018083b741000054807e080061f01a6a080600dcda000080800a6f02b6308030028ff0004813622000281b5eb0003e080072700ab4c80b2080094f214a10803e0d39e40004053bd4004a05e058005a30a8bc01b00800ceb0011ec80d8019eec06a626c8f8000208001a373286c800414d8ac000e08003ad01a620801e0810d8900187c803c0801bd1000ea4802e149250000e07351c000a080013900fae0801207a79c00900829daf0001d4801e119ca0001e083af2d00005480aa0807f31002e30806cb9b708001c080009d017700802c08017e900dee880120939d4002808012df13b3cc8026080013d0ee2c88048141bd8001e6b6fec0012080637f01551880040803d9d00369080300801c730cf150801e0f8a54008018130c00040801c09006a1480180fedb4004a083350f000698801204c1e40106,
  0x1b3a800960800cb3304c4480440848859000254806c81b8fc00642d52bc000c0800251464ab4802608015830d9df080dc15aab80206a9097c000608007092150008004d97fe8001e080b8b700027c803e0305c00004251c88006c0808eeb00e5208114080f69b002e38827264b3f400c606cd28008a10516c010e08004930b015880e40225d00066840e2c0004080067f080e2c80780e29ec00c607d58000120800ef911dce4800e070840000a749004004208000a3126768804e16ee0400860800d4f001d00806408000c57714c8807408030bf00517080462f69c4039817179c04c695b488005408006a10c3ea080320812b6b003524800403c2f40002080020b00e8d080180800c911b52c0803608002a1080035500d4d5001608009eb1141f880980901a8007e54034c000c655324009013648400041c665c003e,
  0x348614021403a5fc002c161c54003a62cca0001208a71b500003c808615f910000a067f44004a09ab8800641f140000500801da70374e080240837d810007e8806cbe00c0000c080207d005768808808010e70016f880500e14d800341161f00006034f1400981d009c000a02ea40018608005db0ea72c8564080b8190006cc801408019930008fc801e028118001c0801517054d50808c08024f5001208805e08003d10711b48060080024b14b38c82220852bdd0000a880500802e19005888801e0802ab9094b1c801e08000f15feea0800a7f72440026399800002408013bb192c28800a5bd184001408324df00014c80360b47f0004204f4ec00340805c0f0070bc80080399ec007208174eb000bb0803a08000d3080010f02475d00b4080085d00738c80fe02e14801442be83001f8083d2fb000160802e25e354004808161d70009248036,
  0x327ec001208000a3058c00801808693e50000b0802808000c502fe80800e0800a990277dc802809d71c002a08003130800359007441002c084392d000038803008006075dc8f8804e080010f0406dc813001da54005a0808dd30080888086080076da2a6c480909f70ac002801a94c03a40c94cc00180803497000ff48016b7bda8003c08003b9b80ec0c07211712c004e08000971fd340801403d8c800100802ccb003b58802c080059f1eade0805a08001af208acc812008001335174bc82dc08004e105fcec803c30eb5400b208001a305629880300801f0d014c28801805d468000208015c10103fc800a067770005408073e5013338804a07eefc001e4559d8001e0804739041ad480481b5e6400f608000e903dcc0803a0b31cc0090312ce40024080005902fed480e01acc5402da080243d0350d08026084768d0002448016081252100046880060e067c001e100003d192090824e,
  0xbb1ac002c080018d00d40c80220800c8901b67880480800301550a28812008006df00e2f88090060e8803e6080374500eefc80040800c7740a4cc800808004930397ac80660c3ad8000a081e769000234805a0800e750d251080320801a6b004dcc8010113514003c0664a404461e7118004001c96800200800acf3310a8805e03f984004a6bc468002208010030040bc809208000bf08000ef328b7100100802fdb00e13080320804b4900fe8c80240c65d400521a91c0001e080026503e7e480080801ead00c8b48004167874009c08013450192e4803e081685b001e38802e13de8c006009f9cc01807e68f4036c0b468400121db560000608003d71994f4807e021768002608037f705d26c803008008ad00b05480780800d8d0025e48030974da400041040ac005c0213dc00a015614400560800a573c6ef080b8025b00035c0a1a880012,
  0x6da600012080741b014d748060559414007e08103cd000640826ab968ac0208076be4023abe82580192083f5bd00003c808447c70c000801d9d4001e08070ff00c2b0801208dcf2500005c803425029c00c208ebf63000020803a0800da3078c5482105d125400120806d250008888014725000000a028f2c000274de98001819e688002ed08fcc006e1d03800012080dc0d000224802e0800aa9016e00802c0888d5f000098806608dda1f00001480120499e8007e080082101618c805e081458d000900811c08244210000b884a208022730056dc82ae08102f500041880049932a0000c0804b1301abf8806813c408004e080047f0067dc804e89f800004e0803d9d00a72480248b7924001c0aad9c003c0837a09000084801a12746800b4249130001e082f06900011c800a08087c5002880800c325cf8003c0c61b0001e,
  0x100003555ed808054af4868007208081a700186c82e8126174005a080035936bb508024080041925bee8800208007738fd3ec801c09552c006808010c900c52485160801541024350801c0801c09000f48806e087316b00005c80ba041648019208d98c001208007cd8d07608004080163d0011e8806cd634400002080198100a6c4804e08028ed000820803a0adc04000c1ccd34002c061574002e3b89e000540944701000018806e096af4000a080cf190003a8801e08097eb00104480300800d4f37acac808421b10c004208000e508001070c8821024208026dd0054a481d208002cf02c028821258014401a2060930014a081d29700132c8050080017502814480100800239045744800ed789a0002a080398b00b81c807808020b900f4f4806408022910baf3c809065a17400420802149026730800e08016ed0025b4807c0808b930001bc800802f5e4001c043e84001e0800101011088805c,
  0x21a98000c060240007e08064930205748006406ba800080ad518000a0802fd10a3a4c8024080534100d044803250b178009c0803ebd000850801208008150321c481680a0db400420a15441000008802408004930a8fb0806a178eb4006208166a5002a28804c0801ee3000e40801a080050902614c80fa080010d0e7f188054245af000c20800a750c946c804c0a66d402400803d7b04a5ec808a080006d150240839008017b30032a080866661dc001c08001198acef480021fcd98000a9b6dcc004e080612d00055880503057b8001208007274e436480540c306190000048030048efc004c39fbf400360801eef000c1880320ba75402140a75fb700000c835c0c8c3bf000004801008000c707fecc806e0816ceb000208806c0802acd000940800604a234006008053e9003ebc802a02306000281aebf0001a92c27c000608344750002b0802408001cd0096288064,
  0xc5d18006e742fe404e6080074f06afd08108080c56f0089208046080393d011604800c1b506400240b8524005cb19fdc007851b20c00e42f6b24002808003a1087dd48152080179500cb50804208019450c9d948022021fd800320a9684002e8a8a780044080007f2d73c0800a4a63c4009c33168c00562108a800b20ace43b00000c8048c0d4ac001e08057d300073880e42129d0051208038dd0010f480641a205c0036080383500d3f8805a080610f0007a480120800b8903a32080567a6cbc00720801f0f003bf0801e08024cb003cc4800a051240004408009a903ae58802ad6f444006c414a9c000c07343c00427481b0001e080e46d0001e4808889b9d400360ea8e80020814c28001c08010c908acc080060800757004c8c8012239c1000b008003fd669b90801e210f64004208100fd002090840c,
  0x532808046e04c9840006080230b002500804801b8f0000c081d00f001b98801006a548006008013f9004b48801a4140ec00460480a8003c0800509160440802a0804a8f0154d4803e080bef3007c30801e08017d5005534800a0802fcf0927608012080008908001a30482ad0080c5092c006c14395c00060800347007408807e08002dd05ee5c805e0806fbf0002a0801a0802bf900053c8016080159b062d0080260b94c400120800ceb149890802a0324ec00760e29b0003606777c003223ae8000c60828bfd00049c80dc01b0e400fe08031390007c081c20ec0bc0190081387300318c804a0800641105c3880de055ba401360804df9021de0814a080008902f5bcc008731e24004607e1b0004a494ec40076084039f0000f08012cedb34004a035158007e0801c3d04ce7c801e0886cab000040800629e91c00640880ec00125a27780138,
  0xb9960014e8f82cc014432facc002a024d38004e7abc2c000c08008f9003084800208075fb008ef080841141e80006d95ddc007608029110180f0800e080064100757c804608b34410000488002045b0c002208005f331e9c0802a080497303519c800e0816a81001370803044a8f000a2096f5c000608376610000a08034080008b027648803883027802da4ff56c01c40806c55001e6481920809af300e5e882c203bacc00ae080076129f538800206b824002e08002e79fd78880020848a750002cc803c3d0cf40006080a4f3009b2080400cf5a0006608007f711c76c802608008e942f6e8800a0814d7900015c80ba05ca00002c0803aa50019a880280804e8b0072188030080a5f700d9f8802c25dda0007e01ba1c002803e10c000e08abf2f0000b8803a08ca54001e0800eb90adbc8808a244bcc00a208065a101b1b0851c08015410ae3a88008,
  0x80008b08000c704c415008a09f620001e080183b0032a48004349b9c0042074da800180805f6300286880e4080775900aaa0802c160df80094080089b7635608002080d03300111480040e04cc002408e8e40038080071f00c544801cc1c82400020801af3004ba080d0cf36c0002428231800ec0800335080051b00686103d2080154100541c84c60808939002fd08036080493d000a4480120473a00008080006d02ee5080660806e450007ac80102f9fc4000c080243d007044803e0805683005e9080480547c00006a3d20c001c47487c003608048b901af708008080175d16120080ee0311c4000e08147910007b8800a0822e65000894803c13aa5400aa18d538004e0f3c8c000a080c1e10007f8800c096c6000200800a9300422080100800557002d008014081052f000488805a0800125019514819802492c02a4081c9330001ec82401b25ec008c058354005a,
  0x8031db0293d0800e117194001232dc50002a04393400520884b8000e346b1c003608571c3000130803008351e5000550806c0c3a8800280803ec500f13880ae0801bf700e514802a1dd528001808137d500049880188823a803de29292c01160801ec10cb11080a0020c10000808022db02c660806008007cf05dbe0801e0d8fbc006c08168890005cc8058c8a8ac013a020608005a0d234c00909f4b5c000a7e768000600800a7b0342c0801a15a5a4005403bf0c004608012af00148880801f8118001c097c2000bc0800fe91c9018802220c8a4000c09fa5c006c083052d0000cc802608186970001b88048338288004204a1bc04c8081a6090001248280032f34002608004a9259f188004085e40300027080363dc6a40006080fe63004158803008013910139c8809c08021a10085e0803c080c1e7009be8807a,
  0x847d6b0001cc817420a76401324f6688000a08008cb00240c81042f933c000a080020b02ea588032120d0c01bc0b5b4c001c0800959008b74803c4e8b44002a080384b01bfd8801a085597b00002c800408002a5414384803c04d73c015e3a60180070086907100004884ac0800815079180804005b20000680a8b5000f63e819c001c3d5d5c00060800be10c8700801ea5351c001e0d0c98000c100002f2240708032080122b1e79cc8066080073705e840802408002ef00e698803c0801a8903058080ca40eda4001208028f70006a88006c93594008002647c001e080e3c9004a808046082642300027c8020080041b0b8994818a08008bd0c2fa0830e0cbda4008291668000181999b000c6a149e4003004680c011008527c00be08003b30bf898814019fb0800460800d690a5aa481a4080031d072da480380802e190986cc800a,
  0xa0b744005a08004a936682880080800b5d37ee488048081f5dd0000b880700800e4b147e888042080116f0031ec8030080004f08f814801e080122b01918880147a8a90006408000b3080011b294e2900540800101047b20808c0815197000268805208016e106b49c804409f2bc0012081ed190001188052033ffc002411615400f608034af0007e0805a080075102b7ac8036080c313003cc081f408007f70ed7e880b808010a301c12882102984e800620ff32c001e511258004202e74400121068e000dc298068005c08030230032b0804227559c001e080033d00b630800a39d3d400c2080250703fec880dc0800af102682081e00800ed1004fe0808608002d70129c48052081ca3b0002d0822a0d288c002404f984003a06c5a0000e080112700eaf48042292a00001608b0ec002c3351f400cc05b60c0028027c8400aedb43f8003c08000a302cf40809e,
  0x176188005a072d8400300830a4023e080abd700880880d2295e9c00ce08029ab0ad2788036080397900092c82f4080007f1d48548084080016f05fa348028080511100177c801e4d4ed0005a08256b70003e480620800e350132b8801602532c001e1be850008a080050901494c8086080015d080063d00ee310012080022d72038c801608000e92c070080ce7254d400520800c4102f340803280d39400662a72d000041344d8002a0878f9700003c80123a4eb00074023c78004c0814aad00087080b4080345500232881440818b350015608140953ce0051c097588013862b408003a1a16240050cd4914001671e9380012057c5400260804945000cf88034962d60008008003b94d27e080940803be3007668800c197ee0001e088d83900012c80320800eef15a1808058202ef00002798d1c003a01cc0800d808003fd020dd8804e,
  0x8004fd0159ec8004080a4270053048006334ab800245232000080db2500021c051de80148080013309c6a8804e08000c501308c802003a00c00d002697c004804185c037208001f7221778808a08015250016bc80fc0ed294013403aa84007003d884005c1d939c000a710298000e5f4c8c0010080041b00dd1c800e082b6e1000170803408000131d6a78802c08000ef08006a301a6f100180801223004ea080a659637c00080c09e4700000481203389d4014e0320b80050cd3058020440b500000a080010d3d73f483683996ac004e01dd800004077d18003608000350875f4804a03c6c8004c0800dd548c4e08018082b72100033080663fca5c00060802849001428808c0959c000b8432f30015c080051512c4c8801a080025f00a004800608034bb045578800a08004a9005cac8078086ee8500009c801408207cd0000748012,
  0x381ef8001636ca5c0026080017b10de0080060804d83000acc806403a164016e08000c7015990819e138aec00020f57d000180252a000105b91400050080011901ac208030080ab730027408042084ee3b00004480e2407bf800e608010fd01291c8028080026b080069d00b7850050080028700d4bc802808009fd022164801408003f1783124800a903f3000260800df301568c80e2080adf9008ee0817a08005290896f482f40800827cf9bac8014081d3510000a4801e1038a000400800a31001ce0801a51c16c007808003e5320cfc8022121d2800243eb23000d20ffa5c003803931c006c0808f9f00e8fc816e08009a9003118816001dcb8002030ff28000a1260b4002408229c006e0ac2d0008408000a30160588016080f121001a4c809e01ff400108080b6290005b0809606d52c002417d0a4001c0ef424000c14e1dc0008,
  0x1139ac0006080011b190668801849baf8006c0801a6b027f0080743bcdb8016204b91404de08d089b000018802a0804fa900030c809e16958800bebb1874001a080689f0209c8802801ac8800800819b8f0018288096d02ebc00760e8cb000440809f370005688040391578001e8784cc0008080050b04621c803c08000fb2816e480181fdb0c000a081d13d0008a0801e0800551009c3c80e605dc580022034d1c00362368c8005008042d300648880580807c1b003138805a07b9e40020be73bc01540831cf700059480480832d7d0003e480c805c854004ca82064020608028c10008c88100080040702db88806c0355e004ac080016f036c28800c1008b000b408005d110ec588004080059500b3408038224cf0000a0800065080013d1103dd003e08001b73c7c40802408003cb006f588022080050921db84804e0802f290623b8809802b8e80078,
  0xa4abd700000880c408361150001e08206242a1c00de4e2618006608024d900f1b482a6080060d0319c0803a08e8cc001e0801c090b9130802a08003f501c2b480a202428800d8080007f08001cf08515900cc5295300056023a7400040b820c01343d8c2c0036082dd910002d880582ff778005c08037df0058408012022184003408002391907ac806801f36c006408462650000cc802408009e30075cc806e0801949001348801c08002a1080043f007d41004e080103f0143ac80b612cb7805e20800e7500e24c80a6085de80054080016700df8080240801c551ae09880060801609103ca4803208003ad03752880820806983004d94808608002410637e880d80812f8f0002f8802208000ef10c644805008128a5000344801008086b700468c801e5e85580002085689d000044803a36123000a201d24400206db75400060802195050140805808050b7003090801a02282c005a08057a1005728800a,
  0x551ac00ae46f6200002080006708eeec803608003350331f080d2080928700077c80ae032ef001680400a00034059a18003c080003b2279408050087d2eb000020804608091c900bd0c80123805b0003e080041901ceec800415fa1400840800f4f2f7f9c805407b03c002693775000ca950094006e0801999000b8080ee08006cd02031c80201b044c004e1dac8800103b6418000c0806d73011a308072080098911f694801e085cef1000030805018a370003a080007108000950222b5009808023950b464c8130452c04010a08000670810f880400802405000ee880240fddd00030080041927fd50822e080025103db6c801e080189b000ac88002082d3cb000074800c08017b904f444801c09436d100000c80fc6907d4008c17dd64015c0806efb010b04800a1c56a8000c0801aa7006c908012082b5830002f4806edb7510001612e844006208c3a8b000040800c,
  0x800e6b01337481681e66b4002c080185500ea8c80d808004a903bdd4815608017f50012e8811812e05800206109e8004608003b900bea4800608001b70083d0800608048f700072c80e04e6cac00600a475c000a0e6b50006c23ddc8005c08191150001608136080025908003f5013be5029a08000ef06ea0080f2a85914004e0d4a80003601f7b4003a0800da37afe2081a44e0df8015c080072700ee2080180811a79002730804a39f1e40042082313d000878801e0809e6f003e3c803c080013d00d84c8118c6d47c00ec080023b020fe4809608d7711000050801c0811ce9000318800e93e12c00240fe4bc000a0e0340000e1329c40052080008b0800175049801003c080fe5f000558800e11404402d60989c002f418a6280190a039f8000e6c46c4003a08004d5003c488008080010d013da88018080035b006268801c1b3510006008138b3000bd0805a,
  0x80328d0022ec801208029650122108054080191b076008807a0800eb9002d94801c08038410007ec8066150e70000613778401e203b680000c0939c800b8d97418003602f8a4001e373b30003e059824000a08002e304f14080ba080058f546384c24e6fed700012769d54000ab80188005c052940005491cfb8001c0800359328560802a08005ab080079d003a1500d80357b4003008181a90001148006080014b04f1108038080b443001400801c080016701b4f8806e08bb11d00004c816c01c77c007a08058b500946082e8081317b003bf081fe5a199c002808056750039b4801808044bd00303c8030080017509be74803e66bdc8006408013af05bf50803e0c17691000004806c08000472321b48052080011b0c03d880720393e4010a08350450002c080f0080d88f00022080b2727fbc003c040cbc003054f024001e1c0728003c08002a132e0b0808a,
  0x84d65d0002ac8260050bb4000c081190500086c8012021680011a0aa63c00040821ecf000864802c08000b508001011acefd008a080003b081268801e0800fb33aa3cc804e496f00006008d43ab00004080407ea740002a8091840012080150b004938814a17dfb4003c03561c00e608003c70cc55081f0080029521d9b0805a080006d1e63b481040800515006fc4801c4bf984003c080127d01113c806078f4d40092080003b0e3b40801203ef24006612c97000120801c8b06042480b408004a319ecac80c60988abb000028821c080991700050081fe0803cb5007c4c803408f3e1d000054801208020ab0038b8801840d92800300aae68004208002e70610ec802a0822a5d000ff080c00833e5d00009080300b6c1000026dc90c0012080e401000898801808132cb0006f880f68ee3ec024c080025969365c81086f2b3c01bab9adb001a0080011901eb90805401f118006a,
  0x806ac90011dc80240800f434b8ed480440801931001e74804803b7bc00241446640034080154100324c802a0213d800320803b210296d4800a41ead0001208170d50008f4804408002f526332480463e32f80080055318007e19856c00fa0800133080092500c409002408041350005a0805008008c3005b40805408004eb03b0a880180eae38023432e70004560801ca50062cc801608015292e8048806006df3800724f9d64000808001f33fffa4801c080048b0b511c802c0807c730001dc80c40800a6749fd048002080f2ff001cd8802e08017e900237c802008006c506190481907ea914000808017e1001844802808011a50028ec80180822ce7000d8c80b023a73c00280804b0b0003b4803c08116290001bc8054080183708e2cc801a062ff800046363000030081c735001860801415c868006417ccd000840812b6b000768803c08001bb01665081a408100c1003a68808a080e557000d5c82ac,
  0x8002b304bed880841ee200003008a10710000a080fc0800ad990d948824605bfac003a0800d79002a4880480a13b8001a08034ff0011bc8040081dc5f0004bc80420802327015ae0804e080134f00105c81e27a0f80014230fa1401f20802807011508800e08001075d9664801c08001af9113f480500800a57053144801c08e2240026031ea001f608002816f8e5c80e6080015b0b3d588052188c7c0116080018d08002cf02f64900780801cf91000b8805e0278ac00cc1f0c2c002a10000170800053602e81002c0a07be900000880120800b1134310c801c01a2d40008080207d0ec3e480b401a83c00040800b031bfa8c80c830211c002e3217e0000e12538c002a3fa1500004080004f099078803c08105bb000330800e301edc022208001c10c8b30834008018c70121b080180c8d60001881bb50002a04aed4008a0803275004248806801a25802fe8de73c0168,
  0x25b32c004008860e9000054813e0642c000080831ce700005080180800397032f808022080139d05883c80420804c67013d28807e200d3c001e05118000482990100042080770301527c8056080082908a040803a0800293029eec80d808001390800239015e4d000c0800107029694806864aaa4003c0808411008824802406ae1400e49fa39c00cc08018df08f93c804e0804fdb00174880e80800125cea64884620806a6900276c800e08005990576f880040800209016d4080207a7700001e0dc5d4001ca3707c0038080010f080013d033c05004c047d84022e0803d03044b9880de08001f724906c80501fe95c00300800a7b0c55dc80480b8084002408052a5019e74808a1f4080000613c67c00d608091bd00d608805408080ad00042080061ff7640060025e24004a0800061080007146e8c10006022ef400dc1f985400560800925af0c3080480800d8d002a40806a080597500063c80f2,
  0x853ef700005880160800233309984806808060e90002fc802208021b3001728801224fc84006608adf8004e080042700af8c801208012bf066048801a02360c00429308f0000408172450003a880240c9720001208007cd00303c80600fbd3c0012080edd900019880c8080142f003f58802a08027550006d480222ea730043808016cf0024c080900265e000606f1920001a0800fd900946c816e1036f0017461c078023a070b4c001608002390da1488038088cff3000118801808011c50051e88010080074598aa08800808097510004788018053be800289cd9f80042080010f08001a302e6d5002a080032b032be0802008015490134e083de0802d43019c8480640801e3d11d51c80746282f400dc080e23d00129c800203fa48000408000f1080037104125100180823fd1000a80802a2d39e40068146ef4002803498c0018027edc0084319e6c00189ff33c0074,
  0xb96e400a00825b370000e4801e0837f3d000060802c08006bb04dea8801e085a8050000ec802459e9b403880812d61000b3480ec5662f40064056844001a08000e90800125022e210028381030007a0d2e4400664eba5000181b4ba000100802359001c8080920800a93002bfc801e0810751001ae08012081352f000cdc81ae0830ce500042080860800dbd00127c8034be7acc00060800053083d6080500aa780008a08012af005054805a08004c70076b8801008000494c561880060800779b09f648048082d91d000084803e02d38000240800bdd777dd8815c346d8000400ef700002608000f11d98f4808a09313e900002083240802a8300978883e4080015163a9d08016080630500120c802a08003df011f7080060803f590123e4803e30b2180046080049d00c1d4803e6ab68001e614abe400180804067002ca48010098f68f00000c802a1d97f0001e059b8c000c1838040032,
  0x801fd3000744813e0806a4b0055208036080432500843c80121079d00018d6b4e0000e0800f7f10f99480b40800f31003a64801e1c9ae00034080045d010158804e0800f5b054b4c80483e1da4002617c480001003c72000320a151c002e084fbc10001e080780814c650004b080f0113eb0002c080006bc0f03880761545840014080179f003964800c083a27f0000f480240867655000244804e020fc8001608032a7009f9c80de080004908001251bdf8100081002700064080011b00d548808008004eb0d7a0880b823d7f802c4080422f038130802c02c10800720a98a4003608000a703d5f880dc56313000a20d0ecc01d408003d103bab4824c081d2850002948026062d8000060800805005cfc801008002659536ac802076388c001008017f3001a648006080111500c9a880380800071042158801e3e240c0058b0b1c4000208157030022d8800c0928b7f000010802a,
  0x807e610098e08012080c5950098bc80b408297a100008c800a01a7c0000208a756900007c80060801867004d50804c0810a830008288072080a931000fcc80020803c97003f70802a13f96400460aa610003e080387d00b69c80ae033b6801aa217754032408209c04b0022d84002847f5740054080181d002d0c80066b2608000608055e7007af48024cb9814001203c600000e0806ffd00c2cc80462b366800021c507c0088080068327009c802c24157c003cbab4bc00220801b05000c90807e080025f37bcb480180807f87014754807a08016f900ce90800c081131d000508801e081034f0001c480581edaac002003e8cc0088080b04b000534800c080041b04167c80180ab3840006029fb800080800d8708756880360d0a2c0028080028d497e1481b8080031d0583ac80880805b970151ec857e080434f0011e080302726c0006c081d4e90002088046,
  0x1e35dc003204b3580036821f3c001e08102230031008006080c1db0028ac80de0600680030080004f0d4cc881bc08000bf0b10e082e208020650028b483109b00f4006015fcfc014c0806fb5004d0c80640807685000ef4802403804c000c08003b3080052f00666d000caafcc4001e1d93e80002080c9af000a0c800608037070005c880120803e29004384800c080541100701c800403b12400ae18abd8000204d65c0054080397d0286248208080158f20ace48252584718000e23fe040006080247f00aab0803c0800ffb444598808201f9d4000e08009d900450880420481f40136083705b000468849e0801cc90029f4804a080dd170006c8802e08001150176c480020804c070056488024140630000c01ef2800160800fad04aae4803001c0d400149ac84c000c08692a100010c804e08043c700cdf08022080094d00c9fc8012704b38000c0808c890053108008,
  0x82f89300005c812a0b6aa800e408023d5000ea080fc1c4e6801400800b9b0952b8814207dbd401e8b09924006c08045c700169c8028088ac4300014480a4891ed400be088ec130000a880428490b4002a1b0030005a08a824d00003c8050096a06f000014801e080080f86df80801208049d30007848016080900700087080080639a00004080091d1a5e18801408086f5011cf0804e08036ad00715c8102080a759004850809c0800233080026b00cab9021a0801223019b9c80f60800cc7010a8883360803805000b7c801e9e90d0002c082c2df0001e880540805e130037d080360829d0700072480120800269080036d0079410202059b2c015c080007104aff480500800095097214801c080006b02ee3c802c0800ae522988c800608029e9024388800c0809f9100ae70804627906c001e336f48000808daa7d000028800c6aa3c00034ceda9800549870300014082db230001e8801e0803d370023fc80040204b4009c,
  0x8003fd08006790061c90054081f90d000150805608021af0009a4813208000a3141d60808408039eb064b28801c08033cb00e6a0800c06d848003037354800260806df70006c4802a0803bf50052a8803408003d10098a0807e032bec00380808365000c14813604b13803200804d5100bd988024080002b08000670fb901003c080048b092b58803a08006470178bc80660207d8004e07f2fc0060080302300746480240b241c004a080c6cd0019d080b808000e508001af013261400e06163c0082096d80010e0621e4002405bfbc028e0800bcb00bd00806e07d0fc00243b09e4002224d2a8001a0801ead00228480ac0800029242a0c80261c97c001420d544400a4080011b0215cc816604f9c8002a0da244000e080078d7f56c8800c08012af1b5260805a08007ed12da54805a08007bb6ca3b880764bbe44000208003a1003e08800c080db17003350801008003cb866e508056027c1c01d4,
  0x383d3000300801ddb0062d0803e080008908001010d45e5009a08280f9000060801a1f741c000a0800043068088801e080289f06813c800c08013eb002304802a236bb000ec9cf298004e0d8c7c02220d7af802620b88b4009e082c971000bc88010022848000c0801529001e0080900e90a00012081fd6b0001bc80381d47ac00880800eb901260c80b008027d1002b348082080524b01c638802a08006851c404c8320087c7e10000a4802404f7ec00b401eddc001608001753c57a880261323f40024080585d0123bc802e080608501a0b8801205f97c008c031da4005e9b538000e40800191008ef88284081ac5d0000b0815c080875b000338800a080083f054474803005beb4006c0822b4f00078c80420805eb70058c8802c08049e70015b0813208207fd0001c48046525f6000260b4854001c08039790005648062080032b4facf88250039468005c0d18400034,
  0x80348b00297c800205f420003c027e08001605f73c00920806731017408805208007c30113f4811a08002953d05c080560800d8d027fc4805408034e1010aec803001a63c002e90f4500014d387e80004080000308005296c00010042267f0c006003003c00923806a8047e08003cb09aa4c815208130690002688250080116f037398803e080416500dea48010080022d080075100c39d002008025bd01a4dc800408001150800257021a2d00c813e7f4004c2343e401380800641233f04800639da100032056f84006a30e0b8000e0965ec004c0bec14001478f4b40030080040f070edc801e3aca200030080738d000640805208002d70688ec806208029ed007cd880040802b3f000bd08044161eb8002e01e0540140081182700013481fe08026ad0018d0849e1ae85c01246aa54400c808021f5030e2480341f3914000806a6c400240559e40016,
  0x8075b50005e480180802b97003284809403960c0068b37b24044808001b76f8c7c80025e2970000a080842500c3e48134080adc30026d4802208ac65500009082540810b7d00011881980800a610bbd08803c01b9a0006a08009fd014fac80061f9140000c08005c9754b18802a10bccc0032c4dff00004080033b707c2880b408000c1026100800608000b3080022d017695003606cd98000608559c700006c801e0b4540002408e551d000078801808003351449d88038080050b023fc8802a3f8614004e08019b1092798803a080031d14cfdc805608002b31fa5d885940803c0d0689e0801c080263b032a7880181800029086a18801208002dd0086dc803c08003770a5f9c800840d29c000408013f3053544807e0863580098910fa800600808e2500eb8880280801d09006738802a0e6ba4000e1c65e80004080146b33af508090359bb0001a136e5c003608147bf000d90822c08000c5167ec8802a,
  0x516d4004ccdf4f4011c0e8e5c0256080004908002ab1e933102ee08077e100369c800c08001af03f15c8044675e44006c0ca3fc0024080063d2ca85c808201b39000d26152ac001408009c739622c800a28f9500008299740003008007db00b4a08030290d80007c0800d1f51a7b88008081aac5000668804e0848ba500004c81140525a4005808026cb06eb448128080114701ffdc81060f2c8800200803ebd0133288118080004f12b92881e862e8c801f20800cc700dcac804608015c50050e8805c080268f08354081a808003551f101080900cdfb0000c08001f70080e8801e0b771400ea0800f295820a880780804f190004c8800e297f6400247618cc0030080ad650003bc800606c9c8000a153bc4007a0801edd0ed3a0803a040134001a08004457f9a38802e7b92c40026080358d000830800c080004f131398805a08009890cbf848028027b640044,
  0x807614004c080300d0370bc802c080020b0619c4802ec91e30005008001cf6170f080302e07900046822c5400140803437067bf480ee08012d10fbf4080300c0ba0001a0d003c0072663628002208001a50d452c805a08181b10015308056083019f00013c8022080015b08002830509a1005606a49c00100811da1000ad4802608001fd0800239012a890240080083f033ae881f80721d80330598e0801c88c6d5800100800acf10f158803c0808bbb0046508044080125303e5b880e21d19cc00240807969002ea4801e080002908000350a4881408a080ded10002348002080008b080017b07dbb90028080160f0017e880202248780030080040f004b28800a08349bb00021c800c05781c002a01de6800120782c4009608000bf08002a101ff39004806de78001a4beeac005801fe6c00360809497000e28801a0e36cc0028d05eac006008001cf007d1c807e0813c790034f8815609708c00c8,
  0x4b6b400240800035080032b0ad8ed001e08077210006d881d6244f6c05d608016af000e50804e42c14c002a0801db700a8e0801c08000fb232f08802c08f0fd9000010801c0845f4f000048801208006cd23ace4801808002e3048e4c800e08003a1013fe880100886fb700004880300800175014e98809c08030df03aa10809808009eb03fac08030b53720000a03741c00140801d89001724802208005db01e4e0804e080285d00137480620836fc10000808196080374f002874845e09ae6800461498ec0002095018006a24f7d4009ed4ab18008e2f1cb4020c81d17400100800c5f013bb4800803c79c000408000250f93548024153f6c000c06a3ec002003937c0078080082700b6fc807e02ed0000460800bf5001944803c66d0a400380b690c007e08000951208908130be46d00180621390050408009fd00dd88808008002cf1eea8880723260440054,
  0x1d928001a08074890004fc802a16198000700800035079f208056080036d1ff2bc802a2bc46001c0084bef30002a080de0800f25001fa4820682fce8002e6d4b1400c69bf0d00258084d00f0000c080320380840010080032909c5c4800e0800481003e6080162b1db4006008032c904437c805008002691a615c800402cd3c00b0326af400400800e17003bac806e416050004e0803bc301adac804e0ff20800a211609c0010214f74022264c65000260807d4d007174800c2057a4003043f28c003c04bc7c001c08007d3004704806808493c900041c804e080b0530003b0814210c134000e0803d3f023810805e076f14003c05124c001a0ab9ff9000008800c38b030000c02cb88000c080028307744080240800649003e088028080141b11a0a8806226c66c001818434c008e11701801ac086db83000040800a,
  0x5c988007408003ad1187e0819810001010b7dd080be080115f0027e4803e08008235569b8804e08000c71076e4803016c81c000a080003504d328801e02bfd4001e0803a13058890800c0801c8d03e77880620800c310e3314805e0800419014568801818c618003c15fb700020080f3fb0002308012080128f01351c808408001bb00a9c4807629ca18005c080285100442080580a9b90000c0803dc1003c788020020f4800120a1738100001487ec0805111004d3c80160800083080008b137311004a13165c00180ecd4400b4080121d01e45480040805789000f6c80660865d4900009080320ed854007e1441f0006408003d70137b8800c0808413005df0800c08011a1004d288018080263f04c968800c08002b3012b108030080034781e1308014411938002e080028110dfdc806204efc8001c080028308005cf00d2f10020708a90000aa683fc00de08070ff0004e0801e08003a9009324804298a4e0000c,
  0xca2b9400180802cb301d43c80501880a40076080246700960080205fb640011808277cf00009080140803f5f00e518801c08047ed000ff08072080038f016164800e080045d24d2d0801008003b313c230803283f38c01500813ddd0005b4808e080050301827081be0801ab10dc27c842002e42c008a7961e0005205def400360800713005c70800208009a9002abc802808008530588cc80128f7af80060080353b008838800e7841240004080672700999c8020087e2650000bc81f20801a1115deb081020a1be55000014810208004d5d8e008800408000c114d18080260f85ac001c08000a7080019902daa5002a041898003c08000c50197d08072080038b12dd64801e17e0b0004208120f500030c80a4102e740484023ba400b40801ddb002544808434176c00840800347029304800e0800313006b988018080509f008a288024065d50004008002e3174810807e080083f01376480188cb8cc007e,
  0xbfb5c00547514ac00140800af30316f4802e0936f7900001880240351900006080052f4d466c800c0800329005c34807e05c9d0006609d6d4006e08001993f7ac88004d5f6c00018699a50002c081a61d0004e8803a2c507400180b5dac005402387400660418200036131d24007850a4bc0006089086500007880020803a1f0010dc804c085903f000204801a1921b8002208041ab000534804802d21c0032080119b00c0d080ee08301d500006c802a08001b1078000804e09ddac002a0800047080026b0aa55100320806a6900c10c808e225c3000f20668a400fa0800f6b08bf088006080401b01854c80e408001e700969c802051c32c00a205062001f601a22c01ee01e728011e08008cb70f5b482c602fd70001011ab70003208011fb027b8c801cc4a2ec007201bcf00020020230006a080882100279c8030,
  0x2fe0400280804121005ab4803e080474b00128880100804969000fa880060833ae100042c801808001370379bc800e0f1010004608023830ed7a480244150ec0006162f90004a080ddab001c9c807205f97800840809ebd00a1f083a80799a0001608006f10823a4801474a1b4005245bfe8003c08018fd01b1b080140805395000788804e03f394006487701400d20800347065c408008080048b0801b0800401c338005408000d3027f00804201a6f4002c04b9dc00468392380056215a7c001c09a35c008a05d2a000320851e590001f482dcd8b2ac00b4081c3df001654801225aa580004171ed0002639247c022e0802d6102d98883cc080042d0096d0806c0813199000f28802a8f4b54000c05e88c001e452750003a05457c004e080045500ae60800e0802f41000cc4801c08010f10031d4802008006c54d896c8004,
  0x811a402cc878aa4019e2df860000c305bd800400802dd3099d38801e0869c37000054807487b3ec022e08081bb000da880de086d4c300008c801e080044905e6f0800a1666ec004e4e62a0007a081d43d000c4480780801b05006b44800407caac002c080829300581c8052080002f08000a70651a900181ee748006c7321500044027268007211fcd400363d8118007c08000c7017fa0801e08002a50134948008086cdb50001cc802a856cc00012081275b0001f4800465fcc400380a4fec001c0801c131d373c8042081e2e30000d8801a080c07f000a6480348dea6c005a082187d0003d8800c0800f47001f80803008032d1002a608386080a86d00188c800414f93405a0080450500a074804850b55400082ed17c002e080060d031770809c08012b50092b8809670821c002c049694001c08012410c19d4802a0800a99001ae8801499eaa00006,
  0x800515008f4880040db780006c0800e2f004e18800c5a4350002c432988000a3666b4006618a5d800481552380038d64b48017edda0cc01800682bc03ba08000e920fe9880600800c0b00ad888038049048000c080057704bfe080120413fc00de0398c00010080033d75b9a08018080d591002730807e0805da30006fc801411d0a4003c080b495000274805a0205a00024228f2801cc0804a410008408036080946900a4dc805408088930036b4809c080137b0015e480021614d0004e1919e400360a40a8024408bfe1b00006080e60808f8d001eec800a08023b1004080801a0823c110000bc80422fab680006273ecc003c0800133141a7c818014dd0c01b484d10400720405780008400d48002e08055b100206480060e958000066da84400326ddb700012082475d00032c80a008003df02fab4803c,
  0x82317f00090080085f05f002b6099b63b00002480060802dc706f4c88014052d5000a216130c000608185f5000200801e087a5270000448040081416700033c8024082c0270005c4805a0804b3b007398801a57e5ac001e081c0510009f880124e2f0c0096081c03d000ae8807608020b90c1d7c80440814c6f0036ac80820a395000de142fbc008ac0d7400002080008308000e909a205001e080067907a3008084123b68003a01a8ec007208006bb0025e08008125f30001eaa428c0006080159b001d68802801c21801a008008ad0030b881b411409000a80800dc7007e0080e036f7c0005a08bcf8700004c80060802eb700298082fa0db84401f208002f509a2c881506f0368001008116dd000348800c100002b1ebbb0803020cf1000140800841061e688012b4930400040818b530021548014080087128fef4804c080113913ce9c8048830e1400260c4a8000fc,
  0xa2be800365f6a9c00260800c8305c2308058080037308d180800c0800853009e588014080a5a90004c0801008005115914e080a409c634b000008802a080551b0008548036081eab10018b880669ad8dc001ebecf300036080112d002a3480ea0802ed3050bf0807209beb4007e09db489000010807c0800e8f003918808408000ad080029506ca51000808003350531208084c0d8f8005a4f0afc00ee09aa5801a408004a90800757004501024c080bb910029b8800208003ad005ca4801c0800083699204803014e1f4006e08138430035b080421cc09c0004063234009608353fb0001f8806808011ab0238d88012082fb970000dc801e080123100dfe88012082baa500007c8090080041904963c804c08025cd0d770c803608035b703c6c0800279f4a4002e1537e000c208006830c440c800608009f709c4f08084080704f00189883fc0800d010dfa908172080c5a700234c8042080247d0006a8803208227a500013c802e0981a801d4,
  0x80012593f5b0802e088ee2300005480b63ee9780012021cd4000a08005270392d0805a06a8e4000c08002bd1615d4803608015370023b8800e4de654052e47410001f20800061074dd4801c857ab400200308bc004e080005921f54881800d91d8004c08119e70015908026bfbb4c00400800b3f00d9d4800c033c5400680a4554007e080152b33f8c0802e087a8c001e021f4800540800bcf03d380804a0cca7c005e18a410003208599c00060801b7f14ad40800a081027d003c84800c08008a5004704805a59e3e00020080092b0078e0802845e5b0005a1751ac001e08052130040e0803e080abf500397c801003bcf400de052b7801ce080098500a4f4804208014e724b23885d20802273001f54803093f844008e08004bd07a6e88012080e9690005c4803e1ec5a80034080267b002340801a080083f00529c8040080565d0013a48012,
  0x8013812009cc802a080037303b620803a0e1e4c028a4988d80004080016f1d0190805a22c7f4002c1495b40016a7e6f80036d74234003809f68c005e08020b101128086440931365000038800a14d6cc0032080022d59e780806408000d3080028d01f0f9004a08011e71ef5e480760801bd70194888048424458003202a0f400120800133029ae08066125044005270bdb00036080017fc75294804208002bd0156c080a80807cd50007b0808c0800fb3000f5880ba124b6400d2021bc00174080033ba183a880d608001eb00a65c80bc03a67c0046c78ac8001ad1ffcc00160800af3164ec880c608004b11254848048080139f0e775c804a06ca58018c01d38000a8080991f0021d082709a7f3000be0801073017454800c080a4d1004644807e08002d71bb34080120805345000444806628000056e9df080840885b37000138801202259c0072080036d0051c08008,
  0x801669001338860808013c30fd7388004080648d002e50803c0879feb000048802a0806f7d000dd4803e2c45d800103f79f8003e5bcd2c00700803af3002a2481200821e4500012c802a080006d080007fb64769003e084a0bd000184802e263220006e0903bc0040080d247001aac803c080039709fb348062019fa8006616ac6c001203b6d8003008001c1080f48801e02dd840052179e38001408008ad001a50802a0420ec000ab53728003808067790004d880400801dc5172d5880680804f630003f880d86c9f88027c0814e9d0019a0859a08001c100e03c8012444958001c0800119010770802a1c377c004206658800181bbe68004e0801d41000ce4805a080020b0d8888802c080457d008ea080100800f6b5a99c0803609d074002624752800300288e8002a4c3b4c00a608078610005e8804860ce58007a08005e700ca24808203be800026,
  0x805e0700343c800c080315d005f8c801eabd2e00030082a121000100802e080e279000ccc807208000951e7a40809c0802e970079c8805a0800a9f03a3ec807e08029c3000f78808c081ae27001cc08198082dbf3000590802a0807bfd001f54803a0af968002c085ee5b000170804ec67564005a01ebe0021608518630000d4806c085cd2b0000c481fe13b760019c37d11800122b6c5c002a08025d90054f0803608001cf01578c800208000a30800185016d01008e08003cb00984c80080b0b1c002a08094b5002780804c08005b300c888806008002ab2b04b880180a41180090c73f68008a079eb40026103a1800340cc510002a11d45c006cb21844002a080576d0015f080560805fe7009d848064096801d00000c8018080534700471c800821e7ec00a20800517235a98803021a1d800221371cc004407f784005aae0e08000a04b27c0050080548f00c0ac80ee,
  0x800257017290800a0d16c401e0080002908000c530ecdd001a0548c800300c4eb8004e080d65500076c805a0bc408000a05ccc40044087d14d00007c801e0800a218bf3c080281000025b3ccd0806803b86000b208007570056f480440d5efc0040045b94006e08010f30349a883a80b4a2990000088106bb1bec006e08181a90000a0809001b200000408005f3080078b003499001808001eb1593a8802608009052e46cc8016061410006e080cbd10003ec81c03333e40072080015b03a0b0813408043070028d88010546048005408006c574886080382742d000240800a8502af88801c54fff0004208000650d8e7c803807822c000417f8440054080010705c78480440804e4f03e24c8078a9a3bc02146ca7c403a2080071354271880b607866400a62751f0008608004810bbff4804603fbe80032080d8f50002a4812a039f60001e01f0bc0038,
  0x4d8a6400c60772b0005c310498014e080f6cb0012e480ba01c27800500871d9b00002880ac09294c300003080a8080007f025f8080fc0802b970220c881ce0800ce500384c802c0ca324000c0802e3700100480a208028d9002ac8802a0f6ac40010398424000e90f1b8002408022bd0082a080766a07c404fa0807a57000f8080b409fcc8000a0802359009e04807404e094008440e1c4007c080144d05e26c800e0800059127c008036081403500010c8010080149f08f6948036080025708002c5011749009e0800fe900fdfc8018068a8c002208058f1020a4880a4249590000a08001d302eb8480bc0311140034034ac4003c37665c00124981800008080595702bc70802e3ee9bc004e080aa390007c88038081db07000238805a08011c3043984810804f47400d008012df438a8c817023f91401b46e84f4000608003f1142350803c08001df0313088044,
  0x80035b006240809679650c004208024430fb4f0800e0801d41000d9c806a08011474633e080627e102401f0080137b0271a4802c15a264007208013810349c0860605c39c0024080024b04243c803c08004b1749c4480960800a6f015fb8800a08039fb0005dc802a03ea600006081bbd500009c8072080035f499650800c3849a8001e08013af00732c804441575c003a0eeb60002a0803401004494803008005ab003084805c02593c0168cbb9f401980800b1506cb24802208009e3043a10803608059ff007704800226ae80005402198800100d432800780803cd10009d8800c0801529008cd0800c094c9a100001880300800a99069858801210908c004e080440b000738801a1e87bc001c083561b0000cc80ba08003556cf7f881d008024cd0506a88016080854b00351c8036773460001e080ffd900471c800c142ddc000e08003b3082c10803c019fd800100800259379b78801e,
  0x80187720d3c081bc16ae9804341509a0000a08b86c005417e6ec000eb263d8000a080215f001fec800e0800371005f6880660bb919d000004803c08008291810c480106ce814005c080028702026c8006577130009a023a6c005020a8d4000611a5b000520800a13001cd4800c08001e70a2714800c0800025080037708a9b5002c08075a1006d7c80ca080f5db0002d0802008016f70890f08034042318007e084bdc100012c80083f30740052044e0806800376a801180619080014081315d002ce080dc0808293006fa8809c06a3b000120c6294000608001e704824080120b31840012080049d010f68802a03f75c00300800257080040700b1e500a401d84c006a08001511ab9688012241fa4000604ba98004e03045c000608008f90169b0803e06d9fc006608114490001e8808a080ce930039bc801e08167390002f88070c6f018000c,
  0x80064903e34080c008034c905d840806c11da08000e0a624c003406753c000808004d502324c8028080c1e100255c800808006854730748054080247f001ab4804e0864a1d000070801c0316c8000c08001751a3b20800c534b28005604e73c01082667ac047e08c470500009080300805e69003e1080260800097080018d0a576d000c0805ffb0007cc80061bff40001001dee0004229f3c4007a288f2801f2148a5c01083b2a8402ca03346000180800871012830808a0802335000e748016089124f000030804232ba94001a080024b02d9f8801202556400100361740036625d58000c023670009c08003fd0126d8800c0801a2d0077a0808a0803dbb000ec4801e109b9000180802f5708bda0800809d6d0001c11f7d8001814e06802c0cfdb38002a0801b650035d4802208030c70007b0803009d7d0007a116a04011e,
  0x8033c1000adc80227cd550004e0380ac008a080074b019aa080d4024ef8007608020b100ec7c800803d55c00960f0b50005e09c0a9f00000c80081ef51400a0081894000238f3800058081a9030000f08176187274008a843950003a08802d900003c811a0800e59002568807e1824e4012608026d500126083d201aa540090082a79900087c803837094c0040024abc00683c2a640034a1f25c0020032374002e080055108deb8805405d7b0001a081bc8500025480180ce6cc001e5d17b000340ad6b80054080124111ca00804a08247af000464800c06a90c002850298c0014080505300268c801826b384000c0909ac001e792bd8008486bb5001660839b2d0004ec81d00b70ec01c0080085d02ba64807433703c0180031714000c080d57700103480182c203400fa,
  0x2a2c8003c080cec9007dc0807c0aa4180012289c2c0080080188f00275c802e07c9380030401b9800b475ac8000ec08b688003c01d090002a080091d00ac6c802a080015b02f3d8805208001f700d104804a08021f5008cb0811e080139f0a13048242190c70006001d1d002da04da9c00d8080043f8a04a4816441efc4002809216c0032080018d00ac30800a0243240072021a08002c04e0e000060800377004c94801c0c4b84003e08002bd0147e0804008f8f510000608020068ba000f008001a30a424080460800c1166498c8002080b893000250805208001151e50ac80180802f05048aa4808608005030037d08138080b387003fa083880800161d1fa90803808000df0780e0804008011c53496e080a208000a701d22c805402e794000608009a3003c78803e03769c00700a74e400620824fb50002c8807e08003b9039b6c8036080384b011f2080c6,
  0x80075701a85c80360371a0001e080758b000b1c802008174a100017c803c1351b4009a08016cf00451880080800bb99600e88006080c6cb00478c802e080044902298080e61023c4025c0803eb90032ac82000e9cb4022608217450000f0803c08004cf01b918804a8b15cc00040801ad50010bc802c083a7470005bc80580775ec003e735928000608007eb492f7c806a0801597008aa8801a08009f515700c802a74d670002a05cbf4015a721de8000c080099b33bd30801408069490009988024182120004c0802a6b001d58805adbef1c00600800185016ddc811c086fab500005c821a080229d00a96880964944e4000808244d500008c801e080015d00a730802a08001d313075c80780809f2300022481ae08008bf00f63082a6b2ad540032a942a00004080808f00247880740800af10059b0801c08001990159d880b6d07c44000a080132d2e8b28800e080128f0098848046080ac7f000210802c,
  0x8d17d90000448082081832f001308800c1545f000323483ac00040803c8500071480140800d4f0052ac802e105900005493b628006c05f8800002080028100cb9c8046080a85f0007b0801408011ef059de88058080051b00dfc880d8080ab4d00448880ae08006c55cfcac801e080031d245850801e08000ad02e74c800c32be240006080cce5008d90802a080226301233c803e01dfe0003608031b100376c802208145ed00021080f805d700001608164170018b480c008003ad003f6c81520ac6900010080361103549082c008012bf22edf081360800b1100222c801a1cd170009a098574012808024cb000be4800c08002a1007f94805a79cde00078080143b00bdb08070410a90005a080279d01932c806008137fb003b64813208001b10ae22880ae081b2170011dc805c080d603000154801c080015b00cb94800236aee800a830000074f77b88006080094d002ce480060800c833479c0808e089b2e1000054800c,
  0x80017500d15081c20827db10000f480de080bcd10003708028080151721f840800208020c5000ae480d208029bf06ec78804608001b7011ed4809c080164f00734480060800e8f014d18801a30000054e7aec801204447000280800d216733e080ba6da67c036e1e9670002e02e6ec005603ab28004c0807133004bf080aa08000d310942480a808029e90546c4800602f4800028080050337467080240226c80048081d7eb000d68824c0803b590021c080020800125056e0c802e0800d3f011d6081800211e001b604815c001208084ef009b70801e08344a100006c80244bcb04000e08044d70313f080040800371292cf88008080623b027f38800403f03000aa499124005e274b0000aa080305b006fbc821613fa8001b008010f3008fe080460daa6c0140080016f031e8c806c66742c007008144e9000b34804e08013bb076bc0803e0800ce3001954804c1aea6400c811c9fc0288,
  0x4f2f40000a081e30d0008ac804e0816c2d0005108020080046909bb90805e0429cc002408031d5000654817c08004a305bb9480042d5ebc00120801e3d01a4a880f80f2698022808005cb04f8b882f40d798000105e3c20006201de9c002a08032990105e8807608b85c700002480307465440002080004f08001a50ef579000c038e60001c83ccb80186053334002a08004a304156880ae3eee0c00780801307006c9c800e8fd1600006080a9d900094480460802f2900382880183efad80044036010014e082c1402121882700004080202901c428809c100002f3e1bd0801a08006bb2b762c800c0804e1d00721c809408113170016bc805c4631fc02440804ffd00141c802682f2d0003a6c40ec00320868b3f0000f88004be03b0007a08009ef0023448006081245b000cd0804e042514002a081f74500014080ee09ae32700000c80780287040212,
  0x80d7b1003660813a0d80ac01a827f5dc04ac02d40c0054082438900037c8004080b28100780c80a2080094d3bd870800608013570103748018080e14f00321c803008009ef448404801409cb2c003008010693e97d4808a0d368800360b830d7000004806a037f68007808013d9279918800208028d9002fbc803c0801223000f648118080020901334480621712c8009a085d94004e08009f593ab48806608fff2f000024801a072c58000c0819171001810805e0804d2903fce4802416ad3c002c0cd004022e4628f801fe0233bc036602347000ac2f5128002408002cf384e1080660800b290015fc80420805c4d01ea208014080281b02b08880d6080048b0049ec8008080582b009cf480520800871078d6880300813915000f788018080da5d000b2880420800049075bac803e08d4e15000068806c01a450000c027ce800120804a57014bf4805208001df09ac508006080044916f9ec8002,
  0x8019fd1d6bfc80360806ae10166b8806608f804003608032cf0622908024080184d02a008848c13a7b000040edd0800021bf56c00540801c4501cdd48082606138004e14394c004803129c0042047478004a01be8c01262170b800d81f7d080072080107b01cde48022080045d07fbf08030028d70000c0800841314c88805004cb980076100000d3f177c8062095ab80046a7ab4c0006023df0001808e3e0001e08041bf0136d4801802df9c023c08049ab00039485ee055c60012401f0c8004a0800751008a4c80423e9a80000408030790082f8801e080077302ef5c805a08002ef13ccf8800e069bd4006a08083330009188006080163d01d814804e0802fc300147080920801f0d005a5c801e150af0002e29148c000e0801e6d06b6a880162d666c002c09cf0db00001c80220a2090006815788000d0,
  0x17fee0002a0801acf062d54800c39912c008c5dbd7401201c1aec00120800cb9014bd8820a0918f3f000014808a080066555b730800408a970300001880f60516540042080e9b90002288008084767d000148800a08006790ce5ec802a15a02000421bdcbc002a356f280042094a91d00000c81920abea00104b5dee801c618d11c01500801bf70a8e9480c20de4a8000408238c1000720803e1a6b0c00fc04a35400060610a00018080f521001e70801e087fc2100016c817e01fc08028e08011a71a4ad4800c0814dcd0005dc800e0804ea1006ef880240800065b2b920805408001c95cc618801808034c9025cb88028089c14b0000a88068039e0800a63fe52c002410884c01ee11c1b80004555ed00030bd46b00032bdab14004e04693000ae6d99f40030080008915c9bc812a0d5000002a08004bd58050c802c,
  0x1a38f800aa132bbc00ac08001c9ca233c802a5c94a801280800ad955c41880f001ed4800ae0caff2f000004801c0800be94d121c804e08003551bac38800c053f400012082590f0000b4800e080811d0026008004089a78001808001e73811f88032070f240010a616f4003c080862100027c804808003710553d4803201af180144080e1bf0004d0840e36a8d4029a3a60000034080228706ec5880180809739000ee88018133e48000e082daa900010c801c08001fd3bbe2480a20290a00060080143b007f208038080193100097080d0084e60d0000308188084c8ef000040802808000ef08004cf02b6510038080004708001f7236901003a086536b00002480fe03a4f0001032fa90008408a4645000078800808005db0d9d1880a008015c11ef918807e0e1594004a0810673003268800ad026fc00480800517a587b48134200a5c036013789401981bfae4002a0802d890017a8804c,
  0x5b6490000a080188500092480260800f25001010804208065f3000374804008483c7000324814a0effb801800801e7108a88881f40961b2700001080b4be1e58001e080011bcdbdcc80121b7948000c08002f9007a9080a20800e210021a481a808005d115a5fc81221f613800ac3a70a0002c0805da900d7a880101c72080018080059307bb288038080357b0013d880181440f800305911e8010c08a2a000262befac001608002770b803880300800989004458802a037884015808033f100069480640800067046f44804e1b8e20005a08171530000cc80da55b24800361547b4009c0805e21002abc809608002bd0052588070023448007808001af021018810a080011b01945484c8080008b0612ac80340804283007014805415711c002008049d3001004800c080010d095a1c800a96dff800240951a5700003080021abd8c005a0800b23004268809409f030000c,
  0x8006415ac2d083a8080013d014820807a080470500f644801208021850539a8800c167890002808004a33f9360802a279b94000e4a86d0009c2d09980012042034000a01ca400020245300002408003d105d81880940803e65000db080de0d8cfc033e0800a634b296880fa082c3d100012c80080808f3f00092c80100800065295ee4805034cf04003a0802dc700f0608006080bfd50067a4800608000610800269078589002c080295d03f1d080720800f67002cbc80120802eb7000d48822e066adc0232029b08000e01aa8c00180800a9322e4fc802a08000717b94b8801e080ee1900017c8004080895100e2ec801808002dd0800371016dc5001a080038b004520817215b244029a08052b10044e8802a0802db502d4d483ae01d028001407ba30004003e370007a08002ab7a0c9c801e080085100410080182fbe10001e0efc8c000408c7a3f000024801a0800481055508800a080022317db7c801a,
  0x801da511c9f0803a0a75ec001214980800b6080139d000e4480fc08013af001664834c032cac001801ea2c000c033714002603a108002a2617c400a6bc88d8003c02a03000c8080026bd041208096081302b000a3c82ca097f3fb000020801c026bc8007e137fac00241dfa3c001e27a1e8002408015971780e08032080821f000c94807005f964001416c4a400ee07843800120deffc001808001a50160d480082fab84002a0803b2d000620803401e7c800181000071519048800e03205401d40801039140ec4802a12d49000100d0ef0000c0a2918003c08004934cd10080722b7a240032487f180036080070902413484bc51a93c004e0bbee800841890700016084bc4000c03aaf4006c023b5c000807b49400040800fa1003f9c81328d51a80054,
  0x8031a906f6cc817c080d567005f44801e123308002e080d2fb002b5c80d20808c7b0006188020080b3770054c880488cd308000614e484007c039c6c00f603d42805d0080b8eb006af8802c0633500042080226701a2e4802e08006171fd0d0806008018a720bc50800e133c64003a0806a910195608012031ac400140801a2f1a7d7c802a0801db30068c0804e08016ed003a0c8030080167500bd94800408ff7c007a08408830004b88046081f6070005c4803608009ef015c30803c4c6a28002c0233000174080026508004cd0081990010080028308004bd00c28900080800a8b7122388060dc54b800363b2c6c015a587598023627da6c0142080089f00f67882a8084ef8002a0424ac00367dbac80004052b0000064239cc002a01cf2000125316fc0090075fb4002608052ff000910800408000b34d2878805a08b50c001a01d9200018,
  0x802b6f00105480de08013f3008ca880280546d8003098cf88004408ed3ad00002080c40804937002388801208004d50800503005ff5000c11b74c018006f45c02160801a3f00bd90837a080103d0248a4801c08086e9004f74802ad7d8d0000c080082901e40880240802195005cd0804405d6c8001608002571b8a3c8032114d8800220dd334006e032018004609add0f00000c8026ce024000060802bf90401fc802442964400c463386400d208002231f0a40806808016db000a90801e0a649c00540d138c00c00342ec005e084757f000330815c842fb80012080ba250004ec80e00800515003bd480720310d000420805f0900064c80d608969c1000060832007b32000520800cc700e394800c0810e470000fc80120800581008700800808007e100473080fc01a8d800a811274800a208000d301a57c801c0801625004c8c804a0800e215cd518800a0b6a540084,
  0x45284009408001eb01119c8024050634000608005b3012fa881a403c42007ce9fd14c004408001cd070c4c80280804c2100864c80203aa324000a08461a10001c8802a080009d02499c806e2c0398004263accc000a08006df0678908044080dd7d0001a8801608250d9000a8c801406061c0022081e77f000510802c080118d004a0880360805fd500516480240620ec001865dc34000c0801a6905d97c8010991c2c0026022730003c080b867000ab880423b9524001c080006d04d124805a08006a1059238802a0b9a5400b00814855001d248228080019910107483b80a41c1b00000c811608001b1079028800a0804bb5000b9480122000005bd28b080140800d8b54ce78802808013450cece880320800dcd00f884805a080e6e300032080183dbf50001e09ea1c00040864b79000144800c0801ad50019148068082821300028c804208006230049c0801c080bbc90003d8803c08000ad08000bf027c31003e,
  0x1ebdc00620800595073640803408116510001c88104067ab000ca081ee230002dc824e08079ff0099e082220800527014bcc803c0cc68c000ac47bb0005c080214903a148818608fe3dd00002c800a0b8db800385245e800342693a0008c0803d2100449880f4114d20010e0820a110001d48060ba3f24000c080074f06d26c800808bfc8d00006480400800b2d0ec274801a1007480028080041b011058801e0803341008cdc804a01b4e800420800ddb026674801608003d700baa880f00456d8003e05690c04de08520001ca0822cdf0009f4800680cfe0001c13057800505d2b2800420683ec00d28397e00072080d1410025f48012078758001e18f4fc001892fe34002e86ac900036034d340006080025f0add18802a0829477000144802403ca2c007859622c001a0800c310b16088022082276900114c8038,
  0x80dc9900013880060807d53018dd4808c05f57c007c137f94001a2eefb8004c16440000de09ee2f300000c82f008000490850548186b62928014426203001b0080152505ff5080a8141160002e0820695000144804208003c73069c0805c25c348002808205bd0006788038845408007c2c72d0008a080067f030b4c805a0219a800180800e3b022668802c0804b1f000680802aa6165c0070082774b000534803008002a12cc52c80180801b4f0188348062282928002e08000e3080014b02151d00420807faf00aff880380839b230000c88004169320001e3827940074080569b0006a481b0047b0402c20800a9903553881800801ad702a528822802e1e8002c1a33b0000c08016cf00755880220801b6b00ba24804a61820000349a7478000e0801ba70033948094d9c23c003e0811fe3001e08802e08150b500120c802c17b8dc007e1d0f380052,
  0x8000c70a320081620803f8b000abc81640c748400b40801471000c1c8154080023b6dc98c808c080062f733afc8168080469d0072ec83b4080385f00eda4807808655d30001dc801e0801eef000f388018a71d7800280800cf1001a88803008122d5000bb8801808006f10059588008246ec800280800ef9003f1880240803d43000810805c2c6ca8005821e358003808130b7000788806a587d84002a08003ad019cb08024,
]

theorem S0 : RSFrame.seg 52999851000000 52999851997444 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404014514004500004514410510514400510504104114014114410104500514104514100510004114500514110110444540545510045450514105514005504145145510514554541555011455154155515504105154451145115404154115554415045504141155510405154454105515554544511544514455154550555511405554540145505455154551145504555144151545515545554551104515555114155145514555544511145515045554545555515445554554545515555154555145515555144411545515555554551515515415154501104515405154555554505054554555555115455154555545515455114541144505455544555555515445544551555515545154151545415555154555505505555554455105515445554155555515555144555555555455144555155505555555555555555555555155155555555555555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999850991808 0x0 D0 7569 = true := by decide +kernel

theorem F : RSFrame.finOK 52999851000000 52999852000000 52999851997444 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510010410404014514004500004514410510514400510504104114014114410104500514104514100510004114500514110110444540545510045450514105514005504145145510514554541555011455154155515504105154451145115404154115554415045504141155510405154454105515554544511544514455154550555511405554540145505455154551145504555144151545515545554551104515555114155145514555544511145515045554545555515445554554545515555154555145515555144411545515555554551515515415154501104515405154555554505054554555555115455154555545515455114541144505455544555555515445544551555515545154151545415555154555505505555554455105515445554155555515555144555555555455144555155505555555555555555555555155155555555555555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999851 * 1000000 ≤ n → n < 52999852 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999851000000 52999850991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999851 <= b) (hhi : b < 52999852) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999851 52999852 RSData.cov b hb hlo hhi
