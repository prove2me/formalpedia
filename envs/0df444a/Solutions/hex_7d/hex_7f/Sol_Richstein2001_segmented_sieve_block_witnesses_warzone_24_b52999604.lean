-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999604
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:35.569675+00:00
-- url     : https://prove2.me/submissions/e72ae3df-bd24-40ba-9b0b-1525bc132ab4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999604. Every even n in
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
  0x2ef3c015cbaa9640028080040f005fdc804e080008303cd80804208007e100351c80240a4de400083b44f4008805a2c4007e9297a800f201e184001608003c7003b588044111a000030081b6af000fa0812a08009eb007eb4800c076674000208024dd01d23080060fa77400040800c4100cd44811a2c6e9800249e5b6001da1c6ddc01a0cc00c4000c0807b3b00146c8466b49a98001408008f51fe020800c080017f009e98803c0802ccf000eb080700a9b30001401caa8001208047dd0003d481020800d21002660802808000fb080033d018e1100544ece2800480816da1000858801a038b94004e01b338000608003fd0845a480e2080021d014a788044080877f010390801e080ceb7000a4c802e2bdd78004e35aeac00e601cdf0000a0800e1d00267c8098080481900046c8094080067f0280ec800608039dd000be88042a3a364161e,
  0x85cee10001a482f608005950149488060083fbc30002d8803a080290500072c802414000400020804945009128802a08034bb0031b480780819117000d1c800608026ad000e08800606c7840010080189d037cbc80ae08be65d000030837a01ea9c005437b8bc001802cec400100b16b40096081fd030005e8801809d22e500001880b60c82eeb000004805e1a082002120806b5f00065c82680a938c014a085623f00010880060276b4001e08047a50287d0806e080dbcb00017c80304a9344000602d2c80042092504002a0801ac9016370803a0803feb00ac44803c091755900003c80140805297001c0c800a027768003c080411502823080540801ddb00d21880240802a9d0ad5208284d24fe800ae08256f90008e4803408055670116ac806e0a755800b40800de706c2f080b209831c00020f9088002281e16c00600fcc9c00260801697093e38832408001610a74708096,
  0x8039790079d48002080089b0352f080460800265750e0480a8045b4c002008029d50009c4800a06d1a0009808374f900013080240800e8f001e58810029ea8801221be3bc00400800593007674815e0800301009568802a080040902b3cc824c081b5c50011d482f2081e9f5000948803c8674200026101bac001e08011a53d7368802808005030053e880cc080085113bb7080360800dfd1f5d148038080ff5b002324805a080c82700512080104ec78000020800cb5039b3c80281574ac004e0801e6d001770801408093a7006f68801e03ba4c0036080038b04c4c080280802c570005d0806cb098c800120c4e3c008c084a5610002e4805808004eb1e08f4811c143f1400e201cbf000f208000b308a4e480180800c890dbc1c806a08006ad402d38801801fc68002608002e30c84d4810608133e700024080600802c690b478080f00800935004ce080de397b6c0014080221b004b048012349bf80082,
  0x80001d080006709f331005a080207d0d758c80a89bc9dc00020463480012082934d00009483d00800a932760fc81e659afd8001412f250001808950c500002080540804955003bc880041a70f00024027b8800b60819331001054801265387800460613a4001a08051070011388022c8a69c00860800a1f043f7880ba68a4dc00fa05bb600036080091d0023ac800208043390019d080224c34dc00f608008273bbd4080720814b87000d2c8038060c4400e408015bb01f92481c808001e70743b481bc0863fc02220801091284f78801008012cd332448800608007ed00288c80140816123001c84806403bd6c000c12bf6400300802bbd002cc4801208adf23000060800c04b9d800a86ecfe80014080064101add0809c0801475193af881d41af7d00016042a74003c02d2f4001e2ac570002408000831007e88102080ddcf0004148072372ae00006,
  0x80004f165324804208001b70757b08002055e1c000656e7e00024141c28009c08067cd003b60804603285c01344d17cc02c807a814002606f5f000040801ec1000a08800210457c00180578cc0046080429d01a7d8804208003f500f0cc805608025cf011b48805a08005575dc334800a082226b0002d0800e801044009abe5300000238e474000c08095f9002cb4809c08016eb008f3c808471b81c017a029fb0027cbd5f18004008000df08001b10aff99001e08000ef0762e4805a080753b001b78806057ee680060080017510c728800e029e94002e080020b0249f0800812364001c80835d7f0000d083c0071ab00046c3dbcc0006bae7a80014019eb000043a1598001e08c86ad00002480185493fc000e0b9560000c035768001008019fd05656880541260000012080485b02307c802a2eed38009c,
  0x3555d8019408025d9000b60800a8439fc005c0801a7b0134d480960800683046e38801e02498c008a08203350008f8805208006b904043480c6086999b0000a8806e08000e9506a648016080040f026160803608000ef999edc80140800043308014803a0dfc98008008007db00b8d8802a08007cd15ad5c800608003fb095558801608001f3070e54801e0800ce306f810806e08003cb00724c802a08002bd376fa080460809b630008dc805608019db05852880460d71fc047006e2b400180392440046081351d000fc0800e080025109ab44804813e89c00100800989006c84800805a4dc01f0080008b4a4b34809208005e708b6a08078080285b094d9081481081200006081aadf00222c804208000e9080013329cbb1005408001f3d8b598800619da0c000e0825feb000080801e071a44004002efbc00144b9784001608008711d2590800e0802821006c2c80dc29d03c005408003df0225cc83de1d32680222,
  0x79abcc00cc03952c0106624288017008000c1073388800a080634f018b1c801a0a9c00004c08000b501cbd880a2080051500381c802a09b9d0000e080010d1b2674804c08004271b79748024080024b1c274480020828379000290806a08011c30091ec80180ad5140030080019100b3c4800806e944005e082ed03000120806c17d5b8005c0c545000420806b57018acc805424d88c00780877df100003480dc0929040168080f4a90025ec825a0dba28019e57bdec00c408009d9017e74807421f49400c60800abd031280809a0809b77001e6c809e53e67001ce260344001c0ba414003c080177728599c800208013910b5dc08010435660001e5a2cf4002a080003508002a107f711001204026c005c0800e8705cbac805a489b80001205f3a4003c080022d00f74c80462d6c18002c080028d716800807008045110083a08080023260046c,
  0x800fa33319bc801408021c70b86348048060e8c00ee08195e900109880fe080103d00bfec803407d9f40038080d9810056a48226080128f001338822808b0543000018803843734800240808563000a60802e033b94000e7fec3800060801ac9000b54803420052c00300800b23006144803e60350800a82d55280366080266f013c04802a911708001641d984007817991c001eb1fa500024037398004a1c31fc00180808d4100905c8154083990d0000fc800608000890ad1f0804286f574001e0800b5d00c5d08044080675100195881ec0801af3003070824634b2e4003c080093501516480520801247000dc880ae08022b711ab04801a75d0b8001c11d9000006080e81b000fe4805a3a11c000240d95180006084216d00003c80aa0851361000398801e1a228c03a20805aa9000f28803c0713e0007c080017f08002230c98290042080187d055a64802c,
  0x80033b1d7760808e02d30c00b408125c9001554815c03dfbc03ba07317000144adef800960801a7d0be994803c08026dd0192dc807e08b01800b408000e51a32c08022080120d002c7c80f608044bf0025b080926652f40004080240507a2a48050afeb6c001e623828001608000bf0750e480980ca444006a029ad8004a04d96c003c02f204008a085b4bf000028800a080080f2e4a3c806c080e431000dbc8002080c5410003988052686c4c00e40801b3b0104dc800c08170ff000114803801d6d4005a08033d30027e080c4019ea8001492bbd0007242f85c004811ff6c005a0801b91000938806c080016f32af7082500800a9f0f0a5080200260f0007808002512728a08010d76100004a080075554f8ec8010080233500276c80360223200038382c90011808010c90045c0804a080258d0022e480300812ccb000424801c09f5f9100000c803c,
  0x764b140054080141b0017948044053fd400de08070bb003c1080c402a1c805400800ed5002f88808c07d590002408402350002188004080013903b8e080144f3a380006081631f000124802e08008bf00cf908044110858002e0801da50639e4803e08002f503e030803a6eb83c01942491c4003a080134f06126081740c5ec8003008003b30163c8800e6b576c004e0802cff04d720800613684c000c10a234005a080025f0e77488160080005305ebd880920801b37004a3c8048080154100233c8030080009d0240d4819603790802481bd3280006038a14006a070ff8006c020640003e02932400ac3c99cc000c0932c5f00000c8042080c6f1003b10810e31cf2c00020800611257ff08030082e44d00019080040800fd30a6cc8800e080048119b37c802408147310004ac804c080112d00146480620800e59001bb8800c080cbff000230800c222f58009c,
  0x8851401b086f21c004c080011904d274804e08013d9055bf0805c0801ddb11d6b882640800a6fc46a508070cde210001a080006503ec748016080452b00fb7080240800d21003d088060080061f2b9bd88024053700000c08018df001c68801e8a16d4001295f1780020092858001c08021e900627080c25ecfac00e2102318037e0803079000e7c807401a0a40016080003d15c1f8809c080015b1b6d80801a1df87c008844c1cc0044291284001003adc4003208021e501b19080a8a0d3600012080455302784480166c483000124e1e8401b6d75800017408000a708000b50bd499006e080050b60f25c8054032c14002e080751f00133881d00805d5b000298800a4729d40014080b2ff0090ac80ee0800a7b23418080260c24340048094963900002c800a01ccb000f20e44ac003608018d1000a408036080020901feac80280e85cc0024,
  0x80018d3a9f6c81720801505008e0880900aee280024b61930002008000b3080017b1867110076080b5bb007d64805c0804603006334808a01a338004e083afff0000a480220fb14800b40803599013d108008080048b07a300809608074ab00373c8058081c19b00072c800c080020b1998e4801208025b10404288158184d7801d81e6ee801460805fe70024a4825808023dd0146a4814aad66c80028080002508002bd117679002c08001cf116650801c08016ed1cb43880de0808fc9001ca480780800e4b001f5c8006082548d0001e0802a08017c90009cc801e0803445002a90800c0800101080010d0bb4290014080079d004630806c331258002a0c6c87100000480760804087055a88800602d3b4000c0805975027dbc800cc41ebc00600800599024e7c802a082457d00007880200800e7d01c4d880240809d2d0018e083c0080106910e62080168443ec000c080dccf00075c8048083319300027c80cc02334c002a08000a308001335fe921001204b66c002c,
  0x217e58000a080a80b00066c80aa0802afb004ae0809c0803dab0003b8817a0c845c0268021e6400062e2ac8000608b7f4000208006a1006778801243cd6c00ae0806c050035c8800a0823d710011dc807401bcec018408018b900933c804a10967000247728f80042147374003c0810189000904806a080a0db009ee8834a0800f0d0025f480c0059be40012029660001059f340001804e3300012080c86b00198c80180800a7f00536480780800c410101ac801a080f0e9000a788072080022d577cdc804002a83401e6039d080012080033725887c80020862437000040806a0800139105414803208000fb02c94880700800ef90075d8801408175f30005808024b532f80130d9003802b2080b3ed00422482ae08001c90ff7888172080153d00177c8020080002b07ced4800c0f8ef4001c080d38700281480480380c4002607ee78001222dc3c0084,
  0x8013f921f96c81980842e3b0003cc80560800b650a91f880540278b0005accb73400240801525014674804e1a5378000c79d540022e0801ad505f86c800a08838cd00009080bc080011502fd2880282c689801a6475d84024664e95001bc020338000a0802fe7008e8c8002080009d086ce0800a0800e1d0dc884803008004b108448c802a575aa80018080815300aba880561000029bfa16c800408006a3003bf48042124710005009583000184ad1a000ba3ddc2c04602bb5c40020033ac4004203a748004608000ef373e3c807e0206a0001e0800b1bac587c804a080405d00b710802401dcc8000a083663500081c804e080041bae76688030080008b192648803e08307ed0001e48028d3ab2c0042084d7f70001c8800e080e8eb001ffc802a0800653005ff880d00800a13007c6881dc088dd4b00002082aa083cf670001a4804809eed2500000c800c17688c000e,
  0x805c4d0002d080362ec0bc00500691fc001c03810c006e08007cd0e64d083c009815000601496b0000407cd28003c08010f313965080240201a8004209eea4003008014bd00441c8006080083f0510d880deae7824013831cdf4002604786000460801d7504842c806203c65000dc08003a10496f880ae082765300006c80aa08008710156c880d8031478000c034ee001305dc300002c11c048001e086af0100002c80180802209010d2c803a27a03800200800751069e68802a0798bc0082080038f00693080ba8609ac008c082acdf00008c84a80235a400ba1018200020b86960000a498e640044080ae2b0069ac805219a0a0005012dcc0004602baac004a05ed60002e0925a400542e2f9c005a080215900a128800608067df0003fc801e08002517e68a0807808000e5035bb0801e,
  0xbb694019e026d08001c080032b040ce083e00800e59022220817ea861ec0038080042d08004d500376500040801ead180d74806c0810f5b00087c801e084ff2d000048804208001cf00acec8090703b0c001a0817ab90011008042080247f003a6c80101e68c40068081495f000d9c802e081a8cf000e1080660326dc000608007db005ad880c208008ef003a2480280800083134b2c806c18c9b40012080152512ea488038086bd8017811e15800b617646400600800737005aec80780803847079b4c80362e48a00028229dd0005c4bb8e8040608127df002004806855cf9c0006267a700036080005308000b303babd000c0d5d04001c6e514c0014080ece70007dc806008026b30031f48028080016f020964803c08020fb027f6c801a08145c9000370803c0c82a803a298a8140004083649f00015c80aa1a66f8005a08000c708003e5018f45000a0803ee7001a1080060800f95003354805a,
  0x800029080002b34dfdd000c29bc1400120805d41000ff0802608004937a75d4802808001d3080036d009fe5000c080025108002dd02547d002008021af14bf2480840cdfe40030821f9c001e3c4898003abd144c00620823a2f00008080361ab40c0030081e3ad000c1c80041038fc00422b4058004e0800101017ba4802a08000e30a093880c60d18ec002009d11b50000148012198a78005e19eec4012e2cc2900028081ec91000120870e01f5cc006e7e9988000a19e2f4002a02118000080806c83000af0803c7612b8003a1800013b6f0ac807808003e5006b4c8068080334100092c80820801a4d00c3c0802a1f5fe4005a08007cd089028804a08005f300614c800c081eff10000dc802a0803cf700060880422cdd240046080724300a36880020808233004b1480120800119024c8080060b9e857000004804e0819993000718804208030290022dc80400800fb50fedb480ba0818a9d00126080e6,
  0x82dcf1000184820e0f0df8025408084cd000280801eb0a25c0034080156b009ffc80066df9b000186d9da000020e0b7c00100304440008092f58700002c808e0800be904ecf080120800d13020e8c80e0080098f010a84807894324400340800a97048a148044081c3910000a481489ed14400a2080c7730002b88350082164100039880220800a210bb26c80060800065029928802608005c9d6afe4805eab27c0002a01c0ec0062080016108003cb00da6900240800b510159208016080077904f70480362f245800740805a95000aa0800c0801f75037358804208028610052cc8042086a35d0000408148184ef0005639665c00a6071f58013e037374003ebdd24000a608890cf00003c801e0800b89786798805a0333240014080193300a1cc8004080d9b500228c866c08034f10170c4804a7d7fc80012044ffc000c028204003a0801051039fa8800e08152f3001fc48088,
  0x803cb5001b3c810a115b4000d80800a99019cd0805e080059330dc8c8060080060d464f4c80bc0800af102674484ec0b362c00168491f8002c0f1840000408209a5000228803607af040014080017f25abc480169a8948000606129c001e085463b0000f0800c184b18002a0800de50625a48090080049d77a42c801802beb4000608001a300cdf88074080341b000b0080040810d350000d8800604fa64001e0606f0002c0802fdd0009b880a009fd36b000018805a080184902dcfc80380806fbf00154c81da05ecc0006a0c5dfc004a08006f70034b880360a7ccc00e403544400580801a2f000954800c02d4ec000cc2850c00421df7c0000c0800175054a38813e6978cc004a08011630024588070772ff800d219b594008c05a16c000a080052f0c202880380803d0d0069c880de1465dc01920800779004328801050b9c800da,
  0x800eef011cfc801e48f340007e0800f31006fec8022bad6800008080010f080046300f9b1001c0801871029e38809608009436f43ec801801f34400060800265006390800208029ed009a24802a1d1cc8001c08bec0003c0532c8002a086880f0000848014080736100101c808213420800780801343234be880a81800005080007fb6eab940988bdc080190082159f000108827e08000a70a44d484e022bc7c001e080016708001af03bcc1001805f9f000a008aa46d00003080120801feb002094804a0800b8d00ba98801e080513502522c800a080039700aa888014d8d120001c243108000287c1b40082785760001e080a9b10005ac801208006cd07d880801e08002931081a480d4080c893001bf4800408003a101623c800605113800602eeca8003c0800f6b017070800c080bf6b0001c88012080c69700012c801802256c0032082b567000080801811731000220801f7b131724801e063810007e,
  0xbdf000042080541100261c801e2b2fc00006080083f3b4e94803208010c1017cf0800a08017ff0043448036080e2af000f9080a838a600002008eab77000040812624c66400fc080881f00062c804e3edda000240817bd9001b98801008016af000f7880b408001cf01491080e67bd25c00e80d80e402f008030d70037ac80e4042a940070dd136c01d401aafc001e1f7aa800da2e87f4002a17bf00001602427c00a81085dc0006080015b536118811c08055e7002b40802a08005bf002a748004080807700338480142e00dc00063daad0002e022ca40026d7532801cc080101f0084f0843a083de3500008c802208001f715b448802408008290020d0806808009050f59e08022343ddc003208971690000588036080305b000ddc80480800125080060d01b525026816d3ac001408029d7000c1c80160801aa7004908801a16a75c00245280440030,
  0x6b8e88001c28eb40002a080094f1154f480500804f49016b34802208003710917e88038080064703c208801808045af0003b880583cd1e80008082078001c08001af0cebb0800c533478012c080017506180082c640953400ae08000e9041fd8837802f9a8016e10a95c00ae01f190001c0ff8e8003292ed5c0004083a4870002048072080098900229880180805d190146288026080044500530c8076032100000c091668001e0800acf0039e48020cbf734011407bf04014e08012cd00646880480884581000048806c0800b030033c08024080bef90062b8803275dd2c002ea7d1080014082d1330000b080040bb7b80072783c24006c0803bcb01ece48002088612f000038826a49fa5c00be08024c50ab7988080a5f38800f40920d000f008000e50276908084179bf8027e070874015008059b30003bc802e0800095080025105c1310018,
  0x80a2c50056f080be06f6cc0008152264003a662df0005008001df096d9083e40e0f08049802028800220801a6b000b1c80120800aed002b5080124573ec00088cc75c0046080094d6ab0f0802a14193c000e08b129f00002080460802033004134800632e308001e08004b108006bb00558d0032080048b003c28809a0557f4008c08001e701def4802809edd8700000c80360800a8b001b608084083dbd1000438801208007c3165f848014126b74000c12d414001c0801367001cbc80140809fdf000254802808007bb0f464480aa086158900011081181273800048049c500008073120009a080035903345c83bc7a7c8c0202080c01900417082e4208948013c1b1cb0004208bb39d000054801a979e8800040800e270033f0809e05270c001c0314ac0032080040f02f828803c080eeab000be0804e588b740004183aec0056080023b1765f0800c,
  0x34994000a6f9660007408d045700005880400800443015e58800209d7840252080398b012c7084ce02ad0c001808000e308001251f9f7d01024c144000360802f2900ae5c800a0581400030080003d060420802a08008e110c1f4804e0815a570017d0800c082d11f000a38805608000f111a79c80d60802e6f080d008056080017b08a91c80360c7328004c5c67f000780800c7707eae0800e080155f0013f4800608010390017488034083bdb900021080127ea37400d4080159108092482d00aedac002e1a1fd8000c285c30008408001df007db880140802fb30064c081b66f3d6c00520803e1d025050804408e7cdf00002880640d21e000540800f59000ee880060801eef00a9ec806803d804000a080b465001d58800e080571300742480041967dc0006080601101e76880cc18a2000030191d6000120804819000fe48060080045d00a05c8024c482040062080004f11b5108090,
  0x824b0f00069c802408096d100f2dc800608002330073c8804e080010f3f7ca48006081d7fd00051080062653a400cc080011b08004a901308d00182300c400aa440a880082070104015e03d8b8014e0e69f4008a1e66a800028e202c00781053ac00300877c29000064800a27cf9000123204cc00320800a6301ad58804c0803347011190806c0802ce9010878807a08011270f6ba480d808000e90c989c80940800eef0392dc80660800cb90b8920809ed15da4046c0841d4004a08039ef008218808a1c5bbc0096145fa8001c0800047080006d069001002c0a2d087000008804003d2180144037da0010e03b3c40032080281b08c360801c0802eb10007f8806c08001150369f0801808001a301476080600804c73002220802c08032e9001c28806cc4e730001c0803ebd00844880201d918800160609fc00080955aaf0000148028daf0340048080289f000b1c8014,
  0x30022800aa08069b500060480ac08018d900834c85761ba3500020188ef0005a7d894c006a0800821061c0880e61669dc002417374c0022311c1000200868d0000a08005fb0808a480020801357038968805808004d501b8288014088900005a08033730006a4803c90df940066080387d0005388016302d9c0044088fb5700004c8012080205104259080961a485c005208003fb013320809808ec34d000010807c146418000201f5a40040080543b0143048006080013301b648802a080d355003ec48084080393d005afc80560821b810000a0803608001010bd04482b80852a9500008c806c0821fbf0000d481fe081925f0008f0800408005153c7e78809e1fd90c0264080051b0231948070080067f3885e480780800223cf0cfc8060082123f00021c8032080019113de908052080864d0001ec8024b44584001e091908000208f714004642001800a4080042d2778708022,
  0x1d7e8004203ee940004080408700144c801808025f7005994802608003fb01c39080a808987d100004080f608101110003bc8010080009d0276b4803608000713aebb880180800c61036eb880b6080187d1da1b4800a080002f08001c13bbcf900665322840012704838001e080c3710013ec804a0494d8001c08002651e8e208002dd66b4009a022de8020a0b796c02a20801afb050890804c08009430067988008075ec802be1b88fc00d20802a2505cd2881305d8088001e0801aa7001bb4805403218400240800e2f00c714802408044bd001dc48062bb48d000247e7348000a08109570002dc800606a428006c0801475172830800e0809043000644801e195158000c028c000004081ecc7000a38803866c32800040805efd00d080800608364810001d4809c08001f714940c808432307c008a347a60007801f3b000bc6033e8000a0803edb0019ec80de,
  0xd58a40034096304500000c80600800e5d02fed48002141b80006629ab2c002408051c1036374801e03c8f0000c0daf48000a17d84c00320801147140e608046084ba1500003c805c9946e400c617c7d0002a0800853009e4480460801c2715d89080663ca19400b4081b2a7000354824006d5240366507030003e081359b0001fc800c06adfc004c08016690308f480d411659c00ee08001e7080031d01194103005264400002520b5c001ed3c48000300aa5600028089aef1000030801e08008ef004a648048080023914b4dc804408001d33a5454802e0800d3f011d60806c0e35380008080078d19b298800c0801091001be08006034c1c011a08048010006e0849680bc14001408005b3003a0480a608016e50675c080501f7de000300809b59000340800a08016cf232f14802c0882fd300001c804208df2c5000010804208008e91752a480603ddb3c017a,
  0x809f77000224804809b95750000148012b035780010080492b003cd88014080010f0700c0801e08b57e90000748022080232f13b6c0802a08034c9027eac804803f63c001e0973e00026081556f00062c825008000fb025cd4850c0800eb113d12c8088081e4750003fc809008019b500645c81760f0700000c0802b6901ed488046080970d0001a4800e3290c000182d161000047ba3980056080091d002704806008000a35923e48096081ac0b000350805408007db013be88018080388f0065f8803c0fd7e0004601c11c00241544f400480c83ac001408004cf04b51480120911c25000010802804e42000480800133080030104cd11028e08043270263c4820c1e3f6404240802ce1001ddc801e0800071599f88804a08004b100d92480167775e8007202997c0018080059f00555c800c04eec40030080a2290009e4803808350870000ac801608017bf0167108014055e8800900f0928007e,
  0x800a9957eb14801aa2ca900072097c48900001c80700801727033f2480ba0802bcd0306d881b0082820500031880e4082d91d0000f086240800c25035628801235954400268cff38002e0804c2d000c24802cabd4ec000a34767000ae080151f036fcc801a089d8000240cd288000471d57000500803457000e30802a080385f007d8c801208001190761c880040801c550db57080086464000004080078b019a88803630048c000e0801319090ad0802a080021d00aabc80e405951c00300803cdf008354803a023880002c08017b9003b48800c0937a7f0000108072b095ac001808043e101ad1c804e023960001c0848d570003a881260d89cc0714080042500ef7c801e0800407011208800609153c00082067f40060d76a4c004e08000c12e9c00802a34c39c005a0800e5d0020488076086ab790001d480380a8bd4001009a65c00684bc95c0078,
  0xc36f0000324e07c40040185eec00381f438c004c95a54c00141e418c00d036546c00f008025c001487b8cc008402464400360e60b00006080062f4fa4ac80360804177009d788010143778004ed28634000c083810700074480803b62cc003c01c42400c4081598f0001bc801a080795d0005508028141900002a080065b012504801e052a10007e04d25c000e08071330008a880600800dfd762508800c0801025229480827026ea6001143d6d7805da0809bcf006e4c804a319c9000280941a000a8080100301bf30800c0896083000018809c0802353017040801a085d64d00029c804608007cf02d1808024b0713800080968180010080026500c1388008080002f08000499bf1390006ce3654001608000f1053ac08036594e64008008002a102084c80b408002e323455480303f33c4002208049e70142688012,
  0x805d4f005a008270622860016208454270000e48168183e4c000e08021dd00089080b40ecf38001c076e3000022a8314001c0800241cb244c808015fb74019203b650010e08000e5080062b014add006647214800348ee8a000d8080125313bc3080080800d690111e08096081be2d000c3480062b280800103b1d98000e0801241000fbc8018080138100e594805e077a000066081caf9000e1c806008000890239c4804408936d3000044802408003770411d4828e080d565004558831208054fd0069ec809614bf48007603b81400063699c00042055d4c000608009c7166890805a0816e4300029480480809f23000d44801a604be800ae171fdc019c1b708c007408000e9021c1480a801d564001608000351c32c0803004fc2000e01f6ba0000a0802d9d0472748080083a357000104801e08168dd000370809403619802b808030b9033348821c,
  0x803ae500052083e401d9c8005808665770001c880665fc48402040818fdf0000b48188100002b53108c80100803001008f64801a129a9000d6080076d0091d480320436a00006a2bd8c007e0f5f7800fa0809ef900d3a48066d8e08800480261480014209920003a0801fb500285c800c3be914005a08003a9057ba08032a3b14c01020805243001d78801e536fe40058080095900369c803c08019310507e480540800ac109d07480a804170c000608004d501e7b0801a140a5c005a165718008208003b90800757006c9d01407643e4014a0754f00042081202b000a3c83000431bc01aa052618001c080062b0c5400802004fcc0004628c2cc00080c5d7c000a080c0910003f08012080009508004cf02e46500f00803fbf000474802008070750003948042064e0800040819067000240804e08226f100012c800c29fea400ba3ed498000c,
  0x4d79f001da035004017c20681c049c08000f10800191013795012e09ecf0000a49eef4003602415000560801db3002ecc800c18605c002a080026b00b8b880547b67300036080006708000890fe53500120804f850003208018b01370004007bff00072167ea4000cbedae4000608028db00cdc88002c63adc0088080055710ccbc80600813bd100282c807801ca04003804f1b4008208001fd0163508008081315d0005e081e608000bf08bdec854a08003730057c080180422d0005008001517fbcb0810c0814dbf00133880d4b13c10000a08079af001d1c806c0800e7d001b6c80300800b2d032a54800e01e998006408004e117c880800601f32c002a35aa20005408006f1006e58801a2bc24400580a5a44001a080125f331420803618230c002415d6f400360802c39004dc0800c0800071066e18801c08000bf02b3b0803608011d103222c8092,
  0x19ec18002acd436400560c11a8001e46e01c000408006f101cecc802a1889d000080c0920003a0804b490049d4802a01f75800027447240046398808000e083184100014c8082d1b3c800180800959084498800c7ecf6000184c4490000215460400b42e1b8400f081068c027008025f9000d7c85460800fd30090c8812c0a7d200024083fb390000c880520802513038304803c05fa0c004208cf52d000048801808006a3014e98800ca76cd00044082802b000238801c08051c1001590801e076f5c00021110d0003408008e10770e8801a100001f73aa8c800a08029f300ca80801208022a30016a480207f13cc00160800043b0b290804e18621c000c0800f5920f0dc800c080b4b500123c804408002ef042f8c800a01b8b8004e4f8c24002a080072700259880321185c4003009efe11000014800c08001070587cc8106,
  0x8000e32322608002b2cdec002a08021c1001528805a0800095040034807e06d0d8000c0801c0903adc08042080a72300a5f48034080a459000f3c8008053dd4006a0800d6901bab080360553a4002c05252c00d81be4a402fa0800b890a40d8803471aba004e2b13a6c0028022adc0006a16400003e0800bb729a2fc80be997b1800360801b0503e3948036c7f6b0007e08008f500237c8042523d70002a19b1d4003c0812227000264801a8c58d00070080006b0800481055b91002011b5b000281a19c00062037b04006c08099af00f10c806a08002813da730801a1420e40022051738000642e7e4003208862d50000288018040528001208010b10012dc8042134870004c0f50880404082d3002b80803a6700070081f0080016102da20808c0800c9520c0f88012c65e9c0064d4d5f400444c205c0046,
  0x8006a303e9d48010bbf7dc00022b2820001608008bf6998ac802a61656000380800ffb0f9f10804608010250219e4817c080631d0026fc8108080986b00a18480960ae050000a080742d006264805686c1d000b8602d000006080033d006fcc8090082f935000264807e080154900e80880180807d3b00dc9883200800e5900122880601ce1e8003008395ed00005880285f6028001a02c974009a08000250bac9080205ab95000cc0b17105000008803a08007db01fa4c806608001eb276ee88006021d2c000e080718300287080221a2c5c002408006474be8d48072259e60000c1b5418000808012b3098ea880cc5610a001746319b80082080ad0500c96c805408006d302e59c82be0800047080009d0d1791005401d8c800360a4bbc002c3584fc03048328b401a40801253001014804209e43000120800c41686f4c80560806ca1006100800a02e3bc0006,
  0x8022670e5304809c07af44015c080489b0005cc82e6080010d2a1e30800e081169f000d3c807208007bb073630805208138c7003ffc8002080427d0012388010083679d000798800607f644003008001cd00bd6c818c10f974000608024b5005ef8802c080048b18fee08034080103d001338804a080135d0078a4801806d1ec00420803373003af0802e08003fb004614819e08002ab049b788116086b9e90000a4814abde4e804fc0a5ba0000c08313e50007f880182f8f08001a550fdc007208058d3011200800601e4c400644bf99c00123636180014133f60000a0df22400500802405006454804808477c70001f481ae080018d077c408080080470f00464080280800e71001b908018080051511f3408032bc31a4006a080011b00d8d88066080107b00e13c80b40211ec0036080d2350005b88074080016f08002a500aa0100a2080036d04fe9480a0ab102c012801b96403480a1fec00cc,
  0x227bc80030081068b000138807a02c0b400583f5a6c01340c847402200800e8f00647480260cdc6000600e94a0001636d3140044080038b00446c805408080bd00031c802e1d4c18001808002b308005a70093d90066080a5d30013448096100001d2040c080240805ffb001608806808005ad048ea8833c0285d0052608011c50070bc8012081a2810000c080201d7680000a03c47400660800b57001ce0804208394c0006c866100044025a3800060804d0f00030480229252a800922afd9c001614dd68001e02ccf4008a080064d003a3880140819d270002908010bdf930004208034a5007cec80800882f7f00005c800c02060c00166622c80026080944f00062c80780803e570003d4805a059498024408008833992708206189e5c000612aac8000a1508dc001e060a08000e0815dfd000fd4802a021fe80036,
  0x801a2d0b2cd0806008001a3068e70803c2407e8005208005932e7e148042080078b0023d0802c0a0c465000008810c2d5fa000540f8838005a1154ac00c205e0400024259598007638e6ec012203deb801de0807d9f000b04804808211270000cc80440800959b9d6c4816c0e1abc011c041c2c01a408454b70003ec814e080006b08000b3c98b81005a1e237c006603330000265e519400940800e2f008cdc803229dcb800160803c530009e4805c08002410472b4808804941c00bc02e6640090c60d9c009408005270800655004345005a0803023062ac0804a172004004005ec74002c0895d1d00002c8028080041921faa48042080007115b28080d8d8ed90039808015250020e0804e08002dd3f00ec802a08403ff0000d0805e248d840054080acbd00183c809608016d905cd608212155df4001e02d440000c0b8648000603b2f40022,
  0x80392304f7c08082080019126b1c480de20c1000048140010004408007eb006748800c0f9350000a3c4914001a087038003608054a902e3f48012080003d0952b8808a080094d00e2b481b4d0d60401d6084bbd5000310808201d9c4033c08161270001d4807a09ab56d00002080580244b000661562040008563e6c0076021f48004e23b1dc002a01f06800860dbb4400400816381000264805c23bff4000c31b8a4001e2e93a000300800a6f012200801c6e0b98009209254c001218000112ed980803a080048100729c8062af8dd8001808528f100003880ca080071f2daa4c80d803429c05ea04b400000435bd2800240800f5b0a53f080620803001002324801e0800935002fb0801ea85c9c0010080085147f2ec80320803335002690800c028e8800580806ca9001308810a78914c007207d7100060,
  0x185cbc0048164eac007208012cd011480801008033070088208008080042704e23080162e3b9c00140800cf10016f4800a0b01780030080015b033b28808c080a5c50003d0808203660c00c0080098f002b4481f865ad1401320d780801986bfbf8016e087a1590000548014c35fbc0024080e33b00036480580939aff00000c83360801a7b031e00809c080ecf5002058801208038e1007f8c805c080157d0033f4801c08101ed00078c8002043850000c0d49c8000601f8bc000608007e103c08080cc0b1ef800061d0f14000608bd2c50000508022095cac002608008e909aac0801208001990090c4801807a7d400060722e0026e17ab34039008000f108001b7192f8500380808dad0050b48028081e5bd00030c80140800a75006a7c8064081208b000654801409afc4001c0800c610025ec80563617780030080110b00a01881c00820dd10001688032099168d0000148012,
  0x80193301a118800821b438007e0856cb300002c8018282c34001c081d2d90001a4805a6a30b0012c0260e800da3575e400700800359017a848032080006d119a40800a08005db223d6480900804eb500059481b207de7801aa06b1dc002208048a104a6108048447f0000540800029136f08801e9c5a0c00d2080052f0036a881f40806f7d000df0803607622c0004080e60900063c803c0840f27000204802608079af0005788054080385f03ef9081a4085479d0002d8803a080058f00c084802408067ab0174cc801408078590003a480180803b2d001ec4804c0827ac3000174800c7453ec005403d49400ccbd3d44003cbda1c4003e2fd41000940fcc7800560817bbd000614824a08047cb022a8881a608387490000f482f8068cdc0012080a7150018d880c60581ac00320801475002c788022080881f00057c801a08007570db94080840ab6f80028080006b033108807a,
  0x25cdc013e0800cf7004d6080600800955030d6080660808ba30001cc80be08000971762688072073ee400423291f000140803ebd005488803ad595dc00b60819201001d38802808293c300007880b44364d000a808054610007e08020080076d03412080160809ba700bcdc80840800d4f08d5dc80440458ec006a0800d8b013b90801808000ad24b2208134084f5c70000c8808a0e54740096080fb47001e688574030c30002408008bd460de88018080016700e3b8802c08001b107e4c0800c0802cb7001b5880ca09b704300000c800c100004708d6548036080022d00b430802a0d3914002008001c10104e4801601e6f0002c27cc38003408000f1080020b01f1d10008080247d002480802208008c3002004800c0800c9d0110f4804e01bd68000808287570000c880221330d400180800a3d02c5bc8002036100000a089601100003c803203d6a8004609118cb00003c805c0a33fc00520235e000b4,
  0x10f27c020e19d3e8021e080de7d004e34825016c3a4000607b3f000022809240052114b28009c23463000020ba3ec000c8508d4000608001190c7238804c056f100272080003b080065306ab450012465478001003c82800b01cd8d8000a194f4c00185ae07c0080141b8400c40803ec5000c24800c08002ef0d6c2c805c0f1454003c566aac005a081f41500008080fc080535d001c5880f6aaa97402b60853b000080800b7b4797a08064100003d08000c5041419000c08193e7000cc08102371934016a9f365800a644280c00e601e050000c04c3b8005a1e640c00340220d400300372b4001a0577a800460e92bc007e080016f299d008018086ae95000030800e02b6940088080083f00494480ea08001af08001d301209100c80802cef04d8408204088e86d000038817e088ecd50000b481d0,
  0x802a25000d4080be08000b508000e333ba9d001e080b26d008c588026080283f016f6c800c0a5a7c000a080312d0005d0801e080077381131480120808d710040b080320803b530005b480226f7578002c081c8c10006b0804c081aeb500046880742f9630003606f27400cc08014e719095480040584ac00480ac55400900b394c002c01a7c4004c0800e570ac9bc803c31418400ce0890f000040b2c9800601473a80074080d40025605bd1c022a0800e7d01f24082d01c6ee0033408190bb002658800808004071da7b880302304b800160c600c0030083414700015c800c08018ad0d89b4800804627c00520478b00048067fe0003c08004270099a88020080375d005fa8800408018f50143a080060b0a8400180804969009c3c801a91e2f000540801625030d588034081875d0005a080140803109008a98812c030160014e5bef840008,
  0xa01bd400b6080089f003038801e0c7a1ff000004807808754c10000ec81b640ddd0017a0f8d7c005808003fd5a89dc802008028bd007f9480220ab40800121869fc0060057354006e08180af0002188040168c48001e0805e7500026480244b91a4005c0802605002044806614fcc000940800905742f988284080035b05057080580800d4f002a60800c08000e508000ef043a29002c08007db00353081500328d00288082fc001d40801d9900d1d88048082a9800700801391007ea8804210000612f86a4804e09906fd00001880247b0240007899a770003608006790e8794809c37ab5c00242433e4000e08044fb00161880300b3dee50000088012026d2c00127364e0004601b36c006e0800b890fcbf880a2020e7c03be06cd9803020804337003b548024cb55040046231c60004407f258005a08003ad05fcec801c42aa0400b6,
  0x80244d0027a080100800eb90db3c080201b1c0000340803335000be88038a15988000c08001e716d69080e8080011912dbc081e2368ee400f60db0b0044a08006fb00b4ac8010410d240024040164003c0822a930000b48086a82330001e08001cf33ed8c802e0802dc7082c08807808cf20f000078808a21ff2400661115e8007a0802ff9053cbc802a31856000585cc85000501fd450001e1e7b74005808059f30066e4803c0817cdd0000b480ae02b0b0004e0802501030f248138207bc40068082dd3f00007c809a0aa7c0000c08005d1006af8801e0802e03002e8c80382826ac001608009a30047d080300802e57053d9080120801c73005a248054c7134c00c03f5604013e08058b500bd488014044300001008002e7005b20803e07cd6c027445273c03022a4318001604d724000213df98000607d0fc0004,
  0xb5a8ec008408058c70070a4804808f7fc000806b21c006a5f1c3001dc0800823016ca88150080497300a988801c77c940002a080046309b244838c06065c018a08002c5037740800c1d8908004e523f2c00060801f0f0a7a00801a027b840046082dfd10000c0802402a55800260803be300c25c802e0803ba700d410807e081ab2d00173480020802d9d00ec508066c1994c00040800c2f7f51a48014c8fee4000a033fc002ccc6d168009a097e5d3000024802a0800043197ee0802c0800851096ae8804e39ed6400280805107004b9c80742d02ec002e5e591800680807e470002788142080467f01af0480e0089f43300002c820e0800edb11cf888174028080010a19727c000c1075fc009a08026ef0832e0803c757fc8001a1cd414001808051a3000db4800408067c10066b4807a30a2c800900247d800a008007090cdcc88044,
  0x800b650180a8801a084ae0d000064801208121cd004360806601b544004e0631d8004807eab8006608001eb01d914809617af5000280b0fa0002a08001a308005cb00f6e5000e0803a4b00049080100a52100012071514001a7a9ac8000a09499350000248032ba5fc000160800029080018d1d2a7d000e0801fb50049b881360da424002c08ae24100007c806a06f420007e080009508000ad0e453500c20800d1313f760814ac2c2cc072ccec23c00662471a8003c08001c1099350801c58b58800149f22700004080008908002d712e7a9001e0bda8c001408031c300be94801ebf9a5800420804e5f00035c800408000a70800305022285000e08006110119808034938028000c04ad000026080065b00b98c802a0801b3b0040a0808874a8d0003c0625f800020800ae503495480040ab51c00902915f400f60818805000540801e080151f0078848042069f00005a,
  0x80006b045700800a13eb34003208009c7003d7880b46a38a00072080018505f5ac801008005f33b226c804408013eb009f94800c311df4003c30b264000a0a2c30004a08017f5001dbc8028c7b81c005a08003ad03ea78801808000490acab8809808000b5147908809c100f400054342338005e85232400fe082fb550000e080fa080246b027bc4806e08043cf00079080120800a57caef7c80180800cb5001f8480180800373383c148016080023301b120808a06de9c01ee0805c870006b083960800b93373bc4817e08104cb0043988042080218503810c80020820d010001408040432e40000e02a7ac0006a5996800240800985013970800a02d74400a40c5b94004e0807781006508801c03d0e00012038a8400060802bcd003150800e03cac400700804d0f00182480260802417007a9880a6080726700ec1c8030056394014a084b97700004886c00801bef0441d88018,
  0x802b6901317c805a080092b8986b080140803c97058ce8807e0805539003c2c80369cc4a0000a080eb01000534803608013af00a7a0812e0801655155dd481d40b5664018608050b702a0b084e008da3a7000050805203a83c00129f7f68006c082c18f00033080500803dc10216d0804c373488006c0800053063ea0800c0802a4f000fa8802c08005db8e7ad080ac0800407004f3880260316ac002808000b5026f64802a080011b2a6d68800235af4c002a080c037000310800a08003f5024e0480a408090c0016469c68021e2374ac0010104bbc001a023ee8006a0801241095484801805a0cc00126a6230001e3a620c0092080481901b7f080220800cb9004314803808017d5159e54802a5e5ad800ca094a4c700000c801e059778007e1b228c01d0084d82b0000c48042080135d01f6888034020c1000442bd25802aa080274d0177b482dc128454003e,
  0x80004307b4f8808008046cf0065388078080014b01ba18801e0be5405000004809c0842cdd0001b48042150310002a03b8c4000c2d2194001e5f5858007c08008f95701b080488611e00002020fec00160800f4d5c1bd0803c08002813aa7a88006080008908000971cd70d00140800a6f003d7c80221f05c000320801e2b00155c80722942c800f41a7e1004f8080001d4f2a2082a62dcb040006024918001a06d84c004208001370bf1d08004080481d0011b8804a0f427400242276d400280ec5ec0062083cb8f000178800604e83c001e0801433008950801e1bce1400b40804be50096f480220403c800060800b93001884803804a4a4003c0801607003ba480d0046a04003e0801aad001f5880240805aa100e6f080b861e8a0001a0804ec10063ec80542cd44c00ea0800355b8d41080040804b43007998801a5b09fc000c08001af080064100931d001c,
  0x9b624800463f483c001408695090000dc80a808001c1080033701294d006a08005cfc09de081020202a4023605c5f006f40e9f5800904443a800080800ad90d9e68801c0830479000420800208001a303bf9c801608008c30a4c708008080018500cda0802213880400141cb02c003c0804513015b2480180ab7cc004cdacfc400060804f2500133880721b840c000608577810000788026098a5e900001c801e8bb310001e03fd24001617545800360c093c00721772e8001e0a4d24002c0bb6af1000004800c08002ef224f248046080221b000fc0808c080601100f538801c0800ab50238508006d102ec00200801da701610c802208000ef0901e0801801c65000cc065b9800de0a9dac300000c85182734c401b071776c00b808390910002ac80181b64ec0038080332504c64c803a08006ad017a78801a2610140024283004006a,
  0x6012c002c0810b9b000124804e07e5900018648fa000c408074dd00043880200800ce5011b288274ac10700578080002b0da5c0804e63821c0016080007f59bb1880680820039000298810214910400340804e6700285c801e025380006e0801b2502026480102a7ac4001204f9e000680800bb72e93d0803a46b84c008a09f1f8000678fd74000608003d7744a50800808008a5001f60805254af7400080801ead004324801e08007f71d0690805a082f93300095c809a2964d8005a080013d0800407023a6d0012080d8bf00069082e2081205b00015c86d8bf39ac00087a525c0018080321d00b2e4806430410400060802225007b18803e08002ab0b8b64800a0803209003d68802a04d87400020a0e40001e0800d4f002284806a08004694dffd08026830a940066151d78001812c7280096109ea4001c1a58b4000208b3000024,
  0x894670003408004c700e2f8801e0800a9f2b2a44807408042d300706c83f608ff18018a748314009c0800e09030c9c802c488054002a2b3ea0008a080092b5280a4802804c14c0078020c3400c0426e7c0050082b3d50000dc8004080a349002334801208009ef030780805c06ae680004c827400038096635700001080605b3510001602ac0c012208017330031a08096cbad4c008e4d5d5800240807b8b0002d0802c080060d010958802808014331277b88074080a651000500820808000bf10e87084f8080156501410080080451f0001608010af02ac54800806a5f400223542d0001a080148d00d264808a064a38004c029cd000141f7c980030026c08002a4bf2fc001c08083ed000e948014d09d44006ac38880000c0800281799c08804e772a94002a0803299002b98815808236a70000888018946928000a,
  0x3235800ec080b82d0009108250081447f000150808a1a8f74001208000f101b258801e12551400680765f4001608004b102d6c0802c0443a8004608000c712684c814a020ef8003cbc709000d408cc03b000028804e036df4000408002cf009f6c805c0800fd105647c811e02913000980435e0000c0866f47000038800608002f918031c809a3f60a8001808ce98003201dc24001e04559801ba081653d000b0481fe0800067080007106b509030022a0580312080128f0508a480540ab1d4000c080c473000294801208006830c09c0801a08346ff0002ec8024219b840018a7273c007e767d98000a06bb5c0002080267b004d008028080062f0062d080980801e17011680802e3bf40c0066080f2bf000558802601fd24005408044290079848012092b4001ba032db4002c14462c001012c09c0038080136711dd0c802a,
  0x80dd8900018480700d4bbc015801ff0c00060a04480058071928009c0dbfc0003c080050900c528805a0802db3005b4480208e024c00a8584a7c004208006490d8880802e08000ef02d12c8036080adf30033d88380080085f4b6bf880185666a800d20354ac009c08008f9008ee48064029f04000e0800133035558800a08001b1080033b03c93d002488dfc400080307c4003608002a1b493b0801c05abb800e4cb4c9000480812d910001e080e408002ab2490d8804a084626d000434805808452470004ec8090080008959b314834208042b5030c90808c0837ea3000148808e080051500d3a4802603a5d00066c8f3fc0048198f7c01b001e38c00180809c6500ad3c806a080035b004890802605ac2c017a080016f0bfd1080840801669304898801c080153d018150806e080137b003a0c802823418c000c08009eb05ecec802a334458021803db580040,
  0xa7400800887778880084080003b0800233279ea1005c688c48005408007ed07b44080b408088a5000a588028066d680014031b2000240803b23002618803a080489700f4a480b00804a450026e48100024b3400ae156b2800964a75ac00e608009efa512d0813208004fd3b872c800a084939d000048807e12b934006e08015670352a080c0080bfe10003e0802408a29010000388048080149921635880187a9d98001091b1f801a4846750004808e60b1000060802a08003b900f2ac80c80801ac9000b9c82ec080721900020480020bafa0003a032de40012abc8b8005a329a9c0044083b8cd0003dc80fc7803d4005a02d46000400807aa5006d20804e08081df016104803038697c00cc03f9cc00141def0402e0082f03b00099c800e0b3e2d9000008804008005d501870880200803ba7039aa880040803121031680804a165784003456b56c0020,
  0x80c77f001900805a022114004e08070ff000590804c0212b800300f1128004208090730002c480de0806f7d002148819e0802c4100db0c815202835803e45921b0020a69c9a4001c173a8400960d80a8001a3baeb400580808b13000e34805a080109d303e40800208003a90b6b548006339f50001c0d34e800380309c80054636ca000a001dfa0007206225c0008080047f1dbd5c800a08000a74b64c880f092ede800500800da323b6a8810608020c3003c8481283790f40064082946d00063c801a0803e0901d44080400282c0001808000ef080031d02685101740803103004a5884321df034000c0817c65002454800e32e39000403c2af0001a3d3b1c001238a6e8004834c2f8001c0523b0006201f61c0034bf2bcc01504a37b400320c9ac000660803d9100841c80b2071af000ec,
  0x8022030014b8802a080009d080010d62738500200836da50000a48028c7083c003004994400e408b12db00009c801e0802c09018c00803627a08c0236080dac90043d884b44a5bc0001e931704001a02a470002408054a90005a88004100001f410d00811c1c7368007e0806607001e34804c225fb4001237d6700002d53a840040080334700368480380801915061bec80049f5e14006084be2c00240800107028bcc80e608003ad0292c0803c08005653c51688018080dbf700159880d893a508002808001f700e718802008024b5090488813c02ad2000e00800293c939e08214080a05b0040f882a60802d1d00fffc8204080028d08003b900b365005008000fb27505c801808005570065ec802401cf54000a7904e800542a651000201a3710004e0800fd304ed1c80520801efd0015f080121fa66400203a32ec001e0813d15002590805402bf18003c08001390424708048,
  0x1b27e400fe01a8d00060083d9a3000670814208002b300a53c817008010910023bc82bc474984002a080062f00618080c8080075507585080540804465015b78804e03d84400420800869707a58801055be5800c60802861000984803e083d399000200803650c48c000c1ad61400343cb39401ac197e54000408009eb9e3094805a09270000360815cad001b3c800e080337306f778807e27854c00ba080016108002e300cef90018487168005a6974840006a5bae8001c07c020003e02d22400180805e750005cc8010080032b00e544803c189f6c00120819e8b00022880660a8b7c014004b48406580800d0f004b6c805c01fc34001202eba0000a08025cf039ffc806020b74c01761b8f20000410195800384300b80048080138b005b1880180bf1880012359c8c005803cfb40068069c2c005e,
  0x801de10071348020080071307ea24801e08063eb01ff7880160803fad017274811408000bf03e5bc81020801f4b00e9d081a008052c3035030807601c53c00ec2b3184007e035b7003420800ffb00257c805408228ef000cdc804203d8a0000408157c100148880080800281011378805e08015c505c43c8006dacdc0006e08010e7090a2480360800d55002278807224614c0040080048b04544480620800a57034210802808003df2dd98080540804bcb004fc880063bad44003c0c2e5c01680804789006fcc80d408297d70000d481cc08061870070d480b414d30c003e0ac82001b60e7ac401ae137b680030d89e8801040800f470039d0812c0509d8006408000bf07d190802a084dc5f000054801206ff18000e0a3c34005e08035990212408014080276b003d88804c08000a7080031d015f0100ae1af94c005025ee6c00060803ae1002c48803c08001b101238080463dcbfc0144,
  0x1714f8001a080048b03fca48072081d1bb001820802e1c5744007e025cf8003c08009550192f0801a080065b008df480220800a85007848800e035f540024bdc9c400721aff3000360801b6b044aec806034766c00f610b9c802740804289004cb081c40802ccf01a61881904b9ac800540802ae301ed8080060f1a34004201ee1000482ee3600014080c71b005b78801208000a3080020908d89d00300800355036d64801655606800140e3da00094080742d0015a8802a0f387c006e486fe80052089435b0000248020080022d08002d7007055030608226b700083880b40807969010ff0801008063c1000570805608046c900aa8c805e3cbb680186080109d001404843808014a1041e14804e08001f708002f9048271003c0808a230048d8808c229a80001208045e300c7c48034080064d34c5e48002081aa41000b308018080748d002240800c4c86c8007023c0280008032a28000a,
  0x80625300eea8801c080010d17c0d0805a08162a90002dc803c02fe8c00b008019a9001934801e08025f700158880880803e3305734880442ac550002e15cbac006e05d1a8037628da9c00360b8f20001837a9d0003e3426440012080036d49379080880801d23004c80802406877800bc08114004a20369e400380801127026b7c8004080d42f004b0c800608001c900abd8805a0c5e740042080001108000830ea9c10062102adc000696c290000608009a3002f4480280527c4006c26cbec001446883c00280290ac001409eadc000a080775d001368803e0297ac030c04d47c0292080c1cd000e7080720254c4002060ffec001c0800133080028707131d003016920c004a0808a6d007f008024041078006401eff001e00800d0f015f9080269eb58c007c0cd64401100c845c100000480540804eaf00070c80d6,
  0x81a6ff000bc480ae0802a010022688006080417703e934801e08001d303c120813208085510093b480aa080af6d0056a8805a0800a81dc6894822e0800095080010d1579e902221631bc001684ece8034208181810004bc805601d76800460ccc54001e165030003c08006655005c8800ed33e74002208115930007988002080044f19c2c4803a0801a4d0318608054051828007a044d6400280800c2f87b73c8054080166f048e64803e333dd0001e0806bbf00330480480c3c8c7000004806a0802b130abb10803c052998001e08008bd1319dc80de28000030800071d4a581002c08000bf140108805801d6e80024080b105000210809c364b18001a080008908000df073e4d4202090b4000440800101051028801c0800305357f00803643d07c00262e479801920864f5700011c8312080028302f30080a008039a70012c0803c080059949f81880120512dc001808144ad001e84802a080006b0af0e0801a0801cf3006e148072,
  0x1040c8006408020c3008070801e0851d9d00003c800813deb40028137d3c007e49b048008c0f200000100800b470a19a080e4080397d0509588048080008bbd12a8803c080663100eb5080027d0d740016080f5210001208104085638900026881b4080003b080055108ceb10020080051b13d390802804dbe000241a4f48004a01ea2400522bcb60025808067ab007d1081be08005f300625c8016210558007a415c4c000608000df08006490200a9003008001fd00d6e88024080187f01b3e0807c1887180104080d2a30067a081600800ce30e6820802a0801f670465cc8092080009d0c72e88004029b200014507ad800520805bd5011dcc828a0805ebb000340802408000bf09d28880480810445000c68803c080031301c0f0801608a48c000e02db48000a0804a8f0143c4807402324c0028080074f00294c80440802069001f4c802a081c3390008808004035328003c080094d890a00801e,
  0x80008908004c104477900aa08003b900481c801e08001b701d2b880960805d4f00a8d480b2080850d001968801e080e969006d44800c129864000c217fec01ac03f41c028012c564011c031f84045a08045ef046098800e09cb3c004e082bfc10000a080168e0b24006c08a171300003c8020080c8e3000284801e0288e0000c1a93c8007c08000f10b05b0800608556df00006c808c85f13c003a0871f8001a03069400480807aa50047cc8022080b9f90008d080249aed6800200556a8002e0809881001014801e0d7130002a7413b400500272a400640801c2d1dce8c805a2daaa000e409f04c90000188066080015b08001b705bfa5003eacc090025808021b3018160803a08007d3011cc4812008002bd017eec843a08021c1004808837e0b1944001208001f304df3880461ac10c00309642cc00682e0abc00f48e6c5c000e0230480030,
  0x1be2a40084234bdc007a04a738002459b6f0013008018df00147087820288bc00120df7a8001604a67c00320803199001048802839b6b8009c08005f300393080140801fe100089880460804159000c6c8018080011510b66c8026082183f000b0080481c5d10002e5dd89c002a0807aa1003540800c9ceb08002c0e4a90009a08001852e722c806208029ed0bcea8800a0800985002094809804229c003408053ff0299ac80ba056928010483dbf0007808443ff000140847e08000e90c0e0480a80800dfd00b184804ab413a0001c0800097030c78800e36b734005e08011ab0871b08020080018d0c2fb08028076d40000805ccf002e0a9fd70001408014cb003cb8802410000ad63e48080160800a57018e4c800808012b500a6f48022064200001448561800180800aabab05488036080d9eb0008bc80ac08012d1080dfc806008001fd016ddc801e,
  0x8015670016748026315ae80078080258101898880708166d800180800949c04548801e11523c007e108d2000860801f8502893c820e08037070098e8800e08017e1000bec80540800191049b64807026808c003cdb9e640006cdd070000e08003ad09a87c802211f730001a08000bf091f7c803a0cab180044029900000c1f6258012c17c930000a21c66c001a07887800485b0f1800820800cb301926c837e080058f011b388032025a3c0022080129701a490800e03da5c0088081d2c00741d094405043c59140016080003d081fd8803c34d1900012cf3f84000eaad4100010080469d02505080f6191b2c006208c1cd50000408012080040900e1dc801c0800fef01b75c8018022eb40012080002908000ad0726f10030082ab1d000b10800c08259df0005288026bb8cac00482ffb0c00480208e4004c,
  0x800ec3030f948136082ee850005e885360c773e9000004824608000df080033701ee0100100801655000d2080020a23d4000a080222b00a7e880aa0462f4001c0800565038e8c800c043a4c0012080635f00f00080541a6d1800240803b9f0004b080140830a2b0004d880720528d40006035f98001c080021d0117c0809c081178b000108804a149b94028e08035710008a881ce16267c00820879501000108803202f704004208c91e100005080120800c730348f4800403c84c00024be260010008000c70f8ca0805408024df003df88036796f5c005008291230000c48162080056507128882e0612408000602a3e400606d30bc00080fefbc0022b033e8002a035f64013e0800b15003dc8842208cb6a7000014803c0816f5100224c800a080013308003590236b900081118f80066028ec4000c0801f0108287c804608037a3004c988062059bdc000c06c1fc0034,
  0x3735c00a2a02bd0003e0470b4005e080019102d4988002119edc004608004b107a8c8807208221110001ec800867f964002ea28cb8012832fab805e208007ed432c7c802a08005111f0eb0808a080a55b001874801c05a1bc006813870c001c1a070c00020823e910000988034080143b310110803c0800c733085f88012080671f01dc948078080015d080023300c12d00603b454c001a03965000ee081040900039c801e960678006e2d2324004c03462c003204f300002a08000ef00f6a4800a086f8f50000788012082cff5000a2c807e08003130153488054080003b0a4250801442959800520800425005c94803e2033d800780a32859000008801c08000fb015ea08032080013d08005030125fd00d208013bb014618803a2f44ec002a0807fcd000690805408008bf00bef88006afdcdc0012039e88000208016e504225c8054080397d00cbcc8012551a880042,
  0x1f2ca400580800047080017b18441d010408004cf0224848142080013d08003ad00ed9100960801b050412a4807e08115f100037881880819b350000c8809a08030550012248360080f1550004a480183bea94002611b5e8000408013370c0d8080862051ec005401ad34008e06141000320b8e9eb0000048078088373700016c80580800ffb0740648030081432300012c802c080ddcf000c4c801e08015b5004be88012080076108007c90030dd0034080288106f954809e2e0df000a808003cb4524a081900d4580000e052e8c004e0663e8001c057f300098201be000060800d79006ddc864e0a98b8002a08005cb004034803a0a9ad0000208016c3074a9480100800dff117bdc801808004ffc6ce0480540d0bcc0050080187f011dec802403e8fc008208acd8012608032170004d4803e080003506a7c0801c11cfb8005c0814db3001e50803437dec8003e08005270072ac80a80800463018eb48094,
  0xeac3c0038b2aa94004608004e10684f0809c07b1c8002408018ad006630800e0fd6f4006a0800de50765c0806c095d459000018805008010c900bc788054466ca0004c38c5380038080ae9b000328804603fb0400ae0ec790000e07bba40076080501b001158808a2317bc02b84e66fc002c080094925280c80460bb8c0003e0803eef004484803a08013690015f08014c03968000c08030010504b0805e081daeb001a4c853a08001e72599e08134081b149000118808e080efe90001748002080bdcd0004488010080050301006880260806401006cdc800c0800151010fcc803406e0c40006080102b0098a0807403a5c8003608001df019fcc80700569dc00021c3b38000c080004f08000a7047411001008000618b9e308018b0d840004408053e90002d8809c7ad700006a080322901026c803c08014bd00b0dc804a080096b0bf1a0809c082c8970001a8805e08009f703392480e0,
  0x800dab10d724803263546800460abfb4003c080f2090022bc80e0033bcc003c080cbc300146c82a4080177b18eab4818c08019a3001be4813408000c50f9fbc8018071c6c020a080a553005b00803c0800ec3011bd8800a01c71c00360807f130123788078032ef8001a80244400720362000040080008b0800277032881001a080c09b008524806a080096b018f18804208003fb02f364841a08002e300bf40802c0805261000cc88018202598000a081741d001f44807208043a9030b408024240d98008c080036d01cc6080d208003f120bedc8006087119d00017080280801273000de0809c02cda8003e886b7402d0b1a6dc001c0812d55000ce48030144d14003608015170d14d8800c60747000380804b5901220080040249d8008603448401380802d1d00094c83f006e764002e18da4000240aab68002a80544c00060800f53026298801a03b534001c,
  0x8001371fe88880660281c4006008003df007e54840486a16c00880801741000b3483c62d0f78001e5aa4c4005a039738002c080015b00d360801e0804e8500040c800408045c7000c3c80500800cbb18d92480880285e4008c0800577004b74808212df50003001ddf0005001ea90004e0800fb300d55c803a080241901cbc0808608001192785c48024080417b003a4c802208004450f826880ba028854004a368de000120803a6702ee8c80302a692c002a086119b000028803c0800e6b009b5085089dc44000fc08165b9002aa881400801dc5000988819c10000471867b08098081dd050001a0802408004a90b66488012080727f003704804c19532400680804b1f031ba4803c75ad5400960642e8001634757400306ca92c00321d480800221422b40008080166d00251c802846df340014081e1bb000a3c8012080120d00f5a880040a3800002a,
  0x8008410287588014080fc00018086750008208007eb003ce4815e08e27bd0000108072082188f000d6c8244080e91700114c814a0800277041c10803609a11c006c055e24007202a888002c4e28f0003608004930038fc801208000ef335cc0803409a2d801340801a3f04367081ec0800095276a8880160382ec003811e694002a080006d06e2288064080153d00192080b0020b0000dc0802159007cf8800e4bc764005808006f10024cc80de0800305010440802602527404c8080281f05a0a480580821bd500017480120804d83034170802a080001d0a728c800208008ef8b4ca880040800ae7002d30806008024a10006f080500800b7b0027d081300833c5900009080ce080cc8900025c801c080023b00a0bc80500c35e93000004801e08004c1c16cc080a2560da4001208023f9000b3881a20811d650032dc80020398900078149da0000a0807d45000e04800c0821da5000bc48032754430001c,
  0x52518001e0a25c7f00000c8018089e33300006c804e023190004a410134005a08005fb39207880040800a9f00d500803202b5c4002a01a9780004409740006e080346d03f07480042eaa6c00845ad8540036711f18014a083deef00006c81b808001390800757013f950004080023900a1c4804808028d900f0b4800c087f0b100005480620807991000af0803a08015c111f0ac803c129fcc001a0802737009c5082ca07249c006a311ce800125a9f84003c08002c5008ea480ba046e4801f86c8c5800e408000650ed1208068161fb000120800dd3099424801e0800779046f30803a0800f5300120c800e08003f50134e080060800b230036ec801811effc00a8080062b00519481544c9e3c004e078ff0006e01d34400b8080068517880c80e610d1f800a608033ad002bd482a80800dbd09cf7c804008040bd015dbc8054069264000e0800cb50114988058,
  0x2eb754004808f648d00002c80240bda24007808011c30154b48028027c54004e15af80001a34000c0030080669700ef5c800a3d5ee80020419578001c01c1a000e408001610c1cc880500851a570001b881440800f673acb1081b601d6440442163080000c080158f0a6458803008046390309d88008080051102a878805a0800dd509b0b480e837bc3c010a08000ef02a5e080520800355012a5c80080cc28c00240800599003bcc8022089ba5b000060800e133c1c001605a108001e0802b3300078c80260def7000c0025d3000880800b3f016bc08032867e3c0004080044908157c8006080075100f0788012080454900744c800e06f48800124cb5bc00820800133014be08224077048000606f31400a801f0dc03960ed8f00258bdb96000be08000d3080013701944d003e03cd580016d97454001e0805c050054008054,
  0x8002cf0318d081540801ab901ebb882fc06877000180803a2b000c40805a080238f002714810e080204d10b770803408006c5095ad8800c081937b000210804208000113ede348018080cdc10008f48026081808b00019080840eefd8001e08416ed00040c84c00a5baf900000c8054a7366400020800bfb151180801c0984a800d4023060002e080184d2975ac80268bc9b800ea02c77401d408003d71eb144803a080061f064458805408006fb0331e0800c1d0208001a0800c1105413c8016085affd000198807a04a04400240800cb30406dc805e6665d00012080236b0097448066080142f017100804e0806a7b001cbc801e08001c9068388802a080048b00510c802614c2a8003012a9580004064ce001160bbfd47000004834015dcbc021005304c00120813531001590802c8de218002e17181c008a094068025808011a707fe48808664219c002a0230980012,
  0x2611c004803c47c001078021c00d4051514047a080095900cdb881c29328840028080065300516c80fe08049df000e18801623daa400061160700050027a10001808000c105cba081860e17b4000405111400026ac8b8000408c040001835d5d0002a681dd4005cbd8e6c000a3854d000080804bf703fb60803a046ecc005412e6f400c803b1940138080199908ffcc80d812fa340052666150006eb3e3e4001c0802d650990fc80360801d7b0123f0803004023000240816cf3000108807e028254006c05811c0078080065596bf1c8258080349d017d248152080277700fb90801c8230f8006e0802531007a8c8010080dd87000ccc80d20800251008298803c0800abd0812a080240802a8b006108804a080041b08004b10053b50004085248f000354800c39d44c006286d16000400316e00008,
  0x80055d00e4e8803408017e9192b10800208006cd01dbcc801808001cf08002650095e500460801c55000b1080060b0124001414158400d208012df002a68801e0803637032cb4803a0a80a8007a026344003c080204700a8c48364080037709084c80d21f4f70001e0801d0900228c80661b634800065f9b8c006e884e6000ae080389900520c813c0884d0700003c80508b7dc4005a2dc3c8000408053b90006f080c86d2ca0000a98b9d40008725bfc003408000c50d4ff48096080d2610001c8800e04eb8c008e0800c771fe69080b40800b650412f8827e0c31ca100000480ae080008906d1b082f80e8d400096080804b00033c8138080472300036c8060080378d03b13c802a066330004208001eb032394806e075f100028a735200048080023303381080088f7a40000603b0540006b65cd80096080044555d714805408018e500091480a0ae38340008,
  0x800649002970807e04ab44005a1481a00062080291100066480660801ee308a470809c08016750077d8800c0801f99000c40807e08011f5009e4480d803d7a4002402ce0c003a852588038a1eaa4c016e080b657000348800e0810279003e3c800402f31c004208005fb4035c080ec073ca8000c085aebd0001f08048d18dc000e40332a80114457750001608010932e197c8014080d7210002e4800c049cac0046080089b001bd88008080035b02ca88802837cf0800020801d87048d0c80760800139030228819e03750c000608006f7014dc0800e19cd6c001801de9c00a2080003b0cfad0801208021410026bc801808ad42900001c804c1374e40018122e14005cc0f0ac00120802149032458802a08011c5005374800a0824c4f000570800e25285c00421a29100102080277300b65c81aa59a96801cc0804ce702dcc0808608052c30016ac804e,
  0x8000c101ddfc84ac048b0c01a4019eec00e40800683207d84802402f44c0046b34a8000180800d4f141f30803212f4340028585474003603bfd0002408001014b0a0880483a29d8000e0802f2704acbc80460807bf100f990800e08077d5001b14800c097c8bd0000148094080006517b73480146bb99c004608012710d00e0801814931000f0080002f08004c108a511001a42ab34007008000f1080064d015055006808038c9026dac823e0800bfb052b90825808001fd029880844c0384b800240841600030080092b204ac0808e307fec001e0804541002c588042080c2b3000ce480120c45c00018085faa7000030804e05d0840032080055110775080360260b4001c08096a90001ec800c080004f095f3480262e57a8004e08b36c000a0c988800e60330a4003c080038f5cc3e48004a67ab400420802ec10b49d880cc01f170002c0806c9b0004188064,
  0x29eef0003c080007f080016709df9900022247a40022080094f005f10808c048cf8002a08000e3341c3c821a08030fb0011708036082668f000534802a0804c610056d0801a08005ab01309c8048080100f04070c80120800ed1023fc880ee080565d00057c8014080261500272c801e08019b103f5788004080062f0afec0806c0800fd10af578803e02278c00a00801675000abc80980303bc003a0b977800d204b5ac0152026d400478080827b005bb0822408005cb003878800639880400640804d5900042c8032080125f106b108018049fa0000a03f77400120800c1110a38880080801c3d089c98800c080020b0157c08016080024b028f5c811a08008332c1720803808006a10a5af08064080011901105880180800c410059b8805408a6def00003080148df8c8002ea7199c0008080103d01f93480a8085748500008c8160131d3c006620cb20000e108bec002201cb000062080031d00503c8040,
  0x8408830000e8806a080003d080043f13f1f5006815fb2c00e808016b5052ca4813e08066f5000408802602731c00040481a400260809ebd0003f8807e081ec7f000404805423983c00420f69e0000a4fbaec00ec08012b5004534801e3d6c58004ecafa5c004c07ac1c005a087087700009080182d1620007a1876cc035808016db001af480080800a210057ac800a01f1e8001e08a202500008480b45801dc017446bcfc000e08000d308004cf0186d100880862e0000c0770580006081e3d70016d4800e081363f0002e08016cf029400366f58980074095f200042080181300dd2c808a3912f80036592ba400760821a790004b0802608001996f901c803c08008511e7cb4804608026290527a0807a0803cb500db4c8054080352d004ce4800608099e50033b8803c081700b0015408190042ea003ce0b9be3100000480061f5a18000c080c881000e208028,
  0x800c910605dc80021a3b78001e0800a3900aeec80960800be1001ea0807cc4a718001a08013d90021d480222c9e50002408000c709c1f880260823419000734805a0b2a2330000088090080195b04d15880c4080009d080016f1ef301002a026fac01080800095039b04804a4c90480016080f0d30026ac805a08001cd02c08880f00800239bf67d88104080004908002ef1dc541018a1b4fd4021003e37c02cc027e6c002e0800a8100c1f880680826aa300045880046cc0c000500800e71005620802a0823819000e84805e08034630138908038092f76100002080300864a1d000040802408000e5533bd8805e0981ec100000c8074080269b0bf90c80540c06237000004800c080d187001f3480060802209000d48801e19ad5c021608007d30d3b20809a08003373e2dac800c07cefc00440803c29003e14800a92176800543b9e50010208001cf00fbf482060801d75001d00811e0800ef901aa8481ca1e49d0010c08006cd00cfa88020,
  0x803c11001cc8802a0801a170070ec812608005930042d880240228c0000670a63400120617700002080aae900026c8022080003508000a708ad39018008008a501270881388708e8002a86898c001a082883b000530802415e60800760803d3f00113480242d3bac006e080173300ce0880420803d7901891c801208085d300059080c054bcf000b208687b500002481f20800d8b01678881d6080362300053c81d808002590c279c80420804a45002988803e9b972c005e025e3000380800a93011a80800c919af80034080085f4f2c00800608001b7058c8c800e5f2df800ba0f19640012026cc00060080150b00128080ae02807c0024080040f00b63c830c080306701387c8028884a0c0186080181301ef1880120800305012edc801e6f3be8000808070ed0136788012080024b046f3480a074add4036208047990014b0818a080079f002e748050080431f0003a480240808ce90003448004,
  0x801093036560801608002770117cc804e228cd8000204ab2400701000047b227148006080142f051f18808a08000fb068b44807208004a900675084ce5c892c007a0b4160001c063ca8000228889c000a0554d000085667800006026f240064080586f0032348002080e3c900048881ae58742402e80801d1b054ad4804401cd6c00300805c09001694800a0802ff9003480802c0816bd30003f88018087b707000148801608006ad003ad480120aacb800140a4680003c08016bd057b78802a98b87c00220800a8501bbd0802c0800ec3003608808408005e703dbd081560800f170970c481f20800359545380808403b25800a207bb8c0018080020980036c8082053a000036033a44000c3156cc008a080598900c0488134080191b00460081020207f4000a08054e90108488042081ba090000cc8044080271906fc74823ac127e8005815a5180048,
  0x800dbd0a75f4803c59b63c005a080064d002aa080240389d8007e08019cf12aedc80ee0800c1119ad00802608006b9002a94805e7b7188006206bd7c0030401564008408974bf0000f480e815daac00560804bdf02783081180800419009060806c0a05180068081564d000418822603cc24015c08000e908003590266c540300800101035de4802408002ef0055ec8026092c80003c0803103000698800cd08c50006009bff0001c080006d080007103e62900740800b99001510827c391228047407a7b0000a080033d00a9ec801208007db0048788036080038b00453c801a08000e31f9fd880240800c2f032b10800409e5f80096a1748c002459280c001a2b4c60003c08001af0098f8833c0800c9d8839f08022080205f001434803008000bf01ba4480180ab5e5700000c80b408022db0018b480062ddea80018325ba8006e08032f90017e4801208004091229f88064080485b0035108008,
  0xea1e4002e1656180056081263b002c748078022d6c01e40800083080016104929d028a08000ef5cd740803a0ab03c033e0800f475eeaf0804808234cd00074080420808047009934801e15d880001e82940c001c02a72c00060806ca90003008126081958500014480240806f9d000774802408002dd08004430122650048086f79f000024801208000594f33508020080384b015eb08076d21d4c005c01c144000a08c31c30000488026081d1590006a48058080e77f000804800c05058c002a08021f507203081140801367022e78800e080043f0942ec80300800af100305c80820803565002b98800208004cd02f98c807602b18800c608058c7004b6c814a080058109484882a008045e3002aa880187e037801c20803ee1001e5480380805e0700080c80581fe8dc00200f6bbc00341365cc000801e8d4007808007ed08ff0c806c026e04012c036e1400280801e2b0009e4805008fcead00001c8018,
  0x833dff000434852608008a50186c080380847d610000d081c2030efc00a6b27d0001ac1f2628000630b6ec00248fefc4004008029030049ec800c276294007808009f752acc480080800871015884800c08020e301f43c802acac3900006080e6290004fc80160b8a8800840805d470016b08024035bf80042080006d08001a303243d000e08074410023a8800a080080f002a3c807a2526a000a2483e8c00643ec64c00260802ba30041c880460800cbb084e7c804e088f2bd000120800c080015d037668823c080018d08001cd115cd1012008046b101c570835a1096b403044d97fc0066082238700010880249354000006080652f000da4805a08027190018c08086189f94005e08165010010f8800208003cb006974801c08007db001e2480261cf5700048080042d4625e0800c08130e10038a880460831cc90000fc80383aa0fc008acb100800160801931006a2c80960803bcb02d9608026,
  0x80004308000e33533210006080f17b000a948046080ab89000228809c0801f510d51508042081f31300120c80de0803b9b000750803c060af800080a4d5800be0dfaac00b69016a0000601bd34007008006f105481c8014532c1c00165f7720003203242c00f60805111007e108322083373300012c808c14026c005e0804f07000d08807e03573c000808010a30206e4802432165c001e080291106d348801c08000950abf30804208007ed00332481804aafcc01fab93c9800fa0333b4001808030fd01b8ac801416124c008808a5a01000024824808015050397fc80a80487c4001e0803c8503d4008018067330002e080280301c32c800e0803853015f8880285b09f80072101ed4000602b93800089b208800420acd2c0024265474000a1a6808004a08062170123d480dc6400a4000c083e95d00012c80bc0dd7740060,
  0x20c26000544497e800fc2f8a0000400a5a800030116fa0002a0802605032afc8026038f8000640800b2364492880380c4dc80036a75574002a100003d1fe24880d00811bc700091880b64958e401b40809b45007c7480982603fc00160800607003f1880320800bfb00263c80c40801b6b1f1184812c0805c8900038480180800b5700270c8312080e035006ae080aa080ecd7000424810625b6c00002043e8c005e080002b080010d402c0100200800eb1007e4080042bdb6800ec3701e000a25a739401ea09e628008a0329c40002083260b000830801c1465680044a0beb000188e78c0000a080120d0043748044080028701a7d4807608026650023b88068080904100062880e445ef20017a0809cbf00241c83840c6896b0000048006080327b03c8c880300800305005878804c0827a000781645500018080246b04248080060a9b54004a,
  0x138dd4001e142b60000619320c000653ef08003608008db03122480a408002bd7c74ec80040ccdec00242bc3a401220b408000340804f87013a88813452b0d00010101d9000320804f9101d1448004080051b0307bc80721fe540004e080169711da14838c0707bc014a157828007c0801999167700802008020c513a3c080300859b4300026082b824d0d0002a94235c00340804d830226bc80b608b151d000088803605006c002e080268100fc00806c0d52b8000250a934001c08003ad005a0c80200800bc30fe87c80044f938c002a0803457001ef0806625db4400fc082d5c50007ec80189abb64000675a1d000300f0db00006cc08ac005abece30007429cb18003c080008305cc50805808001cda36fe080022b6ea400b20800e59004de8815008009a9004428836208005110e695c8004080049d023de48056,
  0x2091800400807e41000e5880260801dc501829c804e0815d2b000460802808001eb01a4f0805c01cad8005a7bd45c00122b2500000c08fd08000c06c350002407ba4800340802ab90022e080020800827071fa4805e05d5a0007208ecd4000c0803c4f0113f4826089a6ec05c40801619011f5c807008003f508004cd00b5a501a608002bd026bf0801c08c7a80066080004906975c805a0d3b1800080800d03023b18803608003ad00c43480240ea68c00181a0df4004008004072fa8ac800c1695cc00120800959001ea88060080058f007ea8800608043ed007bfc800c02145c000623b308004a58a06c001c080125300468c81340673ac007008001b70d9e54806201a5c00136080160928188c8266243a58047408007270865a081ea68ac84000808212e900008c80520800d3f001878803207603c003c7a192c000608080a50001d0800a,
  0x807c0700179080ac0415c8002c083ac9d000440802208002f92549c480680c7c9c00160ba300001403d7d8007c08001c9013320801e2f0d0c001e080018d0505f880363bfb2c001230d068003c08005cf0ee7a0801203c264001e080008303300083ce08133f7001b7c80ee0801693000d98827e091414007e0318b00144307288005a1e81040040586a1c001a080163d003820805202e7ac000c0800ed500135c8026060478000a080127114715c8062080033d8d104080400800049286bc0802ac0629400062e04a000a456685800240805a9d000370800a084a27300003c802a0d11a80006096f6870000248006080153d0286b08072080d1b100336c80ce08010a3033c5086820800eb70317f48066080ca39001c80804e23c10c00200300dc0016098e44d00001881500da1d8003e084549f0004ac804c0336cc002408001330f8c1c801a,
  0x8000f102c68c8072080025901635880dc7e6f0000125f460c003e5d182001b40344b8011008fab80016c0fe1c000608004c72a39608014080033d0be5c88012080589700e06c807e2c6b88003a64410c06720804eb500de00811404171800604f195800084a11a8006008009eb022738804608010c1032124805c080266f002bac8072080004f08001b73b42610030080675b000a408006039a4c007e0800c911137b88154197f1000063764dc00200ef1bc003a080020908004fd012b110014096290d0000288054080060d9cf280801e0bd72f3000004804208005fb01e8c080700806a07000a20813208002d717b0bc801e0800191030240802c080015d012448816e27634405b8080026b0ce26c800a19a688003e774a240010080ac930021fc808609181fb00002080640800e7d087e28800e02b474002ac69d28003a08009c701f59c80660800a6f003a9880500aff28006c,
  0x837c43000138801408262450004f0801808334f90002008052082f0ed00012c801808000611089cc80aa0800e270058b8840c08080ab0065408012249414003c082144500042c8014082f1a300097c80820800c9d2d0eb8807a08030a9008a348036082494d000508802e08001510b6f1c806c08236a70000fc80e00ab5b4007ebe263801b00bc27800040802f57000cc0801e08000ad2058cc806e29ce88005808003ad12fca880440802fc30061d0805a41e93400220800083080010f02fc290036066aec0020080184d000adc801c08001e705d924802408140dd000c9c807808007c32046fc803c0865a4000613a17800360cb6ac00508adc04005e11457000780803d2d04176082f4086c82f0001f8819808006d900a81880aa29ac64003002464400460800d8d014e3880020822b890000ac8006245a9800063ff514002e080db3b0013b080440c998800e80697f8001408007370037f0805a,
  0x801e890042f4800c08000f10800265028e6500760800a61003390800e08032d1004bf48012080018500f010800a0836b2100053480120800ddb0c0be880ae080040f04faac801e08000251c7d008018a70010000c080316d02aeb88036077334001208008290033d8807e0802c9f0c36b4800c080a0ab00b07c80120800269080027700b37100c29176cc00583c300c003607c05000ec01a518034c4bb1600024246558001401a45000ee0802d6108aaec80ce7377e8009c0206c002ee08f5a5b000064819eae8b58001c2df990004e0237e4002a08014e3008b80801415be2800063cc6a4001608001f3089ee0800808024cb0015d080280802197011ac080060801ba700a8b480240802e6f0aca1c80300263c400180809535000aec803e080043f1d87e0801008001372754c08054080335f08d7f884dc0818365000da0800a08020630de7d480360eb0200038080f8210001f0801e080715900047c802e,
  0x2130c004a1aba48002e0802fa5001df48018692664001a081dc5d0003f8813c0802e030011a080e001e6a0019c137fb8000206167c00420eb2a0000a1231ec000c0d9404001e3b3d78006c0dd820007a02d53c010c080025f0af2848374080113902c51c800c5821c40006080239500c14880220593c400060304f800d208006a3023e74818e14474801bc2d6d40001c080201110a478800c0bd2d00014080069d7dfc98800642f3440040080a6d50051fc802608006650162b0801ca9ad4800320800be90bc644800406266400240c831c005a08003f106bc70805401c8d8005a09a7dc005c27746c014450980c014e0800d8b004e788344080597b00e3f08028081392d000840800e11b48c002e080189d118368801e025164002410587c00300800c0b003f3c81820a95200066,
  0x802e7901b7d081980814b0f00016080340800a39004248808c08014591ba0a080ea08007e100efbc803c080089ba51904801008032cf001e5480600800151047784809008058bd0156cc813ad44da003720800137080026b0224d5004e0872e17000020800ac4d334000c0ccdbc00480e931c00300800f672c4ffc80500806d5d001004803a028bf0002411dfa80024037320008608007c93e699c828808884ef0000f4804c0804229001c14805008047dd00eb94806a021978001202f19c001403d60c002e080103f004d70802a0807a1500189c800e48c760003c1b01180018185018000409a590000c0826d53000108810a33b044016831a63c000c080041b00367c80347985040018aee724000c08058ff00120c80de080039761ef30805c0824db1000ae8804c0800a8bc55260828408017d500f1a8803004a5780408085b8c10000388046963c8400122c2de80006,
  0x70bb4002c02c30c006c084aee700026c807c0808465006444803c0918b4003c20d2ac006e080213505aa7080120800b293ac81480a83e4694005a0813679000398801e080004f30f5d480180d5b3c02227932b800ea08db74900007480d2035860002208118b5001584802c0806647001b04806c082026700026c803a08024850248588020108f88005e087328300015c80bc08003e5014eb480fa0800d010014d080080800419021340800a8e0e540036081231900024080420800ac10838ec803c0805461000654804e080376100181883ba87df8c0050518bac003a080002f0800035089761005c086bed50000b880420731b400be01af880054080107b0b3940804234068c000c1eecf4002c0805e8501db1c80120d60b8008253c694001202e680000249cb340012049c78005a080079d008c1480540802cad00133c806a0806a370007f880f8080276d0160888114,
  0xa002e400020813931000ae8808a0800449244a8c801614c718003808001e7019b28801608007d30324248008086c56500002c8096080263b00ca008036080428500200c8276083128047e080acf900213c801208001cd0080e880320937c400583fdd34001a080894d00a4c080580f597000067e432c002a08002d7128310800c16edc800f647ecd400b6081b4e7000140813e0b012c00424df740001c4818d800140801bf700116080a84e83b00040080115f0027908018cd4be0007a0807b8b000514803a080016708002dd00f649000c0801e250d7fa080660209dc007e0811bf1003ac8800e08021b508f10480a607479003ea618ec400da08121f7000278804208596890002cc801e08052c701cc48804024a9f800480251e8002a08003ad011a8480660e5db8001a08006fbcdd87c803c4bf3d4001808008c302764c801c166a640042055da0001e,
  0x83d70f000328800a080079f00f3cc80d42df6a400120ce1c80066080442300256c80160800d8d00b880800608015b502468480900805d67000a2c80260961f710000288058080028d01cd58805421d2900014080008b08001070a81b9012404e24000bcb5eda8001e560d14001614aa2000420800c619c08c4801e193f2000506c8e0000341a0f58000808016e102e0b880300805617005f1880b80802da900505880300810d27000618805004bcf8004608012b30a3c14808404500c0062080013908426081061f7064006e080675100afa88276089055900001c81841e97a4008009256c002e15f5280086084c9f900004c805a080aefd000868802e0800241046f5c80540802f83009bf480203010c4005e0806d2701a7d8801a3a9814008407aa7401b404208400480805fb3002c4c802a0806faf0002a0801208001b102f36482300805deb0004c4809a021bb80006,
  0x777f4002a080567502aa18811e0d739400d401c37c002205b4400122050b64010e08000fb013660803a080011908002870ad605006c080298308730c80180800dd301874480b002ab5c00ac31b81c00140833a3300004c817408028ed008f3c803a5105e800842ff6a000380803f7d00c49082a603697c021608004d5003d888142080370100042c80c619cbd80062082649700008c802808000d3080013d014ab5002c02ae8c002ec5ca600098080023901e830808a0800959010fcc8004402954005a2a19e00024080062f1047a8801e0800c6d00a08c800c0b22e400081f3b1400520800c77322b90818e0802ce90265ac81ce3a8ad8001608010f13202ec800608004cf019e608036085ca2f000054801208008ad56cf10802a09436b100000c80363650d0002408001fd01acb8802408026ad03da408096080007f08000bf5a3a5d001811fb2c00429034e0002a0805e5700402c801a,
  0x69605c00220801f4b001938810a08016d30012a480222e5d5000740801c8b011d58800c08017b90050f080fa081e90d0000b483ce081cf1500080081a208032350123248008047b6c00040801ddb00219c804e0350b8007408026350062e0809a080031d4fece480ce50255000481903c001cc08007e1071868802a080a5c50070d4804808029e301f7c48062029780004808000a314f350804c08256010007f8808a219dd4001404a8240066375cd0003008089230002f08156080ac5b00224c8090080521b010fb480101d0394005008000df0624448012021f400078086ad00060091d1b700001083961689ac00340f1ee4004a0a5548000a0803e5700078c800604fc380024080011586880080a80802051004ad0806808003a14c4de080a2249e6c018a02854801229a2adc00103841bc00300805ffb01677c80060301080006080621d0002ac8038,
  0x80018d08936480260802b4f02d3c8801e0808eab0001dc8004ba753c00264f7d380004080029308007cd0060310008252fa00030553fc000fa260124004e2e7a300006105f84003c03279c0008a35274004208006c5053348802e080033d08003b300c145005608000a307eef0803c30f09800188a1e08006c02e01001249e4d380254080040f00b0e0808e0802c8700c204835409c87c01520810b250055d8801c080004708001c926ac010008081da8f001730809a0800347023bec8060089b5b70000cc806e0225a0002a0847f750003ac812a0be6f80048081c7d10008e8800e01cbd4004208461bf000208801e36527c00540836be90005248022080003b07c3e0803e0800a6705d64c80525823000066080909500039c8012186ed000021ec6c4009002c4c4006608011ab0064a080d24ab924000c03024400060964a800600800c9d04b4b88036,
  0x1c17980048047e28002a08a772300003480301ed00c0078098cefb0000148016b411880084028830009c5c27b8000c05fd600050080812f001dc08084080cf61000548807e05f3fc00be092040024c080085d0111a880500aab7803d690953400980800ed5004bec809c0800fd1043b4c804011937c000608002e7005f5880ec08006df003770801e0802dc7065014801c06cb34004408014d5006f2c801c383cac000e0800a9914c3c080069266a4002e0806c2b0039788024080039709de908020030ef0001c0800ab54569d880260800925b3691480ba355748005408ecf29000010801e577324002a5bd1a0002a02a0ac00d008009232b3e3c80b608005d1007cc0813c0802fd109e7d883621da4e40238080be6f00888c8254080076d0deb9c80240898b45000044804c080733d00074480086cef9c0006080d51f00205080280800d1f0024608006,
  0x4236540018080103d00d7048006080c029002dc0802c040918000a04212c004e67c6680050080850d005ed880d00800e1d0023e8804208001f70be16480546fc4d4000c09e214004805ef8c001e068b08004808000c701cb1880c604c0ec00300800a6f5953bc801e080068501aa90806208025f700a88c80dc0802e07000504806808a261d0000748120174b5c0246143d08001008013ed24b1d88018059d48009e087014000a080029508002b300d9f90008080446f0005488006025b7400040800e3b00278480781682dc007a08014e703c1908058080004f5f964085660841f6f0000dc8082080007f3079b080126d9d340006080063d0a374080aa02350c0004077d5400420816f6f00012080060d6e84002c2491e400c41031640090080076d0049a480c872e84c000404359c005c9439dc00a8080a94300034c80ca059e200044,
  0x4b7c10000c0dc1d8001004e9d8000c0801615016800802a08010790012548026081880b0000a0808a1b8e6c0144088f2fd0000f4817208a4d7d0000608038647e30001008024bb077850802c256e28006605fb54023e080037108004c100993100c8082ebd90001a080f6080022d01852480d018249c01c40800293487a9c804e8c3870000a01d6f400060801a1123be9080622e726c008e1e7410000608004250882fc80903330fc009008033790429cc8018080bfe3004c7480020805453014770803a01eb4c002a7ec6480018080ebb70014588018080d76b00019880209ebeb800ae0800e95001384806a03157801864f10c401160802beb026260811408002f903705882820800c9d013d44819e260d88005401b59000780802fab008e608228080031d005410802a1efdc4001008005ab57258c80560801537054050804001be70001808011f50012008042,
  0x801933001894803c0805b7900393480043250a4005c3ab434003c08000f101b6348072d0880800240229c0007662a8dc01fe080067f003fd881c40800cf10949d0802a08007551214a480340800b9b49e09c8092090581b000050810c05869800de0800949928d94800c080d0e700078c802a0800a8b0057f08006be466400087ec17c00180990bc00128bd440005404b908006c1609c000480f7630015c4d42680034c13dd000a808000df08005110258c100320800101080022313352d00520800d8d0089b8803216d33c00060800e2f000fc8802a01fd84005a0800199a9f340800a1eca8c005a5518680098c003b800180912e8002208000fb08001250dab2d004263cff001da02ae1c047c0800337052ae480480800dcd062e3c800c0b8d2c0064208be4002608144130000f88028087e09d000108803005a43801da221fac001a,
  0x4ca5a400aa75dbe0001c0813f2b000138816a03866c0046954d6800c677a93c00860800083080015b04703100e211609400242d05f400260718a80052080006b04a2bc808611304802a00802ee700c87880ac08013f90023d081980801a9310536080e0080090734db608046a4fafc001408025e100a814804e0378b00034080329f0007388014035140000a62d15c008a08008a504ea08800c3d3680000e0a55ec00220482a000800800eb937b5e080b49959a800f4080071305abd0825e080102500120c816a0622c0008e028fec00148405cc00b4080822500dde48238080982f00066c80fc0804273001ac4802c6e47c400b40800fd304ba6c806a9c93d80012144c6c001e756d0800080b9668005a08030850005b4802a0803a79047da0802e08110bd004f8c80600802f6f003e0481340800455005df4808808002e7029f1c8038,
  0x8011f5042414802c143fe400463c1668030202192c012c0ba21401120a5dc8001a08006d3003e2c8010080049d72d38c800ca7d2dc008a6d5df800500804f9103680880126e6cb40016c06318000208024a1003044804608005fb3713e880ba4596fc0140080fbf30002148004080069d2b1724809608012b500ddd0827c080041b012678805c080002f08000df04e341005a080201d000e24800c367084011a091353d000040807e080526d02105c8004039e6400d8140ba400b6a440a0033a274c5c000e0801d71014d50801c7c1028004a0801ec50030648018080238304e92c800c04e4e4002201fc3800240808b21003b108026067ef4040c0af1c400061000003c03780c04866651000080801f67031420810c3d46580050080ab19000218805e08008dd00ef7c8008b511ac00ae0800fd90ba100800a19a694000e02a590008e,
  0x8007bb00e2508008826600001008003fb3cb82080b008000e30ad780801c04228804400800239010f1880127e31c4000408304c00240800407006c24803808053b9036afc800401e84c0098082514b00008c8018027014009a0800fd1002c58802a080024b00a80c805a0802b4f007bc080980800493007150804602a4ec008c082f4c002a0800dd504ee68808a08051df003eb4834608000e91d3148803208000bf077d44804008030a9003b7c8086066c280006d671f4009a0e3388000c08001eb08006d300a5f1004806942000440807b5f0002f881d4080a291001750820a04405c001c0800dc70e181c800c080107b0026ac802c8d05d4004005b9bc001a0d0300006a77748c008a0800133010ae880244f07700062035bac001008005a776ac1c802a2335980018cacc38002408020ff0032a0804e08447400020800ae738f18080700e97600012,
  0x82f647000138804e080004308000a7040195402a08071cb000918803808001eb5f7238805208012af002f6480ec0800ce3007e8c801e0a1bcab00001080280800097080009d021f61009cb95278010805e36800aa0800fbb001b148042020840007ec28f94002816128c0096932538001460c160002208018130353c4800e0802f6f002fc08018b753f0000cb7d678005409a7a6700001080d208029a100460481b40224f4011c08dc440006d6c280006a085323d00012c802a08018b3006c78804e0800761005244806e03b7e001de62a6e40338030454005801b954002c087f00100004480d00802c930444fc803c08007d300c8948008cb0cb4005a08009492cab50801e03956c001608012bf0050b88014080017f22964080a008000a331800080080803e8104fd3081c60800337011a0c804a083248f0000d0802410b338002e080273500641480440812d87000b8c8124080049301f0a48126,
  0x81270700074480083a49ec0046080041918807080426c4cd4003202876800363b5f34004208004070466888036081bb1d000124801e08064390029f080101b5f70001e0854b0b00009c81ca0800329006f8080d00867ce50001e081580819c550000b081c808050290046a0828876b6d0002e081d7cb0001748030020874001208000e902463080a8d21320005c080b2a9002a5880220e249400080800e4b0036d4800aa16f400008080013d08004450194b100b20802cad0005048078080233304812c80a408259df000284807608004cf0055c880301e718800aa094a12d00001c80280810ca9004bfc80f2080015d4aeac080de04d39c01a2088a4000de0261cc022424b8b4001208040a3001f8880e20800133954954801432294c001c4d2af4000839a364002808071690195b480541855a4022e08566ef000150823008229f30005b0801eadadac001208006550036108004,
  0x803eef004c60805218d95c009c3624b4001817eadc0108080037345f15c819e506598005c022a300006082d85300053c8040a9ba2c020408254c900047483921ae448007608024fb03ede480840807859003d8c802c6477dc0036082baab0002e08012300b240048080143b2bd1dc806ccab124001201b7300034178ba8003608004cf7bfd1480621709c8002801e97800140807835009ee0800a080c4a5000144804408003e5010ff4800a0269d0004a020c0c001205f638001231cd9c00a01d81340014080815f003d7c813015137400e602240005500807e0100f060824c1b6918001a080067903926c800a0812a0f000a80800c34bd68000e0800e7100ba3480ae081b34f000250801e080f233000c7c801811f5dc0016195888002c0800a75c09a0080ca286a04006c08003130426cc800c080128f0443f48078,
  0x803bd100d7c0802a0bedfc003a6159d8000c081a55b001fe0808c27d148009ab9ca54005608001fd20c21880821241ac001ec3a2a8001e096ce4000e0805abb000d10800408049550006488024026a000018080071f28eb10802c269318000cb9a3e0000a890c0400300800185015d2c803c4d6ed4002a0800cbb010020800e084284500005c801608b3f800ae072fb400ba08000830421f880e001ddc802ee987bbc043c0800a31002b2c800e08039410013a8800a080501d02a66c80a20804357000a8080928e5ecc000a08005db166548802ac63d8c004468581c003a08011f5002ad8800e067f9c00945200bc001e0804dd700070880aa2d274c0036080010108001f700f7490022080730d0002348042083cd2b0003f08074225c6801480237180038090e780018080083f03305880a20804d2901e85c804808026ef002c5480d2,
  0x8002b3015950802208003053be314802c08004ff55b7cc801008000833bd564802401de5c00266038000016080bacb0001a48014081c32b0000dc800a08020ab0a24688026093004000c08112ed001ff4800a0800757003a208026080e4e9004ffc803608005d50094188082082767f000804802aae4770017608458a70001dc80041785e4006cde042c00c008004cf14a8c480da0800779017b1080160e8bcc01100802ccb00061c83c601c13803fa080078b01c86c805407f35c000208180d70000b8801c0800829012ea08008080092fb89750805e1683b400142e678400465502600078081f4770008d08060081cd990000f08050042950000c0800eb9003f28805a0801f4b051e2480160800ce504b5b8800e0dad1400280802b330010748006080864d001020801215899400960800b65173670801a0801541003fc480f0344da400960587300070080000d14997086ce08003a1053edc81aa,
  0x80041964456480460806c5b00637881da080947b0003cc8066080f583005f2880d408010f3155ed08024080357100062880180823cf50011c88012170df400160851fc500004880380a8a2a90000088028159ee8006608000fb0de0e480140804c7901633c804e0844dcb0000b8804c082989d00006080cc08009ad21652884ca463544016c0805dad015ad4800207131800360800185080033b056975002e08006797d4150800c080378d001b18801e0803fe9002ab4805c1b97dc00ba0800137014f50801608000df080010f12cedd40329e1dc0002a081b14f00099480a620616000aa0801ad7057904802813ed2c01a6080050b003a90801c081666d00151880781593480014081ca530006e0806c0800043039688802a0875af700008c807c5cd60c004e2df06001ca0807735000514801220f9f8004208051490016cc835abd5d10005804a8800072080028103423c802c08172d5000674807c08055c900867c803c1c611c0242,
  0x82c521000804805a069978001e080ec7b0002c480ae21a6500444080033b006348822e440f04004808016690158f4800801d8dc002452f4b40004082e9670000cc8038021eb400060805a7f0289008004021d98003c08002f9009a808002080577d0018ec80120801cb707b21880700800cf10e7c48808a080d66100564c802008006b90079548036388b08008a0803c7100052480a605a498003c080493700bb208248322510002e080010f080015d00f595000208002d7092590806c0800c91002e28804c01a280013edaa47400320806d270005e0816e0834cc30007dc8028505644003e080eef10003e8801e0af67c00c60862700118038a000084080b37d0001688318080078b0237d8801a239c6c00160802cef068178803e04750c00060800827059ea0802408016cf000d288018068698002e0808341001cec80321563b80054b9cc0000600807ba1001240801e,
  0x803577017fcc803c080df33001e44801808006df00b7a48006028e9800280927d800600802287103b7880da6f00bc005e0806a9100f648800c04a4000056080023b025d8c804004314c01dc080dc490002bc801e01f9a000460800a63074d24802a033600007476cbc8000a9f1d7c000ecc6b3800340801f99024a80804e03327c01228d6160014207bc84002c3f6d34005a0800649004070805a08005bf005c54828c080c03b000f3c803e03764800240f12800082d1de34007e49f380006006f5400116080307d000e6c8078708a7c004809c293b0000148028b31384008c9b5d0c001c080690b00177c80960276a8004a04af0c00840800a9f00f32c80b205365800bc1a68f0007810000133891e0800a081f97900099c8012120d980074082a5db0005c080a0080010108cb808032030cf40040,
  0x22b3540014080009502b25c80760800053080011b7756c900327cde04002a0802a1d0777d08030081f2f5000cd0802216e4bc004e4923f0003205144c00be08000fb01053080060810d230003e4802003ccbc005a0800089026390800c08009ad02c48880a808017d5005cf8871201a7fc000e0815fa30000e8804221cd3400368d1748010e49b184004641ad5000540801b3104d898802c08001cf063fd0800a080b5670006e4808408013430f6a8c80bc0805989000764808e0800ab5002a00802c08051c1002548801004615800240809497000b40802a081a9f900075c801a2224e800340800239080033b0087f1003c06b508002a082d3310000e480bc02c52400400ff6e401c8080198100d32c87ca08003470ec8a8801803d768002a03648400040801d0902ecec80060d7190000c81dba8001a3a7374003c08016250268e480101ade1c003806db140018,
  0x41f74001614dfd8002c08028510017908024260f78008210b32400a890ddac046208000717a6af08036d4cd9c001808000e50800161019efd0056077f780060081610500201880be081a4e300150c812008005a71a5794824c080351700d854802c20c6ec005463f50c000c9bfadc001208000df030dd88024083832d00029080123c5e94000c0803ffd0010fc8030080186700291480fa0800b031a0160803c08074b70033a8807e080452b01d76c80060284a0002c080325d002728803c0800fa30f1d908006080ac9300799c8046080094f00484884460801d871c13a480280801ab9004e9c80320858c2b0000b8800c9453e0001c0801733088a28804a0800ab500e4648070735f6c00260801541009ba88042080109304095480e2234360033e0801edd004444801e08098fb000e9880401aad98000e13ee7400421173b8003c0803f0d00085080042687b8002642b42c0070,
  0x80e1400141e54ac0004080e35700107480361280d00012080009d43e8c4801e081de87000a5080360f4c740008a0ef1c0064080148d231f9c803c10388400420801e2b014430800206980c000a08005c90062e8801e08001af80cba480141c48dc001c0804eaf011f7c803c0baa74002a08019330069f0804e08028bb001ac480a4080830b00a18c80fa08000a3080022307fb19030008016f9002508803c2d94200012052824001e100000d549000806008009ad01884080543233e8007a42afcc03041da444011608000ef91da70807c08003c751feb8801e08000c701b80480801ad4e40024080113900cac4800635f3980028080164f11f65880060804bb301b06c801217f658000208128d500010480220805a9d000a208008084766b00013080de0836df700079c809a3356a000145cb1a8009a08018a7093ce480420800053080009504c8c1000e4102dc002e080051b02a858804a,
  0x8003730abdb080bc05baf8004c03378000c808016db06de10803601ef5c00483eff6c002805150400a808fcc4d00005480060800e75031698804e0800d6926bc44802a08004e1026ad880141149100024058ef800120805c51008a648022a50d8000660800175079ac480260801ee308b0a8802e0803275002a5480a40817e4f000afc8024082069b00096482980801b2502762481b60809bf9000d2083920800b1b00436480f408006c54db44c80020819e8b0013108004080157f006df8804e08010b118042c803e080060d0047b0801e080009701a1d480180801ead0007c4802e08032b3044448800608d1ec900003c803e0803eff042be0807e080017500dacc804808001a30161fc80d2080028700aeb080161d3694001e080006d0800251033b89006c08008690d9ad08014d850680082080c2cf00038482000802b3300985c841a08037df0005b082dc08024850b549880cc08001eb019cc080220280ec00025f163800285a59b8001e,
  0x17c93400320803fad00e2608018591f1000a20848cbb00016c80120801f67001fa8806a08a26cd00006c80660800823015798861a11c8fc00820800503016b90802a0819aef0008dc801a05700800360357d4001e216b80000408006490ded98802408001bb0389708050044510000a0636fc001208002ab01f2d8803eaaf68c002402f74c0018323b3c014408024c500088c80d80800fb30023ec800a08040a9026f5880320847cc0006080002b06e1b880120f4e1400b808023b1091d6480482962d400740801ad51d37c4801e080148d13a7e08028080094d080bb080180800e351e5760805a080580d007164809608008c3053d0080f608004a31d2fa4800e01bf2800102d8c280174039330051c42cc7800c20e5b4c000408007e1001ddc803e0801997008ed080d0082ce97000330802c0222980006ba076c00160836c2f00078080442656480034,
  0x8521b30000c0803c064728008008001754721a8802a0bab9c005809730ad000024805022e89c00340801cf3003dd4801a072d58001e0389b40064080075707182c800c1530840008031eac002823fab400500800779003ee4803c081ac0b001054801c08004d53978b4801808153910000fc80200b99da3000004803a080062f2a568880242a5010002a080103f00120c800e08667db0000e0804608005ab1336ec806c45402c01ce08001a386f52082d0020b80037e08356b90000548050468fa4008408007b5002954809a0804ffd017298802cca60100024080be1500083880362ad1d400042815740026080007102af5880180800b6f00954880e479cc10001204a11400344d76540002a0c0400012ce8cfc00b23404b800120800e0920c9f480cc26034c0012080728f001068800c080016701d7c0802010f000000a1c20e40234,
  0xbc88d80026080a7d700b8e48004080314500816c802a080817f0002408012080035f006b4c80480805e310004a481760800119651f2081440800377025e28802a1979ec0022081a8f900120080380809e2700277081080809941001580843e0813f61001c7c812c0809c6700a87c803a080315d0062b880120d587c001808185870001bc80360fbf88000621ff3c008c082c77300029c802e0806d7f0031388036080097100234c804e069f90000c08025ab011fb8801408017270e32f0804208027b300062c800a10001cd09d878800cc8d000009c43d3280054343c20008a0800359b5a0f4800c8cf7240084b1d1dc00860800209080050301dc210004de0438003c08002ef00a9e080740804417000358800a4d366400b649c98800340800259120e1080de08091d900024c80188788bc007a080279b0007d0803c0802cdb04ff888066047fd401e6078a60025e080a9a3000e54834e0281680004,
  0x2f464001808004490176d4801e1ca8c0000c0801867087b18800c080033d0087d0800c081bd80040d0e1c8000c0808ddf00096080121ebc0400de2b3e000032080074fd2481c80280bfbbc00183af97400440800b8d001684800a080c7bd000a808042bf65a4003c07a34c002a080075101ec30803014d03000140616580006081565b000d64801c0803bb700048c800c08017630011c48050080044367852480e4461df4033c06b0e403cc0802da10022f4802e0be5a800182ff89800240cff00001e02352c001808004070969cc802a08016ed054b408018080048b0816908056080413f0035b4802e08000a7080040f01e169001e0801c0900aadc80a20801f7b0f6f48803e2b8d64001242cc3800100b85480048063df80020084edc10000f8801608017330e2ddc804e080891b000b70802408072cb004638802c71e630001607d8a4007e,
  0x30ba54001e0235e0004809fc90001ea87b5400260242f8000c0800301018790807c08007730084d8806008333fd000078817658538c001c08001cf0363cc805a080170f082020804e2e77b4012c08010392fb8cc80980bc3bc004601a610001e2e3df40020080118d17e204804208008f90fdcf08040080035509dd10809e8332ac01f20800fb30e3b70814aa9dbfc026e081dd25001920805602b3e400d20801b470121d080180813dcf000760801c944d7800180802011060fa880b42c4b70000e096224009004082c003a6ec3a0003208009ef05927c80780800a9900440c82460cab4000100800641017760802a6f6a4400122f8068001e0800a8501479c802a473da8003c08000a3c4d6a08030375840008607f6f400340802d7105ef1480f80a28e405c808001f305eeb48074080c12b000434802806630c0074,
  0x80954b007b0480040805e1301236c801e05662800de0803d37001644809e0805cc90068208006097ae4017808022e5001284809805f3bc004e12ff9800fc0800d2b00272081740800b47012998805e0801105045aa4801808024b509b55c80560802065000a608052080115f0a0cbc802a08003f10faea88006ac1d84006e75898000105e896004a420cb6800569cbf54001608000c53a85408008db5ff0001608036e9000dd4808c0cc484000c0cbd3d30000048030080c22f00035c800c080197900847480063a76f000400801e250e697081be2f7bfc02c833974400020904eaf000040801e094e40b00001c8042080023315d00080040e6f58000c076920004e68ea1c000610f788005c08000970800119090381002a319e7401b608106d9001cc0800408ac1800380800709d8fa18811a2c544402b808134d7000194801608065e30007088036080098f4a8b3c8018,
  0xcdff8005a5b5114008c083efe30002a483a2085b9b7000248800a0889aa90000248074086d121000044803a3a2a08006208c8b33000064801c0801f010009cc805a02bb480018c69318027808002bd08003290351f901200896fdf00005880060801e490024ec800408009590019a4803e6ad098004c041fa0008403dcc800e4080002b0a54b0801e080003b080007f05cf1d02000800da31765fc80e40803bd10082b480460b1300001e08010a5008cdc800c08005510075cc809608002f502c5808012080011506af2c80480842b1d00048c80600800443026f1c8114205d9400740e0efc003a0e2fc800f262de3c03600274c40012036d40002a0800125028964802208001070174d880b00800d8d00591880760801343000d148006080dd87003e10805009ddb000640293b8000c08001c93be890802c080042d015878804008002ab00766880061c0d1c0072080024104cb488018080006b059f28803e,
  0x800ae700376080480802b3107e5b0800404dfe8002a7bb48400ea08137a10002a080120809a0f00866480261ab3f000480800b930189e080bad5e58400ac607584007a0523600264026378005808058d3004578804e08001df690ec48002080025f039e9880286515e8004408355f3000050819808032b300ab8080a0056c4001b808013df03253081a808091f9000480814c0800139b85ff88010080195100a0c8801e0800eb103a3a4805408005110770ac8054132e04005602f810001e081201700081480940c62ac001a4597b80054048e5000a202e304002e0801945001770807208001cf50468480680612a4011e0800ffd006240816805925000da10001390304848012082ef97000a28801808009072f9198824a0800859706944805c4a999c009430ee2c013a08001a3012100802808245dd0006f08008080299b00a2e0803a8c6bbc002a08003df0269888060,
  0x8ae5a800765aae0c0048080122902e11c800eb93050004079dcd0003eb08e5c0016037698004401c340002808029c305c2b080262f2afc0034028e240090af7f64000608004cd0f20d08020a627900028100000d29970080140be598000608007b500e9cc8358086aff30000fc80120800b6f01fcc88008081d5670015688012080a3a5004bec8052080116305136080ea7e896400060800c830030c080020616640048182ffc00280809f730033b48068148114009a053058004203abe4000e024b3800be70baec00060461d0008c1325d8007004e6d801e808002dd0defc8803408001330f96008288086654500003081100f4f10000408002810dfe7880148556e0004208038e302a544804608011ab001770802c075de800b8107e6804da084d6170000b480180813b6100015c804a08006113609d08018,
  0x800e8f00382c80fa078d2000080832fa70001108042080074566b84c800a1170a8001226a77400f808164c30018ec80b408005f3039cc48192080b2b70008c8802a05fc84009602ddd8002e100003d266de4801201d7d8002a08001750c7a4c80542832fc001808025730030cc80420800a130117a880060854940044080762d000c4c832408388bb00073483360808041000ca0802803baf00006112fec0012080025114f5e0806808045c700caf0804c019f3800a2080098f23b02c80300831a9900054c800201be90001608005d57846ec800c0a1ee3900000c807e4b75300012080043f00a05c802401ef9c00120800df3171cc0802669850c0064080051b1892dc81d00812f5b0001dc801c82c8e400145a9e240030209734001c08060110004bc803829e4d400061f362800783be138000408005095d906080ba6cd19400980808af10003c4853a,
  0x8011830080188010080193301bf4880d408083650005508082080187f02ddd48002080024b08002c50284c9000610f2a400a0080328d0018548078133b54001411e51400048a1fbc0030080001d6ea0b4801408019a9003124803608052970195e8805a0813adb00025c819e0809f53002138802a02218c00a00800119071afc810808167f9000984818c02ced4002a08058d5003e28807e098bec013208005815476388008666998006c0800c5f0012208108031c7000fa08b530700002481620801c2b02707880b4347af0001808000d30cdbc0801a080178d038c3c805a0800bdd00146880780f5368001058e0d8001a08221e9000d348030b17c240136c2c77800180800d8d012e288020080380b026158803008009a93164f880660828c3d000074801008007eb4aeaac802a0800b3f0cc6a880b6149a7c000a3a0788006208189a100032c8258080356505975c81b008001c9045f1480b208064f100d5008116,
  0x802fa500be3480a60800bf53cc8b880121d340c002003b5ac00fad4eaa00072046ac4000627ecd0007ec5376c00300222e4009202fed000304e1d500024080061706a3b880040803bad011b80809c0802f4d000648802c086066d00013080d808034bb000bc08024080034717a248828608a016b0000b483680803d750008b48330382fcc0028088811b0000248002242a9800f06c2578009605729c0028080011508002b3066595004848366c000204515800580800095049998802602a7c400280800b6f00c51c800801c97c00040801ac900717c8006179a4800020800c8943240c80180813f2b0004b4800a1c5e400080610c40003a08002dd08003970056f5012c08002f900a4c48020081920100029c806a080004308000c70382e1001808005ab0028b08048080024b07d8e0804a32957c00ac0e165402c00800b3f00d67c82f80b97fc01082d960c000e,
  0x803f6500abc4801608001b7148518801408005ab0057a080040807ce50011e880a408f934f00001081180809bcf000ba081b6080006b026bec827e08020b9001d48818a0800509003e4c81b60804db30081d8800ea068d4004205a4880076062784000e53df1000a2084d6870001c48040080448f0007d4806e0b813000240a1e48000674d31c001e080783d0190a080160804f85000ccc802a2e27200044c71c380010080002f0648788098088bf8001c0824a3d0001b0807e083134b00018c80780811aaf00336c819acffbf0007e0807bc700dcb481e0066fbc025808000b304dd8c810e0800c610110a880460800a8b0255e4802a36ed4800120804a1d01827c808449a69400242b1f3400666f772800900800d1f06b17880060800b23090ccc806608019ed011970801e039c6c00068eb64800780806b9300dab88038079d98002213cc14002a08084610031b08026,
  0x80e62100011c803c080666101d2b4802e08027530bb3e080440800bcf0d1c0880f00cbaf801de5b2f8400b6080429d00287080c0080016f48f830801801c1e0007c08f73df000018801e080062b0839c4821857073400be080017b090780801e283f14008c01a01400a004e7a4003881629c005a040888002e08007b5009204800e08003f106c170805e0271d4002a0ee5c0001e0801d9f00209480360805f270007c880387da0c800460c37bc00f008260ef000d5c810e041be001340801ac9001918815408836bd000090812e08278830003d481c203fe30017e08000a3080025102a3fd018c0802d07002cdc800e207280002e55a64c0092290800004e08002650089ec803c0b3abc00300800c9d0028dc80700803d97035c34803c401dcc001208046e50098d0802a08067ab0092948060110a9c0050032eb4000689e6900006b73dc40048,
  0x80088300732081860801c4f14ec448012080abb900087080200800083021df080940827cd3000708801e58a73c0014085db4500006481ba1b5e5002ae08030df0016f4805408000b506da54801c0c213c0078080085104ccd4800208068690064c0801e99512c00be0805bb100064880980812b81001648807e080187d0011bc81680600a4000a0eedb8000c08063eb0012608020080078b0e7da0801008009f500f78080260800d4f001274805e080040f0087188012091312500003c802c0279dc00d2082110700074880b81c7ef800e6080122900137c811a08016690e0d58821410a1c003d2080132d0034bc8008068044000a0800065048ca8809001ebe8001a03951400420689e000060c290c0036080341b0004b8801c08012370228f080240694f8000c02d0f0000e080009d01abcc81c60809319003b288302cb70ac001808027c50aeafc803a071340001e080003b084bac8008,
  0xaf9e68001e19e4f400346733a4004208000bf02d780801e08594400d4080476f0146ec822e043e40026a08004cd01348c8124080027700639c819eaeb628000620ad14006e158600004608003f50b5b6c805c080378d00068c802408024bb02d184805208002e359ce50805a080399500e22c80e40ae384000601b108001a0800c2500896c8084080206902e00c800c0b3fbc005808bc63500002480020800137019c40807602b4340056080023b0b585883369df86401f20801f3901d27880600d5fb800360384ec019203c6b8003a080e9d700048c80140993ac000c09ea34000408048310162e480240806209005a3c80660804dfb009b58801e08033eb01b2ac80420801d5d001398800e080edf1000a4c8010d370dc008c16db0c028608001a50137588024080011530d590804808001df1497c0802608004a3110594804607ed380012080a1e30021e48072,
  0x5780d8002a09a45c000c080c827000c5c800a080004f485b0880380be9a800780e4e980078546818032408010730a90d083fc2da9e800dc1e84c00024131dd800207b5b880004080015100b3d080380801b730008c080120801e890111ec8024021b14007c02a03c00060811d65001350805406eec8002008001cd0261888028067548002a080368b04050c80301ff55400320805e45000500807c01c008001e89106c038c1dbc0c00280800a9300414c84163c416800c008000e9022b2880d60800551019ddc80380802047000cbc806402aa44003008004431219ec80060802b970006488018080c3a70029e8802a081424b0024548036080a7d70014b8801a7dce7c0004521de40026b1d930002408005bf002b7880040800c0b01db20802008002b30600a0804e021f8c00102d78e4009801e24400400319740026,
  0x1679b8001e0800b890c651c8038080015108004c100c36500040802cb7004a34800608000bf3a1cb880321432dc002a028090002a01a96c00760ba150000c2131c8001e080529d004d648044080fc4f000214807e08007b512b97880100ea828003684534c001831f8b40048080014b02c8ec807208030cb005b38806e0a9264004c0807b77010c7481520800c77001a308042080022d011aac80660803a67000e60802212308400e008067df005d7c80a00806241000954801a082718d0000f882200800053075c1883726be0a4015c07323c0048080071300f7bc801204672800140818427001cf080700546f0000e08014a1002dec8004cba03c001816eef4000808075fb00026c804e01c4f0002208149c50032f4808c080156700ebc48024039df4005a0edc6800a20800dd5002c9c802a0800b8d6dae60809404acb800b4144ab0002623a0ac001e,
  0x65428004e08008a5b481bc8006080003b08000c7046361004c0800a932aaff8800c080017f131610806c080047f53ffe881020c513c0456029358002c040390047e363b7c00120801ff301b99080f2080160f171304803cb1fc140042084b18500007080062bb6c4005808037450263ac803e08007516557d8801208012af0c1f9c80060804613006de8802e020afc0024437de4000808314c300007c80480803fd300ea4c804e08001750218988048065018002808000d317e0f8800207336c002e08003fd93526880903c1698005a080854b000f848008021ebc00121b3a40004208107470027dc801c0801f99019ee48014080180725b88c80be0802f4b0223e0803008001d36d7400804e0800067024c3c803c081999100024c800c1b04a400083532b4002a08005ab0061d080360381ac014a05dc7000e208000b3080013326ad2d03b0ab8194034608814000563e189c00a6,
  0x80207700a6f4805408015f70108ac80460800cfb2b083080f8080ab0100020084ae080252700182482a808002774330dc80040914940014b8e97c001004581c001208355310000608018080c27b000ab0800c01f1b800f008083e7016578801e031134008c7dfc2c002e08606bf000168809605328c002a080006b45bfe880381a29e800101c5948000e08cbc21000044803c08482c005459be7c00be08010bb088d408014080ecb9000158802408037610014908090058370001e088befb000034804c080055701113c82120b8e08001046e6180242d054dc00e455067c0184080300d03570c820a08001c10204908134986f3800240807a93001880801850db900054507a7800160800a1f5ca8c4803603e550004808000170800209136c8100546465a8000e0bb5f85000004800a069738000e0491fc003c087ff3700003480b2bc07f00014,
  0x8016452efeb0801c0804a0300526880021acd9400a80b2d8400a27d4ca0001e080186700467c80641aee5400a80271ec01ac93f364002a1be7a00010080002b0599408068c1cdb0002e0455340002080035f0082f080840800e7d28b69880b21127f400182454cc002408001071b984c801403be3400401bb2d400320805c0f0239208024080e43b000d4885d018e8d801ae0801ec5005b44802a314c28000c03c5d00048080003d080032b12dda100e0080143300106080ca3add9c005482d334001a080150b0b7c5080ca06f42c00500ccf1c001c080059503b04c800e08003df0080a8802458a7a0003c0793d800040800355018c608012099f49b00000c80060fc4b0007a0801d3903d7fc8004b0fa9c000e068bb80064759870000c02a91800540800287114cf0803008002f500c33080f208009f501f21c8114,
  0x211ff8001208015170e8c2c8042080afa3000270801a08c1140004080b6a5000d7480065961480078080074b073b48802cd800a005f4080926b00018882100804be900372880121a71fc002e1773780008113ae8006a01e71400542779a4004208017b3004338800c04be1000a47b10480012080035f0c0af4804c02a5ac000c0802629028884801e08019ab12487880780800e274c6788802a08005ad00525c804409cecd1000014801696fea0002639c59c004815a81400521f9c20006008006f768a420811a0ad3dc006671f9a00050345c4000c411c538002a0800ae58b81a4801a14d130001eaf877c009ab15ac0002a0210b402c40805ebb00147c8486080002b08001e713468900140802063040330804808001df01d260802e2adbe400c013cf2c002002e384000a0806f83000930801a0800ffd00196c8006,
  0xb7f98000340246d8029001abe800240801d350123b084c21a491c000613342000a0becc20000ea9503400b2085cef10001e08036babab400720801723242c7080361fd28c009c01b99c00180800c7700393c81340814ae9002864803c0804a7d000794800c0804ab1035e04802408098c900dc0c8004c950c40032247bd0002e0b1354000e080083f0232d8802a0800dd308ea5480460801b31000b28803c080374f004140801808001c100bbb0803c0800e21007a88805a08001eb080038f015535000e0800d81012038806408004699c0a808002082b07300032c808208001072eb13880b40808cf300039080ec0800cb5001b58834608000df04d3f4823608a063f0000408010080811d0001e0804e5895b40014080025904cea480160a131000180808233008400808c0801a21066658804c0806bdb0200d0802008014e7003df08034080149906c4c8801a08002390b16d4812c0267dc00160814323000150800c,
  0x537b8004e028a3c00122fec18007c045480006233505400a8080694300112480100800a850959c4802c085634000a1064a0010a080046302b10c801c7816ec0042080083f5b8cf080a20934acb00003c803e04dcf0008a01df740072b1ae980378027d780034042f000222081a32d0001a4801441e9fc001c028554001a08001cd59bd0880240819495000be0801c032fe80014802d80001608024790008ac80200811e1b00142c8052083203900015082ae1bc07401a82059bc00a8c4ea74001e080148d0f7ab88008080d099000118800a08657a300003c808008005fb03a9cc80d20801231008dd0806001a03000d8080227306c700817e03e9dc00d807f68c00562e3018000408636b30000608014142958006a09d529d00000c804229e320000c080005308000c10c0d990002821e7c001008022910007bc8032,
  0x80568f0004bc8036075c00001a08001af06c31480100805989004464801808000c70bc2ec802c0968c9d00001c801c08071830104dc8050734a740064082c495000384805a01fd10001408fbd80004080051b00a0208042216dbc004801f86c001a0800709012aa882460860d030001cc83180d331c018c08016f70ba7f4800c01a144009608001df0d304080040800cf70c5fb880540800ce30a9b90805408036f7003fa8807e080023954510c800e01a470002808005031edc80801e080028d0145d4803c5a69240006b72940001e099a74006608005d11e106880da2566e4007e0805273001c7881a40802e01000a4080062467c400340803eff0006fc805a3e90880008080d4e3001c488208080001d08000ef25429905820e6e7400140807e61000f14801c080006706288c800c08004fd13c5548048088129300008480a80802027000d5c804a21a348001c0804c330059d0806608048cd0011ac8026,
  0x80010112e81083be08025bd001644821e08001e7009d8880ac080189b02a7808012080bbdb005d3c805a08001b100b688c008272338003a0802b990112d48032080092b036bc0800ccd3408003404fbc0001a04faa40064080035500df748002080011904c7c080a85612f000040803e77005b98800c0800e5d00de9080320801e9504713480100800065080017f025d65002c9cf2a40196080026bdd3178821e08af50d000094806a147c78031a87d16c01a40800d851534dc804e080009d08004a9016c61001608001390e474480020a4bd000420804429029c0c80ac08113590026dc800c08191cb00041480060800133080015b032af100087a84e0004808069b3007fd0800a030cb40080d0e68c00223ed5b8004210eda400b60807e7d007468800c0812d91000fd08196083ee19000174800e6292e8036c1e7f70000ca0c5f800220a4634007e0800b1b0025088066080015b02d1d4800c080078d00519c8054,
  0x80060d1c625c80360d6318003a0806f790047f4800805fe1c00820802d61001d7080786acaa000721cbd7400ba08001df0b0448837a2bfe34024401b1ec00c821a13c007e08001c1261700801c3949380006564774001a08005ab048e7880f073443800466d9b0c0042084ea19000078802a0803b7b02a48c802a01a8500056081f6750008fc802811e1940032080ac37004e70802208000ef0800337063bf5004e08006b901b9308002080187f003fec80060c6b60000a080c1370001a4801208b05eb00001880c240febc032a,
]

theorem S0 : RSFrame.seg 52999604000000 52999604997926 0x410400000110510514000114514045554414515550515514411514514145555455555410555504554115554505511455554551555514550455550544555455451555555515415555455554555555515551555415455155555455541551554550555511455554555555455451545551555511455155555555415555551511555551455515451455455455555551551555455555550445515555555551551455545555551545455555455514551541555555551545515455514555555051455455455555515555050555545555555555551555515554555551555515455555551555555455555555555514451555554551555455155555555555455554551555555411555555555515455555451554551555154551555555555154555555551555455555555555455555551555515555554551555455455155555555555555555555555555555555555545555555554555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999603991808 0x0 D0 7528 = true := by decide +kernel

theorem F : RSFrame.finOK 52999604000000 52999605000000 52999604997926 0x410400000110510514000114514045554414515550515514411514514145555455555410555504554115554505511455554551555514550455550544555455451555555515415555455554555555515551555415455155555455541551554550555511455554555555455451545551555511455155555555415555551511555551455515451455455455555551551555455555550445515555555551551455545555551545455555455514551541555555551545515455514555555051455455455555515555050555545555555555551555515554555551555515455555551555555455555555555514451555554551555455155555555555455554551555555411555555555515455555451554551555154551555555555154555555551555455555555555455555551555515555554551555455455155555555555555555555555555555555555545555555554555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999604 * 1000000 ≤ n → n < 52999605 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999604000000 52999603991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999604 <= b) (hhi : b < 52999605) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999604 52999605 RSData.cov b hb hlo hhi
