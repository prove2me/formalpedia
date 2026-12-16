-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999907
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:09.222556+00:00
-- url     : https://prove2.me/submissions/0092a781-5d29-485f-841c-0253d2896b11

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999907. Every even n in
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
  0x8000490dba38824808002f90b580883100803aeb004f088032a5df4c009a1d0af0003e08001c98d140c8024086df930000648016080047f02d3608024d5e17800322265ac00ea08279cb0001a0805808257410006908036598c5c0056196ce800120c3efc002a08004812d136080160801a3f0035948030080003d08000594925650084194e740138080160900116483f22cfb480012080796700dbac80061c6208007c0802b3f03d89080140800c6d00c3088064080024b046fe0804408733f9000028814e08005b30193ec8356080753d0068908004661a28001e222b040038d4ad24002a08007b5508d6880460800e710096b4805005f9240004c5deac004a08389c5000040800608eb29b00004c8028080285b03836480184321ec00720abd5000027e001c0018117d6400041b87240012080013d189ed0812208004ff018934805a01c138000c080fe930051209634,
  0x36f3c00120800223211c68802a3ed90c003008008f5008fac80b42505e4011a3274c8000203b68405325119b00030080033b080037700d9b10056822afc00160b1738000808034bb000ab8803c251d5000540846bcd0000b8801c080022d32a2d08018080ca55004980806008009490fce40808a01ce0c00904f8924000237bda8002408001cd0233c081fc713c880054080091d5a24608014099f38006c080008302102081da080074f1e1e2c80763a9e000074080fa970007288168080166916817881ba0801b55097734802008011d70eb364806a08010510060c081b84acd500052080ec7b0030848066035e200024080116f000f1880060800419497d3c8054080fd2b00050480060358f800620807e05008c74804808007130089ec80182a681400401eec4c0048080023b1ba914800871149c003a0c15c0002a0732b400120802443008c288078,
  0x8002f50066f0805026ba5000100802831001590800e0800c6101e30480780f7f9c010c0254dc00e6cbea6002f402f7280022080035509c09c80060497b8002aadc0640032795c700304370f98004816bdc80072080550d01724480243cd9740032080c3850005f88022082154b0000e4801a0c911000820800f53010a1c800e080568f021fd0803c17bcd8009a08000c7033c2480d4080065301f3cc80541649d4000a0430200018080e2bb0004508078023b80000c080b839000378807854afc800440821c6d000dd08064061908026c360a90014a080006b038dbc834008016af040a7c80080770bc000a5f69580006080006b0324cc801408022e50335d4803408020ef007b0c800e08016930a64e0801e55e0640072080e1590031c0800cdc3a4800cc02849000060803d85006734805894d0dc00380800cf1012f04801c,
  0x800f07000edc808c08212f9000f9480c6080b2c700b2d8801630642c006008006cd02f88c803e089987d0000d0820e6a58640002143cf000cc3c2668012c080021d24b600802e87a80c00960800a8501132880840800335007410801a01b9d4002835b02c00e60f41e0004008e920004863279000a401ce2800400800e7d031c988044080109312ebc0800a0800371021bc48050130114013608000c1080065b019321007271793c004a0b44cff00000880b846f09803a40800529004e508028080260f02da20800e08010e71f1f14809a08cec870000308044080281f000938801803549801264bf64c000a01b978001e080048102c91c803e01db0000300a0ca00108177ad00006522424000a081c7c90005d080600800fb323157080380b84c0003c035d6800de0801ac90fe44480a6678b4000600c0900006e0800371004ef4800a,
  0x8000b3080047f05691100cc080080573cea8803003112802ee03c6cc005c080a74500205c8066080025f01a188802e08238fd00030c802033956c002e35b860003e0801fff01032480a808000a3062e0c803408005996e687480a40cbcec0064025974039208035c30009c881c608017a5000e3480745a025c005e01e7c80050080a1a500bcf8800608005f32d121c803c100003b7b589c800408000490800329063a8d004e080096b001a40805a140424004a0846a450001a8806c0800e57008c20800a08a272b00006c80264784c00120080071f0ab8808142080204701b06c812208a5bd7000028801808017d512b488802e02ee3c0054c3bd3c012608000e504024881820810873000bd48006080628d0068d880048cf8e00092081672700017c80541dbd2c00360818653000b7880100a10280024080268f0a938081380801d3906ea308242080101f00dc648058097f1e90000248002026228000a08001e708006d900a35d0054,
  0x8003010ad86080300fbe00001c0801609007ae8800ead7f740012b4bb58003408016190136e0808a080050b00b8748068041b24006a0800d0101966880b408105f5002d0080269dbe5c00b411f68c0010077ff4000e08023c5104c90803c0bbd180004489330001a0800053035324802a05c2d8000c08117df001750803c0800043064d3880666498d400301f68bc0060091128f00001c80b408001eb05f38c804c2bbcb400780800287010e5481ee08029ab000ac0825eab79dc01bc08054710005a483ac07424400060801f750ab0d88038080008910d4e8802a0800b9b00abdc8010069d2c002c080422f000524804c08003e508004c700408d003e02f5580016080686b00674480126f7818008603494c001c08013df02d7a4800808017770058fc801608006b90147d8800808013270014c8801c08001b1080025108634100180800959002f1080122592fc00440813f6100031480fa,
  0x800905376e7c803a08157a900139880260a6e6400720803a3100b9d8800408002810c77d0800c0d81f8006819ad08001203331c00880803d43000c5483fe089f9310000c8817a30aed4007832d5e4012c0801183021d0c8024c6844c00dc080be5b00414c805a57a06800067888a4000c0809c5f000aa4809e0f3f9800ea0800133080016f01e98d00a8085088b0000bc801c0807039003264800801a944005e080003553eb0080260b4884003c0808e7300445c80520661c800620833b0f000244807608000c7015d9880601072f8007e0805a8502844c848c08019b52212d480240616d4003e12edd0002450dec800909bec58023265c7840342338a0000020801db70148ac80580801147128de4802a080068500ebc880140800e7126a8908054073d180018080061708007db002f390004080050922fd108026754a54000a02fdf000080800067080018507c4810090,
  0x9ace6801360818c89000c3c80c8080019900ed2c80d038d8ac0012080006b092ec880186e6d480056a156940138080156701b5b483a2080156b127868801e72afdc010e0b0c500034080042d00c4388062080099b0023548028080015d00df2c8030080554f002ea480481603ec01ac08018770019b480e405dea400d86b6a1c000408000e94eb1e4800c080d7a1000384800e080ebd50011688064080093500501080ae0800137143de4800658a4d80014080a2f70002c080460804fff00f39c805a080d89100600080240f3408000c0804c990029a080200d00a0003c697778000413b2a000420806b0f000e7c804e14cac0004217c664025a080006b08002e304076901c20802aeb0005b48288080e4eb001d8480160800107036588801e08009f730dfa480360807c19001260804208046030003848008acd9b4003622226000fa01dcc401fa057ea8002e097824f0000248050,
  0x9575a400180810a8f0031948040081af8f0000cc803ca85ae4003808019cf0b464c807208008e937a530800403772800121273d40002080e68d0026e0804e0824d5500035c80300809d2d005b9c8054183aac000c0e7f94000a3674d0001408007d300c488800606197c00ae08068d101b140812a085079d00024c802a06ec88069602a60c00260801139376c608034180d08006808107db001418801edd666c004608001b1029be080440ec3780006081ce010000bc80100845ea1000324806008003b3020a6c805057c254002a083457f0001d88006033fec004c088981300009c804e03d9f8003c080065500f300808c08019b5001a488066148bdc004208000e501cb8880dc0800257011760802aa27cd4001a0fe9680064080005302e890803e08431400180800cb50d5d9480123313400030081c513000be0800408009fd0bb908802c08001519400008024,
  0x317a0c000c080043f7ae6ec80562797f0000c080abfb00ac2880ac082a52f0000c0800e080207d000ea480b80ee6440110080227308860c8012164cb0001c08013df273fa880260bfada70000048066088348f0000a0803c471f0800dc0821ed70000f0806e082ea390003d4801208006f136d250803646af0c00880bd26402d69e82d800900809f6100a9f883b004208800460800bcb00336c807e02f7c000420803995037704800803a30c002408005170800595004235001e0804b43004bf88066080166f00268480a0026e440018080006708001df0c629500560804c0701784080300800bc305a6208016043fbc001e0800db75e7568809808000c51f3f788096080ba25000e5c804e08000b3232580806c08003a108005fb00b39900180846eeb0000f8800a080134501599c8012080006108dcc0803e08045ad001cdc81602a75840216023ec800de0821bc5000fb4834a2688b80244075f0000d27d47bc0008,
  0x2285c006a0800dbd64d4a8800e0840c61000044801c0801609002bec80020800aed02c99081c0080157f001e30803042d0b000181c2ba0001826fc70001a080e545001a7480580505440062080092f0042b8805a080059f004b64807014d1d40020080ca01002df483100815e9900132c802c0823bcf000944805a080008908001b70e5bb9003a080041b07641c8044050284002a08001a3009d5880780800061080021d0ae12903000c5d98023e08010c90411b4805a2e3e780074acb3b0002408004fd00f29880220e44ec00240801aad0023c48018d96314006608000c70ab720806616ca04006e0804e17000718803a72a34400260800e270804888018080e4f50005188084080259f05cc8080820801b9103b85c809e080543500ecc0822c5ee76802583a9ae800a208067e500c3b4800e055658005a0802e0104b9bc813e036748007609306c018e1996600040080040708006a1003ea10096,
  0x719cd0000c080127300133880369b4ce400740243740012614480000a08016a900cb04803643860000a80ebf50000e082aa1500028c804e080026501c5f880b4199b7000f00800551143350822ecca04c0016084a5690001c8803e0800599010cc4801e0812b87002090802202e50c033808006bb00fe6c82040459c4004808005cfcec00c803402ffdc002402becc0036080015101c6f880480800989005d7880420c1b9c00e40840b1f00006c8096195300002c080b1190001d8804c0800bfb030690802a080004908000c1039e7d003e08086170068c0810e01ac7400b2032640004828161000240801aab00487880140b7040009c080109303c26880ee0800d2b0017048012080042500d368806608070510010148020084fbd300003480720800047060e9882e00802a1300bc58814408004558635b080660800a1f28b7d48030091c74001413b5a4005e0800a75006e4080f2,
  0x23f058007aadf354007608006a1010d288098080893900647881a408000251363c080ca10000297de4048020342494010e07133000a01677f0003c211668003c4f5de0004a08075e50031548280080055d0083c480cc080059908763c8008080007f0810c4809465823c00141b929c00e203e6d0001e3dd6340026080226700cd18806408044bd01f800800c08000b302c0e8801a3b4b24001808c0440024083c59900008c800c145d740010080003d1ed5b481080e4954004408f93eb000014804e0812bd10011508006041fe4002208002bd0a878080a4302048009c3a0d0000d808fa4cf00001081f00801867004dd081020801b7f00c5f4846a0800c6d007348808408028030061308012082a26900005c803408003b90042548084054b34000c1bdfec00060800c0b030138804808001cd05d498800608008e1086bd4802c539dd4004c1adb94001e,
  0x107c28000e08013673be474805a301ac8009a167b2c02de01ece80064080a057000210809e080189d07e20c830c08121a5001964804e08016d9000b6080220805cc30025d48024080130d135e4c800c583f2c00121daf78003205a184009c08005650810d4801c1244dc003e01e1a8000606b29c000a080036d08004630042190086080061122c384802e2ca60000bc045a580010080754d0021a8804448e62001900801ac901704080a86d4f7000bc030c880034080047f015f908018080074b030ae0801a08085db0002bc807c08006cdd0293c801210e57003e0080174100e23081862a8c2400cc55843c00060801d3902b12080040929703000018809808012cd001928800a08000470cdbcc800808005110053ec802212ae00003c080b43d0001f8800c08002d707005080240234d80170027028002a16169c0064bc05d4004e0800f4711ef50803c,
  0x8005b38cea888020087e4800e8081b8800a4084e6a30003b082ca2c209c01c8179cd4000444b4f4005a0891d9b00009080026e03e40054080078b21b80cc046025f98002401e390004208003f114193c805408116e70040448012080bdef000d80809e3424fc004013adfc01140806efb001be4804a080b46500b8b8805a3b25ec005e081451f003a3880f6080107b00f08480ae080074f005a30809808005ad0046a080303ae740001e0c1664007008017bf0013ec8258080092f0fc2c482461bb2080006080722f001e248068086d319000044800c080e72f00086c802e080d2e3000258804408079d50003d0800c0801d7101d7688202080f79f00036c80fe080041b14e5b8800c080032b12a2a0803012a3000024080139f016f788078036d18007c08002ab08733080420550d40162080986f005478802c08030b90052f08028069720001203906c002a080392f049b7880a8,
  0xa6f98003608027730013448048080146f00f51c801e08007b50036f0807208043e1001a4c8018080a1530030e4801e6c4ec0000c0819f4f00073880600dc848003e15ab14003a08000c7023b6880500809b45003fe8810e6492a40270081f0b5000e8c802e080350908250080300800db729376080180800e9b0768f08006477a2c000e08032150279c88070c5d948001e0801edd10497c800e08083e7000310804c134388008a0336cc0048080051b022d04804a081d6b70010c0820e169b9c01ac0813265000304808202f1a8001208d39c003004791c004a7596b0016e0807ba900cff480ea24340001f008427db00036080600840fa900006080060236f40002080003d43ea30809cd23de80004080032b31df7080422e8c84006e0800ed12fa3d0801672d8b4008c15127400042c64840042166b60008c127b6800780805d470033688028,
  0x818d450000a88054080158f005a90800c0802c81016e48802427489000140869899000028803a08014d50e41148144080a80b001bb4822408014e300139c819c08013eb02cf3482541968bc000c06d844009a0801625009378802607d894005a08001b100abc8801ec24bcc002e064200001e114c54001e080012502572880f01ebaa800023d877c000a98e95000545757180042080d9d3001644805051dc54002a0f7eb0002e070824003e44b1c8000ad7b6bc003238a860002801bf30021e2e8e440030081f49f000d34803c03929c0004080004306f36c8006080268302005880201fe508004805b3e8026a05980c00c008032b3030ca480240801c731cc744807c080069d004134806086310c001211f22000c00800593009060802008375530001a0816e16c38400282ac17400020a2a300094,
  0x694338008a037df4006c08007db0049d4801232f8080002080ca550065a480401954bc001808006fd5d9504800e0804b7700a378801c080d23b0004b08002dba474003008021fb0008fc802a46f95800160805045000954803c0800097038ed480600800d2b03465c801eb12e98002026544800460816b1700054c80303f3414001e08000590e6190807227ec9400ba046fc800500f566800700266b8002a07382401e805248c003a2bec60005008001850bef00803a080015b1a8884802a0800007416838803cb87f400036130b6c0698085f117000094802e0812f2b000c788002546f8c00182c8aa4004e085c4b9000058801cbd18c0002608013af01757c806608027c5001c4880a20553240006111c58003c080055106ec6080160803f3b002184802a08023c5014520808408042dd0009788032081b4a30002248042337bb0001c,
  0x8001d3be4f44800a07140000380955d0000a04485c005a53e428003e08001c901c4bc803c081b64f00008c8046bbaf580018033918005a0850b9d0002dc80ce080037108003fb0147590364080016700d800800208000b3018a4c80e408016eb007334807208028ed0d5d708030080055d028730804808008f5003e20803c2ad0a8006408000bf16bc6080080800095020210803c02ffa8002a0227e40046158478006c08039bb000d20804a02705c00240516440016080913300ebf880300806d73001338800222079c00340ab627100000c801e8545b000140800107059de880060fb6e40082027fd800127030d400420804a23014c10805008020fb061d30802e081a7fd001be4802a08000e30142e0800c09a057300001880141f8220028e577f04061e08023330156b8806a080050b07317c801471a5fc004812ac0400ba080800b000b78800a2a27b40006,
  0x8049b500304c80243a31bc0034af18d4003c21bba400a208099910009008012080ff6500158480740800ae7004a848024080269f000de482746460ec0188080014b08005bf00c7950010053fac001802e7040006da608800780804945031b7880200811f3300360880a60800e4b047ae4825808058f9007c4480489587c4004a53b3d80166081abeb0007a4803c0801709050a84800c0e3acc00148ada8400182e3edc000a0a95c000420802519009b7c80324d54a8003603e3bc001e08009fd054af08036080439301997c8078dc000c0042100001dbf933080de080024b2e636480360c96280006dc416400a008002f9008fac80203c91fc03160801bd11d7c9081f4081afe70002c880600808e7500f928802a08328d50003d480040800a61002b2c80624d96d8005208005cb00768c802401b7740026083aba7000290800c083118d0000c880dc18c3600386,
  0x80041b0043bc802a0805a2f000288807a0800e27007244818cb4fc44010808011ef00b6fc8036038aa0000608025f7000b6c811208002b3415dd0802c1ae838002a1d5594000a08100610021f080780809b8d0033c0804e8cc43c002a0804d1b00057080320802b5500900480460800655007320804e02a6e4006c9403a400262280a00018136fd000160804297007fec80180cc06c005408013af0066248024080625300063c800c08002dd268554801e9def9000900ef0d0003620df9c016817349c0074d3c2ec003a060258010208049d300738c80664862880048645ee800260805a5b0082cc800698f7a0002a057db40048037dbc0106053af002240f1438028c080628d001bf080da02ce5400240819fd3000b4480340ebb54000e0800a930255108024084c17d000208801801dc38006c2c3d40002a,
  0x38d32800180803a8007601bb340090080013d29541c809e080060d002fb080dc0821b3900037880240800ad908325082121848ec014e0801d2304bb7080380800287008a408004080103d0038e88002080686300574c802201c1d000064a90dc000e080222500789880400804801006c18805c0418d00040080098500a170808c08511ab00003880180800515039188803408006fb02676082b808002cf0b301083920802e85001dcc8006080b37d00ba4080a80813c0d0023b0801e08000432726cc801e08302b30009f880880850a1f00004880300817929000eb880960801d63002664800c0809a4f0003b4806208011471f7a8082320800dbd4ffe9c80c60810e890005d0800808008510d5980804e080a13500281c8016062688011a081c0370000fc80924d28a0006642bddc001c024204002033061c042c0800af1224efc800a1ca790002c094628003c0874357000020802808003d70075908044023bb80046,
  0x635f40000214ea240016226c500174073f98000e1b5a3400220802a6b00b44880300809df100769880260803079002584801007dcf400320432f8007e38dc7c0066080e83100031080300b833000121f3f0c0054080062f012604802e080004708001610554590186099681300000c8368080095f01b5e4801e08020270038908076080158f00ef6480061d7a080080081a4fd0010a880240803469000610807228aaa4007e0800fbb057410809008024af006530804c080bf93000c48802a04bbf4000e07f0b8004208049df00bd74800c088f19100004c800c0800bfb3a0274809a026400000c080066529e668801e0805afd008e448012080144d0a03688024081b9c5000540811408001fd1d99588020080006108008530385e9000c0fbbc0005808000df08004c1010e910050027f50007801e880005808004ff8978d0803c080375d02b458809e080f0e900020c83a84dab3c0064063f84000e,
  0x837ab70000ac80fc08f7bd7000044817818c75c04dc082112700040c800a080999b0073b0802c0ba598000413e69000320506b40012031268000c0800c2f411f70807e02395400160802653043a588084080007108007b5033c010008080187d0028f080280802333050be080481377f000060833d1300057c806808023530494a4800608080ad00873880a0080008b08000b3321ee9003c26f4f001800800119072090805c08012df053d0882761f1b54012c0800b1500250c80a692263801700ccd8800360800449003454805808035dd0011948036080003b08000ef5e8fc1000e090a81900001c811408117a90005e4804e0800761012fe0801cbf14680014080010d079b80801664683c002a2064000030085d14500006080300800bdd851c408048089a3b5000090805a08986b90000248014080062305fc2c802a080106905fa80813e08150b900057481c02ec14c0152075160004c08001a301873884fe0824b3300072c8006,
  0x8072190012808010230160001206ac440044080046900457480769a351800240800059080011b0f228100180800d8b001470801808001910146a0805a521db400a8427f5c008003b0e401a80800ffd00480c815208028d502ec48800c03deb0008808004cfcb1c00802a022c2c005408004fdc8505c800608000ef08002bd012049003c6e5c80001e080020908003f100783d00720807d8f0031e0810208086210002c483da0800fa70014f880f60800aed0022fc80420800cb3010b5880540802f51003650802e0838bc70000b4800e107198004e09c2dc900001c802e118fe00024083db9d000108801eb4a59c015211ea380016175adc00624625c8003a08311bf0000b4808616931800420801a870b3d4480461f26d80032080577d00427c805e4937580096a1310c006c0aa634000c111474006822b074001e082c9990000b080600809917003970801e03180400a8,
  0x2c4bc0005e080136d0081cc809e192ff80084080acbd0007c0801e87626c0030082500900015480e85788a400fc0800115b074a4823016e0ec029805a09c03e00800a678ff5fc80160801115002160803003a9800014a482880030061f48002e080810d0011f48030a7337c0032b5b35800160800bc300231c802608e926f00002080765b34ac00620817267000170801e080277f002614804813b53c002208016e50022e080143d75b800c4bc61f000c2130f8400a608001a3024ea0801808005cf0154b080aa03f49c019e080010d14cc2080180409f00052210c0c00ae0801fa50952508018080002f0f9f00801a08bf28500001c8054080086900e0548222080694f00c86080600807eeb006fa0824c09e258003a080358d001f2c800e08007378f40c8801e080055700b56c803a0802065015be880240800581007500805a0800fa303c9e4809808015650a4dbc804e,
  0x800b1b0aa85c80f8061a54000a084d80004a08004d5062164801e08051a703b0f0801008002cf07317081f8080021d3f0d2080f208001c100e7dc8024080075100eb6480a810c52c00e808004bd04cf2c80d2c37350000e2646140012c77690006410fea8010a341f74000c0800107015dc4801e0224c00012080112d26033c804208036230004588010080017f2e4898807208013eb17a45c8042080247f00c0308014083f9430001b88040b31738019802350801560804be30004a480f80802f110121048012082d21b0003e885aa0277a4002c283e0400040809cbf00192c80240804f25001c8c802c080a9b10002fc8016080220f002c8880020801a7d001744803034ca7400400a37c4004a03e480000a080279b0040bc806603fde0000e0800935007afc801831fd5c00360a57d800660800a5700406c8010080074b636dd4801808054a9000324806e02ccb00018,
  0x807e7100a7588048082ceab000288802008023ef0019a880300801e95005f3883960801aad049714805e08017b3079b0080c80aebb0002404ca18000408060850071a08018080023906b6108036080132d03d1f4803008006a10219e480023752600070d7b740000e080688700063480460dfed80084085e4030000f0804a080079f041bb4837e08002a101c00080220805227025fa4803c08033cb02145c804e080010d1e3e588048dd5758004e023fdc009608007db2cbd70803c0806869008d188014080008b080015d145e110078080538100fdc0803a084d94b00015c810e08020330012f080b60805c750009ec81742e988c009c1b4b140010080154320280c81084634f400960800f9502bff8801e08001f308003fd0127a5000e05b150001e055d2c00103dacf40002107a7000044b9798000e07f2dc00100801f8500ad64805a08db7250000488036124bcc01c40800f672db9b4809a16329000f6,
  0x800233cd12d48050738d04004608016a903b790800c08002f90070c88060080378d003ee880aa05c114000401c38c00120800623699b28800c22fa40004408005ad004f8880340800a390032d0800c0801fbb060cd880140801f9700179080180800305026360803c080b9830047d885640809203002de0803c08c770300003880061f5b3c00400800293252aa4804a068648001004ba68000c080207d0022b080b40801a7d00b1a8801e022ac4001470d7440016ba32e8001e080da1d001bb480240804fcf00323480060818f95000b5880781433e800120f8484001e080130700b6e880600801529001bd88072080346d00c204801408006790105d480c608f02003ae052a0c005208101270004e08008081d8730000b0804c080fd97000678807e08028d50d1544803c094974007e0800161c99bb8800c085f39b000090802408503b9000048802ab92b0c000208000a70995f0800a08004450077ac8012,
  0x8000bf0800259027a0d003c865c1c001608003a9064410802086f8f000940800a13034698804808017f50012a8800602d45c00ae08045af002790804e08002a508005510057e5006203ec50004008004090b0cd0801e703464001a0804327002ea0802208016bd01dff4809c071f9400060801b59018e8883120800cb301505486182eb15c0026a41058001e2a3fd4001e0802881014ec0800c0a09d8002204a9f40072054300003c081a1e3000c18801808014bd001f08800c08004490c66c080720806ca90008f4800e106840001214b34c0016097530008008c51ef00005080280587a00002addc44001e0801ec7004fa0800c058888009c056d10002269d704002608001b11a0a80807e051b2c0048080085d04ce8c8294c762bc0166710a000038082183900007080e20800907198bc480aa88f2e8014411b0f001da0569a40070,
  0x8005090667dc80540a97bc0060117f1c0054876b5c000435e71c0002066358004c08004a300d6b0803208007db045a9c8040080043f01041c804a0800ad9002278804208082fd004e4482865325780176091a17900004c804c0983dc008c08000a30a8494802895f84400623e211800fc04cd60002208001bbb14c14803208001cd01b388800a0802807017b4480e0102cf400e20802f11019ce0800675402c00d20802309000e10800808008e10ecce080241d295800060bc41c000408716890001d480240bc64c00180801d5300519c82185555b4043202d5d8005a0bf1dc0010080205f000b7c8018080c2b300018c800e08082450002788046022c8c002ab3044800a2081413d000144802a080004f08001150cdfe1007e03f1ec000e082834500056880780804be9016c28801c080124708526080123714b4002c0812605003c5c800a0274b0000e,
  0x803a13002090800a0a9944100000c8008114184001c04b654003008005d53a9e8480022d1a90003008095570002f080100cbe5000685513c00024080e4a9002c9880122631a4000c193ff4005408001672b0744800a1ad900035c080065300ed88803c08010f300abd08016080023901818c80f201a840001608008bf005b5c80c60d7dd800b6080159b007984801208021d70c48b881200801549001838801e0c67b401f608006df0d77908098082dba700016080241f655800721ec934006c075964002e0864db7000180800c0826df7000708800c37f470002003dd9000820365f4006c080ae4d00807c805a0839c1d000180801a060c1c004c080dc0d00036c8242080835700c1f081fe04267c001046716c00660800cbb00ac0881560802c350045cc81b675b070032402bde80006209e8c00120993d8000e080c92f00550c800c,
  0x7e5dcc00060960b2900003080780829c2d000120801403bd8800241dd130007650031c00f602b248000e080b23f000184802401adac0070080149900b0f4803c3f726c001e0800be10050a08018080b2c7001110806c02fad8019a08046df021ed482dc3fd01c021a1eb77800300800c7301e0788012585114003208000e30cf0508096080aee300384480e208000ef015660810e08020ab0009e4801208015c103c7e0801ac9bc0c005208cd480002080b07d001c3c801e0802735007fb8806c080524300fcd0810850cde0005a932d4c00300489bc013c0804307001a4c8066080038f0dda1884920904d40008dba06c003c2dc8cc009c177a4c001e030d880040100003b08000b50d70b9000202397400ea08010e700289080be05013c0270080072710bc54802a0826e00014080035f260d688030645e48001e0802c230ae28c8006,
  0x72f3fc0050080077903739c82140800859002b5c80120c1e0003b0080066502f1e08012092e3c00a0080044300459c806208001cf00c958802a082f8fd0001048016285f18002608000b502074c8130080051503dd04800843a3fc00deb57d80005408629110000f8800a085c72f0000fc8074165fc4003008004eb14e4cc80880801dc50012e48114089426d00006c804405b63c007628df70000c8ee43800060c5cf4001408016bd0f0df48040080207702c64c80801fc354005270c3e0002609173d300001483be080179b00a6c8801a079fb4000608002d70800709006dd90040202ba80056d69afc006608786a10001a0807e08162b300031c82a0083966d00026c80e408013f9005d1c8018080187f000fc4802e124290002a9659c4003e091900003c0800425026a3880100298f80018b9a798007e64164c00660a74900002080b7cb00028c8028,
  0xa556a00012b6deac000818d5bc000a0804ccd000348803e1acadc000c080070900ad6c805a0bcbd0001e0878e390000448090086c80500002c8040080524b000c548104a80e0c00f6080050b0e2940807e0a7ccc02440800e590385d480320800dc9552cb880243d441002700803923001ab08118080000d08000bf185d01002611e0fc005a28ae00000c46c20800360807fc9000724805a080041b005b58808e086ac4900003c8032051248000a0acd64000e53a038005808022090226988060107448001e08001e70898bc810e4009b0001e082527d00009c8296080109d000fc880ca08006a106744c8024081e3a90005ac807441e37c009a080353b001110806e14ff6c0036080daf5003f88801c080009d2557b0c06208303af0000ec810608004cf06e0a0803601eaec002cad7de400061f295000640812983001458827625e06c0014081d38700022c8004,
  0x75aa0400601995fc00480800aa90785648014836f6c005a0804bf10061d0813608e1ac006208008f586cb4080880800f1700651080140800445082c48801206a3640046080a1800bc03a660007803809000b20954e400ae087ea49000030813808012290048c0809c08e008040a0825771000454814408004a320897c8022080014b027108801208001cf0191f4809894a6a4004e0800c5b717578812004b3c8000411a2d000422f78c400660808369014be0806e0890cf700006480709983ac01be0801ebb03c4e8807004c158005408006bb032b20801a080111500616c8066080c6970006a08052083248b00024c801a0801d950196188004080178d0046808080080121d001e8080160807f8d0039b480440802bf9000fec804621414002c40334c802be174d4400de080107b075d80803201bcdc002e259a40006e02db2c001e08006d30152488004,
  0x93f668004e01e0040006080444b0130a080288c9370001485b7d80024088c6b10000e0809a08aa1f7000054800e080047f004210801c08000bf080013914b339001e08017d500198c806c0801ba700a05c817c0800943087ac4848c06d34c0010365afc00381a05fc000a0a7eb0008a08007e100fb34802a0800737435b58801e190e8400680807b3b000f2c80360802f5704d8908190304ef0000c0817d230000d88026084bba500013c80760802e790012c0803c08017e91d9d18801808006fd280d5880680d9928005e081df7500024c80120800ae5036a38800e0bc0589000004805a221cc800a008008c30684a88038145d9800e4080085f06b2a0803c9e85e8002e085adc7000054801e01fa1003060801b5900e8d482f4338d54006e0818f9b0016408046707154001a0800083024e00800c0b2ad8009c28fcf0001608035e7045f9c80200805fe700561480d008023b1040f748084,
  0x80025108003590080bd00281157ac00320804ffd000d188088080ba0d000228803c080023300840080120801d3f06591c8042080205f0154f882c008006530bb8f88012ad726c000c08093a7005494803a080033b005208804808002b315103880384463c8001608009710021fc800808002395c593c802401ffb4003a08001994b4f50807a0a53a4000608000bf08000e3022c91000c080087104cee8803a08001f36c8a5481b208024410787c0803628de0c00222e5150003c08df9cd000018800608000c70e4744801a08039eb005e4880040800a6f0017d080060801d1b0b5a4c808c357bbc008808016f7001644803e0802afb00176081186e3a9001325e32b400060800463dada8084ca03a4e4003090884c003408001332e2b4c80720a3bc000064838ac003ec44bd8004e08ed1400120800f6b167ea8801613ac7c002a0800bb9286de8801a0802cb7035e54803608000d34b8a2880129229e40036,
  0x8dd16c00480809bf90008a480dc0af41c0018023b5c00b4385c44001808005b3003d5c80300805e0d00af148090429c0c016408002e70331e48154080011900e6dc81880807de90013fc805208012470c05b8804208000a7566544804a0802089000fb084c808003c7009ee080040800edb038b9880060803059004adc805008046cf0108dc803c07232c000401b78c004208035bf00577880180802c1700c4f880420f8c1c00064e11880018153a68006808068590007b88030080025101ad388054130b2000d21ec6c4000408006490cf984807815dc5c001e0801625005bf8803e09418db000014800a0801c3d059358839808198410002a88064080993b001e00858e42c1a4000847b95400b20813b0b0001b0800e08003d70128d4800608013eb005e18803c0e11d00004080a7fb000228805001ab78004e0801a170026d480120802f11000698802408007cfa2e620802808002cf02e530804a,
  0x933794000408003471fc3ec80140c44f05000004807e0802911000eb081ba080a9eb00116481be08084470106a0804808002f97456d080701177b0016e03f21c0060034ee40014024e2400280803d3701311c80860804b3100209080ae858bcc004208088510008508022036504005008010250130e4804e080011b0340d0804001cd10007e0247d400aed007b8001404643000360802b3d07499c80100c8004000807d8cc000608000b3029eb88010133ea8006e35d44c0112682548011c080055d0c6df083f422fde800246e0280005c08000c5080075701cda9004c250890003807a8c00006034f94001e1ccd98009088d9180010082ca430008e8804a0805e490008248028080002b080003526808d001a35732001a408014d50112d8804e080452b004c1c80220800c1104cd58800c080122b004e6080aa025e64005a08025ab001508804e,
  0x80059f003524800a094cd4d000018805c0800f5b01084080821c2534025408058d300049c81ea0801567005640804e0b6e5c0006080753b00268881025e1c6404160800bf57258e8802e86a66c0038080031301d254801c083e58b000114801a56f4d00028080002f7232a080540815f9b0011b88014080611b01d230800c08cdf9d0000288052081ac47001c14800812ff3400300826940024056984002e080986b004ec081b62113a4003e024b0800040536d0008a08001bb04fc5c806e080041b0044e080060800b7b00d4a480540805d3d00236c82a41c379400fc01b7ec013a3317a80004d16c700002080100f042bbc80485350dc006c0804a8702fd8c801c166dac000c080003b0800335154f1500306faca4002a08000d313a880800e0807e290006ec8078080e869000914824a1e50a000f2025c04001c02e91400e4080052f003ce4800e0803b7b0279e08012,
  0x80010f118e60802a020acc003c08009a9006ec48026082f54f00084880040abb4000143722f8004612c39c007e08006fb0cf3f08054442f0802f40800b89445200815eabd2a400b20576600036080026b0475bc801208004492afd5080261433e4002425ff34008a919558008208002d709543c809208079a3010880801e08097b1000efc800408003fb2b830c8032080652100951880660809733009b4480b867bbf4019e44f3a000380dd11000529ecc1c000e084b4630000b08004080100f46ccf8803c080854f0045f0802c0333b8000c0802d9d0316c080940800a970091f8806608000df0819b482e202b008003c089a63d000090833e1bf32c012a08035b70012c08032023dd4005a0a03e80004bde9a00012120bdc00080802d890042f4808202eba8000824644800240811ba9002470801808000a3080044f0169610048083575b00041080a2,
  0x80811d0098ec80881c02240236c99d78002e25713c001e0800f470f20d0815c7a9448026408070630031b0808c48686800660995a4002e075b1000960ccc84021e0afd4800660543f4001c4c7214001e089baa1000078800808021fb0009088004091b0e1000030801a0342340022080023b0398e88042086e4d7000084800e080020904bfe8801e0800a6101b6748034054ec40050081d3dd0002ec800a66f540001a675e6c00965640a00058080420700279083a4080018d080041b035549012c1123d000220800287006ccc801e073770000689763c007208120370003608006080023900812480b4071e44002a82a6280020c346b8002e080020b081aec8098080037700b4f4803c08033a300072480120829099000190806601e3c400b408275450004fc803a0800281005f28807a06989c0078080170f00298c8102105d600280,
  0x2c8b0000c06b32800140824b870001908040080ca9d001890803c08000a70800347087b5900e4180000d4d14b08008080138b00118080340852ae30001088032082c0a7000274801e0806155001ee8800a08043370008648066080080f009c78806210522c000a086b4af0000c0808a08002f50c97d4805a0390a80012038a0c006608004d50037c880140813c870008208066084d2490003f4804c53a2ac00540818f3500042c80620800283796850801c1cd4a800c80800b892e8208807e038eac0022080042503bc5880901f62a8015c0804db1000690806608273b9000624800c0800065afc9d4830c08015490050c482d80800685024184805808803c900003c8008080055d00bb54802273278000da0800071114ff480f0080f86500274c80700e15ac00020801a11087fe8805408016cf03eba0802a0803c4303e1ac80280d4a6c00480b1204005062213c0058080002b08000d3261985005a08001e70097688020080141b00b58880d2,
  0x7d1a4005408bc6c002408117050001f4801807feac0004dd11bc00148fbe44002e08001bb02cb08805408000df01dd00809808015b50c0350802a29230c004608002c503765081283dd6e0007817767001c60819421000414825e0800985008f5884140800115142d40806c080010f494d7880020c09457000004801e080630d000bf880060800abdc609a48004080164f028ca4801408ad3400580d28ac000e051aa0009c0970bd50000288012080066506e77c807004679400320800d2b1b6e808030498a60000a9aa43c00a25bc548005ca4ba30012c08021f5003aa8820a08011d100f28c80060800a81196928809008015671160d8805812d63800740806d31001420800c087fe5b00002880280971580018080c3950004088006532e9c003208b3a8500002884142fc2d0028e07364c000408001d3239c4c8026080064900ba408022080371b0621848036,
  0x80006708000e90976e1000c0804ac501f7e880ae08002b3018e1c802c156964002a080018d00eb0080182f88b000240b7908000aa7178c004a02e6a0000421bce8016e31ed1400b008023ad02b7b4862a60cff800c00800f670f51b8802a1443d4002805a414000607231800782d3a38000e0801bc519bd8480484dd9bc013008062fb000324800e03ad00003c0234b800480803551005498803a082682500033c800608044a50031688002080671300bedc800a32bc2000c017a1e0001a0800713004bc4809a0801b4106a218805c08000c508002d7019c4100465a345c004e083300b00094880501bd1a80010080587b0160c88572216f440358080585d008c1c801808004bd02984480a808000d30d06ec8018471f9c000e13d6c8002a4fdbac00042af564005608035dd04c090800408033350005b8801e08492010000cc80cc1058640020,
  0x80f47f003b2c8012082c7f5000448802808001150c9ee8801e08e403700006c8002d65d180036083c97100005c80404045ec0024157254005401d0ac002075c1040010085a340012081198d0024d8800225e644061c1dcfdc02420800827003848813e0803ca700166c800c08086d1000694802409ab04000637bcd000580800c830ac9208012080015d08008e100b7fd002605f09000246d15a8000a0803bad00302480145baa5c002808174f70008c4804a05af5800820801345161f64800c5e151400480800655a0a66480508d84640046080018503bcd0800c0a82e800ba08001d3010d4c80120807aa5019bc0801808030fb0097b082c60e526400a80800b89b5e85c801e140668004608015f707ea2c80a80276fc01e01c16f403425bfde8001e08002570f20dc801401ac14000601bce8001092a618004a07676c000a,
  0x7dc580014080d6af000550805421309800961e99440028028914001467b50c0022394ec0002ab07e9400860e7ce001004fede002fa32079c0006081c6d500012080200d6ba0008a08023290167bc800404956c02d810dac400b40810a4b00080c802a026378000c080006d0a10008010080877f0010e0800208070f900037c802a4c25d8002801b5880038080006ba1385880dc030570015e09b71c006408003d108f0ac80260808e8d000ec0809a0295bc0038777bcc0018237df4000a0803a630013c8802a479934000e08069b50010e880360800dd30053e4801e0801039003940801c0802fab000708813eac224c0186211c8001c802811000bc0809bb7000238807e0fe42c003408004b1117f9c80ae08068c501f938800e08014e322951c82ca78bbb8028c0279900014080010d0f5338801e,
  0x80016700c1fc804e080006d080010f09fc89000c08e8f450000508064080026b319728805a08009fd01c23c8030080d7b3005f0481040800277080059301015500360803bb901712081960800af3001884865091967c006402cb74001e0800823550530805a0807d7700087c806cb43d14002a01a190002608077c50175b4802e0810ed9002088801803e538004808014590a1268801e0817a37001e0c80440807b1d000b0c805a08007c90538d08006080d855002f8c8004080bd19005bbc80260bfdb0005a0801ae3008b4c801e0810dff00014080580804e8b007e30813ad0661c006c080079d0085ac80660803599002d38818c080081501d0208016080d3150001a48540082f831000054807e06ef2800140800241afa5f0800a4446fc002c0803703059354800a0804465007a10801808006ad5ac42080540807c490005588024080009d05dd50802a12b40c001e03b6a00032080128f002a1c803605c4500010b2c050002018a390001c,
  0x80044900341c816208092cb00ba10806a08000b3904df4864a066328000a08001e73daacc803003ae54001e080e1350011e8805c080108500dfc0802209b364003208021730008a880cc080015b09da008040080006502e98080060800119026484800e17f968002a0801381080af4805adacdd0004008009770252f08074080a9fd0015c8803021e9a8005808003373afcc88018091adfd0000188026129bb400160800f9502ac908078080038b2e5e4080b41877880006216dbc007a0800089026678802a13367c002808013190c882c808001eafc00d20c89f0008e080294701586482ae01c868030a08059f501a754803c01a1b4000c88aff4003e45c548002a08025190ae76c80060849c6d0002a8801808006cd007e58802e089866500003c802008007e10d1fe4800cd85ccc00a6080004308001f30352c9401e0802f0b0182f4806e14dc50003a08004cd12fabc805accaff80002,
  0x9baec0036056a380066080032936d6fc80e8032e2c032c1e656c00fa080235105b6e080260801583016bdc801233f310010c08003290102d882583e7fa801bc070b90002a12aefc001850f454000c2aca74001808007ed02eecc800808016ed000c4c800666ac48005a080eb070005bc81140800a750a5a348006085a1df0000a0800c04ca98006c0801c73004330800c0803029078808807e59819c001e081814f000520804008004bd05d72083020804801002d1c80340800ffb39dc5c8024080058f11727c8026080082700ad6082a03a3d6002ac08000f1080023b0259e9009608007b5004b948054080082913d00c8028080a4690085ec800c080210d00459c802a244ab800420803edb000f9c801a0c7e8000f6c81af4002224ea900050c71a10001c0800ce30078188026044714004008003fd0c798c80182b803c000e1cdba0001c0801b4f074b0880aa,
  0x809b51009868803c4caa1000b44806f80036072dcc046c0480b4002c08009f7015b1480b8080215f0fdaf481b808008dd001ab4804808246050008448004080b40b00b4e4800c0805d4f0004ec803008019790037bc803808195830000f480360810a4100022080160f05640008080002b27134c8034080529300030c808a08006fb003d0880b408006d902ed40818c088261f00004880ba6900b4002a0801951096ea080144faaf8001e09ec74000c080eacb00401c807813daa40060093216d000014816c080024107cdc485be1ab020000616056c00120818b59000150805485fd880012080c3cb000a8c802a08003ad0059d080560806943000274800c08005d1252934801808f1b2f00001c80120831d810000f880420815607000214804861581400340815eef000d2c801a08020c5006da880a246dda40084080479900088c803a276078000e087f74d000094801c41a954000209cb50001e,
  0x80016fb7940880300800cf1002c888012080f9e900156c80480ebd340002080a59d006190800a0d10640002ae91a800280805803021558801201e20400123e6e8000260816a0b00013480042d663c000c0800b570885e4801e3b6e98001e08007eb0e80a480e426d0e4004e08000fbb77fc880cc0801bd70b2e60809e2b349c001608015433482b88056c60f34007005e41c01c40800293080031d005e1d04f60801c5500190880560805213000604800a0801253008a48802608035ef00bb0480240803d7b025f24800a039b1000148cc1880010080bd9d003c78802a266604007810cd94007e095148002a080034700ae9c803e07f048004e01bf1c001e08019cf02e3608066db971c012c493f3c002e379b600014083ae1f000068805208000a3080013d01926d00263150b80022155754000c09dd34000e605cf0001e0ede6c0096,
  0x821a000500806e030004008046081171d000dec800601eb280024066d20013a0801cf900e74c80e22ff628002c0488900042082c2ab00061c807c0832a2900005481a405bb0c009205b258003601fc04004c06e66400b0160a44023e08ac5290000188366084ac2100006c80141d17fc002e08d156d000078802c1a56a0000a08001cf0ef2ec80060f1e00007a080232f0042bc804e6aeeb0005402a2c8000a2a5b440026866e780058081227500025880660801f6701920c807804dc7c001a080094d6ab11880420c596c50000048040035e140038648a540030080016f0ad6fc803a02aa80014c0a20b8000634de6c002e0805fb3024a8080ba080346d007ddc805c08010874fa00c815c0805a110077ec80de05d92001e6100004f7b781c801619b6a806a40800fd1002620802a080af99000814801208382490007a88070,
  0x8024fb05b7b880200cc808005808012711e1908813810000130800035216679005c09827f1000010810c0223f8000e08005db040f64804c0800cb900c24c80140801387001874801c31c134007e08170bf000468803808009a9053d688046080048b0c95f4804a080436901dfa8805808185890001c8800c10203000300800355bef8f0801e092929300000c814a55cc20037808010870548d080683cf1a000180800139017290805a08012410951d4806a02da68001e97df1c003c080035bccf474801849b174001a1a67d0001e08037a300245c80cc08182c900056c80040802fb3000ccc806e080319900053880c408006bb20cc70801a0a2df4002408016b5016b34800c0806a91003e2480240800db70f4cdc807e3ef43800e408307bd000070818c2948680016080050b01307480bc0805e13004fcc81ec0f439402447a77a40012226ef0005601f0fc00880800d8b001be4800e080ba250099c8801c,
  0x8001bb0112c080a8080aa17000f5081724110540288080036d8e299c803e08395b300028080120817849001574801808008f904a674800a0830e2d0001c8805a5859840030080083f00dc14805a080056501e0f083c887a7c0021c3b327800a6080116f002dfc80300801d09012e04801a7974e8003408001fd007bc0801e4303140084276b64000808006230823ac80040791c4001a080033b0edc108058086700000604cb24000e080189d23b768803c76fba0006408001d3017928805c08000a308002830f1d6100160800d4f3395c481dc08437d7000074803408002a10060cc8012962010003ecae554005801f8fc00020800115035840800a11565c0020080794003c08004a300edf480060800e87005ea88330080427d00e638805803a3f8000c08005c9008040801808000590800175028c5100b4080014b1a0d1881dc0802fd1016010809c0800761309ff8812c0c6520000c0836fd90001e88010,
  0x35eba00016939354000e0800b651eed38800a8793fc00020803607003340803a0cf5ac0002080018d541118801c022b9000560804289003cf4806411cacc00a80ab21c004e08004cf1d8170803e8d432402280803f91001dfc812a9ee890033e0dd78c002a0302c000400800427376ec0800e08002dd6205cc8096081d3cf0011d8804e01b904029e08004eb004ce0801e08025f90382d480e6ba317800181eabc8004008182830001f88018080138709cb28800620ac6c00481a6ea4006c08967c900005480d40806a6900ed44813e0802f27001f6080ca7eaf2c02480658fc0004080229f007254800e03951800100808413002628802402b3b0001a084be4d0003ac81660801ce1021810801801d7c0003808004fd1d90f080180801a4d016de0801608017b300d4c48006080105107bb88803c080be8b004a1080321e5654004e0800239688a908018,
  0x800c9500287080280202e0005a0c9c3c00360806ebf000a808002080004f03074c800a0c4a28003608002ef008ea4801408353710000948216609958000a080e35f001ddc80020455500088022380000c080197900f3d880301fde9800a20545f4007802b98c002ac4bd800032080015100bf8c804c063d4400e606e168003a0800de74ba7c4803c080546b00041482cc082ece500068c81200828ca90000f4809c08003710800419017975002e08012b5175fe0809608002e3080031d03219d008c0884a7f00001c802808006650495e4800e0792b0003c0802479001358802808020ef002028802c2df61000460800f43005484810a29ebd000b808002770cd98080240803847002ef88036080332501e39c805010c43c00a208075d9001bc8805828cea8018203a18c00160842f2f00043880320800a61021df4805809d935d00000c80e00801ebb0144dc8168667cfc02aa080010700edf080f8,
  0x82e66c005a0804df9015618803c0800cf10a3f8085dc08021dd1566188044082a113000340800a08008693d42d48006b56b600014084573d0000988022088293900006c80200800b5101d55480b40b243c003c08018e501792c80041645440032447218004608231c50000fc81280cd7445000004801208022db00095880660359ec004c10cd7c000c025584001e82bc900038347800000c08000470bd8f8801c6c0510002a08000fb080025906b2750020379994009608046a9000770801e0800fef05ad54800a0c7b60000808037f3001310803001ddb000b4080115f001aa88040022c3800d40802b4b093920806c7a5598022e0805f3300e2f4824c0a26a40498027884001208001fddb7780803a06b3dc0012475c6800380804bdd020098800a080050314f664802415bea4005a08004ff234b288018543f78003c080006b4569c080504229200018,
  0x5c733000089a21c000dc080006b05a468800e0800287114f1c806c08039bf0014b48004080017b00bea480180800dd50101c480320823edb0001e8804607581c00363997800002231c4400c40800b930094d4800c0800371253ddc8050080b46b00027480587c2aa4001803e49c00e40817e870000e4808c096c14008206c378017414b5300308156f8002b619464c007404919c00de070c30000c22cfa800547c1210008803f1e00008080156b16bfd0800a4d74ec003e08000e90275008004080069d058758803e0802a6d098bac80180800fe90012f48006050b40001c041328005408a5fe50000608110080fe4d0019408120080071f00430080460809d2d00054c80569daf480004039540006c08000430b731880120816add00171c8002080943f000640806608001c908001eb0192a5002e0de8e800600801ecb0069d88054080c2e30054f08042,
  0x8006a30d816880026f60dc009a1ee7c00002661f34000c0382f4000608007f7008bb8802e072a14003068fea4002a08008ef006138801e08002ef0aed74804208045a30016f8806e080d7fb001d9c802808004bd06b2ec80a21dc08803f809f7d8000404a820030008001013b6be080aa081961f0009c480720801337066e48801e02e90400040a49c400aadbeb300028080155f011340803c0800053080011503e629001e0800095675a44802a0800059080007f0641b9001e3587ac0014040204003c82a99c000c080018d00c89c8046437d48000603822c002a08008330c1db880480969480092027c5c00bec84dc800241f7820001a080098f018ed480300d56ac007c0806857018d8c8060085e633000054807a024fe0040e0800e6b147adc81aa0800ddb19ced0807e4248ac00b408019790008d4805e033d5000440263f8001c,
  0x8007f7002e508156080286701853482c6080002b07e7a8810c080147102718080020801169022ae4801008000c701d7cc80620242d8000a3df22400360800337080040f0083e90012082a07300021c80020b8e100016089f1a900005480122c59e00044080c7d5002d28800c0809073000e00802aa27a8c00ba5f949804260800a814e3544800a334f38001208000df613e24803602fdd8004a89cd14015002e7cc026208bf86900003080b0096af000300800e710d1390802208000c55b995c80440805e7301d0748028080037101faf48018b2c94400d20800bf50044a080a8080345501647080120804739024cfc800e0801183161170807201e6ec005201f608000c0804f19001c50800216f6cc00540836647000284809c0801e2b005b24816c03e8bc039208028bb0007108016084b2150000548248084155d0000ec811408001e7080020b099b6d01720e09280056080a2290003d4802a081f72d0008188028,
  0x21bac00602f6124000e08181810000e0804c0d2168001808003a960c3a881e60800d3d003d2c804a080307d07b3588040248b6800ce080052f156cac801c050364003e083423500036880364a19f400180800eed00b174807608000675be9608002087eb402640800f6b00b074824c0806fd701996c825e669d4000044fac280080080007101f928805e377afc001a0800097085c788034084ca7d0000608066080258d0f0fcc801808006bb00375c80ba0800a810035d0801e0fd28400501be944002203621000240800d03006d08802428dac0001440f538007c766e60001808ae7df000090802408007517c450880140800eb9005a8080c408006f703a188800c0800bcf01a520800808003373c4f10801c1badb800200814ae90004888046088f43100003c807802a684009e08007e103aae0842010c1e0004008051230017a0803e32a1f4000431155c00c6,
  0x800377643dac803c0801d210007d4803e080552b00a408813c06252000bc080022d02ec7880540800d3d01c040803409f2e1100001881080800dbd003648823a7f9f1400e6085cf6900027882ee0808c530007c480340800329013e84803c225eac00265b3300002e0804c2100a65c801e080063d0c82c88026080d8ad0007ac803a08023c908a6d8800c081778900021080120802b6d00b3c480186b544c00549ff12c003c0803145040104802008004550038cc80046021cc000808004b106481c80ee2b1178000208000b539a45c807e30aac800a208006df18e80480fc08059f5000a9c80ee08105050013b080141e3958008a4ebad4005e0800067080018d0ce599001208003fda68f9c805408009070bbb3c80bc02c7d401b408032a705d41480f20800bf50c8de883040802e3f000e408062080008b08000c503677d001c163d04001a0801b7f003310802808112a50039c08050579ca0004e0800d3f05d9ec80e20d02c00042,
  0x803dc9034b90803008014b106981080f6081164100075c81b20800095080055d03bde100060804bd90027ac805a2502a0001ead4cd4000a02e6500002080020b07a06c8034080016f08001b108528500f208000c108000c7159b81006c0360b8005a080187d011fcc8082a58eb0003e8669fc006a08017c90023a080a202f13c000c02580c000e56153800360800fb3030b14813e0800dff09f4c0802a080de6100029c81c8b1ddb400a0080cb03008e2c800208000430c3208802acf03a40010080013308700c809c45a764000e080c7c100175080c008faead0000508474080006508220881240939600038080283d01a4b0800a0ce424002a080008b022b78805a0800259007c74802a563dc00006080541300054c805a05d00000480800823034710803e080847700025480660800c770073b88004080002b0944a080062c1ad4006821ac340016071868003008001fd0b17c8800e080051b021ff48028,
  0x80445302ceb0807808000710248408026080074503cc44805423bec40004080210d0007d4801a08000f10800223066f11009423d61801280511d8002a08000d307b37c802808002d70a3df4802070084c001e6c2038007603ba2400662efbc00074080a1ed001c18801008caa59000048800807a608006c0804a23000550804e0347b4007c080d23500011483020e993803a8289ac800e20800239008b14808c088e59d0000f4801208c2e80016b6951400300800977d5e24480842610e40080080cd9700778c800a3831c00230080116f0281208006060cf4000a608640001a08016b505b744802408132cd0009ec804608008cb218bf880081f5368002808f4b11000018805a894dd401829fc460047e16aa54003c124c4400560801bf708c500800c0825abf00012880286b2e7800600811da7001c08800608031b1089c34801808004cf0dcaf48006,
  0x4e0558007e203c7c0072080071f0976688320b643680028783288001a0875b3300007c801ca6a7b40024094fa4002008745af00008c806c0801f0100400c807e0246100012586a2c0082b3509801340805803000820837e0820e85000094804608053950003d880360644dc00921381a8002826b0f8001e081e8dd0005f480300352a400840a14fc0006080006102d258800801c8280034217410005a080005904833c800803f08c0046080003b080062f073801003e0802bfd025364814a33c6100004d0639800440ea260002808006fd00309081c4125f7800600375c80054080483d034f6080420617ec003a17bae8000c1f527000de080543b00123c80b002909c01c80996ac01e408c3040192144d0800020809da90002ec80fa3df380008a0806e8100da3480c061f26c001e,
  0x8c28b5000018802a01f824000832c5ac01305f1c24001e231be80024080036d01aca080141020f800e2c28a0400c8080051700a8148012080002b0b2100800a1e66b400a80367a4008410f2b400480b012401d008078590016b4807e08002934072a882920803b23000b9480da08000710800083046af1005a080ae4900a3ac8040049c440080080244311bf9480dc09d905300000c80a208c45f500006080ea0804ed1023124801a080006522aca8800a080024101e96c80560810873000c588058a3d4d800ba260664001204a73000aa04b0c4034e552ce0001e082661700020c80241befb40028080020b00a3ec8008080871f0101fc804c02721c000c1e9aec04043e647400b8c5ca8400a808657ad00003c80b62015380010081d0230010c8801809fc480060080037100a21880061d9e2c00380802ab90bb2ec803c08004690518748076,
  0x1eb180046080245f0b2854801e0801e01166c508072066a2c00628a6de80010036fa8008408003a18624a0804a0802ce1001564802e0e1c3000320800a7b1c46fc801c4db344000e4764c8001c08000e50df200801e08003773299ac8072251e20005447635801a60800b931bef54834208003a900455880ba3e3bcc00221d61300056082c7e300026c803c1b2254000a6cb808003c0800119267f0080900800fb505aa208014082e96700077880940801c73000c90805a080c5c30002c480f008000ef06a74c80120800515002f5880180801f0f038f888014080075500548080580800d030118b0807409192690000388052052d640012080832d011ca080244d3dd8001e0838cdd000084801e08001c904122080a40805fb300323880480804eb50055288594931be0000608589c7000124800a08009550843c080bc080a0c900207880340f7020006e10dcb4002e04a3580120,
  0x17ba1c00429931800036087b640012083788b000090802a084007500009c80380806d31000884801c08022b70014f4809008023b10089ac813e693c78001e0802cff0029f4805c080009d017734802e08004c17d03b8801e080b963001e9c806001a7b4001e09638cd000030800e0801159022e6480220803d790044d0804e037884004404eb5400040f644400d80805eb701cc748020089ca0f000064801208001f30800371009af1005a0800ddb0036ac816c08386570007a482d008002390b532c804827a224013e081571900085880447b42b0002a0816b7d0000c4807608002516731d0804a25c9dc002434e6bc003a033de0000e0806f650002ec806c3aecc40012d0f8f8007c034d70029002135000726d3f6400b20802eb701c818803c157a70004403d868001603429c009e08006ad4034008004288ee8006208128cb00170c82be0800e87204a288120,
  0x80109100645080844dad3800420804bbf002dcc802408002bd062a9c81400375740064126c2400183505ec0050267044001608018670009d8800c0800257007320808008016f9010ae082a606e7dc0430a235dc006c08000c7224e74801e080057731fb6080f60961c6500000c800608137e7001e788014080025941474080360805c8900dd74800462c874002075f97c001c0800c4104c9a4800e0937b8003408017e91d0730801801cda00024080ced70006a8800e01e5a400180443fc002401ed6400600bd3e67000004804c0801433146d2480c6033f6000b00802969005b008168081159d000350864e08004071948b48090245584000a072ae0000c2a2898002404ce00001403a5e8003003852800101db0f8004e2b58340002080022d00d888802e11ec5c003c080035900b52c805057acc4020a01db700016,
  0x3b0dcc000c70731c0002104ba000063f4dd4002a08004eb014500805237734c04940cee1c0060261a4c0030a14df4001602c358000c02dd500114080042d0037688020087fd99000028801208007db0298fc80040809b9300177c804eadb560002aae291c000c08253f3000684803209a40c100001080240801cf3000b1880f0080018d280208808208028df0524048002031960002808005c926eef080d408077cf00f7888258058fb802160968c7300002c8010080361100135c80501d593c001806371c0034080cd09000e4c802a13c920007808008e95872b0806c03b718005408020650df7d080440349d80010080addb001818806e3cadb4046e0e7e90002813cb00000c08195df001c38803607a424002a4608480002080157f2e29a4805a081b4f1000110805a080926b0004e4801667491000260801669000e44803a,
  0xd4ee4005e080038b0057f0806608ef440014083bd25000064808e0684600008064af000520804f7500045c80440801a2f0120ac81de080013901960880ce082403d000134801e0800265010d908012085394006c10723c0004278d0c00ce08002f503c410803c02672800be11f9f4003eb0e7c0006a08015cd008a2482940800d2100114c8282080007108002f9060cc100fe130c24000a08024fb00e2508008081581d0003a08012054cf4001603cb70001e02fafc002610673800b2080a7c900095481a408360e500072c819a0800a490198c8800a080abb90030b480020800287043f30803608af3630000448030080491900482c801631d298004a5f299c005206ebe00098080a6d500373080066e5db400c408002e7b59aac80c6086ca4900003080142a0f98048a1273a400240800a2100201c80542f10e4000808050b7014804800c08a44c0040,
  0x9c600000c0800f310440e8801e0bddbc003610ee400038048c100036084ab5b0000c480040aead4000c08004cd995e4480963a9c38024696e10c015c080024100998482a0080083324966c808008000bf01c00c8028080032b2d459c8026081903300026880600bdf58001ebf925400a61af6d0001408a44b9000028800c1e40f0000c0800335020fd8801807eb48003c289e10001033dd10032a933ffc00360345f0005c0b583800ac08013072d6e40801408012bf0116c8806c0d87c000301213a00054030658004c238620002c080475d00131880160843691000354806e07714002d608028d5000d3480a808305fb0004fc80ea02fb300228081b5e700026080100804d33002580804e080a585000ad4802a080007f08002330296d1005a132a2c0066069db0003c58267801142ecad001680953a0001a,
  0xeb1ac00261b6470004208043e70005e480521c43280014add5e00004080300d008ec8806c08005cf007140800c06f76800260a9244001004c9d4000208138ef0000c881e408056e702b47081be0800dd5046ce483b8089e69b0000cc803008051c100666c804a036af001000800cb3009330811c080f583000ab880c40806d0d002df080480800e6b006b408012083bb3100003c800808032f30009f480060801c550b0780806a080094d16f9a4805008088d3001d9c809602a7600016080011b178b54801e0d27c800d2037af400c608008ad4053a880260812b69002fcc804c081154f0000e4809e0a2a880024099787b000020805208016e5006054846408011ab03ca8481a805badc00329559400010796320001805ef50000e080029501977480480439dc003008b168300003481680839bd700005c813c0800083022644803643f6b0004801c0e000620813bb300047c802e,
  0x181578002602ba3c00905d7d8c0642080129700546880d208020b10ad5c4801808016b501513c801007887c000808003ad00a43c801001aa3c00020801229000cd08004080b5fd00247880420804a5700c42c806e0800c310012988124080e8750003008014101ee8001c08002d70718e0806e080356f0034e4802a08003551c0f30809c0b76080016090489700003c802c08215350001dc802ecd4da8006e0878c370000dc80280818ee9001f2c8048080049345f99c80124dd61800080808617002a38802203c0e40008080003b044aac802808000a7080011b107215002c080112d05d77c8088370dac003c063f9c00140a0c5a9000014800a0800313038478810808004d5070ab880d2abc1140176080017f017eb8849205101c01720800151368a0080140800e3b1aa788800a0800be9317184802a081d84b0000f080300801aab01a670807e0800a130c332480180802e6f03446480c24cb9a0000c01d8280046,
  0x8076b70021a48012ced7a800660623d40006080ca690069a0804e1d2a4400a00801591002a8480c297b4c003a80801a9300d09081ae08123d9000aa48006025608000608238e100021c801e08006df531240800e081c0e1001e5c8082a475a0021251c2fc0028080510700264c80060825a750001e080489670500032080013900c8ec810c1da02400480a63d400bc080188f0056cc8018874e1c00120b8f480046080085f1e915c8008a3ca3c06340800ef909738c800e08479d1000128804264ac8400460f93480024465240001e080067f05c574800e04077800660f4a24000a08c208006c0800a97018f90806e080c12b0047e4802a0abe0000460804729005244811a0805b2500084080849c076801b208047cb0195ec80100d7f94004240e93000080801709001ca08022c24234003c080015108004eb0142d5003e8c61880010,
  0x20870005e08056390047c481b8086684007208002576ea2008352080004303b37c82f4023304001e520458002004472800042f2410006808692e70001a0800c0800a7fb90b18807004fed80002080226300164c800408a45c700009c807a08006b90033b88004080094f2be6608044080672700161880340800119023c10801e57023400240800209010f2c80200801051031afc800a080085100d8d8803831a648003c72b1d000720834f4f0000a480300801f75002cec808a05399802340feb300094080002b0ad4a880fc080b3cb005010849e0804639022df4803605fa18000e32699c0084318f04011881c4d400300ef25c000c0802821023d3c802c2b08440024056ecc001c08006b900d0bc8002556c400006123914002806578400aa0803b1b02c0b0801819646000720802881001fc4810640f29001382eb00000f2,
  0x800955003f6c8170040634003c086d0b7000044801c08001df00cc24802603203000541a93c800520906840006080fe9f0017e8811a4bfeac009e0277b8005a0233fc00281593fc0018023ebc0008426e74000a08004a995d330805a08e20c003008002390066e4801e0800119080014b012de1000ed2b264001e080349701e8a88036101d4c0022d893d802b823b8a8000c08013810013b0802c0859dd300017881cc036a2003600bd3600024081a7f1000b888006080a86d00029480b608010bb001120802a081122100034c80400243e4000208031ed00ae8880126d804c00184b0db40070051b64006208029ed01dd70800a16e954005c08005ad3a1b848042080193100154080b408002ef00e3a8801c080041965f820803668ccf4002002262400064a3008007201a22400962907c800d86a812800cc,
  0x2e121c004808dda73000064800a0a965000f269f73c001004920c002a08014750028c88032b62f2400b208035bd04617080389c2aa0000621f0ac004e4213d8006608c3fd900008c801c080143300621c8038080325d0123448012061be0003008010e71534c080040800e1d10bf48801808018f51bcac880780805e21001e4880a40801a8900aa3081deaa7c9c005408e5829000024850490cabc000208004937ed2e08018080010703d3d0802e319c14002a0800a7f00a800809e0806a930015a48076085d7f10000488014080056505165080100810c1f0001b0806c05bea800422a4134000e080e6830006f880700dda7800120801b4700270c801a0af3a00024080558500ca8880d223aa540024080222b002044801804d35c006a080008b02d1688026029f3c005e062fa00224b7a3b802ac080010d031f00818008013c33842008016092fb5d00003c8054,
  0x3fbb0032e8a941401800800c250031d4801e080be930005888078087bc31000048800c080147119dbb08014080041b07c628800a7726bc0096574ba8000e08008cb14f8f48046080028700846080320802531008ca4803a02deb80008083e1290000c88084b73250012a08043e100047480620800c5f003ed8800a080201b007a4c80e0271f84015608004c700927881f008000f1080010700f16900806fc12800f073922802040d12f000be08009e31b0a5c803008547ff00006c801408001191f52a48024080091d002b2480fa08002a503c2708020031150002808000b3080029501518100360801aa70015848080080089b8b1404801608001330156788038080bb91004768800c09ba20000a08010a500fbac803008a9e4100003c808409279c02000804031001eec83a00423cc024c035304000209ede80010135228000e0350a4001e0e4e90001e08001910d3eec800a08005e7043ec08056,
  0x8021f100ac2c80380ff6ec00a008010c102cdb48050080195b0a6f648022181e3000020800b11004184809a0800167100788801e04f83c002a01f248000c08436330003f0801a08048a10007dc800606d1b0005a266c14003008326bf00082c801c01af0400d40802fdd0004ac8124080024b0d4c64841a219f0003260e95fc000a0801eef001860800c080050b53050880080800151946718807618ecf4000c0818f050023dc800e0806283000f98801808007c903ec188084080763d0074e080a00673e0001208007bb08ad14801a038cf800900cd5f800780814ea30012b8800a086418300006c802a043170000e0804e37000304801803e48c00dc097bb3d00000c815e3d82b001f60800dc904f68c8054536e14001808000b52eb3cc80320801d7b170fd8803606085400a021b3f40026080011b5054b0802a09d869f00001c807e02672000280455700020,
  0x80217d00227080d80b23c0000a08098bf0001bc8012136a58004e080205100074480182681ac00060f00f0002c0804ee90002d8800a23c0ac007e08029210008e8801e6613a40044099934004608009e30099a8813a080625300361c83a8069674001e0d65e800be3550bc0014080074b05156c8004c630b4003008000b5271f14802c13e4640004080020b08005510091d5002408000c70c08f480061c1268012e5faa9c0010080099b05868c8002034dc80004080152b0de510804e06a35c004801db44008a26db70003033f450001808000e3035b208018081c58b000390801e114b640072080079f010830804e080005303a3a4806c08d4627000024807e04ed20001ac0f9a40118080062f00648c80b40865b6f0000b4810440e9bc003c24b83c001e081427f0002f882c437f13000a2653d4400f42e263c0120,
  0x8022a302fcfc80240802e790026e483a628dda801506d9e18000208000970250948022080928d0004e0803c0f343800260c16cc00421cc948004234f1540010080158f03b0c4807201ffb00102547e84003e0804e4f002a50803a095ece300000c83a8078ccc0032080669700c038802a080045d11d794803607e1d8004e0b9df400460800b9b0026408498090022b0000308038080e749000ce0804208031d504cbbc800a2cadf800083dff4800722f4934000c0800481b351448006080201b075170803c12531800180801421003e988006080078b003e44805ec52080006e080f7b10006d480101e8f34002c080009d08004070928ad007e033d10002808003b308004a9006ea100cc02206800120800a61032de48152bb46800054080da3f000718804e08024790556fc828c12288c00300801d890084fc8014080128f0045d4808250daf800440831d00210,
  0x811ccb000630801409bf49d000008809c0802fe7003a7080820800af1033054806c0465fc02040803f7900240c81f808477130000cc803e0800b8d005960801c0becc8001808000b50678488008080ec1b000118800c138fb0001010695000020864129000064807008175f30002c48074083186b00010c80dc651f8400208bb58c001c080092f026cf4802a8530e00026025d2400660800cb3003ef8800aac4e8c008c080302903104c802a081718b00180881423c252c0230080ceb70025cc802408038e10097f4820a08086cf00a1a8801c08000a32d8070803c084064f000168802610880c0028080f5c900017480b6080121f09b0f0801c6b8bd80068080122900281880100808c0b002ad8826c5f4c70022808008db0080c0800a3c3cb4000c08006a300eafc804e080c5510005288032a55744003a08009ebd391a0803e0801c730012ac80040800fe900612c801e080017f03f4e080242640a8003e,
  0xf66ac000606c8180028073b18008c9e6ab000183c2e0000880806713000870804a08002870065ec8058039b7c002408000b301940480720802f270a0380804e080008301f464800e080008b0a8968823e080e9e700044480180809a57000c5480300800dd517300480c608308ad00045080ae080015d080029304ebdd00ce075a280006019e44001008268c9000b7c804a0803c4300102880f009dc08f000008804037d9b80002dac6cc00120307d0004c0800c91004f08809c0802ee7000d2081a60829c2d0004dc805246149000140805a8500b098822c08004c11ad510807a0381740058dde9740284025264001808298c300005c802e11ea58000e0674ec00240839e650000a48006080667d01b9688058085a5270002888006080366b00075c801a08064490004d8800a65e1f4001807a3040072274a10002c08026c902d0e880ac0800277040440837a080747b019dec80be,
  0x31c4f0001205d2e40066082183f00064080221607f400744d5d140066322b28001c49881000021142540024080078b02af34800408878d500008480aa114a480046080033d055f5c81c40c3cba100000481c0080119b011c04819a04dd20025005628001be08002932c9b9c80b202a660001409ee5b1000008800c08021b3001220801c030978001e0800c7781564c80060802ce104e7e0802408018430b4618804e9df3ec000e0800a3100566080060c6e5c001809858af00001c80420800067105ce0801e080e557001064806a08182ed001bf08026800d6400282afcfc001408000971699f4800a03652800320a955c0012081f10f000230800c04e398016608002810212648522173b38000e387d1c00526187f80066080306700848480a2080013316cea881dc0804f190181008012030734000a148d28001a04723c0078,
  0x808803000268803c03a960009a025c5c002408000e9987d2c80240f5fc4008a08002390074e88062086772100006482b0ac21d400b0086437b000134807c01cbcc001e0800af31cd1908002083214d00035c803a9fc2b8002c0809ef900020080780800359035830802e136d1c006e0cddc8000408ff10001208005656b9e14803c080152b06faa4802a08011d10022208014050a88004e0541dc001286a568007e0d3b4c00424049a8006465fc70015c0819de10000a880de05dad404c203556802be080af4f0001a480660789f0000202116400280800233146bd4805608004cf007b70800c08003b9020ea880240800bdd75da308028665dc0000e0b209c0016c901c800140807faf007ff080300911ca3000010802408099af000538806601a37400187492c400060800e8f00cee0800c081ab4f000268801c0e7bd00050,
  0x80e92d00568080185328100052080564d0077c48020080227f00ce24803a08004430057a880e0a701c8003c029840014408001fd01287881da06a4540334080b98d000c3c8056184a50013c0800925031ff880b4091c1b3000030801408025e1000ad8813c08005113615f0800c0ae198005a0800c91146dcc80620801ff3017f208046080009701c584800e0d7cc800040800529021c908018080149f002280807e08472c002a0801ebb000a50800e29e90400120f5810008a0a34bc01c608020330522f080a808004e108008690042010008080007120f5d0813e08006a3008d3482b2171c7000fc53dba8024608002510062bc800c025ffc001c05592c0002080002908004eb136d09000421c630007e0801d9f0a4b748032080a8b5004070803a0801cb515186c803008024f7004fec80183534cc005a0802c5900cd08810244c1b400b608055b100b64882acdd7470001e233b54001e,
  0x80013700c6d880fc022740034a080003b08003291575ed002a5e14c800100800043080020904e4f900186682c800440800833009b80802a08003130f4e7480120802d65016658806a0b279400022a071000cc080116f1cfc58802e080077300873c8030492d140036026a3000800895215000050803a0802303075ce4801a123a780024080060704d080821601ede4001008432d10001a4800e080009720562880a608021f503053480140811bc90006f4802a0800f590e79b0800c081ee57001208804e0801e2b00181480dc081d3f5000414800608011ab000f48807e0250d4029008001f79640c48184029c9402821b0f30000e55a3b4013c0b447400140803d97008354805208045ef00cf908038027ca0001008003f1dd5140805a080b8c1000b648012095028009608003974c9c7480126c72a800e0082ea5f00018880100885835000078804408005093261108004080a8d700019880300800b9b0c7a8880a4,
  0x802417000d38818c0803d3f0314a0805a08a57e1000024805c07e11c003c07338400640800b7b029004800e0b31880012080187f004bbc803c01e83c002a0859d0b0000f8806c01b61000127270f4002a080947b0025288064080020b0075f0808444a348018608038330122c480c80806d3f00347c805a08461ad000388806a080edd90013ec81580800bc30058b4813e080955f003998801e0816009000ed4802e9dc7a0002a080136d07c77c804a41d7180078ba0c38011825d4480062124f0c001208011692da7308036081230b0033ec801c0e4f6c006c08002770173f4802a08006c502b92081c21351d4003808010bb335f5c804c0809a8b000e64804a0800a931dfc008090081dc5d0000e0803a7701b4041c08ba19100004c801e9e9b88002a07292c001c083013f000a448024080056502aa2c805608814d3000068813608007cf02a3fc80c2125eb80016271bcc0012,
  0x80092b005d3c802a08005cb78499880080f2b280060027e6800dc082ac6b000930801e05ac3c0036078f480018081fa8700010880f80672c8003c08005fb601a30813608004e101278c800c01d7e4001e1311f0003e080316d001a9c81148a1e34028008002592484fc8026bb1120000401de38001e080135d004d648002068468000408000b357a5f0805008b780b00007084ba0442740020377a94003c08069bb00701c801208004e1008920805208003fd0a8174802608003b307331080ae49ba1c0010080348b0018fc80180213b400080828bcd0002e480ac07bd8c00960df3b000380801ba70014808040036000003801eef000340800c7307447881ce9febd4006208000b5539ff88012185a04002408138a700370c80309c620c00c40800f4d003684805c0dfcb4007001ad5400fc0802d8905fd3c81be02cb7801d8,
  0x80480b01aac080240258d8009c08016eb03b1c080180800647010410802cb9ab0800243ffcd0007203592c005a0802ee7003cb8802401c690000c09dc880012195214006a160b0000260ad5b4000608006170366b8807e0660ec000608004698cf6e0891005f280006604b774000c0802351000a44800ec10d800036d44a2400300800095063ac48004080336b0018b4800636b0a0000202cbfc00461d6b5000060c6c0c005401d34c00020800ddb01a548807c0800095080015d01b3610050703e4000040801d4b0651488024261c30001a4451b4007e0dc3c0023a3e5bac00de0803d0304d750801cbec4b8002a08000b508520c80200ce03c000408ec4a7000024809c25023c001a080078b078af0800c061498010608039cd002d54817010145c00a612168002c008017bf011500806a,
  0x8003c714940c806e0812fa300075883e83af098028a080c6cd0003348046080071f0413e8835c720bf0000c0806cb3000ff8800c0800f0b030be080c40802ddf0026e880200688d800284dd468001e08008bd062a3c8042772458002a02ad8c001e08010871b49c88026080438d000db480067b37a0003a08002830238ec800213d1b80046080f8b7005c4c81b683e8f0001e080642700fdec802a08005290a8060800e08008cb005edc806408852a30000fc80540908ed100005480500817ec300025c8042b1b0900040bbf590000c0da448004e080048b03b0f48024080206311033480480800a3d00bd9c801e080097157424880541de740006008000a708004ff040b01001e084333300030c80020800a6fbe01c0801c080a3a500052880300807b370003a8802404dd60004e0800dab01727483a243fe0001140804eb5011928801a23755c00280800a6103c684800e0805c75001058800408044230050708078,
  0x33340401445f2b2c00dc095703300000c80744d44240012058678000c080011b7a50008018ab535002320800ac11ac82c8138080d565005a54805608000c7058630800440c938009e0802f8100204480660a7ec00010080319f00162080060303e400240809e95001b6c8008080194501b98c804c0836e3f0001ec8090080023b326574802008077ef015c5c80040801069046a94806e22a020010018000114ed0e080e0126860017a0c850c04da080067f15a2c8819e79189c00820849a800021d135c0064763eb4001408000e927f7cc801c08000890e7dd480480800a6f00e1b4800c1fd19c0012029040000cc44958004e039d140026080b6d70005c080821b00fc00060414300056055f640004080db2500284480080818643000cd4800c080078b0078448010080658f0002948032bfa590003c0800151022e98805e17fba40024,
  0x81949500068c83fc021f7c0010091d3400a809bff40090081412900060c8012080001f0b4ca882f0086638000608014330232fc80040807c190001ec804408432df00008c801805a2cc005a01d13800100804bf1003318801e069dd40018084b293000204804a08000ad08b6b880169a77fc003022548c0078080ebab0012b480d42dba0400462c9fe800129a26cc004a0458f000a008c8b0011439cfa8005a080127901cb6c821e080012557857881081b00c8021a9ffbf4008c08001a308003a903944d026e080088300ac2081d4082a0d30003188002081a1c001e080017b00fa1880046a6dd00002080566b02c524808403cc2c004e08c7f8000c080c2bd004190801c0800133bf4f7880120801b4f13c6a4804808001a500a974800c078cfc00300808a2300099c80864c1900000a0804c0d0059ac805608000fb1895c081b03cfa6002be,
  0x20438000c54e570001e03e224002a0801e0b0c59808024080094f977848802808043e100253880320809c2f00226480340800f47001e3c804832037c00329de98800300a7ff8001608000e9045144800808257a7000104801208016cf00489880a00806b410030a880720288cc0006080028d00b41881040e663001a40402e800100801655086208865c080108500db508016080096b0a5ffc806c244b8400560800f67003620800c0802903062ea8800ad744d4002a024ba00048306570000602d30c001e08004690034f880322adf3c000408009590038dc80cc0ae5f400746a355c006a4659d800a208001fd029d84804e0f39a8003c080230b001590804a08147bf0005d4802406f8740004080285b000774806e0804fa5004df08012030464002a080128f130a08803c0e3b40006c080580f005f18804201d4bc00de080002b0753c88072,
  0x42c8c007e88add001e4026e38000608034bb0004a48032084128b000448800401ccb000660803aa50158c48014027434003a08f6ce5000048800203319403a6083cfb300004880240800371241cb0806202edd400425f21380004023880000e5b9804007e08341710001a88016c33ffc00620456b800640d311002fa03825c003e08019990040408052025284012c02757c00260801e4d055c8880120802bf9006d9c8028080138b0aed44803e059108006608e01bf0000348010089a47b00003c808408cf61300006c805a19b66000920812b2300031c804209c42ff000008803614bb8c007801e134013c0802a5f005f34814401df6401da08027b901b4988074080058f0e82408066412f6c0078080106904c1e48072080035f0148a080c601e1c40424074dfc003c080043f34fa34800808002d701d68c8046cb0e080008,
  0x38bc94001c08009c7001a7c80260801fb50e85c8802e081d861000084800e06a8700004213d98001e6c16a4004e1194f0000808112a900094080a008024a110368080661ece7c000e0902469000038803631997c001ea9a1d000101dbd10000e04f42c0066080015b018088843c08011ef05775080fe50cdc400340807f790003fc8054080521f02445c806c080bc3b0001d480381f1ca400701740e40282080092b007ae8803815e3f8000c039e90002a08012790028c48058181f8c001207f6c8004a08075250141ac800c0253ac00a0069e94002608003b3080041b003cd1002a080ad5d002c1483a80272a40022a830d8005a0801c3d00110480c6267768002407f560005c0b69680028080025f1caa488032466324002808104390003fc805c0804229000d24812a08117710004388090080127d00727881340802a130020508042,
  0x8217bb00131c8066080101f1ae960804e56b8ac005a090d69f00001080480808c8f003200800c0a9ddc7000008801011fec8001409ce2000240807d9f00215880100803f79010d8880b4080032b010ef0806e0800815048f44809606f3380022b9003403f008162c5000bc4801408022db026a9480a2080602f007868807c038340001a4d72bc01029d97380030c6fdb8001e0800be90bbd1480640345e400449436840028080095f48f96c801a2653d8001c02fca000a878915000080801345056f00805a0838bab00007c804c080487901878c804a3ad8a0002e080010d00fa748074080028d5eae0c80045f83ec017608000e501dae880044ca6a000260d53f4002a14aa40001e080037709e1d48174084c36100004c80d60800f590e007085ae7bd09c000603d988005208002c500cc9c80206679dc000c08001cf05c1f4800a080b8eb0011b88026,
  0x5ffe6000180800281d10990800609ae5310000148012087d245000040800c0281180036726e84007808147dd00027480122ac74800064b8be4002a909cc8003004f9d800820802345000ef48036028e4801a60801a2307fad48004080b8a5000b34802a0800b930204908008080092302584080040800a3d00b508802608004493c3a0c803c086ea7f000104806c08006c5003704800c08003a91ea47480480800fad00644c802a0802135000b608064019ea800740805045000eb0801c0803b2d007608802008003710a8b3882920aad6b100000c8270081951700020480067d42e800780800e2700ce58805cbf48c0002a080142f00a3cc829278f7f800783d1f58000e0f0efc007808003350cb984802208169b1000108800e11014400520802267000fd8801e0950ac007e0811221000c308102232b9c001a08002f90214d880a80482a800ac080184903663080b4dd9a18000e,
  0x8007e160b220809e080011900f2bc803608018430038a8800608024430009c480400810e4900135c800603e760009608274c9000d5c800c16eb3400a8080085d09531c810e0ef97000a40df8c80012080214f000cd48028116b44043408009052d7bbc81c616f200021e0800c5f02d994802808031a90226ec8038080013303f8a4800a080015103b010803c0804c330016f8802c08003e515ab2080400b196000b675d064000a0836a4f0001e0801836861000420804f25000744803e08001b101b7d08010647f7000b608008210096dc800c3b07d40030080083f003bec80120801a2d0286d880100a3008006008000c708001b703d51900c608033cb00b67c802008010c90182548028069bf4008c3adb6c02202779a4024019620c026403bd240026084e3250003208066081500b00311c80c408001bb07923c800e0800e8f00a250808423498800043b08e0000608013570186fc801a,
  0x80023300d4e0801827a910001c9bcb98008402f910003e0801169003134802208172330008108042179d0c008c080f0430031fc802204725000660800293080060d00fd5d005c0556b4003408001f702600480fe42089805a66fb1bc000a8f76d80042080390103eb5c80300ac7f4900000c800c08000470358a4803c045dbc00449d9aec0010413cac00ae0819841000090808c1541a800480802417000c088028080007f043698815c0800d2b2f89e080b01ccfc00054160298000c08000290800065505a01004801c010001021bfd0004a03c784013e080743f012d40845a04965c00c608000470c3c00803c08023f90032b8802a4535f400080efda4000a0800fbb005250803e0a2c3401da08001072c912080d808007d30032b0801208004e17ddc4c80100804b490284f4800c0f099c001813350c0024246bac0098743e940046,
  0x801bef00f0008018085980f000090801e0801a6b0015fc806c090354021808011f5000d048006068780000ab7c35400180801eef009d8c800e082ee0001006120000022723ec003408015cd00a944807e98c2c800360803cbf0057b48030a2060c001e05073000180b1ae00054080d6ed00049880201b8de800222906ac00bc0c478e1000004809c08088a5001a6c842a081a55b00147080b00803079055ff0800a086db9d0000b480845e19dc00080a945c00460858445000078803052cf68003c080bf5f001140803c21c048003c19ae50003c080157f0058f880680800061029de8804e05bd9c00a00805aa30251ac815e042770008e0801733030edc80120800b8d252ab080c2080f22300040c809008005cf05f66c804202ff98009c08004190241d0804ec8d53c0010081dd9b001674803c0c3aec009e100d200046080253d043adc801a,
  0x9dbdd500000c807808001b100f63c803c0dca9400125765e8000c0810217000120802a088d34001a0804db100782880168e17540012100001f2c7d388012080089f00543c804201db20001a01d9fc02bc25083c01e00517d4001208f6d0000e08046e5000d7c800a0800043044220802008306000541b4ee800ac08002098116e081200554a000480802419000870800e9828a400ea09201c300002080346f835800f208115390003748118080048b37cf748008334d84001204bc50000a08002390770ac80020aaca8001e416c0c00ae0805fe7001e40801c058008005c080cfcd004670800408002651b496880182f2ba80006075b94004a0800851002278810e0288ec0240bf789c0408ab589c00a20800a619a62b8803c080073702efd08070891ab0006c08638800320800805002c14801c08029a100189c801e,
  0x8271570007c88002080146b028eac8046033ac8003c034680009c1c04580030080030100658885820800e6b46b0b4801a080146f262b1080462d3cfc00260800745002108800aaa9ebc002a4eaad0003008002d708006bb005d91001a2adf04002a08033cb01a51880660800abd0189bc8024080153d0158b482a00320b400280800edb0706d4800e08018850e5568800a080fe0300086480a4741c8c007202f678001c0800dfd05d390808404a2980042076e0c000c081a95d000fb4802a706128004e137b44002c01d35c01a40801f1b03be04823401d38c00ae08609801a408003730c48d0816e08003df4b83fc807805048c00040c3e040024094bb7900000c800c080024b0a698c80180942f3d00000c803c077ebc005402919c001a08746b300003880b20bb26c001e0804a87007338801208013af0db2f4802a08053ab00d44080120814c9b00012c800c,
  0x83721100022880720800a850e6c64802a99c9c0001a08016d9001f0480460c0300000e0801f3900383c80280800f3100123c80061bbc28003c03075000860368ec00c408006a10abc0c808c08008270052948004c585e40054359acc002a08003e50445208002080061100520c80420800251013ec8828608057e500042c80cc080b6db000234801a0816bb9002600805808003290299708006083aef100015c802001d1dc00220347400018168150003e1f3de403f60801105113608801c080032b0800407011c71004208168e30000cc800e085997700013080ca0a359c00380811cbd001e8c8066080005902c180807e95cf44004608067510079c8802c080349101582080a0081d075000720801208269d10001a480e408001f3010e24813a080163d000d008030794d20000a1794cc005a08122ad000258800cad31c00044178dd8000408044fb001350802c08003550060c8816c0800f290cf000803c,
  0x801091013e408010081a3090001e080180803599002cd08024080015b08004a3016d29001802a1080036080842300084c8078236ed400d806b934001e081d71f0002108050b16d70001e08061090004fc806a0802fdb00078080140800fef002968801c08000117583a080a408178d500050880965029dc00a20207080190080092b375948834807cd8800080372e8000a228e1c005c0e177c00242c03bc01fe300000539dcb8c1ea23c364001401e8fc001c0ae684001808016e10063b48002080346d008030805401e1e800ac080010f00d6b0801e0800233043e54800c080546100183c80480804ea10161c480260801727000b00800a122a240014971284006a08002cf005c1080aa080013712e20c803c058094008e03dc9800cc127650002602ddf4003008dc5a9000014852263688003061dd2e40072080f445002150802e4aab4c001e,
  0x800923907464804e0819f6d0000a88096080249b04544484e2080161b1decd88172080577700057c8162080ebc10003908020092dd0001c08012b908056880120808fd50012fc8048082d81700018c80440804e8500051480700321b40078058ecc0006a7538000981ad5b0001e34556c009a0d88a0002c08002330e4a188018080f269002818805808017e1083568800e01f3dc008a1ffd48003a02e89c0008081aff500032c807c08086a70079d480240804429030eac80240800565011dcc8014080009d02e33c8094020034001e24aaa000da0818efb000b2c80c008019790592dc8046080148d009c6080440800bb71cba8884620801fe10085e481660800bdd00ceb8800208044ab0065b480600800259035a44c02a080085f2b6f10805208013f3000cb4801212919800a40994c0f000020803a080178d01356c803e0806a7b02077081b6dbb59400100b9d6c004808094e100ea9c802009a34c002a,
  0x80d96d0064f08156080179b04054481cc03021c007a61e8f8002248d3a4001e08000710f3078802a02c2a40110b24fb400be08226430003d882b87ec978001a080b71d00239c805408001b703db04800c046514003c2da85c007208001c9011888800a096765300000c800e080076d005158802208006b900caec80063661f8003e0801d7d001b948036081c11d0001c0801e0809da50001ac801c080571f003f6c802408001ebae231c823605b7d8023e0804b07005574820a08001d300b74882280800ae71a4df8801e2160b40026c1cc300012081f5fd00040c80d808052e5007fb4802419feec00a8059c6c00229cc780001a08007e110b67c80060dcc4000125cb2c400ee080082907134080021c6624003c096f34008a45ffb0001e080046901dc2c80160801945051948802a08000ef08001c1043885003645fa98008c950410001002f0100006,
  0x80001f080003bc8073100b604b2cc037808002d711f7ec82560800a3d0373c8802477bda000500800293029440803cd8f4b800582c5b18005a0800c1100546c8060080015d08001c100d0bd001e080529300790880320802b4f0089b4809a21bd900042080d7a1000174814a2009e80072080026b007254802a08013f9006f00807e080024b009984800c080042d10533c800848ea2c001e080002f6a8e20806c09d705b0000088024063c8000400800599050400803c03c7c800c2083350b000754812a02c5b0040a05ac7c004e526d0000125a2b0c0052029f88015c07a5800020080017508002d70277c100840800c9d001468803c16dd40002e080004703a23c8026b13dd8000408005db0418b08044c2e9a800160802b270023ac802008209c30000d4809c0805c51029b6c81180806fe90006cc80c208013bb37693080040803fad01c038803c08001a56f6690807e080de3d0004bc801a08000ad08000ef27cb810078,
  0x88193500015480f40548c400420800e4b05d4f8803c08138730000f0800201f60c006a0801105002fe8801a08006b9004e8c8004042e1c00560bf11000a608007db0021fc80022a8840000c0803215006088801e08013490f4ba4800a704328001288134c0044080009d080015101fa2d00a2080033da9e89880166077340006080025900e7908062c02b6c002a08000c5ad1038801608253db000084803277435800a2080041b01aecc808808041110217148302080083f3b26d083d29fd3c401727c6f9800140818041000b00801608005d13940a480121643d0006602b2b400127bd140001a01c324003a363048001a08002a57cd104811867df4c001e08001f7014058802c08b73b900002080e80801ce1006cf0801a080d17700026c801209e30df000008801e04b47c0052973e48002c08001fd138a40804c087cad5000078800e8f5fb400060808b0700be008028,
  0x80568f001b30800847ec6000222ae1840120080061f33bdb4814005de6c001e080730d016760809408033a10008888066080025f0244148002085f60f000068802a3d4bac002408000670286f4801c080085f02340c803607f3f801b008008bd342bb88050080144d00465882e001e8e8000c041010001e080016f02451c803e861e780006be9c5400b40a80ac0012509a40000c0801db7004498800c055bd0002e080146b03a38c811403f81c02a62bfbc000c80a5ced10000108016063474000e18f1180006392ef40022652e18006808067ab023fa8805a2e283c0042080044900a9d0823e2e3104008a080004908007130375010002775c8400060800d13092b1080040f22080002dd644c00068877c800dc25dbe001400848c41000320801637ddb4000808003370c0274801608000ad08000b5084d9900fc4f04400506,
  0xed43400b80800449bd3264810a2f0fb0002808033cb013aa080620802fa5000ebc800603e9b0002e1d109c0068022fb4002a08001e70f23f080a803e5400010080006d0800071092821004a0906d401240802e9306dd9480c00800455400df480b491d7fc029a01a0e80354080009706e280807a5ee1cc001008003fb010c14802a080092f002aa8804a0f949c004008025b1003a2c80860802b33001b98804e080020b01eba4802aceb7c80048080248500074880186f059800540810271004c60800c18c23800060800dcd2dbd4c800c08857dd00001c806c08004bd1f94ec820808e83c002c06454c000a0800089114390803205762c001e2fbc9000a00898bff000030805a08006fb03addc805005f0a4003002c8c4000a366a0802e4080152527a520826408190850012b8809c0641e00046c442bc00300800c07050e148036080986b00e8c8806c,
  0x80726700b54c805808039bb00063c801a081fab70003f8811a081c0fd00008c8544c8d66c00020837f610001b8801623349c002023545c00cc15d42400780cbca9d000004801601a0b800660242dc00022a1718001c080023900a9e0802608db59b00001482160a3ad8005e0800ce300ae3c8020080057737b16c805e34b5d00036bf57c400380800607b96e1c80101170240030090c6c002a08000df11e2c0803c04972800260800c7382c47480160d5b1000f80801c3d000e20809ab2287c031e0800ae525e810800208007c3002c5c8058081a957001eb4801e794a00000c0800655053148806210a11c0036132e48010c08000ef211aa0c02416be28001808000f1080035f0177d9006647e5fc003c0949ec0092080006d19514080cc0814c8d001a0880fa081b8330003b480560800fa703f18880220656dc003625450800147fa890007e,
  0x9dc88400301bbd2400384a209c005abe3ea00006042ba4001eaa4598007e02317c00840801aab003b5c804c08137f50002c48006022110003807ef40003a0803b9b003f3c800208002952639c880360221540102c6ee78001008089800423f7f7400322657900064b72d7800380801f75005ca8803c08a93690000a0800c01f528003a08004e1347d6c80024d8f7000060800aa901e3448040080017b00de5480aa1d36f0010e08004eb0051948490080026b82b1bc808a08015c10056a0816e0ca584004e34a4d8009c08077c5016830801a119024001c08044c900e274805c01f9fc000a05680800122effbc005c3d012c005437f7a4002208080410003908044028d480036080006d2e1ac48030198b5c0006b5693000900803edb0023b08046080e83100513c800808000f108001011412850054,
  0x37de8006608001b704ba5c81280801d7b004f048048080166f1d9494809a0802bcd006858801a21f1c400a204dec0001cd804c8005408006c5005520801a08092d500588480d0728e8c014608018ad05248080d80800ac10028f080c60801f9d01b91c800405a72c0042168918006e0803001004c4c8342238e98021c0b416000060804d3300199c80340800593060dec802a081f13b0002e8802602191c003a08000e3080015107e5e90006080199308d03c803007c9a400240800049080025f2f388d002a08004930a4d308018080010dc6d3e08032c3491c004c5f0ab4003c08000c102ecd480620801dc5000c38802837beb801564106f4006c99fce40156082dcf7000078802c31e770001e0576c400041b82ec0032080107b005e48802a0800269005fb48052080636d000570819808016d9016f80842802315000120800b29111cc480060802ee7000800801808003711f9df08016,
  0x2a97d000044119a800361bc1bc000202dc8800a00249a8001408001e713fa90807802efc00018080803f007550800a9817d40054035b8c001a0276e0000a0806803003bdc800e04c3f000300e231000120801ec103160c8100884a2400ba08021d70b0fb880b6080083f0029e4804c04bf24007a33b300004e8c57840082080023303fd20803e080019902f83c807608001cd5d7188805c080188500bcc0801c08002b3008628808c08008dd1cf0d0813208017b9178bd4800a905e08000e080d70b00127c803408024170e5164806c063144001408006c54f0c1c811804a0640032c2a62002442d8bf80060043188001408eff00090080069d01f1508130080124705f4f0824c08213fd00052880320229ac0016096be800602373180090080023b3364988032035fbc001208c320002208110930001ec8042,
  0x6068b8005424d14000b408058d301525880781fe6d80014aeb6c0006c428218000c38f5d0002e03e52c001a2c284000040815f790004f8800e08afd7d0000ac8024080af27005a2c80d20b21f000163cb87400800c6ca400460800c89005958800e080102b00f91c813c7ee8a4000e08013570013e8803c0801ba7001f30802406fc0800483ed398003c543580004008000b3a18e00800608004497947e4806818e6a4004e080038f008258805a78964c003c01ab540006080224f00197080180801445007de08010080009777490080020800b5108168c802203ade80014080503f002330801c1752d8001a593d94001808000bf08001c1020b9d0006134e780016093864002c060cdc00304805840012080157d000e608198080092b00301084a808000110dff2083d408002cf025cd8801c08028c1001f808018080031d0065708020,
  0x2537dc008c0802063000824801608003730c288080840800bdd00562880060ca82400b408015f701c5cc804a08002a5033850804808531710001a0800a080059f0038dc801803b16c001a0800a1300de6880ae08023d503a694804021f12c0066080ad650005408006080011503d194803c080ecd700021c8084087cfdb00009c807a0801537149d40800615fd2400520ef61001705b20700214080fd9f001008803e081c1d1001b7c8024080012501852480b20800aed2e99e0858410d8a8002203831c0068080ace7007504800408079c900042c803c0800d4f49ddb4802a08149f3000270802408005570037c88002023c8c003a08082850004b08002080092502ed44804c08c09400480c3564004408bfb7500002c807e088119f00010080a00809c5f000840818e08058f900046c800601c678000c080004708001fd042b8100ca0938db700002480140809a1b00076481fc08001cd080042d01df4d0306080c24d0015c080145ef9280298,
  0x21010001cac6ea8004408001a500da90800605af5c000a08007bb0b703080382bf8e0008a13393c001608008e110a5e080300801bbf0261c0803e0adee400640801bf70009248014080022d053c3c8022714c30007233ee2c00380cc4bb100000481aa0800133080045d01164904e4080158f00246081880818695000890802803f9c0000e2ae21c00100ee89c000808007610064e4801c20af6c002a0800805104c288012060d74001211a360000c08011a102875880020800d8d0261348028080092f003dd480c6080004f0800161271c09004e050c7c004ad3749800100800b8d0024d8804a15ac2400300836b95000064809a08001190d0350800818ec60006408014cb114b88801e865b0c00202131c4001c0876b400c60805ea5003a9880f208029e300059c803a0800a7f00384081a68b136c01b60808aa300f2a8823a08011272117a482d408002570b556c8054,
  0x1b9e000186fceb000040adc88002c03f0b0001c0340f8003c0956a0001808010033f87f080620808b09006a4c802e1cb45000380805e1300056080940819945000498803833fe48020402b9c0040208005bf0039bc83540803a8700a934801c08005ad06606c800e08097490001c0801c1b12a8001208016c300198c800e080175d00239880180c8fd800108cab58001210000e3020c34807e29149800209843380018080348b0064b8813004270800020d40e400280fc1d4000c0801537165ec480020803be3032db8800a08277eb0001ec80060808acd003d68804e08346f3000774800e1837c000526d96a4001808006cd50fd24836008025cf003d4480203144d40568053064000608004454c62908012083f23f000054805608f8e07000040800c0a976800360800b1b057e0c807808011c500ff5c80040801b25019b9c802008019790085fc802a,
  0x4faa00072080012502d48c8078080dac300126c8008081be1700060480340c0174001e3d6bd8013209ba54007e080062f00673881aa04afc403900e08ec005c08955db000044809068a374001004260c005001fd5c00d80bd7cc002a0806c83000aa880420802c35000764806a0860c4100003080083634c0006c0800d2d00359880280809da500025881ac08003a1004cc0805401a1e8001c08017272cbaa0803e1f1aa400760800d4f01759880180804e1d0069a8801a080c4f100035c80b802a1a400127777800044446218004808080bd000c38805208003134731e4801a0800871003f70803a07115401860826d61000bd080f2138e5405460801aff0055a0801641721c002408086ef00132c802ac6cd98002c08001af00ff80804614b23c000e08000a71d4a88804606963c00380db7b40010658ca400447fd89c002a,
  0x80637d007338806e0802f450899bc802408062dd0176cc801c0a28ceb00000c801407c30c000a05526000120801fa5001b6c807808000c10218f4800c07e5dc0014bba77c000a44f928008c086736100016080600800d8d006be0813009414000060e9934000c0800c9d0568748002080f1210048988084080181d0033b0803a040f8c002a0801b6b003eb880780800c6d0b6a48800e080217d03a85c800cc8c044000408020ed009e1c803c0807d1b00276c806c23bddc00ce1d2fd0007c080ad5f0058088048080028107cd28808c0803841002930819808011e702362084808ab4a0005e08075d900993c80420800d3d01caa0809008005771d9d00801e5bd10c007444bfcc002208009fd00c8e8804a0800755004f9480960802141009b9880ee080884300021c80c2081c3af000a188042dd2f8400160801bc51ef588801e97aed40078103884002008000e349a77c801808025d900e5648046,
  0x85a09500014880120ae67c001e747c08001008002ef1c77d88084244140006208043e101e5ec80223851e8002608001cd08006f100b915003a08008dd001ed8800637e474004ebf067000300800821086d3080e608006d3003f5c84c20803ff10039e080048abfb8002408052130143d080660803635000834801e01c0980012080064d00474c80b408007133aa154800e048be0000a08002570800511006bf5006682aac00032080098f01736c809a080040901c8d880480806d93015f18800ec20774002208009258c1dc8808408037f1024450800e0479bc01c0080096b1d9094805604d188002a08000b3080025901ce1d002a2bacc0002a096284d00001c80280802a8b0027cc80c23b8a68000408001a363ce70800c080280d02c6e8805608000ad080016f01fd25002a080576d004868803c0802e39001600804c080a7290034688024080050300a4a0835c0800043080050b0d9e89033a093c9c00c8081cdf300008c804801bd1c002e,
  0x80010f0477308054080002f0bd5e880120801ebb0050dc809608002812621b8808a0a9374003c08031a908e6bc800c0805cd7000ec4806e08023c50188088154081b9bb0002d0819e06ca8c00300801aad1c460480662e2cd8004e080025103c11480600209dc004a0801609000ec8801c0804bbf002ee0804e05e23c018c099dec032a08004bd0035b8803208010af003a7c801c080060784f96c803ecf740000a8485690001208070cf000bcc800c080006d08002c5090e6d006c02bbec001619c230003e5ed86c005a080021d00df4080360800c8300baec8138080552b008f0c806c0801981016f9c828e080008b08001e7049fd100060800ce3001594804850db7400180801a17019a0c800a08048010108308030080014b08001bb010231003c098a27f000018801218e55c001e702498006608009d902058c8048be43f402360255d0017e08001390419048066c0667800aa081724900196c82fe0a6e780158,
  0x804021002e2c8302d68e6804860cd88cb000004801601d88000800805125001a8080a6072e7c020625dc980012080224f0063c4801c0cf6240006080026b0717c080388cc170003a74eca4001e0495600006023bd4001802e014001a081a05f000d9080303cc31000060850531000124802e01bd680072080067f081d74801808331f900063c801201c1100008080055d0057a0802808000e50c2bb0801408003f50f134880be083d66d0002dc804a1635f80088022908003c0802e57005fd080ba215d2400081f49cc03c0082dd490005d4807e080006b03ac108552080687101deac80960805aa1028dc080120409cc001608166bd0002d0806822f360002e08041b70111fc801208002e308002e700b8e100a284bf34000eb6654000240d24d80028332a4800082914480004080042d004d10800c092e0800185843e8003c,
  0x684ccc00aa0800823003038803008009490238e8808208007554c1db480140801b47006b448040917e74006eca44e000c6080abf500683c800a0385800228080263f00c69080180812c2f000c00802028d0c0000408080ab00a1e88060236ec8000208435e300007c800c0612f400060b12b0000408001bb1382b8803865475805dc0844d470003208028082d700036080074b0188f4801a0f307000160805567002b8c80780800fb33c6fb4806608010c9013788800e080280d000f2c81680807db7000d9c80f00a42dc000a08016af0113888002d74b14007205860000360cec9c00065136b8005a60868400401dd294000c080095f00cfe4805408001cf08004cf01e0cd0096080e46d0034c8801e05fcac001808057d3000a748066080a5770013b080a4080568f006a28800a51a44c000e080267b09545880b438d770006a0800eb900168c8044021fa4001c,
  0x8007f70047ac8078082834b0002ac8042080199720b6f8800c08000350b478080b4522498000208000e9075304800a5abd00004808003590c66308024079ba800b608010f100398c802e082af19000420802003cfa000360841a6d00019c8064080132d122d248090020c64028e0750f0027808000ad131d40801c08014bd2687b8803808003a938b0d8805408008e90cc6b0801e082b31f000ae481de0800a490074b88266dde994001e08041ef000dd080460800bcb006c5480740801f0d0fd4bc800408007c301a10c8012080017b10d7f0801a08037a9000784800c566314000421d2540038080d1b10001548054155d8c0022035d60005008002a10078808078080023bd36ff080360e4f94002a04d290006a080004f1005cc80124c7f580006080013706f9cc801802d204012e080183b01b940800a08010af23aec480a80218c403f80ac7d400880800971a7c22c80320801835008f48808e,
  0x80348b02e2c082fa080003d03ccfc80e4033c84001e038bf800e408453bb000480807477912800ba082ba4500008c800a8a2af0000e08031670005ec803c08a839100001c8012023a3800640800c6d001290807e01cadc007a08004e10d11a0804626e134004803b8d400300d26cc0014087187500017c800c607c0c0048080133703611c805e21bb68003e2439ac004e080080521ff8080e808012d110aa908012099b1c000e0800ab5060910804ea657ac0016080013900dc988002080661d01a5dc803c0c8df4012c082e8eb0002d48096080159703d678846e041fec01ce0800067079e5081b0b3d1f0000a24a224006c080042d00c6fc8012080ec51000fc0803c080083f011e388018c23a18001a08017b9000e0c800408013432a1734802608013910405108054083a38d0000688030108ae8003a08000c508001bb1ce9cd003e08006c50d1098801608476d10003248030,
  0x8033cb0016908078083f2000700800edb1311c081a00802ec100b6808036080c197000b3c808a08008ef002c00801608053fb0005ac80560952d97000028823808001eb019ff8803876b688006c081556f000670801c08026f503112880080807e290009e8801e07657c002e088d4e5000030801e4a5c8c007ed37b38006235f2f4000c080047f012c6480400ad077300000c801e082cc650000c080c202cc740010080a3490001d480120802f2900fa98800208388bb00041c86dc038cac006c687da4001408018f5002f2c800403e4e4000c0ce73c001a080102b0489b8809008164fb0009c8815411a2a0008c08000fb0ab6c8807808002c54818288006046564003402915400380802a73001c4c80486ff4b400761d8c08001e0815233001bb480021752c8006404e1b0006c0802b97004ae8801ad9e974000608082b50005c880c60822ed700025c809c080010f0499ac824a,
  0x802fcf006ba4804e080006d021b3880720822e5b000704801e21c368003001c3e800160983b9500000c80b40800e710101ac80320ee8a000d675a3a400020800fd90032f080542fb258010808027c5021898807008000c504e228826a022a94004208002e70327c083500807685000220812007e9a0001214403400700f981c004e0801445009540801a08029650c613c804c08011a701a61c805c080c93700221c801093201c000c1000049398f6480323765e0005e05df24001e080e7c50022f880423f1ac4001408e1d4037c0800115322344801a0802fab0278f080782511e00052230c1c00021cec9800ca139ac400ba081fc090000f081d008028c101f7508040080006d021c30801a059fcc001ca1c49c001ebe5198012c08000652bd0d0803008006a100a230802008018770015708034080158f045ca8801801aa7800240fd8f00080,
  0x799a4000c4b900c002c0820c8f000374804c08001615d4764803612fb2800500802da90020d8800419e4500066a27824004201c2000018592cb0000e06d21c010808013450ed9ac805a1e7370003008001df0082f0804810000670dc60080c608008dd248aec80220804e2b000db080780fabc00006178734006208063e9019db0800c088612b0000288058042678000e323d14004208329a500008880240473c0004e0cce34f000004801208003c705c8008040030d80002c01e77800220800101413e74800c080d0c0036040260001408049d301ece88078080115903c47880040ef64000c608020c50044ac8660080151f003f54801e08414d70003a882dc155d0000440845299000388801c08025310c5940800c486ee800b008ae52d00005880060802a5f0b578c801865114c001e0801cc9001490802a08000e967c7bc8034080002f1042a48050,
  0x805bf1003140804e08a63370000948042077860004020ade00012080d6af0008ac80503554bc005e080008b08001cf18606100242c4a98005408099ad005f708030022ad0000808009590026c08078080c15b0027b080280d638000021ee6cc02461000013b37410815c080186706b0388046082e00f0000e4806c1a9a3c000c08029d502bf4480240800a13145fec80ba0802a7300e400810e0838dc500039c833c089004019a08009710458d880300804c7f0017988012022e1c0078080028d0067e48010080051711e2b48006080ac1b007e1880088e2cf80016086231500003c804e080034702ba408038293e30005a160b8c00242a3f8c00582663c402de1255a8003403b2800008080007186a7f080120d145c00360803f910003e0800a76707c004a0855cf7000068803c0a9640002808004a9003c3080e00800b1100d910804c097698057c08018ad0fd260805a,
  0x8a687c0018042e4c00320800ce5200c488004065e200062080044f014104801c08000a70800295016d35003803ce6c003008005e71412b4804cd6e8dc0068080f42500214483a2062158012a48b19c026008023c5000fbc8172090177700003080380800c8300ae4080280b4c900012046bb40030137ff4005c0808c8f0020ec802e458538006008032cf002e38801a0801c0900143c8012081e1070003408016080bdeb000654802a080002f12fb4080082302d0007608092e7011e5c80324395a00018080721900139080520805d0501a064803608106510003608024080012508004270165790060ab88080026053644007e0800e170ef110809c22710800fa08019a9000ec482ac0d428c005a0791880006084498300003c802c30b47400240800869319f8480520803599001de8801a081978300043c8144080922100b0b480de082bf0d0000b0818c30fa4801b60803aa9001b148006,
  0x800dc7017f34808096de7400a20800151108d30804808095090003a080120f215c010208174d1000158808e080285b00a8fc802614dc70004008001b70253b08204064c98004208001395adc448014024ab4005a0803a8700185880100800c6d10f8d8800207863400520800be901596080b008005d510d240828c0804e170005e88038081300f0008f883a60d0a94003c0825ea7000984800c08008f500801c808c080187d025334801c05a9cc003052db2c001408002a10b539c80340800871067dc480c00805bb10029dc80620802f45010d1880d259b48c0106086e0390001c8800e069904002a080444b025058801e0240f4001e89a1c000b804c2f0018647e1640074080467f00e20480363b7f10000a08013f90526bc804a08002b34091c8800a124764001408152c9001034805a0bfbe80048030e08003a09168c0104085ced500014c8072674ca80016,
  0x227760004a08032ad0007fc802809525c002c0b1a5400c605e0d8003608e3c40010080020902e4dc813401deb401da080038b242c9082b20807c31002d7c800a08007db017418806008002770358c880060800cf100117c80500800125597f1c805e4e3b1000f23b9a5c004602832001c4092b7800be17c6dc004808007b5018624801a036998001608000e30389c480c05ca3840056036100000c08174e50008d8800c083b4c700007080040800577020ad88048080024100f8e8800e298e1c007603dcb0000cb3b608011c080986f000620816e08009d9008dbc80b8585ef400e63acc48007e06ab4c00220804c55001ea8800c08010930168f0800e081090d002dd4804c080158f011db481f2038a48003c0802e1f0b502083da0993bc004c05652c002a0800647003cc0804e08e30bf00003c802606dca8002e0801afb0889bc8024,
  0x800dc90024f080240800edb0826388020c12a7800b80800fd3003858812005dcd8018601da0c021808001c105737480fa0babe800667d5f14000e0f7dc0000a0808dd900231c818eac6a9001ba08000fb03e9c4800e189f800010116ee0001e0810a110005ac800e0211a800062e171400ba0806377000578803608002cf2297d4804ca04754003001d274002c084340500057480120806fcb0004d880fc0813171000e50804603b424003802fb0400462b483800b410e0c0000eb59594017208272f30009c0842e02b79c000613c2b80024080013d08001750834b1001c08000f1014058808008151c300192880580680280084c14ee00306080083356f64c803808025730210d4800c08001d30d547c8024080164f0a34cc805a01f9300004080015d01711880129ba1a40018081c34300008480500815aa500203c80ba0f8b600040,
  0x39bc00016080348101209c805a0802195054c60803008001eb00870080b608020b100d2ac810008fdae900005480ce080691700b708835208003fb080d6c80120ac3b001500800529095c10802a08018ad1a2d7c8062c56738000608003f1028b948004080425500080480500c07fe300000480040800e9b01e9548044029a7c00a208008710041b0800c080096b0163188010026688003210000597e97e4802808006fd01604480020800305430600800c063fe8009408124970006c0801a026c9c001e0803ec300bed08072081b9c002e080258100129082840a392e70000088198082708009a64f74c007808018e505fc0484fa5c35c00006080038f0122cc80945f2e3c000608000c15014808054287478000c508ec00018080c0b30003f080020800f590028648036080018d036160802808000bf555630804a0a45e40046105b70001a080069d00e83480126e1db8000a0805f9500aee4805a,
  0x23b840022026148001a080364f0008b4800c080346302f56c800a08050ed01dda8802c080002b1966c0804e080ca9f0001ac80060800b1b0d73a880400800251034ae8809208001fd02584c800c92084c0096040330004e23fbe400060802665006c5880040800241023b8080d20394ec00020806217002288801c080107300f36080a289fbd4001208004ffb93c58803808720070001d880b8083c58003208032f900679c800c611fd4004608011c5018c9080143538880018441d78018c080059501892081bc0f6a4803781965980016080939500d13480a80210e40038088151b0000ac80160802a83000d20800208033250042ec80ac5e57ec0122083fc0000a0803dc9000a5c8044331694005808002410794dc801ebabaa800120597fc003c3fe25c002a21a638003e08002a118283480460800d210045c0800802b750003a0804091047cf4803e,
  0x81538f0007e0800c0800ae500ac08803e02a514003a089238000c58b0c000f80800119080085100ea11003602ca14003a6e247000140803a63023b48807e08074fb0005a480c00804681000ab4801e080052700a0f0800a08016e110c8cc802c0204ac001c0800fd902eecc803c6251dc00ec02e7e4023e020be0000801d4700540086170002408006f70033b8814e080260f00411c8042368328003608000430800047055a4d000e098ba0000620225c005e0801acf002178801a0800dc7058cf4801c09909a5000024800c0801421001ac48018106194005c0800dd323dd7c802a08005810049b8800c08007d305030080101474e000180800b6f004110804a08023f90068e480ae08005170faac0817e0805c7700117c8054b8181402e80806d31000f248008030a84001c81e61c006e08008db0cd0b880a008050c9002e38836ccbd21000f008037f704c05080e6080a7b10010b48054,
  0x2dcf000020800be10162ec80360800cf106a3c080400348c0025a71717c003c0961ffb000014801608000b322e888800c08015bb1bfb1080960328a4001aa336d0004808000d30110e0802a030d4c00589a3b54036808044ab0047ec800a757ab8000e01d5ac00521a8b780044080215902317082080800101080025902442100180800fef607470804808008c32b63e080440ad41c9000008802a309d0c003a0925b0000808041ab002a80807608197c90001d4801438aac400060cd420003c08000a3080015b030939003c08009ad00329081ea08101f900438c80960800f250026108288080025f0091e081c80806ef9000630802c05d178001208009eb00a294804811e1840006da1238006008124690015c8801c08032ad00084080300808c9f0001e0807801d5b0001e8e3adc002a0269a000020800e75003af480ae61a380000c0805a0d0011a8812c0739100058,
  0x8013eb0042e0807608004c71ec56482f00802fab05d23c80121585f0007202660c001c08008530043bc806c0595d400544ce18c006c51974400360858423000030801408002f547b118835a6c49840006080028d010378807801c978008201ff5c002a08019b1001fe0801808018b90045308044080db23000fb88016086d8d7000024801a09e048005e080327b00054c818e0826ccf00047082ee2add54017408ad08f00001c8010082e399000924807209141430000188024086629b0001e0807808000e5121dd0801808016db001c80801e080103905586c80140803037009b5c80040804bcb00135c801808042d30008c4800808001370800257027b3d00a020000053e86a48200080122b0021bc80e2080031d009630803608007ed2e434c805a25c4d00006081b21100008480020801e4d00fbe08016470ab4007e080569b003828801e01a3040002091f437000028803408001bb017d308084083f0fb00013880264044f400a6,
  0x2db25c004e1615f8005cd69520045a080150506678c8006da44e0000e0802da900c04c808a0800653004e10804e0800a97003cdc80544912b4014e036ff001fa15f364014a080552701a4f880782d48e800060801d630f431c80040428ac004e0808ba30006a880420af5e400360803bc3001a28801a080010701fdfc8028173d3c003c080011b02a48c802a080c70d000ac880300800359925098802003d74800762f25cc000e090131b000040803c198128006a0800af1036b7c820c01ddec0094083ffd700003c801457727c005e058350003c09ff4800a808000a708002a507e649051216e0a4008208030df01f4a0801e080074f16e1448002080031d008ce0808e0801ba701329c800e080285d002d688004083003100006080b6081c6310000d4804c0803a5b01091480d20803079005a78801223f3dc0002021110003002c4d000180d6c000030,
  0x3bf90006608008cb0064e4801e22190800063a1d440018d99b34000608005e70d8fe0805408068b1001e5880220c8724007e0801bef00883883aa8b670c018c08018131e0634803c0801ac90bd0dc800a5c37c0000208003b31cfcb480160807f190037b080a808015430e9ac08156080023900672c80140804e05001a7480e230f798001e080ae9d00044480c888eb6c016e67b5800024022628002208006cd00b39480bc0c572c006a08007e104ce4880060886af700009c801e080008b102ba0806895d290005a080b58700025c805201bfa8002a0800be90070148026074c9800b408074390003708124036c4802f60801eef0058fc8040681ccc000608033d300a23080080327e0006a0802a25000dbc8014080010d52f144800608004d55fe8f880360807f1500d66c807e3f6f10001c04e94800180801237000e588032553abc0016019f680042,
  0x7edab0004007a370011602aeec010e180a28017408011150016c0805e03e07c002a080c06d0002d08066437244003c60e394015201d4e8021a09cec401b029bddc00300803a63000f24811a0880e0000c080020b029088803867160800160800b65031ca48018081a4f10003e4804a092a38005e08014cb0037bc800808006cd02b4e4807c08012b302256c805602aff800480801a230213f8800c7d7470012a118a9401c82506a400140425e40018080224b004dfc8060080106900194c80520428100110080010701be5080280800a9302b5008122082f683000694810e7e5320003404d77802720a47a4011808000a714b734800e08056e7016018807808003552bc7388004083a73900009080420804b130069fc806808004e103c82c804008002bd15858c808a0443b8002ca39f9000040803d85000768801e0802d49074bec800e,
  0x2d64e4008e080b1070009d88012b27274005a08000a30b4ea08002080430f001b44800c5d079c001c0648840054137994001408024fb000e3c808a0804b590003b880ac0801877003bd081d06104b0018c0804ce1019a68804e080855d01448c8028080f277000a74802a08060730003a88044080417b0579508012c530140022759be8005689d8fc00840446a400e2083521300021082fc0885aad00003882100800cb3003bd880781000043920d3880160ecfac00660934f4500003080240811eab003a98801204c104002a02d8700020080008b5c9d50800a080206912ddac8042082a8800c008043e70006188062918154027618b0d800700250f80032080059f36bdac800471d87c00060800cf101b2108068459800003a023304000c294a2c001e1ffd2800060c8d84002a2604780012080044300ea9c809808117ad003b0c808a,
  0x8004ff00eb8c804a0cf59001aa0803b3900100481dada936802040292c00028b0cd90005408005d53f0498803008117670001088026882fac01620804b3101061881f0080040f1866188044103c700016080357b040524806204c480009a080c6b30006fc80028df4e80004080025708007cd00804100060415a400540b0cf4003c0801e8f0f6e3480e6080a3310007b8800424e1c00044180001f0a04d88004080510b00bcd08072d0538401263dc0800008a276f00208080027700bd60800e13eefc00728adf60000a114eac00600804a1d002a84817a07d6e80218502b0800640b7120013a0803cd1030274800601e0e0000a15c3b400d808007c317705480080bab5b3000004802a08006cd0764c880280803383061e488074080170f003d40803a085bd23000084809c3ca46402fc025d540016080183700cd508090049ef000fe,
  0xb6424002120801d710010e480340856231000054801a08015b5048580801e08026650dc7e4801812623c00540800eed00340c80ba03c868001008007cf004e48803c154aa000ae08855eb0000848078090d7400080e06e400660809feb0017188130048e28000e02c8cc006c049e1c010c085fc8100018c815e02b270002e01dae40078080972b00051c80ea080abdd000ed082a0080010f0800137022a110192081529500051c80380800dd5002ca4800c089fbc0066aed6d8001e0800fa70dfcac80240373dc01000802b99044f9480ce1f8f88003a08031c703254480b00803bc301c3ac803a0804c0f02bad0801208f9bd500003c80b6d06e4000240800fd304a578806a0802975002cac808c6782e40006035c0000be0724d400840f0d74001408029110addac8136570f480002704f740006080121d202fd8805809071bb000048802a0800dc90d1a248078,
  0x80076148b43c808c25dd94002a0800ab540e8b0803008116f3000710808255ffa4001e080207700b0108038080059f004ac080d60803b5f05a06c815c08099410001a480e608016e10018b0819e02fdbc007e080039701614882ecb7e10001b00800409181e60800c429e5800380809e8700024880242eff10000472d9f8000e030c2c001e0891aad0000b08016bbd6ac00741d9e6c00dc08012b90cfd14801803252c000611c9e8003c0801b2f00e97080620630ac00242ddcc400a0168a2c00383196c400640808021000924808c86482c01a208002a10056108038058e20002408007c90ad098801208026530078a4816e0982b8051a282b34001208003d104410080020800a49063074802208002832202a8808026583800be0ce7e400300800acf1918ec8030080013d0129fc80140800b3f002cfc802a08001f71b8f0080700803ee101992080f0,
  0x15fc20006c1c4138002a080338302e05480ca0802fcf060d208024080def10008b8800614d12c00442fd8a400a8051a04032e12f67801b219406c00280833a8d00057c80181b3d44006e08001b7009548808808000c108008e10149e9003c08055b70111308018080dcdf00072080f2082c1dd00072480180802c0f068a1481261cff40005215f74400560800dfd004970802a046bbc00a00846969000084808a080078d0028c88050080215f1163188018db01480190082c23d000678800e023abc004608020110ba870827808003a1009ec0801e08025070048bc805208002591450e0801227ed54008c0802e07000b2c80940f6dbc002002a6ac0256080091d03da1081fa0800dc9184054802e08027e302a6c08032080121f0ce48c80300800aed024ca4804209f428001008006173e61d880660800821010b8480a203ae4800300e2fc800600803571005d78801a08842c001c,
  0x30f0e4006816705400a6d986c000c0080a7450003c0830c09d00800e0084490b0000f880d868a8f8007c08010f1391ec0801e08038470044dc801e080004f0a7628826aab6474009808151a90001348004080020b0800293013cbd005467efcc0026519988005a080351d00427c803416e4d4000208293ef0004a88018028d68005e709e9c00920800f95320d58800c08000971b580081301a5920000808263ff000790802408000b51dcc38800c081fe3b000730800a08001250376a4809e2ddae000220c045c000c08017bf0c77ac80300806fd300219c80969ed078049a080075501c96c80c00dcc0c004c080587b006d2c800e08b8b0002408054d10002d8802e100001f322584803608006bb05d180802008003f5010cc0804e0f306400422bbbe000ee1a6acc0066d1e3c8023a9bd39c000e283918000408011ef01faa0802608001bb080031d00edbd005a,
  0x9adb8002608012cd00294480c69f2cc0001c081286b0001f8803808005e7203d3882564892dc013430814400ca0601b0027e080e7550009c480b21246500032080bac100047c81c60802b1302316080ba09d92f100000c80d80955d4005023b21c00765da8300030082fabb0002d080020800f170492748006045a0000160802f83001eb4802c080299b08e07c80125ecd0800a2847e4c006a080006d0210c080780802a13007cb0822406a32802f269cf0c00121950000048a96290002608825c00180a32c400a8081449d000274801e0813e91003c9880a00800a6f0035588074089f4cd00004082761135e4002481578c0024080c289000ab4801e1489a80028080187f00160880200a44680096083a8e300007480a6080090700e580801e0800191782064800652e0a8006c08000d35bc32080060378b40024033e7c0018,
  0x1322d800120802db3057a6c80700802a01002c94807a4000002d2e414c072080079dbbb65c84660800d8d006f3080380804f49000320808408077f9017d5880f00c79b801201e9128001608035d500b01c806c0800c9d02d74480200839e6b0000d48042a31d70014e5d729c008002579c007208003a1012cb080100806e75001ef080662d6ec4001208009a315ca2080500829687000140801c080009708005cb026479000e080775900023c803408189cb00009c803208003cb27026080300808587013640801cb1dc08004e079f5c001a080022d08009ef006f890196086c87100003c849a027328003421ce100054080002b316218805408175810028e08114421638003cbe0980005613612c002a08082090077808030862ea001180803f9101bd5080a208002f90d03bc813408080bd00085c801c4f224c001433284c00100249fc000e080ae13000598804208001cdd2b59c80040a11b40042,
  0x64b23c0196080011b02127082c008000ad016870801608006b9029e2c800681ba78004e08035c3013d648038244f84009a0800e8f4e9ac884200800b5d01177880084fda38000c041330003c08023e309f158802408001d34a20908018080ecc3003c208012080844f00032c8048080fa5b003e8c80041e7d4c00540805107001344812c0814d310007d4803c080d69d005634801a08001bb01a04881065900c40020080033d4e8abc800c0804253009334801e080166f03d198804205d32c001e2d56680012080556700578c800c08012df01ff54805408001eb080033500d67d0012ae18b0008808001fd02ca00802a0d875c0152080755f007fb88052080002f080010d9e226d00bc08005e701af14837c0a55dc022a08068ed00d22080060806e810071fc800a0800a67b24580801408011fb012a48802205103c004e0f5ef8006c70bde0002c2042d8000a087ae9d000024803008009070356f4800208038ff000590806c,
  0x800223021ad080f608005cb015664800a429750004a08099d700937c8052555a980018083b2190000a8805615261400120846c80046080017f01542c809808011f500e7148040864cfc000c330f5400207f2884012408029ed0022d4803008001335ab8d4801e0bfe20001a08001b189cabc8064077544001a138b3000764cf1340024dabbe400aa0b036470000088004130e6001041d7b780016080510d00108c80240814c7500030c803208000d3030200801e0252ec01260b74d8022c0800125060ae0807208f494500005482a60800e9505df9081b008005db8b2c30803610452c00560802c570012388046084dbc70000e4800e1a29100048157340001c0818289001008803c0878a9d000030805cb871f800a23323b40016080026516f8d88050c78748001e2cd95c0006080006d0cf0808058044a9000fe35fa74003c,
  0x80002b08008f9059d2502c6,
]

theorem S0 : RSFrame.seg 52999907000000 52999907997682 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100504100010044540545510045050100105514005104141145010414154001404115451101155415544505155514105155515544511555154514555144555115545154555555555555545555545555555555554545155505155555555555555555555555155555545555555555555555555555155555155555555515555555555555555555555555555555545555555155555555555555555555555555555555555555555555555555515555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999906991808 0x0 D0 7646 = true := by decide +kernel

theorem F : RSFrame.finOK 52999907000000 52999908000000 52999907997682 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100504100010044540545510045050100105514005104141145010414154001404115451101155415544505155514105155515544511555154514555144555115545154555555555555545555545555555555554545155505155555555555555555555555155555545555555555555555555555155555155555555515555555555555555555555555555555545555555155555555555555555555555555555555555555555555555555515555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999907 * 1000000 ≤ n → n < 52999908 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999907000000 52999906991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999907 <= b) (hhi : b < 52999908) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999907 52999908 RSData.cov b hb hlo hhi
