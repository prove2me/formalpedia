-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999746
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:47:07.101466+00:00
-- url     : https://prove2.me/submissions/67cecdbd-1580-424a-bb38-dd9054d250a0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999746. Every even n in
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
  0x11c80c0084081a863000104803a08000470ab498800e019f9c004e080008308000e39a1501006608008dd005e3c817207209002402f4d50002008004a9719d50800c0804adb000a48800c0802e79007ba080040808e8d00175880240807721002010802608481f30003448030080153d01570c80780837583000424805284b5500084080337900eb0880f015b17800fe08000a7036994802802be24001e08001370c11a080de08026590068c4804a08018490eccb0848c2a269800a6141ef400c808049e500787c802808001b708001df0114fd0006181140000836d7f0000a0800223080024b01bb4d001a0800815003b0880040800dc7080d608096067fa400020800dc9005e10801806bc00008808027c104b4b0800803ca60002a08010933b9714805801dcac002a0804e53006a68805c08500770003d080a80818af9000280801219e3dc0028080059f00414c800e08002ef00c010807e025f240046081c7c90001f89638,
  0x8002a5064e90803e0829ba90000dc8256080048b004cf8801408000df9a270081c80800527142ed081f83c7b8000040801aab009d38804808000bf080013301c009001a0805b2b016e7c806c022ffc005a034778001008020a101e3d8808a85773c003e0802bfd0016288010083cf7f000078801e080001d080028d36818500180805d47015a4480123d8a9801d45b87e00284099bf8007e04243c00120801a7d0009b88096080224b037e2c80f60801b41003aa080100b1e4000480c153000600800761005130802404e558035c0804eb3001990801c080a10b00dff8808c0800a31002aa0805208006df013bfc8056080048b08005db009d31003c080a0d9000c58800a212244005c080017b08c4dc804208027770820b8800408011a102e50080782f5590008c0812fd7003128804606d224004e83b53001e807a200023205df84003c080007f0800125891e1d00361dc8f8001a09ddca7000014802a389210007e,
  0x4ded8400dc08005a734bf6c806e01ba70007c08003f10c2e08807e0809e5f000cfc80360970500014066fb8004608838c1000084805c080ffd9005b548036349f5800300800a61059cc88084080004708000610b66b100220800b9b030f548050033e5400040802a8303d2e48020766ef40018080c72d000f04802e08025ab017a188006080015d08004cf00fdd5001208d7c8001a237dac001808008ad037c0c805a03d9d001320800a99003e3c807208001b7030068808e2ace340206081348d00124080780801997000d30836c7318e8006a078e4c002a0800f4703513080420800b29023c7c811c0ca174017e690858000e0802cdb03b53c807c280a7c001213cfe0002a333774000601a10000060805e49007b2480622d5e70000608002f9080032b01798d0004356e8c00aa343d38000c080f7bd003790801c4371480002080118100ed8c80e2080c0f1009ab08030,
  0x80587300039c8012082f92f000060804e080d44b0016448008125ec4001612b35800260807195000acc800608210df0000d0802401a0180022079524009e0800185015218806c080bbc9003a7080280801f9700834080122f4294003208015172015c8804c08000ef08001a30d1ee1008604fd3c001693b3b8008a080927100126c80ec0802d650295ac8046080b735004530839208026ef00310483ae080004f08000c10e6f51001608010c101a124806208018370101808054080048b00b458809c09e3e000be08000e3179db480260a85eef0000088022050304007e0310c80002080022d0ce6bc80b2080214910e21080180e2200000251a624002e08000c713f560c0262e418c00280448bc00141e69d4006a100004931a6888018080729b00097881582ec858000a0551ac008c03742c020827e61c04b8080077900277480281ab47c004808f72400560db6700006,
  0x80c313000d1c804613e2e8006008003b9031128805c01df5000ac080007f080008325858900140801c8d000a90814a08002a10228ac81f80fc94c008205f5f8006e0905fc026408006a11d98cc8246080021d0bfde8800a087c9c000808005810fde44800a0ca08000266889940040080040f60ac14802a080020b00a9208030cb2e00002408023a70060d88042080019904ee6480060fc918000c083b04b000510802414e368002a0807cdb0129e480147b972400ac080057702109c8006431388000e084738f00004c805a080b885001fd8802e15269400aa08019fd05478880520800cf140c644803c080018d08005bf0112ed003c08a714010e080015d08002090165a90018098657b000018800e8a969400040a2e4c005a09602df0000308006082b1f5000894800601f128001e08013f307190480966d3a1001e8662fe002280806bbd0017508148080041944b0808092081509b000874822c,
  0x927615000010833a0801cb700710480144e487c002e08012c10048a880bc42bd20002a192c4c0004082265b000c0c808a080006560cab080b404b498002408012af001d408024080371b00fdf880300319c8002609abdc001c0219b4011c0815bd100022480d808004fd0ad95480b8084b3ad000054803814d1f402a070bd54001c04c4f4000c080191b00d50c801e0800713086880807a0d387c00c622e200025814537000047a54e8003008006110ee15880064632e4009001e50400020988580036080014b123b748036dd41600046971124002a08022850d9e00807408004eb2c43b8806c08009fd0827c080ac080042d005d4882600878ffd0000b880220427440044200000d11a5bcc01c80fd84001e08002d7005da880540808d0b0027c080120868d5500003c80200800955004594802a0875bc3000068802e08000251427c4805a084dc7d00007880c2,
  0xbf6d7000046a71a80006239b74002c2ea99c006020325400be023b08001a0802329004c6c80f408007f7004e3c829a09a06802ca080025f15d6d48014081d75f00046c8054128804001e0411380030dc8bd800a008022310036d8803c08005ab3b79008002080146b00302c8012043378004e080022d0701a4807208039bf04ec08800c0461c0000603019c00120ce110001e0804e5301224480480809a7f0002bc807208002cf00d5e0806a0800059042aa481bca4378400120816bb900027080320848c050000ac804c0836bdd0007d4800203c9b00012a03d9c000a5dcd0800200a4df8000a0810049001284800c08015911fcfec806208000f10b7818803c080002f069f508106080069d00a944847c0800151012214800a15628800d2080501d00099c805c8ed4d4002a08008597b0c3880a801d22800ac0807f43000360802c0801d4b0b1208803c,
  0x2affd8005008001f70ad30880346f97800020572e40020a082609500007c83d208001df101398802824346800b0080c28f00014880040806d31000930807e0800647014b14804a0805cd7006140800a0c26f400060f1b600006080167503174c800e08064c70005a880be08006070099cc803e080002ba42900801e025e7c005a085083300005080a0080040f14d390803e0802821039d04802a080083f3374008006080260f00346c80820800053267a50800208fce40028080007f90c2c4806e42d0c0012a0803c890017ac8032080093500c00880640804601000b408002080015100c17c802e088e93d0000608078035490019a4a3bdc00d610af10025e249e04007208012470025b080020f0664000608059890078a080de081fcaf0007b480e202ade0007462ea68001c08001a305ff4080148e1ff8003a6f435c008c086a28f000064801c08004cd058d4c819e2f63280074,
  0x800065046b90804e0803cdf000414803c0800fe906dc5c802008013d50f6f2c80ac25ef9c002a5537700024080001f08000e3505669001213a76c0002113500001c0825aa5000d0880a4030c8000460800c2f053d0c801a264f40007801de1001fe126ee4021c08077a7006344803408646610000b480181e66b400d20800d8d011a60806205e474013208087770028a882160515ec0030b76efc008e3e08b000a2082e35700005480260806869002f0080060801421241fb4801608049ab038bf8801208009ad12eb74802a05ded000500842f25000050801601a7cc00d2255de0003008fe80002a15b5a400240800c9100df2c807e08002ef009d38802602dfc401ccc45f6c001e0802629004e1880d209435c0042082148d000420805c0d99b8000a08000c7080010734a5bd001e0800025ad99b8808608f20c500005c807607da60017c154b580010,
  0xc439c003a080052f00b7d880c2089b2402040801d890007f4802208001bb015f7880f02d301800200812619002f3880f03c24e80004082e83b000060801811b29000a28ce14c0054080031d01796480d808006fd00cd5c8392342410001e1ef07c008466d6cc000aba1c3800b674d8d4001c43f1ac000e12b248006008133bb002008801808005d108006a10052790324080080f0051a0802e080074bd78e8480060802173000e888018058cf8008008004451893e88034dd21a0003c0810e2b0005e8801806bef800200806f1101c5e8802a08000f10153648052080010f080044901f1410038086c569000050805208322f70006fc800287f47800be0808a5b00bf348006080d67b0001e0801e08000df8ace4c806c36672c000208000430ad7c881026fec3c00fc080349d03ada481300454140230080151700ced481c60803b71001440807a066904011a084effb0000b88094,
  0x8096fb000bd8802408298e5000730803a080c953004c14802a0576480270080048b006d68801a6afff4002a084b727000040804208190bb0020ec8072085d38006a8ecf2c0002043a80004e9a9eac004208017cb004720801e54b00c0022080002b08002590d2c61020a08072d7001f2c80900808b93002d5480800821bad0005fc801208373c1000208807808002cf005ca8803008082150047c880400801fd300af9882ee088dac0056cef3f0000a08002330104f48038080307100732480420803cf700d688804008026b3001ae8801a18d4a40012081d20300137080100800dcd0038d08026080b21f001cc48196080002b080009d200689006808dd0ed000068837808043b50004d8807804c56800120899e2300002c804208001eb080067f00c4a1005e0c5e8c000c080004f579cfc8018d06764000608371870000f0807a08016bd003a6c80701b078c008608ed1a300001080360c010b70000048016080bd71000768802410f5900032,
  0x169e50001c895938000c02fb20000208005c900e054802e2dcf00003606a5b400420ee950006842dfc000646bdb2800300800f070075a880a80801b65076758817408013af001fe08086080a247002fcc804c0800551080dcc801208004c1006e58801e0800a8500b6ac806e084600d0001008114030118000a0904a4000ea564b8005408008dd047000801e09024a5000044833c02b1ec00040800b2d003834805a080112d0556b0804e08646c007a2bc300000a093e27b0000248104514a9c01bc080020b00fa7c820a0800eb900110880704c4fb80024208cb0003208037ab0005448010080002f0e3d2480067b4260000c08000f106ad28802a0802cef06753c801a0800061351100801606aa34009c08022f7001e0c802a0801d95002e6880a2080274d000c3c84f24819200036080dc310002c48008080051b009ed4801e08026650113c88012080404500692c8006,
  0x8002650800281032641003c080008b08003d7033109007a08012bf003134806c24d57400366dcc9000400804307037c50800608006b9005c04801a049610003c08540800186439180042053ad400460800083080010f066a0900b60803ec500041c802a083b3c900030885e0081eafd000858823a0801223007d0480682c2abc006c0804c610156448016414630018c080010d01af28800e03c8bc002e22cec0000c080363b02d7088044819b200010029880002c381b18000606148c0012d99418001c080009d053ac080020b28dc000a08012b901db3880300800493025a58801e1bd8fc00260a10c00060021400011408001390f9358803c08007550bb4e0800a1a5b6c00f20800e3527117880f0080170903983880e40822b4d001040800a080254f0006cc808024d4a4009ab5c33801882e6ee800f609ef5c005a08004a900a11880780800167080052901c8690294,
  0x20ecc0076052ae800320801993012454800408510e90002dc801a080187d01319880520269940032100000d95623080300d23b00004340a2800440e3c6002580800abd0046f080b42904c80022089efd70000e4802408021130348b48030080144d00fa2c802a080060d005118804e201d440038081181f003b0c802e0a19a00054653aa801d4583fb000380800e9b0cb96080ae7d8cc402280800cfb16e04c8010080285b002364803c0801b2513ab8c8050080118301606c8040080f2bd00039c8044329134002e08015c5061b78800ebb34cc0028080018d0378e48048080026b03f0248012087ca9b000048842608003fd0800425009f5502701c56cc005a09265f9000018800608007e11af1cc800e08003012f98f08048af8f20001208002d723fa7480160a9470003e080c12b000ebc801024786c026608129430000e8800a080078bd5d6ec80029d6a90007e0803605007f6c800a,
  0x8000a703a380801a08001150800167014a2d002408007cd245dec80be080052f8574d880a46db9400168482d500018080065529bac08004080152522a2c8806608012310019448056085c2ed000140808208118b50014dc8032080696b001fb88070080029501dfb880840807dcb00b8508018080bbdb000240801e08075bb005b7480540800b7b05163c80985c767c0118060a8c008602983000d67f491c02f008000530800191370905006c08004ff003e0c8058080c24b00029480c85b28cc002209bfe801b22a142c00220870a0b000060800808030bf088310805a0801d41028eec80165ba5500012058d04000e080215f005ad0804c0802bf90071e88044083aa9b0000708082080944f0002ac812c01a1540056337178009c07643000040539280030785a180014082001d000440802e080cb35004d0480de08025f90895f885e40818e6f0000e080841f5748002a0bd4c40016080406103e0e8801a,
  0x801693023a7881086223f801b20800c2500185c83ee071988001e08031ff0098dc80240b05a4011c08004eb0080548046c836d0003808043eb017fc080360800d0f01d6a4801c0f0c840048053514000e080017b08002dd00c4d1002e0801633000cfc81da2593e0000c0826405000078809806bdb8001224dccc002a08005151e48e0806c79970800ae2fab74010209f66a9000008804c072cf0005c08056f30006688052080049302b5cc81ec125ed400ec0800dbd19c86480a22057000346081ebcb00012c800c0806fcd0010bc801e0828e11000060807a1553b400040806c2b00351c802a0800cf707b9308072081dc510000e480301d7e04023008c96c00c4080179505efbc8020080085d33ab448030056b04004607a688002a080380b0008ac8012cf9600003e06f734002a08072fd0103d08288080139f00a46080546dfa98007815f1b80004,
  0x8010391b2834801002d99c004813251c007a04034000a0080039708003a9005701006c081c283000108803c124fb0002608a37c000a08002e313af1080c8080003d09efc0802a08010c100d1fc802a1cff78000a03857400140800a6f00164c80180247f40052080062b379218800811c5a801e0083898f00009885560e993401fa051838000c08019450032808048080642b000250804008018d90185d08020038090000a08001df1c938c804824c06c003ccef304001a08002d70138a0805270df6400180805b2b00f48c801406a2640054227444000c04f90c000408400bb000204801208003730a57c88006080c4eb0002ac80a46f7664001030275400a40813f03001954803c06d814001e4f4488021c08026c9001d308010080036d0396908006080040f1d52e48018082e109000054803608000ad081b88806008052c9002b08805c0c26500064,
  0x6c2a00014496bc8004e5ece1c002a080024b033f68822008002ab0f91f880a408001677c3dc0800c08068e100458880780800e1d60e078853a080081509b2dc818c070354000a080103d0479e8804e0805dd300246c800613e3f0001803a44000240818efb00076880426d5cb400c202ec10000a01c284003801ee0c00060a00a000040802a0100091880720fcf3c000c08077ef00074480540802ec3000804808002ae3c00c608032cb001928806c086d6f90000d080720800edb0c56b4803a08032f9002418801e7af88c0066080008308000a30485110008080011b07c6a0803c08007d302ba9880280800047080015d1a6509006c0b1540002a023ab400c608001f30800337008b2100b6080229d09d88c80461450c8033c041790036809182000786423500064111408003c080181d00645080140800ddb0040d8803c60ed70001e08044ab0033a4800a08000170c4e00800e,
  0x986b58001208000e301967c800a03d0e000ae3497dc00120800aed003ba080c60800bf5003e9480960800da305c7d881100800be10014a8811408022870110e080d2080d87300043c8124080094f049ee48020080bfa1000d7c805a080107900f8008034080d4f90001c880120873e400140800a4901ebec80a2086721f000068803a4501a4004887489c003809f4fc005e0802b3f0111188006761a24001895721c007403b204002a226c6005a05415e000c408028bd00145882280803901000708800808012b902786880289ff738002c4c41b000120b0fcc004608000c706a860803608081530009b4803c08001a5b0a1148014080122323ec9c803a0b15a0006c03220800144213a0003a05b4f40002518e480046081afa70000b480a2080071f0105d8803e0801f9906670480180800329080059f005c5d005208001cf008d18806c16db500014080023917b2888034,
  0x80089f00404080ba3efbfc004e0803a03001f1080060a83bc00300801a87001bd4802a52ed900028080015b080030107d761000805021000343f4248003808018e5091f28802802992803f004357801aa083adb700027c800e2c37c800640800a1f00d9b080780800a8100a02080023ff3a4004802b77400c408329e30007a4800e0803847046be8803a08037a90021fc805a080011907da00800e08159950001fc809c082382100008c800cbdba5c00460802ccb00f918801a382294007008e44eb00003c803207be30004808195590002008060088f951000040800c097658005e0ca5840008618b44006c01daec00182b1bac004c06ec1c001e20f580003c071b3800a2030e64008a080fa9d0002d0803c0267780062054f64000c7c93540046165210005008002d7bfd790802a02825c01aa080077900b25881f8,
  0x804ac303aa3880e20801b55010b84819a034d800090095e65d000020811805f4f000500803bb7000bb080ac080008b01cbd880202411a8015a1f60ec009c080d1e300011482ea08003f1006fb8800418e8b000ae0800cbb05064c8024080db670002648068080a2950036bc80062fd6b00010082434d0008708032080157f0031c480360800095021f40806a8d71c4018602efe0029c0b2bb8002a02eff400040807c67010ddc8036080020b61a8e080ce080b3cb0002ec801e02c2580018082f01b0000b8801e080d369002ca4800c6ad9fc001e4fe0e80064209b800108201e70002408005ab3f09a8809e94f514001e522e90005408027af001b6880641b0cc00044588ce80012d85a1c0018080b07b008dec80e408008bd343d0c801c0800c0b00294c8054099723f00000c833c3b3094003e08000ef9263d88010047c88003e080d3930002e48036,
  0x2397140052080020901e2b88272080a9bb00358481ae059bc80002063b2c0028025d94001208000b32f15708032080004907f2ec80d20800043a9ae48803405fac000ce8841ec00f61d208801aa08000a73a0cb4800a080044900843080321b84c40058176154000e080009505d220803a394c5c006c080102101ac04809c080159b00174c80e4496a64004855a1e4002601ff8801ea1a0cc40042080007f373320802c0800b65019da880fc080023908002dd022431006c08044a101ebd880a01458d8002072a8b8002408002f500acd08046080064d0a3584802023249c00e804d1540144080010d0197dc80ce082deef0001d080424888fc01560801b4710ec40812008001393e4e0080160800ce503ef048012079770003e17a48400120821cd300023080ac01cf38000208003010800313016e7501660440b800060801c8d082a3480180a7de4001a,
  0x253ac006a08000470c7800824802a0500070681630000608001070abedc803c7a04cc004e0800463812f1080146a15d8007e077dc4002e0800239029e508168080260f0beaa0821c080009d08001c109ad59006c56a570000e0804f9100392c804c22698c01ce080021d033cc0813808003290294908024080092b26b36880024c7ad40018052e4400100800047080007f8337cd00a40801763000f5c802403adcc000c75af9c006c1250fc00ae0e610800ccb39440000608026ef0043fc800a080063d0508e0805476ae6801100801d9900d408812002b538009c1b26e0001e02684c00420835a49000460809605576c00be6d60c8004e9a0464003e080010f0b1da08072080a7e300034c804008007790a767c801e0471c0004208095890076bc807401a20c0168080035f15bb84802a944450003a08049e1000b7c809009e5bb100000c8008,
  0x8004250084008132021edc039802e5740030033a9c003c0368840046080259f044f8880e40d6ec001020811999004ecc8110080a7fb0009c480040b0dcc000e0848e690000888054893a1000a60853eeb00024c81501bcd5c002608001fd028aa8807e0805803003a7c808e353400006613c26c01a008009250113a4800cca7704004e0803899043c40801818a1b0015a09cef400320be718000665f33c0042080a9070096288030080092f007ef880400800edb02db5880320800dc90af6e4802e173058000601d874009c080e639003a5c802c0821ca30000c4809a0800cb9002d488368081cc0d0000c882323a2ad400c00800425149ba4810a145c30000a0375b40072139a5800386254a800ee048fcc004a0cdd08001e0282740084a460fc005403560c0036135a00004608020890039848050,
  0x8018b302e40080284931d002de4801cc019801d0b400fa09d1d00122080229f007894810e0e23d0003408002b3592a8881b808102fd00258880040386700036080683f00d1048020080063d5d4004800633ecf800042c0130009c0803983003318800c080004914388080c8028130001e09b4bc002e080e4b5000408801e0343ec00327a70c800a204a344001c0801df907e444806608000c5080011901f3b1008a2b9284043e08025cf001aa0804a0807cdb00721480a01ca3ac036c080033500f51c817c165e840012082b3570000f8806c0801b251d86c0804601d7cc0026056438002a0800a574b55b48046080446503b628800c27cff00092082cfc30003f4800a0b62f80036080221b01a93480143dd3b40012062980002891a550001e031a4c00080800511a9b094810823a61c004c22a79c000e0800b9b115f608010,
  0x8000e5018604825608011151e2940800c6a78c8006c01c4d000440800bcb03fc58802410b20000280800773011d30807e0cb994008604c328006408009590056a0805608006d3c40694801c01aab4006e08549170000e0800a080016108006ad011f4d003e04c9f00108664e8000761b990c008a080014b08001a300e88100f808001070f4f90811a279fac000a0242e80008080010d1636a8809a3f885c003202c5a000100801fd30b0580803602577c00741cda6404b01e8924004608003d12cba40826408000470800097159ac9000e080858700449c801e0903a7b000020803c2f9998009a07a3c4002009ab2c7000014805812f6840042645900006e07106c0010080055d2b668c800c028ac40030089a4dd0000b480182c02ec00b40804e4f00108c8036080bd0d000588800e080039726237c80780d5acc0016728cd000a808002e30351008080,
  0x800f6b07e914807c0803daf007fec815c111e04024208002510129808004035ec800d27b4bb4002609b37800060818c01000c748168831f04000a0806085000b8880a201d4fc00860ee88800040800e870f4bc080062858c400065a83b8000e0c401ad000004801202bf28000c0800665003d70801c1222c801ac70954002b610239c008c80c49400880800a1f05eb3c801e6d989000980851c8f00004080de08089b3000284827a0805bc90014708036080016108003a10543850032080103f053440800a08045ad00327c804403aa5c0054377e34002208002c5006498802a2ac36c0012080035f03d5c080360d01ac008c04d48c0064080006d0ef244803c09664a100000c80920800209006ef8812617978c026460b50401e408110d700414c80c24525d8005808010f1001c98801e080003b08001b116b35500180801b910226ec8036913e9000c2,
  0xe9c5c007e080bb91002eb88058d1d61800cc0800a9f72765080aac9e4bc00b403a8bc01d4081209500017c8172080023909fdf880d4080156b001f00801605883c004acc6d40006408006bb004ae88006080080f2c997c800e080044f007f108078080055782dea0809c179c980040081d7bb0000a8801a0810ec50027ac801008001010800161017afd00720286b000a80802983000de0806c08269270000788072080aaef006d44806808013c3001dd4800a08000f10800119103c81008c0803ec5005288801e08008e9001cf48214059c0400f0daf4e401200800283011d2482040806efb00537c803208021a10025188006080006505143c803c11f60c00580d79340038082fce10003748058080663100032480020805e27004ae0804c279f4800440802065001a00801808156050000b08016ba0ccc001a0a109000540800139080015d030519009a03ccfc0272272b100036079b4c001011d1ec0038,
  0x8003fb03f80080280d29f000180800a850f6480800208000891d7eec805a0c4e98009608001c908004cd008595042a08004633b6b688050081385f000118804608354730001a4800c080235300428480146150dc00100943bdf000024801a0de7e800640802ba505afc083c0044940001808000d3080015b01a5b10018d8d2600050080a24d004ac0800c47d84800180800b1b020a3880d20203cc00044ed74c00140800ed501ec8c801208000c11bd000803008cf47b000020804247d23c000408017ff0251dc80560275780006c556fc00400805e1300051c806c08127c900063c849e080d489000b5881027559640002080bd170001c0801807b790001808058a9015920801208550e5000154806608001010800133015d9100100800fb500477080cc080074f0a8a6881fa5e87940082080031d0b3640800209b08c000c0800d0f002704801208001a508004fd02558100182425d000a6080001f08000293bb26d00125245200056,
  0x1f662c000c0800e7d001a7c8026082dc9b00021881ce080586d0243ec80409329f40038cb861c00be0800d0308b740800e0a744c0042080013700fbe08004080019102c6b88230080035b1169788108080139d055f1881122d51fc00f60802bfd004e1880500850b5b0000588034682ef00018082d96d000060801a03f32c00c6374f20001010000c5023400802408000ad01786881100855315000358800a7e93540390080210d00b9c4800802d6ac0012071110001c08113800384a531800366e74e400108194740092068df80018067288007c01b2700002080af1300260c801c0357fc00420800d3f002a90801a0801f4b001a2c801e080292304e980803008005a73bc5608036080049d14d6dc8198080014b48227c830c080037301e1cc80a008012cd0083f4803008003131e204c802c080113900f944803401b504003c4696d40006080028d0061088044,
  0x61052c0028136f5c00e602ad300058598080001408004070b39988034386610001e039474005a3c93000120080013303624080c00800b4715c3c0840203a0ec016208009e3009d688026024acc002a082478000c080c2b30005c080cc08214010004b8801808233210005d880161c05e4000e080219501af50801e080006d021f4c80820977d000aa0807883001eec803605deb00034080127901e6a880600801cf303766881380a67b8032c9c8cc0002e08006c500e574811610f0a8007263873400300800b9301174c803c08023dd026ffc80346d85c4009e04ddc800220800e870066cc800608220f7000078801e080c8ef005d84803edc859000580592e000fe05be4c00460803f79019338814602d4c400de080098901507080347af178000e081d84b00007c802e0812671002b50803c0802d710722e880a411a2900082,
  0x3d6e000a208013ed002f9480c878e07402320807151001f9881400800d2d1047e8801e080a63d0001fc801c398ab40018092a9c001e2578c800c20801e0714b0fc802a05e6f00018080023902e84080b44da248003c082a5e70000e080100804d330198c080cc35119800080e304800060807a5f011c6c804008065a101d73c80a20809cf1000948801e0800581003384809c0d2654005408006850105fc80a40800a130064ac802477b0cc005e080eb09000de085b808040a30019b08002518cfc003c0801d9f00081480460c0a38006e0803167001f9c80c610dc8000700a34a00008929ed0001e047ca4001e08471b9000428800a08092150082bc801208024f501482080620801ec10007c4802a08028d9000c088108080042516b478802404bcd000a203ba14004c051984000c08072070199ec8032262f78001e0800a3902f6848030085cd970000448018,
  0x445bc0003809e22cd0000108018080020b0eed20800a080328d06576c801e0904f470000308056025a5400900804df90016548040353fdc026c1640440132025d4805b00801d870277f88036bb78ec003e0800e4b059380800c05e1d8000c116630000408019a300e1d88018086a7800500830a6300038880163c72cc001eb357700054080ebdf0003788068c10da80058080504700ead880020b873c00061c62880006080586f000b6c80b805accc00a20801bd9000f7880c602283c0002062d68000c08004cd080092b003a310088080036d1488608050253f40002a0815af100213480fa08012af002328802a08002f900794481fe62ca18025e080175d03c6fc81a008001bb0378dc821a0703080044b01e90000411b0380026484a24001e053620001e02bb9400a219d26000249cd498000c0800d7947a1008010,
  0x893d9f0000448028082d1ff00005480061097b8008a09c924003e0802d3b00b72880300800c3101355880940800283127d7083a208c82e700003c81d632b180014a086db430001cc803402aa2c0014080c047001ad480580801b55126eac802619eaa00004a4b728007470e5b001080800b5d08dfa08058070e900066080025f00af5c8006080565f00f678802a08000bf03d824803071a32400141430cc00a2080010d080031d04ad59003408007e100eaf080c604f8e4002c080ec7b0006c4803008000ad080063d0311e502880665e404fe3562000060080097146f4c080820dd5ec00240817d0b0022748018081a597000174802402961c00ae085ce0001e8700e4008a03f2700038a2196000040800b9b0022c88002cb6fd4004601a2f80042090ae6700003c803006edb4000e08034a504a728800606ab1400240807e9d00361c8028765a8c0072,
  0x5372b001ec02e0e800240801f0f002cb0803c21bd580082080a5fb0008ac800c7cf41c000c89211c001a04de90007602eb5400ae5d56e8018e080835d000e7481b023d13c001208066c5014758803a392b74006608003c7023208801e0800c410023dc80201035d4001c11a0e40048080631d0052ec802a495bd00036085e0390002c48078111fcc000608009050638e88152080044501613c80340804855000444809c080025901890c802a080260b018750801a08003fd03709480520806d930025088206036d54006a09c768008c08087f70003a0805a08003c711a2d4801c080218500dbb4805ace9580018213871c0282a693e800ca03a20c003c330cb4005a080023958eee8800203fa9c00120b75f0000a08024dd00708c80f222b23800960802a010020ec809a08001c111e9388048029658003c030ed00026,
  0x279e4c002c0831e8f00011c83e80800de700455480320a487801240806989000750802c16d7980034080463d00285080180840c2d00006080b008017b3002440800a9faac4000e088c4c10000b0801c041c8800f23dde24003660d4a802e6080023900972c80720800ed100a698801a08038570004c4800c080169302516c803a080018d0a9d58801808001cd3d609880502cc8a8005a083a47500019c809aa3236000b6080159706f4b480f0080008308001df04ee6d02ec64b8dc00cc0b38ec00140353e4004c84f57c00cc0824adf000f5480061fc8c0003c080387d00487880140803c110041e0804c08003710064f8804208001a308001b700e40d0026080dbc70003c8801069991802c40800a67049ef0809608001150141248024085430b00011480480802027141d7480020391b80048186bc8001e080991f008dbc802803a17c002c11073400c00800e2f01c55c828e0836e7b00023880e4,
  0xc85900466080517101cb548020080008905012c80700a5954001e0283380044081e4e500140080180bc5d0001835abe0002408008832d36c8803a08007ed170b8c80020801bd909ad2080641092d8002408006ad0800709003391001e08015d700729c803c0fde6c004492a82c002e0464e80030080045d005958808c08001f70df6408024080092b043f1881c808008e105dab88144ce19a001f008001c100d38082e205466c003c0802f4b00144c80140805c2f0139dc804e08002ef04a3808040080461303870080542ce78800720abc5e300000c80020df3d00046082d55d00009c807e080040f03e058803208005e749cec48040080b0530047c480140929ce3000034807808001a500cebc80280816cdf000174816408038d5008d7c801608024c500df3880020245b4000a08080950061b0804e120984006208007ed001f9080ae9f038c001e0c48e8001e08093b30008748054301ea40028,
  0x5317802fc0800ed105b5a08120070c6002c40803a5b00c688800c3e0f800004080327b0394c8800e080051703808c802e0800b89004800800e073c540034080645d009f2480c01dfd0c002a08018fd012498805408002bd01d70080c8080036d256cd0800a67f3bc000204f85800160815b47002d0c802a080526d0004f88024bae73000ae08161a1000d2c80e4475cbc005a1e6dc8001a08023bf0061ac801008000e508009e3010c45006eb10478008a0800f43042bb4811a100002545fac0848c080033d02f3d8815411f880000c073c0800440633a0002408000a30d37c88006080428300cb84808a080b8bd002258800a186c3c003c3d3adc005406780c00de08000bf080019108053900c608013672881bc801e08003290518408008080f13d00019080404d15d0000e0808f450043548040023ed4000c34f68c00243de1a400800445e401080801c45081cac823a,
  0x800025080006b06e669002808001c10fa39880680806785013fb88072081da170001848018ae143c0016cca7e800060c6ad400320868287000028803ca79770002a08009f7002eb480c408000c70800305013f4500660803991001ab8803e2b5acc003a0800ae500dae8801e0801f1b0e9afc801e08007f701cd408020080061104b380802e080adf3000a74810e08060e900088880480800eb12a3d9881c20800cb50016bc85fc8d4ff4000a08013c300be68801208001df5d84b480140801b2300346c801e1c57a000d0080005302b440800c0804955011d78804a01a0b40112080e983000570807e06e9dc00740801c2d0219bc800c08a2a0700001c800608006bb019a188066078ba400122bc0a800040f63f0005008003df067e1080d20807d1b00040c8088080827b0006b4803c080127d02b6a480022e4aa0003408023c9007a28801201e21c00180803d9700941480ae080015b1e7f98817608002238068fc80880e3034005a,
  0x98d30001a1118cc003a0801b55049de8800608000d308004a303042d00ce080004f08002391ccf0100661881ec011408395630000a4808208014e70fc1c8800c08004550195f0809808005a72e514080dc08002e708006ad00898902188ac968046008377770004c8804a021dac004e89efb800520800f2541ea9480205068fc001c081d3110010d4804208046e5000c18800c080030501a6d08072089b1e30000248012080092b015768806c08000b52c4390800859a8c00040080042501c8c0801a17ff8c002e07a6100050080139100d63080060800dab2d9e5c805a0824ac30005f0804604662c00bc0616f4003609fda00034030eb800560215d4014404fafc012a22971004f4080950900719881f624ad9400ba0caa88007e0806b890012b480420222180020080061f0024f8802a080061703cd1c80220c7d70000c8cd7c800080203a80006094ab40042,
  0x11153400120801b9d042a9880240800e17027f30803608173210002c4801a0828fd30000b0800a04e4a40012218358001208586730001a480500806fd70145dc80044aa6fc0062100718055008008cb1f29d881f4c3dae000940aa5c8029c08002095e1f8080401000029080002f100801008002b700002a08022bd00fb44801002c2740006080026905e08080326091b400420800f5b00548880120800b47002c14800a060ba000243b2728001e08002e7080031d0216fd001a54a9480022080b66300a56c80186ef54400060800259a280e8801414d400001c08005cf018a08802408478eb0004808068080138b3f4db0821a080179b001d4c81fe025f80033808055a90019d0816c174768011408000c1081cf0800e080157d001e7480240693bc003608005dbaf6b4080464f56e4000c0800eb9287544802c080692f006fd4806c0809f8900020c804e9d1a7000300802f4b009f508010,
  0x27c774008008003b3231be4814808001df00b604823a202d1000fc0802c9305ec6881346e119000106307b000080338200012081095700206c802aa644b8006c2125f0001c089d97b000018806008b120f000048800ec25c0c003c080647500ddec800439b58c00625e841800183c40b80054b4fc2000104d2a4000360748140002080082305465080520800fd9002124804808173c9001a3480382e8934003608004691103c08054080007108002230a94c9008868b698001802c478001a08034af003964803a06bf1001224c657c0606058f60028e0816fd90004b4800ada217000180800281025e00800c083a3210002e8807e9b9ed400c0071e14000608042890008a0805407c938000c0811c71000420801a080144513a09c80362c3e0000065dfb7400280800083027eac800212d6a0004e1a471c0064,
  0x802335000a74800211fb70005a080009d2e3de48052080044597336880480e3b68005408092470019e0805c080002b12af48803c01b53000349aca8800080802e250005788048135fe80016080af2b0051248026600bb00058081a4b3000b408026356c84005408016c302dc0480821212d80020040f4800220687b40042080c367003b4080f801e6b0026208003b317829c8096b89fe0000c080013968c0588012daa6cc006017b2840072080a51100a980829008241930003a080f6080040900aafc800608008ef0101a88072097bdc00600801d7b005a8c80b4d3a02c003c080dfa30067348036080e61500029880580803c650099d8802a0800337034cd48060570d14002a080241707afa08056083cfb300022c803438ef8c004444cf9c0124080705700369c80122dd1e8000c08043e70120c0805008001cf27e66080a00800133116520831a0803aa500976c801c,
  0x68ce4004204fae000d208002ef00923c805a080024b00762880403d42680146080064d002654809ad00cf800960800337527b2c835608db93b000070801208025931052d48034080076d004dc480ba08003d71704f0803e1a89840022035370005008851b3000110804c1a47f800322154bc002808006df01773c80c680abe8006607074c0036080010d011b8082909d1a20000c040d6800120812b3f0017848076374c88001a2b17bc004e083e85d000088811e08044bd01dbd4802c53b30c000c423a6400220c1a58005c08d040001608148d5000b4c8062618550001654cb7c003c11d27c004802463c00301723140038d349b4063c080164f001204806c164e24004636b5b0003e08020fb00289c8004087d8010000cc802a093918002a080440900225c80a20800407029280804208181c00e4,
  0x39fe400a22e7be0004e100002f50c10c803e08001b10bfcc882fa0b15ec04843e90f400080809809002a14801003d71c000612def0005a08000adcc09fc81d0080215b02acac811208016c300e3b8803c0800577a724a0800e08001fd02ec1c802408005c904a7ac800c810a9c001e080623b002eb880040801619179ca0801e08001a304af94c0300801835003564802a051c30003021f9900044080071388ca988018080b2690009c88040b4ef58000c08003a902d7808054080ff2b004db8807e0811351000dd481da08033a300130880c80821c800282906b8004a2198cc0178080652100026483666ce8f8001a092a7c0022080025f01a5808008048c5000060c3dcc000a10000d304e6f080e604fe4c001608005c902d16880da08054df0005cc80700800061080028d02952d002c08020ef011fcc80420822a6b0000c880546086c00076080085d00204c801a080834d002560801e,
  0x8003b300863480620800bf500b788801e082b2d100014c83b2080032b080037700be69022a1242dc00480a8b6c00ea0427000018670bd0002a0800d8d4a477c80600801c73067ad4801808000c1079a9c8042081c97f0014788016c35ae401020858f9100025882ac080023907ab8080260ee57c000a0800c8928326080300800c25040ec08032057ae40054080605f000314804c01c23c001e7382a0007aa2c28c00060609e000100e5140004e081daf700104485f60802e850a44388024085b50009a0802dd301323c800608069c1005850801a09572c005e08a56470000c08006080061f1d9994803e041d5801363cc08400420803dab02bb488186042ffc006e081ef3d0001608004297dc8001a02c5f4000c080285b0150a4801e0800061d71e50801822972000249695d80028084d3510002588008085407d000068806a0810fd9002cdc802c08014b1003f148034,
  0x872b33000054803e0812af9001d3880700543180032081e71b0008a4806c0801a930f60a480340800eb900afec80260de2d800780921080532655eb4001808000490bf9c480b01b0f44005808013810f512482720800b11015cb080360447a4002803321c00020802e190154f08084080028d0406a8800a08fd6df00005480b4ab030c00021a1cc8001c0800139016b908042910eb4001402269c002408187ab001a3c80400800e75244b6c801e080010706d5008018062a3000380ea26000420800d0f015a4c832e0800745018480833613ee1c02b204a3d0001e08000df13572c802601dde8004005b9980020080577d0011d8802208008230cd5cc80200843019000064802a0912ccd000010800c0a1618004e19bab4006608085a90053f0801c08001330558d8801e0800a9920814c80320806421006368804808003710079d880100704b800263b10340010,
  0x89f4a5000048808c4000002d9a95cc01c080082301402881340805d170089e0824605dc1400ca054cc001c40800065037d0880100800f0d004a888030111ca800480802fd10027d880b4097a400018080dd9b0042f08018080a2af0098a0800e0806917006f5c8042080326f0154c080a6071484016408007e103d07c800a022c68000808001254cf858804c08000c5037cb0801208006b980955c80f02e830c000808011051aae8c80460814a350000f0803ed55e9c004808003fd0109e480ae08373330000b88384080f9fd001de082140811f050019c8813427bfb0007844e66000164d7c54008ccf03dc00460a07d00068a0d9c0005e080015db3a30c801a0375d00030080023b04b6708064492498000c0801b59098f1080fe0800a9f14257480ac080063d60da4c802a08153a700022880428c0f4c00062af85800120d83e4000805657c001c080b735003bac803c,
  0x9acc4002808002a5025cbc802a080015bae08d08264a28238029a0835a1f0001448042081ee1d000930800e0519d400a008091330045fc80206190cc0046080434f00aa2880ae080585d00143480800f2d2c001e52eaf000660803b210023bc802408073030011e480400a996b100000c809e0801ad7042a00800c0801cf30010d8800604ef5c000c19afd400300800025080005313121d002a080114700737080163dc794001a08000c503abb0803a0826740050080017f0f66348082080063d0800943002929005c08002e30118a083dc0802921002ad8803873faa8003c080187d06f940806a080018d069c6c80c201f3a800580805347000df8800c08032cf002a60802c0800277010678800a086b84f00015c8218061534008a080335f028b5080d8092fc0007008016d909bbe080120814dcd0000fc80540804b0b002124800c8f5dac00080803fd300088c808a080062317964880f40827ad50000908032080b609001264803a,
  0x8008dd0244bc800c08033470683f480240804133001734800e0c72d0009468a798001408000df012760800a56388c001a13e9b800160801df500c06c80320801b91002698805a07b46c00160ece38000c08005b30f6690802408123dd000168803c080730d005eb0802a101d9c006e0801d23001420803c0821eab0000f880f676287400be0803cb5019f8080180802681043a1082e4088ce7f00003881aa0459dc015008001cf01c5ec80180802d49017c0c8270080040f08005b3004dcd00f02a42f400481b9efc002e6fd5d8002a02b044004203e820002c08035bf002ea8804869888800104a4a98000c26c9400026080406100517c80460803263001d8880300800b8d0023e8803c08000830500d0801e14a45c000608000e511f2c8805a075894005a1c11600128044110018a080195b029a3c80240800e9b046a64805005b8ec000a080033d2af3008026,
  0x4e6e40001808009c700bd908036085be4004e08001e702a55880a22009940030080026b00918c80320802b3d001400809a05f214001a74c13800340de2d0005a0964bc001a4ab958002e08001cfbf62a4807212e658024e08007ebd3d2dc805e080002b1ec6f0826008000b508000df4eba110244c9a8d800e6080a3e50019dc804024a47c00300806965009dec80de080118101ad00805409dba8001e0300e4000608003b3003f90801e0a86b4001a029ae0003008048a1004dc080240801669001b38803a082c6fb00033c801408e55bb000034804c080e40b0001ec805c080109d04013c807c08024d900465c8026032ba800d00803f410017e880327c37ec001e086cb4d0000288012d648ac0010080046968ab7c80e0080380b006634804617e998002c41a62002b808004631c531086240800185080040701d0d9000a50d4bc00c00265bc004208013ff1dc9d08072,
  0x800305007040803408001b1080032b027589000e08052930002b480183d036c00782f1824000601d5d0021c0a56e800d80800e59093b488258033e7800224a7d44000852e86c02ee9aaed8001608a4e8700006c809e080130d007f608010dd66400042811efc015008325670004ec80120586f8000c0884a0001e020274005aac4310002a02814c0042046ba80006080b6e3000354803c080051721a40480360801faf00a3688018074c280002081d5ff000164801c0800125305acc80120228a8002008021e90b7aa88034ab6c3000240801a69003048802c0800bdd00c7d081aa8e759c000a0800b3f008d18809e08011ab033254827c02c41c026a080087108866080820801d41002a0c809c0800209028ddc80180801a6b001a94803e08011c5001b9880240eabf0003c0a56b800708ad8a800020801ae3045d8480060b80d80004,
  0x644cc4002608017ff276be080840803f37019e58806603af6c00600802e6f014d5c80be080244104a1f080c20251ec007224450802981b1a5800960800b110061748030081da610003fc80980800af36ec6b480fa0803d750005588012423a74028e01db6800c82eabd8012c093220001e0dc42c001c1612a40014080062306731c80300800119032b7c806408000d31a2764801e1478a000c008005d101746080145b0258009c1c0880002208002390685bc8060080b1f10004a480aa03684800480800be10174f881d843a2f8000808000ef0887488096063d6c003c080810d006cac82d40800773c1281c81fe080ac570014708026283bac003a081dc41000ff0802a087181b000024805a0803a79023748800609c07e300000c806e08008bf084d608010051e4000f608031ed00837c80a20f3990006c081e1f10009d8800208032350004848064098e0d700000c8056,
  0x8015c100ab4880609775c80648152f88027c13deb000181396800012db6f3c00983570bc007608414230003c0803e0800a93014f24803a080006d7cf83080148616b8002a083aae100005c8058080121d003714804e05ec0800065c7fb40014276b140018971ccc001e5573a8000c0b4730003612982c0018080caed00056c804cb02164009008286d50002c4806e08000e50160a0800605ee94005a080092f0044e081da080ca010002d483c008001b71224f48264080015d6ea44c80460804eaf00dbd880304cd6e8004a0801e0b15cf0480881a3f94003608000472d3738802407c26000600800ef916662080180800cb903f03080420311ac001a0800a670497c880460a1e8c001408019310f77248076084a90b0000d880c8113cc80024863480001801ecb0000408039b301c6f8803c0800d7900c8d0801e0aea8c00b4,
  0x80988700c900803208001f308008830098250010061584000e1a7c200096080413f003c74802e48d068002c080052f00598080280800a670033f080aa18b33c008e0829a6b000b40801408000e902cee8800408005ab0079b0801e0800d55034ac4806212e95000067a5dbc001e0434c80054052ea001b00806c31005e4082100bb52004ce080105100ba64801604bbe8001202d1d400120505500032022d44001c081718500039c8042080e9ef001290803c2f4b280072056c7c001a080035500976080b208000bf0734048062b14478009001edb8007208016b500146c80160a9038001e31ee9400207fc7b4000a04a5f80030080a43b000258802a080042500516c800c1b6c540060029874000c01b3fc0038071ccc007801c45400420825429000b30801c01b6d8001208022db0544d4800c3017640042,
  0x805aa9003ec08010080006b0b00a0804208026b300177c801201c6c8002a08d1b9d00005480420907e0005c0816e830009088028a5eec8008a080004fae3ef48002080b11d000e80800a18ac8c001a080045d38d968807e0b991400be080031300a740802cda65580174a34f80008e086ed970000e4806e08002230568e8812a34e7d4020008003f501b7f483480b8e3eb00000481ba085bee3000090801418bf980010080049308007bb0044e9001e08002a100a17c800c0d6b24002608002e310b5f880121f8fa4000401ef84001a634c8800042bb2a000de076efc001e08023330041e8810a1000067043d14808a0361c0000608099c700079c803a8cf940000c0800c5f004de880bc087bed700017081ae9b80ec01400800e590dbd3c8154080215b09adac82e202bdb801a4080a3fd009ba080c6080f0350038dc8002080031307a170804805f300003a08f8a400c6,
  0x85efb100024081460801d99016ef481fe0f3d1802bc4d81400012035e8c005408001bb46dd9c8002122ed0000408028d900f1f8802c0801723002e308052080055101bb048036036780000eaf64bc002e080d74d0072a8806006382800cc2dc870002c915c28001008007b5508d588068080b14d002a28801208419e3000064801c026f64001e08003050083d0801e080702700ebec80ec08076850184048058ba54cc001e06537000080c5440008e08007558424b4806e1421a802ee1b0acc004246f2e80048c0096800de0808509000694808862bd64006e08e18c900001083ea080259f02d2e4800a08005ad017fe880b4021660000e0981dc004605c3580030031488001e083299900033c802a020cb800300b6688003c03cab0001e080016701f3a4809808057ef00089c821c0801567007a0c800a085c0e300004880bc,
  0x80d069000210834808000f1054de0801a0250f4002a0800f47004268800ca00940000c080b46b003848801008000130de198802c022af000180806c2b00748080040e131800209fdf8800a6cc4854002608102ad0000e0802a2073940012080276d00bb8880b40804c07007640803410015800080800445006b788022083cb2d00009c800808034370018c480940809cbb00510c800c080163303f804805a0800017080001f2e6801002608003ad0daf9c800c08011ef017494802a080ee0900302884a4024e000004080017b080051700a9f900180804b1300097880480a66f801d008033a1002a3881c20222dc014a019e800024577768001c03f300001848315000a80800241009d80800c772f380062080103d00ae4c800407c50c0018048dbc0002082155d000118800a8c88540030080032b5e83cc80981d1f8c001214eca00010085f7ef00018080922b2fdc014e,
  0x80715f003e0080580800e71001a70801e080e7890001bc8066096d4050000188008023908003a03e88c004e08003f1004428801a6c461c0028080024100d434801214e6800024080003b1f4ec8800c05ad200032087260d00006480660802beb0026b08046080963d0049448002080047f2f37a0804c1cf09800085febb8000408012af013b9080b4080144520ad3881e84deb580544080260f0039f080c24c7d14002a080c091000508804c032280003008004190ea5a0803204b6ec002a080224b00c8788004080aa7100b820804e0802b33011484803e0800493107488804c08002f50b71b080620806c6500d934801608011f5168b40800e1f540400100800cfb16b5ac8008126c74002a08013eb005aa0803c01ce5800701d443800060454a4006005781c0006ad2d7000ae027d140186081331f0007c880e4080094d00ad4083302183a0002c0802a970ad84881cc,
  0x80a8b5009518806008006551e2bd8800408004ff211d408006082d56b00084c803e692d280040362e68003c0800eb104f140802c5738d8003c371a700034cb89c8006e01f234003a08a0313000018800208014a10459d4801608003d12d9d68800203105401f00800119079a04800816508c000a0800e9b019380803c08001cd014f58800e0e2904002e08000252b01d0802a080069d19cfbc80080c142c00220560580048080b5a300259880920524cc0012080c59f000710802e1af4fc005026bd540036080177b00fe68802e08004190064a48036081e05300162080380800cfb0f71908028080019900afe082c003e2a0062ed6509c000c02b34400020807b35007688805a053ac4000601f5b8000a03f35400124c5d50004a0bc14c9000004800a1f66f80038c0e5e8007e080fbf3000d9480041029b400740e81ec0096,
  0x8000c5080015d08bfa900100800107120a08801e081443b0021b4808ad91fb80038080580f0010d8800a030d14000e0804d650044c8803a19844400027fd7a000300800a572dd0c0803c1ffd3800a2081f0f10001ac8028d938e4008a08018c100df20806e031204005a2352d0003401d928003e0833f6b00004c808a91e54801c8080b179000388845608bbfeb000074817448862c001208002f5052e1080520800071922a348012083c101000048800c08001eb00a410803608004c71d8d1c8056080501b000e38803c0802f57003520807c090a64b0000188036080205f033d2c801e07e9c0001e08455630002648032019ee00010080107906ee80803808131b3000230805205acb400c6080112d085b608002080518f001d0c803a082611100025880b40800097267000c0a4080625301494880a60801849088a04801405977c00700815f7f0002348060086c1c007e08035c3000b2882c603d4cc044a,
  0x1fdb4001c08002f900693c800c08036f7064224807e2749c800200800da3002c38800c081d72b0000b081180800acf002ac080080801319002170801e08004c71c889c803cd270e400ee06762000421aea4c001a0803b03002be8803c08f1555000050801c08005ad260838800c21c9600030080047f01974083bc0838b6f0000f882e20b0b7c01328315e0000a6b00dc00420b4b28002405d0c00032320b04012c08017cb272be4802808018f5000d5c80020697100024080044904bf68804c172470001a080036d01cbc4808e030d8000b008033c100902080be17ef74005c047f2c000a0800593155928800e115fac000a0f15d800e4159420002a080dc85004b84804a080017f1ac1b88130488a18052808000a70588d8816808094a50003788002136d14003c08006cd00de04804e08000890636e080100800bc3057540805602abb40036,
  0x3b838003c021d5000540800e091975c880380a9b080048292d180004081a30f000180803c2998f8001a080249b024e8c801c0809feb0053f480860800c31223c9080a008009a3014310801e08092cb00f51c801408002f91347bc80d008005cb005e74801e08044c900da7080200800c5b0c9dd081ae080052f003f2481b801a884001608001610466388024dd26b0002a080052702d774803c08006f700363c808a46f5f000900c6510001a6d9f0c02c406a4a40196156a9800060800dc77c0ac4800e02ed800054080152906e40880060803857002a7c80180214ac0016080174103c4b0800e13f6c400e29a60500032080048108007570051a500ee080103f27cf308066045d4401022419800032080105101085c80600b1bb4008208000df097bd8c1f20801a0300cb4c814a0803fcd005520807a180000d2a5dbc81360b8980015e0800abd0b702c816801a47c0030,
  0x805c7500319480040800251020034802608007f7056fe0803c080013302e6a8801ec364dc00960800805100f4081f60804b6d028cec82060809469005d98804e05234c00c0065af404cc01d3dc001e080023905e878800c15cfc0002608209cf00007c80061d74a8003a080038f08004e1004bcd00140800c0b032dbc805a080038b7704f8805808048f700c918801e0800133080022d05b555002a08f5d1f0000488092019e14005e172458000c080105102b62080241f7598000c080031d01350080c64de4dc011008c8fb300007480100800259591abc8024085b37f000054800e08031c307c55081bcc2cc68003c080a7fb001b2081ce9a7ccc0384081889f00043480240920517000014808413290400460800f7f0028e0805c0801471082c888064619b60000608005ad03e364808c1855c40022080004708002b3053e69016e08001cf009f2480a80808ce900024c80180d7694003c3d64dc00120d6380006c,
  0x80e1830025708016118ee40030082641300081c801a0934100052026dcc002608001a3029b4080060833bd700070480420834483000050803a33ff0c002c0802f290052dc8094085ee4005c080064d00718c819001b81c01e808001b108003ad0238ad000403a044001208091510003a8802651cfac0144080b5790004dc801e08750c5000148803a081cc1b0003cc81041770a4024004a8b4019e01f76000701455c00018089eb000248d10c80006081c5d100029480260812db70002f08024080122b0a6498804c08001a300e790802a037734003851a9fc0196080062f0094e080440c68780208059328002007e75800d00d08a8006208000df15f98c803a112ef00066080824900038480c637c0980060117348001408f213500001080b20800647083f4c8056080005308001c912176100100800025080010106a0810032046774003a0800859003498801a,
  0x80157f03b440800a08043370056ac80023b03f80070080096b0032888042081201d0006b4801e1312c800560800d2d42553c801015cda40062080018d080032b00d80901601b4f68022e08023bf02058c80180800427010b0c80f60800241006fc0801a0d5d9c00a8080023b0182bc800c08024bb00449c8060080013708002e3021cdd020805e1dc016aa6e10000700a09e0005008000f1039980809a16ccd400a2080041b0deaf8800208036e30032bc807e021bc8000c080e22b0005f0806c08071ef00c74880220379d402542f83b4004c0800be901e6e48018081451b0001448050362b240024020804001c08070750196d4803c1a028c01500801ecb095f3480d808046d5016f74803808c1f7300001480960371e000300818d4500178081da01c93c001208000df138d78800408000c108001fd02d06100ba08007c3003ffc82ac08058bd00dca482e8214c5c00180f35f40008035584002a,
  0x3d3be8001e0531a400a00800611049d6480021aaa1800229f39b400ce362d3801daba131c0046033258010a51368c00540684bc00b208003fd0208988006069354000c08000df05abf4806c0293f40084080018d01fa048008021514002a01a680002a080b58d00464c81fc0812ee70025bc825a08057d300038082081a5a10003cb3ce9800e6080b2150004cc8016043b0000ba08d0cc00140f3f34004609d788001e08886bd00003c803e08023c9007220802e0254dc01560811a1f004e4880300d6ed80014080097704f2b0802a5ef5ec008a02fa98001e05431400fc12b3bc00300846f8d0000bc805a08003475701a0806a08005110070d480e604bc400036161d5c02200a5a2c01faabc6e0003497f6f8000e083c41b000374801c7561a4000803de8c008a,
  0x801a110036ec80722f4c58005403f590009a081114700054c831e080158f082500803e057c5c002a79f6f0003c0807c490003b88004109d10005c08003d101e8488028080151105a25880029bd59c0066050248009c08001850f8a20811a083d67900007483f40288e4001408008f914da64802e0810d53001e00803c080025f0800293008fe9001209eff40054070dac0044080716900481c80120801a8901fab0800a080160900bc1c8068080038b01243c80be0c543000bc080a3ff00c8c8805237cf5c003236bad0006608003fb141c2c801c13917c018603d9e0008a822bac009e0c36d00052643944005c0c9afc0016080133709d9f8808c33b2d00064080020b02095882ae69303401cc080204d10665c827806d87c002e2e11d8002408015170118e0801a08092c300e204803695d5c0000a08002ef01e72c803c7e46740086,
  0x1a2580001202443c00460800751043ad0873a165d64011a080179507782880280e5ed8005c080293f08ace0807609e745d00000c805035b7fc0010080026508002c50097ed000c1adaec00442c95f40046178398003804415800105cce98002c08006830ac520803008009713ec200809421ed78002692326c001e045f70006404cfc8003c08006410dc0b0804208073bd00039c8006641b80005a08ef44002c080009d02084c806c3dbb54011408253b5000e8480fa080045500a38081561a9c1c0594069cb4007e085ca790001b0805a04448400a4c572ec00d208001f700ead0800c18d91800340808e8d00081080420800cb93e5d04804a08002410800745007ef9001608046b1000c24801408184df0002cc8006487268003c08001670344e0800483788800306f6318000803b4e8000c0806bff000f10807ebc9f2c000c,
  0x811c9b000844806a08011690021008012083ad2f0000548006088890004207257c0054d417bc0038084c93d0000348072091f04700001080480413c0001203c54400400a257c00240a3104009c0800647005e2c801e0801afb03702080180295b0000c080013d1e0bb8802c083addd000040803c08058c7003478806c3df97000100800067080006b1d64910038080274d00a8e082040800d69008818819818a02804b4550bc0003008005cb46a4608050040c40000a0806a8d00021c801e08001f728bbd080300dd79000e607da740016080055d01e16880e60800d8500526c8048b2b9a4002a080047f02a6c88046080121f330e34803c080055108c7cc806c0f1074003c8a7a940026080183500bf688004089b1830000c0800805f0b00052080060d0d0a648026067dc0004203556c01360850fad000030804216aed4001a0812ca30024b8800412de900008,
  0x751d7c0048308e74001a08010033cf59880420681440022080025f0168c08020080018d8660008016081c18700066c803c08832670000fc80f808001331198c4805404a5cc001ea18f78002e08012370ce61c80084f419400888c1c9c00060a0500002a35bc8c005a08059db002268800801eed8001608079cf00165c8050085d84010c082ecb500012c83ce083f6250000b8810c0800427049e9081a0081cfa30011b0802a0e80e4000410a55c005a38fd000078080610f00093081020809af30001d4811408021af01124480ba080004f08000595683b100301800013544ef0800856c200003004bd6000100800a3954dc80807408beaa1000028804808001cf08001fd008009000608036f700151480068c54f000300800a5705bdf08034080412100dde880260d732400be01d16000260801c99044d7c804e083828004235f9d402bc02877c0356080048b025af081fe,
  0x8009fd002604800e020b18001e08001a31cf10c80280800b0332091c805c1dd9c40010080332f0577ec801208000e908002c5063361003e0800e9b00925480120801ef7005e0080225e48ec001e111a800150080014b82f92081d008008ef204dc081d80206d001820806443001e8c81480804d51000aa4802c0b513c02fa06ee300040080549d000930800e026d940030be463c005208052e500f3f08026024f2c00281cc6a4000e08041bf013fa88006082739d00051480220801e95000d38803208002bd0344848088080253103cce4800e6dc8c800040800b7b011eb080481336200050080006b066940800a52047c000c04a07c0062080429100b1d0804e0800f31002fd480340819c37000b7c80d208005996f30d8801279817400a4080008916b874814808032c904a9ac8062080b70500330887b6080a4c500064c800c4e99dc0022d571a0000208032b70012ac802208064c70006488006,
  0x8000613121808050d33f6004f0080925700030082360804d41008534801208039950718108004080160901156880080800137080022d0101a9001c0830a0003e0800a57005a14801c1caa540108afb6b4003c081ecb30000cc80066c3bb800487e2fe8009608954400200807dad014954800c535744000408036b9011c1c801a5280f800100f0e88000c080061f01afd0803806ce2000a0080040f00c360802a4712c400200cd02bb000004801e0831f390000b08010080037100d5f0803804a440001208012791d429c802485864c00705046b400cc0817ae500096c82a808005e716cec486f4020604001a0801733000af0800408005cb08006bb0033a9001801dd18000c08004c10844e08020080283d003c20802a25a2dc0004080074531cf14804a08018370873d0806a0899bef0000cc803208023f3089d9880480804973013588800a2da53c003e080303b000e98803a0500dc0030,
  0x800dd5033274804c080405d0479f4800e0800dff04676880b4029140009c081a9930018f880040803b81001380801e08035dd018414805a080d30000c17ffe8001e152a0c0044081461500145c8004080280706c2048032053a88000c1c055002c44877a804b06956f8006695b3dc000408032b3002e8c801e02cb680024a1ba7000148ca38800221ea7ac00c00f425400a80807e05014724800e0818be3000188802e089b96b000024800c0804e400320800493035d40808e08026c30e48c4808a1a559000a408015492c4878807808031390527488010080064906de488012161eec0054081f4ad0001ec80240d28dc002a0800d130096f0802c0801247002248800a040d7c000e02ecd8002203729c003803c00401500807e67008a1480880b4fb4002c0800133021e0c80c608002f9080035501b70101240540480032080732b0001fc806a,
  0x9032e90000288064ac6a70003e080011b045544812a043bc000b40800065114a688282093c0c003208003df0820d080780800049041d8080580801e49000c3080020800409021004800a08004b10145f88024102b70000e080b2d30005ec80660319d8001201f17400b22b7a0000024f860400940800c0702682c80264f019800040806d4f004c808020067240002e0800b2d001af480f8794084004605c6880398c85b3800060800ac121eb4c802e08009ad192b70808608009eb083ca4809a02d090001a8114d40076033390005c0834a650007b880364de87c002208264a90000d880560800fef0a66fc8054bfeebc001e0803b710009f8802e6b29a40018080b17900423c803006df74003e081add70000d0832a6e5d54003a080009501b19880a8080022d0595c881580803a270026c8801c118d7001700806f9b0010708196080071305e8848194,
  0x817bd9000118801808001fdb5b1b8806a1ef56400cc080043f0229ec8008080078d022354803080717c0004080dff30018b48008080060d008744803c0eb184002e21597001fa0803aeb06e1ac80ba08089ff0004d8805808002ab009b88804201e4140270034fec0072084f9e1000030800ca6e0a8006802943800160820bbd0013ec80cc084b51d0000cc800608007557e2ef881860803577000f3c804a695e580042281cd4000c60c014001e08000e547a700804e08001af00995c801208004b118bd40807c03ef2800bc08003470e0c90825c35f7d8012c7277400054080293f00c3d880380842b9f000308802e893604004803ba6c0014031ef4003001e884006c08052b1004b1c80fa04afb800e608006b90023cc8028080038f2067fc800e080007102ced0803c326548002408022e501d4b0802e083bfb100048c8374482a44001e3c89f0000c,
  0x80234500076c804e5058f8006a2800003080007fc2d525406c8e734c004e0465f0006c080076d002868800e2ce06400be080043f004c20802008208970006a080180a487000b83dfb00004e080082305c364820014eb3400ee5b8b28003e08247c100040480301a525c00720800dd309584880782743a8001e01f81c00c618c79001e62183e40178a6800c00aa22220001da1d38c4002a080037711f828803a080112711fd0c8036c712c80012080003550139c802a080113901faa0804808005570029d080361800cc016a8c9650001c70a17800020802b3f090d1c8022027b100012080018501260c805c2f0edc00a6048468000208046d500619c8094080363b03708c8002022318004c023a60003e35078c02520800c2500a7c081bc08142a900344881c60f3984009871a29c0010080a625000dd48032,
  0x800269046a8880620884b400180ace74006a0804771000a50802608926c000ca2a684003a05a228000c080006b029d6080f00800503026340807a08014e32aca94801c117eac000c03a80c00300e397c00fc05f754007808015d70fb3048542085f62f0000b08054047c18000c27b890002e081467b000834800e01a6d80004126e100036149e44000c20949c006e080238307f45080d0082cd110007b0807808008710bbc808150080079f26676080f00829afd000600804202befc003813caa4006c08000d3080025f01e32d002429f264001c080b94700104480447512dc00400802db501b2648024080019100d9448032a0820000fac51da4014a097c9800200a0ad390000088066080033b24d63480c64cef2000c008078a100f6a080640800e752dc6a880ec080645d00514081740800dd5002998837008002770583c88060080bd950062888002,
  0x3c0c000420808153004c2c80200808df700683c81424bc76800120800f070fde0c800808001cd01250c807608026f5004ea881b8b681d800f408be000098082334b000310803c01e278004e32bbd4001608090170008d080080800d85752780800a0802e3f0388448048090fb4008a5a97c800780801ca30db37881be081326700121480d20359c800248c34b0000a2cb50c000807f90c008e08098b900423080a806582001040808c8900036880240800c2f0055d0801e01dc3c005ed1bd28000206a77400300bc3d4002e0800a99024618805a080649300939c802a0816145000c3080da01fffc005a9b7c08004c694710005a0b828402a8080116f07988c847a1cb62801600844f800060bbf5c002c0800dab40160c80285a2a54009808005d5006ebc804e8f6398002e0800355031d04800607c530006c,
  0xc0b04000c0809c2b008214817c0800f17003ebc853208002c50057308032080136701007c801e0804193000410800c0808a5f00504880120802a650574048016080074b002358800c08031d50037b080080593c0002808029c3003a5080440270880004080229d014220800808032ad072bb0802e0800209273894802c0805209002dac806a08045a3011e08805a0800f0d33d194804808000c18d77dc808a0c49b00098080007105a8c080040593880068111178002808000970f226880e688882c00107d5644006808002c506b81c8046081090d0005d081dc064d180276cbd4cc013008313c3000144815801dbac00c6080010116459080f00801c730018b0800c0800827010678801e0ece540034043e6c007e0812a63000348808c080248504876080640800e7100697880c801cc280030427498002227b3c400487226f4004e143bc8006c0804e9b01c7a0803008004937b5b808060,
  0x8014e708b66c800a0ba7b00038140e4000060800199156134804037e3fc004e5db688003808002810543b8802a08002c515d9fc81f80801ec505f50485fa0800ce50cccb081da0787cc0028117f3c001a8e0178003a080187103f054800c08022b70820448006080085106996080483fd050001404c048006a0804b31000d44804a101200000a04311c001408024a105c824805208006f70053a0801809d2f000360820d01000f54803008001eb00936c802a0be830007a2d8c6c00302fe04c00588fb614000e1fe650001c08000e508001a303f6a9000808001b700d4f8804033d45800263dd23c0034080a3ff00ac5c804e080042700fcd88042082344003c08000ad017e148006080035f037fb0801e0558b400302fd24c0006080f3d700067880480800ffb039918801e0800fbb01f7ac80fec56560030a089d1ef00002480d84922ac003c,
  0x800b930013a0801608811c011a16248000d4080309500fda8804c08001cf019140803c444dc8001e0817267001644803c08058df0002948054906bc4001a080050300e1288184081c04500015080aa05f59400360d747000580806ac90003c081163c52b4045c2d61dc004e08051710014c080780bf6f0000a08556cf0001ec80260800f6b01be90807608003355d4674803c08001cf00a8cc802a6e764800860aa5cc005807760400144a2594005a080462701ce20804c0923dd50000188042676824000617cc58001408035810005f0803c088d4b5000028807c2ca2a0012c4aea8806e0249c88010005f98800320801ca300ae74803a080586f009db0807401fe38000a08344050007ec803603c948005008030a3005b788040d19e980026040c54003008013910559e480161000013818850800239f6dc000a138c18001a,
  0x3b418001e08616c0008080c5db00140c802e1acd00003c03c2b8002ccd12900010080120d19743080aa0800755007b4c80cc08004eb0081d4804c3001d401260809ebf0051c0823003292000460801327018d74821c08018491afab4814c0d56dc00240616840040080937300147c805608040df001c708124080be150019388074080503f0237a08010080091d0f36c080a40aefc8000408756eb0000308008080006502c7e080040883f8003608e8cc00500812f5b0000d4800a01fb1802ac080008308fee080080802dc5050b90808e0800ae50023c4802a08000fb08002c50224a1006e5f60bc002427e78c0012cdd858004c081180d0004808096034f74048c24b1e401da0801a6b001698803008015f70055c88002080013d08005d1018095006052a3bc0006231d280010088bdff00007880020a80c4005a08016690d2b8080ee08011e700a6a480086ecf9c005a,
  0x89b381000018801211d654000808090af000994800a256aa0000608099cd00027c803208001192bbc10806408b06800180800d8100157880060efbec01c8100001f080006545252d006810c99c00540571b400180818ce30005cc80520800c73009d508032080045d00da8c8022050ce8000e0800e3b0392548006083fa4500008080100d75e0000622d1fc001408012af01ccdc80d21114a8001c06cf900866080b0e9003a6480062c0798004c08001370104a0800e08000e30d47dc8040080836f00f24c800208001d373f64080287ca5b0006c37ed68002a768aa4003c0800989038bbc800203cd5800780800b1102484880300800c9536d0588012080b5010008bc801808025310400e4801608017a5093888807e56ce44000c0808231001c2c801e2bb9a8004410f360003a02913c001e0838fcb000090800c020328000c08b43a30000c0800820fe900004,
  0x8046b10022988026080149f0082dc8048089615500001c803c08016db00148480940803229000a1480320800551158b28800410000655144d08018080ae61000480805a2e4ff400ae090d23d00003080140322d800160809ab70089f48134633cf40244080154100c414830c1461cc01560801a4d002ec8802c0df27000060226f4002e0800fa10025f880080adb78000a0828bc50000fc809208007730600a081720cbcc4004e17efe0001a0f0cac0016083106700078080620507f4002a0293d800661ad50c001c080028308003f50152ad001e085e54f0000788068080281f007028805a75d9cc009008011c300368c8034082712100021c80268b50d0000608074fb00029c8028080044526f9dc80c608005ab0ed618805c196fd0025e0a3bec035408f6cc00d2080006108000c50260c9001c080003b080003d06ff91000c08008f90041e8800c08006fd002040801801df70001a1602f4003a,
  0x80ace7002d588036080582d0015c48022082b89d000378807820f178009e0b3e0c005a0801d5302a3c8802a096671d00002c81c0080259f01dde48662c01a300022086c04f00002480360858819000240801208006fd56b0bc80120802467061ae880aec0e1fc00141e31ac009608000539a3f1880122b672c006c32bd1400040801a3f07f3ec804815c8ac0032b2e8b000063de424001e080254f075d78800a08031a902844c809603e7d8006e08061790014b4814a0800e2700624880220800a13ab665480620d2d10000a53e3ec0042047aa8001808001c10346c8803208001cf04ac9c80302535dc0798081f4d5000cec802e080006bb40528802a0dd0340012080060d0eb140805c082823d00017880100804d650194e8800e080ea4300086c802a0811f330002d8805a457814011ead8518002008004430750e880460802cff00066c803c01b1140008080009d27766c808e,
  0x1cecfc00aa0800a8500392880de01fea4044808004ff030e9480f80803eb900bac48088080094d0181a48030081eeef000144801408007ed004c84802ac585b000280811c1700018080080800bb9028cf0800620f1dc00604cd8f4000603bee8002204b27c003c03879c001e0800e571ff3e0804437295800100808bf7000a08801e0802a650ca0ec8096080103d05be9080fc080024b0800511010519000c08029d704f680816e05b79403bc18f0940058b7a4f4002608015410095b080188c1b0000120800ce30288648046bb9bf000301338f0008014ee10002a080afb7005fb482fa0876980114164780006a080df73004a3480060800f1765676080500e3300003c045038002836f2b800021258dc00d008000f103951c802a080006108002592ae1c1003008005153481e0802a080059947733c803e1147d000103ce1f0001e08001c902376c800e,
  0x8022210006d0800a092dcc001a0d0588001e023144003608634910001c0800cc47c680010ccefe8001e0800f6b17dedc800e031e50005809ac80007a080127d30e1c4801c080a76f0002ac8008088a643000064804e033e68002808525310000d8800e08000b30177bc8028080040701c3d4800608010690013e0803809168f7000010808801bc6001b20805ced0024c4816e0802327080660818a12b70c002608cbc0019808b009300005083960a700c00220f7b60001ed88c4c00601e72fc000c022a4c0018499c2c00320829a3d000148805e659bd4002401d73c004e080077929e428804e97a7840008084375f00022c8024080010f0394ac80181b8114002208006f72d17d0802a0455040042194f880036a5fdbc001208002933a5a3880d203966c00de080385f016c98819a02f53c008a080020b08d260800a,
  0x1fae8009208000a32c9ffc8192080158300b5f08016080049d08006f700342d000e091a9f50000388022080e1970013bc807e0810585004c9880240f7e6000600800f4d00e6a0805a08041bd00a6a480780808021010fa4802a080024b0bd43880f2142afc0396637618027c8059a0001813cb10006a3155640036080230b04a490801edbdcd4002a435ae000060b8074004e051648000604cbcc00b07f8d0c001c70e474007a38c7a000186197f0001c1409b8000c01e360000608026f502cb1480500800305048454808202607000c00801aad05c8b0802a08093f700150c806e03d5800010080c197004560800c0800bfb002748803c080045d02871080aa1a2f9400700818cfb000dbc804a08002e30153e885aa0800167080028100cfb5021e08086090018388184222f3000540802b7b008cb8800804260800463e21dc000c08127630008f48032,
  0x2d3d34004e08000d30815b080b805c5e000544cd5c8009c0800133080022306a801003c7db9680054080011b08006230163e1001a08003551cd3bc80880807877000834805408000ad01785c80426067b000121ba2b4003608002b30071a0803c3e4378008c080739f00845080483991c0033a08005090851c480fc42bc64010ac75640000a0833605000594800ccdfdac000e122228002e18000130dadcc801e01de20006e20d42400901569bc037003ccb4001a7de970001e64b19400a2b213b0002e089c1c008c080289f09b9fc805e0800d4f1ccfe081dc0806c550049d88022080a39700072c800808016af11231c803c1850ec00460800529026bb0808c0801d4b033ba880961170c4006602018000fa084736b000054808c201904001208008690174d080b8080017b040f20807408012b90cb72880120800e8f01c16c800a0804e670048c08024,
  0x800d2d00475480dc3c128400207428dc0006025fd801320c91b25000004811408001a300e45c8120133e9401bc033b5c0030084a7fb00006480340800abd00239480b40c6d14003c0be94400121047a80030063168003c081454500015080600800a8b002310808a04d7b40066464e5000aa1371640202180000b448308803c08004b1003120800c080013301cea8803608003a900563480f608042230022b0806c080160f00c9d8800e080060d56f6b48066081d95300115080766d1dcc002a0808d79007110801408001b708003d700e8290024291d00004e02dff400a227b320033608581cb00007481ce0800cfb00f1d8805808861010000a880260929b4001e085c65f0000a0800408001a5012348806008005cf0ccdf8800c08107fb000300800808000e5065450800a08a722b00003c8078080061100e66480260800e1710ce2080a20801387253834806603c65000962bd7bc003c,
  0x2fbc4004c08029a70309e4800e0d7408002808029050006a8808a09a204500000c80749cc284002410ea0c000a22d880002c082600f0007d8803c0a375b100001080180800757023480808201a7cc02820800d87001ed881dc4c52c0003c31ba78003454cf600048503190000e0800aab0095b4814e0874f80074189170000c0801b050c0d28801804893800b8080009d29bc6881b2080159105c7bc80a81eab7c000402073c001a08007d30906c8805404c3a00058080927d008a308006080b9b700825c800237c3a00082080009d3ff8f4806805d2540054080010f080030500d1fd00640e6ebc029a0f9048004e080002b0800071229b0d0006545b800014080059f06aa388010080043f0078188030080195b000f488066081619b000c5480f8081764b000dcc81e608005bf15a7f080f6080c51b001594800608000f108002c50593f900d005c3e8000c1093200032,
  0x8000b501d00080220550a400600823b9300045c807a0811227002be8800c08006d90042d0802a140e8400422a1f48002a080222b00fd6c800a0802329008cd080080f7ee00018080025f0100d0801c03a878021e0800f6b00223486ea212548006a0800d4f510dec80120800acf007a1080140cdc180036080334102857c800a08004093e69b88014080079d0066208058450330004e0800e1d3ef8d48024080033510e9b48006080161b0182408030025c200014082568002a0821deb000eec800408000c5080075701a04d00360800dab14c01080540800827009eb88050080aefd0008f88012074464000a080010d080023b01b7b100723176c4001e48ea30003008016f902367083302dd710045808003057245208040080067f0070e081e811bff0000612653c000a080ba61000150801a0800e5d1b57f4803a08b3b9f0000a88006afdde4005c082ea390002bc80226b22c000085fbe10002a,
  0x80a83b0048b480140802bf901db1c803610a168009c0828d8f0003b080283749a002b8080013708ff1080360f4f2c005408262c10002dc804453488c000a080044300960080082faaf000cc176b4800a008740f5000138809e0801ad50036c48168a130ec02e26b76f800de01bdb4000c0c63d4001e35099800a00807ef700ea18806cc72720000cb89938001a0838c2700011c80a604e19800721b4bb40048080049315f32480720800b1b910530809e080b6590064e4808429fffc002e080653f0004b080960e5e84024c025d9401b00586ec001808006f10780248026029e30006c08007370ad4588054168010020e54036c01380800da36c6d8c80420256e0005c0c5a08005a10462c0070086756d000024805a0800175080031d00e8e100240800125473778803c36f9600006576894004409140d700001c8006,
  0x801d9502c2c880382b676800641ef96000505fb7c0038e086a9c019403422c000408005c900d644800e749c98000a057fb4001e08011690b101880028c4b24005a0c8390022c01ab0800aa0800e57082d5c809a01e93000180800655093fc080c2038654004c0802d3b052be48050080098505359c807008001c900ea9c802c0807c19011dd4800a08002930800683009a09000ea2b09c0052020b9801740800e17025f508002080560b030bb4800608066d100050080160c371400060989580074183be000181b4550000c08002ab288e0880960373fc031008024670194f4805a08010fd0a0ea880f00dc608044a055d7c00060802ee7000c48803208006bb007d0c800a080cbd50082e0808c0800de732a8a8801e47438c00420806b27006cb8800a2dc12c0008081a4e30000a480b40802f6f0010248064044f0400141022240088,
  0x47ba60010008037070184208158637df000040202c8001e0c2244001420edcc0066080009708000b5019ca9023a0632cc03780371d4001002694c007408017e1005f8c81367315e0001225c9a4001e0d3380000608012bf00a404800e0805419001b388004080247f02943080300816a9f002490803208003051c8acc813e046e5002b80800755042160800403175800d8080280d007cc8804a0833dc300012480281b0f3c005a03add0000e08107a50014bc80ac0805dc10006e480ea056f58000e07fdd40016174cc000420d2ec4002601acf00006080014b080083f00fc7d00100f6edc004405235400d217a7e8003405e29000300800053279210807e0edc5400c608266e3000288817008003ad08003df00cd79003c0804d9b002530804608007b5025a1c8020080072705d7348016080aaab001b78801408007d3006fd0802802dd8000b4,
  0x8008c3d4c6b480c008268d30000ac81de0814b330002d081040801ecb003688804e4c55d40024061e5c000608bb280106080098f003324800c08000611e38dc807e0809ebd001068802a040d340012dab560007208003a100600c803c02748c009608549550001988014050cf000460a5765d00000c818c080cfc5000c6c809e1388b000f4087a3c500004881b037f33800120803bb90147cc8042080095900f7e0803803a210003cc764a80036031fb40006080af4f0013008030088643d0000208048af7b9000a05f51d0007e2bed14014c0805c29000364832808025730107348026019f60006009ee60006a1c17cc003e080349d00ccd081840802e79001068804a020da4016c086382f00014480320800107139da8808205852400201e79f4000a08003b31cf3e0804e5128740020081dda10019b480045cca0c00240884a9700003c804a,
  0x800a49ad7aa4804a08018d700638083180816589000f5080a8184100003408014750311288012392ff4002a71dea000020afffc0048080010d00fc4c831220cc680028080139d0046c88018080040f1d470880060de15c000c17c1e40096080044f13411880d8080011905e008802407cda0009e95929c001e080e09f00095880a6082fbd300018c801408044bd0019fc801e0800c730012c880104172b800ea08007bb069264803808036af07630c8022080092320b650801831d8e0011608007450dd3748148080022d0097d480f0080061f008b14820c2013bc00a83440a400040258cc001e0a7478006008066730003488054037890003c08002cf2b78688044080e3c9006e908034080422902779880060803e6500812480265b35d000040809eb300565880080b4d480064100001f417210804a72d514004208003e5080db8801208000ef094fc48246080208909990882ee,
  0x564cd80026080bcab00050c80062d4370000a0af1340020080224b00f3ac804e08074dd0018a0806a2da29c00380c605c000c084716100007c804c08038d500a6bc81dc08005d1a65f74821c080076d5426148006231e50004603cd5c0002080082700dc608012080f60b005e24805208013df0015a8802a08a60670000548042080049d014640838603c66401b6080202701641880160831ab900063c803008000a353226c80200802861000f5c805808054f7000ec480203b4b6c01060800161016500800627423c00260a0665d00000880043efca0003c08000832ad728805c793c1000640800eb7003be8802608013670bc8fc803a5d1c6801560f2afc016808008410022d48030080532300092480320805f7b0089a8805a0328fc00303e3eac000609c245d00000880cc0824e110000b082f408074a70051e8805e083526100044480180806553007e8480020803c89000f08803a3ace0c0048,
  0x494ac40034024d74006e08002776cc3e8804805d3f80016080582b004a94801808d68400420800bc3268f38800e01a714002a44b448000c08168d90006b0804601dbd400320801d950f11c0801e9ba07c004e08003010070a880040724e0001438e4680076099bfc100002482e40972f4900001c80060800407d6a368802a08032350785b48018474cf4001843f9dc0010573bdc0006082ce4500007880902ba1180092d116a4003a2255a0003e069e24000a1aed7000440c0e78016c0801d3f08d6f082e205fab400180800fa700f2ac80bc0800185080037300f125003467f4ac002408019a30ab48c8050080088301474481f6b6cb38004208000e305154c805c3e321c000a080009503b448804a1317640096174998003008b76130000888168a244a8000c01ff70002812bee0001a080086900599c8022,
  0x807c37000790804c0808b0d00040882fc0800e3b24452083d208001cd029a7c807c344d6c001804fee4003c080385f00177c800e0800a9904cd0080422105cc002e1996e000c81c2250007ecbfee400040804c6700384c800608006fb226c80800c547ff8001ea213d4006c750bac000c3d404c0102080066512c5288036080035502634c8012467b0800380649180006086a9f700010c801e080cdf7000130800408005270045a8801e080063d0ff3e480cc09a7ac000c0815c7d00018c80060d7190002c065848003605a374001608003e525f8008066080f925000444800c08001bb00cda4803c049c2c0126080018d01ccf881ec04f3800036080007108002570b78c5029aa5e6a005520f85ec003e08090430020c080180f48500018080891b0048e0801632079c001a080345700550080548449e80006080039744794c802a08021af0990c88006,
  0x27ef402040dc95c01ec10917c044402c5a400840a6179900000c800ed81e9800060825a470000a4801803cb8c002a08000c501db78800c0800ab50031308058080243d00276080c65bbad4008c0729c4002a08016e10050c8800a0806421016224802c093dd7700001c80060d95d00058080085d5b50c08018082e1bd00039080381c55e000cc08000ad3a4d8880120e7bbc00480e7f4400e8080042502f4fc8038080153d17e1848138039c2c02c40800107360614810e080c7ff00938082020bd1bc001e0800757092ac0803629712c003608fa5cb00004880122433e4001277bf20007808001cf046950800c08002230126d8802001d6f80048022418004e3ee3b402560801877036600805008004273f32208012cf5d04002213b798001208004fd005514801e08011f50035e88048065268003808022250ab8f88042080091d0054d48012,
  0x216a3c013608017e9110928814a080214f000ffc800802902c00a8084d94002ebd51d8002c08054910033b0825802e700008202244c002a08000471515a8800c092010007e08053ef0028a480060801e2f000f48809c048f3000a85e3e0001be080c011001214801008b899f0000b4805c019ea40060080016718f6d4804808018d100143c800c073d9c0016035418027e08659db0000c484b60800ddb00b2d0c0421f94a4002402416c0018080cbd100106c803a08001f3158f408006cfe37c005a080cc230001808042080259d0038648036080156b034590809008002413aa5b080c008f60b900003080740c97480028639c78002c08019b5093460800603334c00220422100006235a6400020800133080085f00da01001c0841a2b000168800802fac800ac080006b87b9a0805405fe980038b02048004608006a3492dd4808608027370081d08076,
  0x187434009615bf700024083c7bb0004988038080013305679880120e4164000a08007c30046e080500846f75000080801e08000f108004cf0140ed00244b4d8c00182bcb9400360803acd0010a0800c080389900396880360823b15000a5483f40858a270001a480aa0800e6b1214208004084cbf700004880240289b00050080028d550cd080045c30b8001408ab4d5000080801802dfb0009a080085d0104ac806e080281f04dfc0803aafff8c02300804135002a94800c080089f0815b48006d9dd8800823286a4018008016392cd27c810402bfdc001e08053ff003a00801606e39400307698e4001408029d70051ac802a0808ec70053788046ab57e4000e12277000060d19bc00541bb95c01ce0801e0b01cc008064022038004808001610800223070579007e01a844009c056b14002c4bb6cc001602283000c603bd24003e0800f250027388192,
  0x8004b1284f78800a080187d004d34800801f61c0012080071f8784708042070a8c003008017410033c4802e0823ccf0007b0800c08049d30160f8802c0cdc0000a8cbb090002a08002a10721ac800408035bf026a3c80020cf350005a080e0d5000d8480544c303400180814c110000c4801e501278000c080003b0b5f908054643888008210245c0014059a14000472ce7c000e0800acf1a15c880ba0800d210ea70c811e080730d0008b88350080535d005728802a080314b010ffc8010080682d000564803e08010f300e4b88006082aaed00012480240f19c4001e0806c7700153880040800f070019e08014080201b00134880f408003f50310508032088e979000034801008038e101d00481a406eebc000e067088004608002dddb51fc804e08000650800407067981006210820c000a025158005c0802135003430818a0389ac01d40eee3c0042081e67d0018f080ae080021d0114e4818c,
  0x9160a0004c03694800960668dc0026080959b001f70800a08001e70bac6c8024577d34005a08003d707fd40804e0a3ee0d00000c803850a8a4006a0800eed013da0802c080e54b000478800a0801ba700fc3c808c08016d30022b4806a082fda30000d88008852958001c0800b29535d40819a0800fbb00196480dc6e4ccc00263597f8003c14b370007c0240780138080bc8f0014b8822408001a308002dd00c6e1009c080d55f00149880ae447e6c006a2d247800b002a818009cd21720002a08109630003c4802808017b3039714800608001af0126f08036a7d90c004e080007f01df88817408000e91212c0807e095ad6b00000c80360800f0d001968802a080197917fea48006082666b000078801e08004b10150cc8002080fe93005f988042080d5c10001c480060804b130215d88040196b78000208000c708001eb023d35003c1e7904005e304050035a080312d0023948486083310005c,
  0x802ce301e90c8042027960000c08383800480808db500085881020804f6d00038485580800a812f83ec802c08013af004c6c8082080013d3dd2988008195b68000c0804705008380801e08c484100001c804222d240002e0800ce591deec80aa082aca3000710802808000a7080022d01fd4100143874b800043a4e50008c0f0158016017d2e800140810e1f002710802a08052eb0275b48088241c4400c2080141b0f234880120801c3d07464480520803f8b005160817008156bb000a00800a08001b14e483c800c0230ac001201a310001e080d103003f0c80440800125b2c1fc815a082e92100013880801b11c8000c074020007802365001e6080843b0023b4824608006f19d6468803408096a700d710803c08153e3000a0880540802185000c90825a04199c002a080018d08f3c88006090f4f300004c800a10aad8001e08010af001fd480066b0be0002408002e3006c48801e080b03f000dd480fe,
  0x80019108001f30d0ef10068080082918dae084aa0804b0b0096ec80e20fb2f8003c08000830215d0801852f7a0005a0802f81000d44800c0800e8f0b7594801a265520006408002f508003f100502900e422149001aa0a857c005608002657b9a308048080c2ff000ec0803a0800f5b006b1c8032087a327000028801208041ef0004fc806a2225d00008272ba000ca6ce73c008c0800e21001564809405e6a4003006a464000e04adb004e0080917b0013f08060080022d0178f08010080036daf293080e408007730443e880620801efd00170c80c64d3908001808005a701aeb8800a083589d00054c803202fb900016080c7e100144c806010000495b1e2c805a08000bf02de10807a08159ad00232c8070182b5c008608e070005208002dd9b51048176080267b0023e0801e14b2bc005808c04ff000084802604e0e8004008008f501e1388024080065502d5a080020c79de500000480be080079f017760801e,
  0x8008150bfeb080500800a1f5e7b908114080328d00066882dc3427d003780800097030d4080220800301016fa4801e080413501c1408026080038f006afc801096ee74003608011a71434d880ec0803d7b02f39080040800191263208806e02fee4004608009a31b4aa0805654debc001019ec9c0030080070987ae3c8020056254003608044fb003608802e0965a7f00000c80381fff54016006762c006608005110800989003271001213c1640188080017f080025902f4c500609a1d5c00be6de48002ba08016b52e16ec8316043920004221696c0050080a0330004ac804e0800067b6f56080a00870f7900006080b008000b3038c80807208dc2c002a082132b000148801c080234506c9f0800c0800469003ac8801e106e24003c17e674006c081bb9f000dec80f20800305098218802e0890a690000b4803008004c7256104801a08019ed03b70880300801609081fe8800c0edd60003001a8c000e8,
  0x806c6500ff8c802803ec4c000c080ce7b008634802a0800ceb06f0788140cc2e58001c24999000024a4c34005e032010005008030d10007108018401260009c08025f700b6c8806a09c95a900000c80c6033f7800800800f7f052e6881e4080015b921600808c08005fb021088806a09decc003e080c5510009c8810e0b249c00100821c2b0004bc800c0311dc00120800ce5001aa080240801efd0258d8809c080001f35fca082f6088ef4004208009ef0ea770803c0b89d800b204308c006e0cea9800e4080a58500299081061180a40056089eb1b000088814206cda40098080b99300202c80120800c89013f6080280806b2d001b30800c080120d1f91e88014080083f702170802e08000df10d0f48006080015d0285a880540800161035b808066080778101352480de1e99a8002a024b04006e06ea98008a22e9ac004201ceb00018074b0000e8,
  0x80096b0c3948803e080b08d000be480105fa83400120800eef0010c8802a080029507eb1c803208003376efd2080461733c40050080608500042480460800d795edf58806205b744004008005bf0061748006dd00e8001808005170278b88024409920007808607df0000308048081c9c90001e08020063860002a2e3fac00e4080065300406c8058080017b0ac0bc80140801cf3002ef4804e080283d058090802a08000c7055a1480f432f7b40416226f28010608d370500002482e21d37d800780d4d78003248a9f400120810e1d0006a0801e2df574004608000f1b476f880140a6ddc1000010800c08518c50000c88030164438000a0800599002d24801e0800907037548805401ddc0002a01dacc000e08151db000a10800622246c008a0ae730000a0803f3d0055a480d2034de8002008013ff18fec880c6081002d000ac4810e3bfa7001f089bb3001a6,
  0x80036d00451880120813b95001be4802057d13c0094080005908001bb12fbc5000216a7b800600802abb000628802a09c7daf00001480a20801ce10015108084080855d002e488166080080f0235a480240800277008e1480c208003df02a3708012080116f429b548004080014b029e2c81da08002c5109ad083621b771401540ea33c01fe0800f070460f8800e080205f001294800608003cb24bf60808a048b54003a16ea68001e0804c330014648020791fd4007608000df02f0d0808c0808ac1003ae8800a033dec000c080010f01457480260801ec10017208012089745d00003480040800e1700135c80301000011230d0cc03e2b81b800125c56fc00902300d4006a08001a5237a8080c2080387d00185c80a808065f30040f480a2080064d002458825e0808b570012ac811208000f101cc98808c08077f3001150809a080107903c714802a41dc78021e08017631be95c83300452e4002a084c3930001b8804008033470037388030,
  0x91fe7f000014805a02d8c0001c080c31300040880180800151119e68807e08003290090b480540800c830015fc803c13b33c001e03ee80000608000a3080069d019375002c08d429d00001c80520b77f8005609accc010226eb380036082af950000a48034081098b0008dc827c087f09d00003c82a80800b9303a1248052080023b27ecb8804808020c504ac5880b4164250003630acbc000208000a30429a0808a0803e57008cec80540800e5d00dec481900806d930002c480c602c9e8003c11904000087045300036027f1c001e246748004c0805cf900051080420815f2300213c8024080402b02a8dc802608043eb019ee8805a0b51d40042080107908d6e0801e08015650e0e1c801e07e3580096035224007808012cd00a814841829a53402400345240020d27e04005a080156700d68880644398600018ab3ed0001a08000bf080014b13f0c500460834f0000c,
  0x3464740076090627d0000488080081040b003a488046080229102619c802a08006fd947ad8800608507a700011480020be8e8001225f99c02d001fad4035408002e30085fc801808a154004c04581c006e59f9480216169204004002ddec0006022c2001042228c800221142640072080264b00603080060a0c6e700000c802409aee40006080027702e77080542927b8000650bd4c00121baa8800600800c7301fa8880080806c910089d8801c724a7000f003f930005408003c700ee38801e13a634010a0816d7500084880ee06c7a4002a080d65d00610880020a336c003a0801e4f00a9b0801408001370800259027e9900640bb08000680800dfd0489d0801c0800223034ab88092080152506181c83ee23350800a808001010432788020080178d013d6880a8061d9801020800dd3001a2c817a080041b16ea60814a080132d0bf6d4800c,
  0x3cbc4c005a08092830050d0802cb75288005a0d61fc00101e753c00061ab008001208012b306abb4802c080ab4d000ee4801e0840d270000e0803c1a027800464ee004001433aafc00880f8f64001a0813f19001330800a080040702d4d480380286f4001ecef090002a0353bc001208980bd000028811208014e3004884805a08004bd0523e081a4ac37e8001a080777100107c86ac080008306771c8014068a040006081352f002048807c08016f900a0208014065a2800700802cad016f08800c0800fbb00600080442542e8002808000d31fc638805a3aad54000e29ea08000625ad6400460f92400080381dc0000a11909400020819a270000c8802a080a6ff001bc48012316910008203c5640068081e85900079c8006080be8d000190800c06c3e8001208f47fb000014806656f288003a2051340068,
  0x800b230acb2480021c1c18001e08004c1064fdc807c08001e7064dc4821802ef04002a0800301138dd0802e08021f10050c4802a378840000208061c7004904802e02b9e0002a09352cb00003c800e28e6d0001c3c9348007404f490002205043c003805e2d4004802c2040064080005334cefc80447604fc0070080009707d33480120dc6980084283c5000540b6b08009c0703500126292d64019808756f100005481ce08012b5019cc883e4080026518e6108002080c7070023ec81720800d550121988032a588dc001618f618001ab3360c00180211f40060839654005e08077cf000738802c08001c9018940803c08003fd3462688066080bd5f001c84802a08d758007ebf44f40006080663b0007a080282e7730002c177c98005e080ae4f000aec800808013ff211f9c808a01aca800187db4f80052,
  0x304a8800860803b3900254c8042087e0df000058800a08088a50020ac81b0081d30b000a14800801a1ac007e080624100243880300800a9300fb98806018b45800040ae840008409e55d9000018808001cb2800b4027b9001b4080009708005cb026ec902be0801f9700d85480200803991005d64801208078830004d880182e9be80024129a300004037f380018080052902b1b88074510e9000b2080018d1b5e74802a0801e89085038810a0803d970148ac809a0806539000930804a080671300bdf480600a13540028100001f324c9c820c0c6171d00000480d80438ac0012080c06d0015a0800a04d334002a33235800443abfd0000a0823917001254800605dbd0001a0804ce10004f48076080a4930016b080080812ae7000be081304dfc40019a080170900118c830c0807dbf005554800412a08c00d2080033b1749a88024080001f850c80805a02fe44007410000353454cc801c,
  0x3fce08004208066610014b480040802cef001a4c8042080016100f25880ea210744001a081406f0002308408080156509d060820e5c4f2400060846bb500004880a409073000520801e8f03e6ac806c06f36c0042084a797000210801e0800ac101121480548a2e8c005a0800fb3002a1880240a4c10001a1027b4005a024c98000c1433b0003008002e30052308034267588000808044c9006dd880460827cd30003fc800818325c000c08005d50443a4801e1d3468002a080017b01ffac8034a9467c003608015bb002160802401e2b800a41006f0000c0809085004948803a0804f8100321c813208023510586e080540805b010033d8802008000c70d8428865e08004cfa40de48008593cfc000a01d92800360ab111d00000c805c216be4001c0800f670c3f548012407ce800260801ff300140c80ca01d808005c0800089218f00802e080064d00c9b48096,
  0x800b65001798814e08007c9bb1f7c802c08014a122defc803c1a3dc4001608028f70005a080260808e1f000584801808029a702ba8c8082105ba0003c080044f009048804808078fb015378810e080063d026e8c800e080246b05dbe0804008051a101a52080260801dd70ccf4c800c172f240042080543700504880520c4a04003e771788001e08015c5000e2c8084585de402ec09513bb00000c800c08005935adf2c80420801511006ea0808c0801aad03aa4880d6080006708000a702bbb501b20802905000bf8820a23003c000a08007eb0040b0804401fbb8008e1a1774002a1c0d28006011d2e800020819bb500058c800ab41680003021efa000a408fb4d3000038801e77be2c0058080012508005cb00e7cd007a08003fb691178801603e8bc005610000175c6b6080be080133734e39c8062667fa000180800cb9383bd08052080062300fcfc80920805ffb004ad8800a080071f00639c807208d5d00014,
  0x1eb700062085d2c010c080bf9300048c807acefe00000c08001f367f208801008003a9017bf880380806c05003ad880120813af3002834803a3681c0008402e1e800a8080006106fe2881400803a870145288064080062b013ce0802c080aea700096880120292e4003a04a01000f2080a30100371c801e091aacf00001080160825c2b000714809008009d9001c7480660800df3071d1880300801537002fb880b050310800e408001250e9050801008004490118b0800c0800ffd180c1880440804cf3036c1080de0807a1100071c82fa13de0001b00808699000560802208e1c4000e08018b30a4a40804c1fcc38000c08004a9166e30801e0800ce50017ac80265a4078005208009550065f4803c01b95400540800337aa23a4804208010fd0030c080627b6a04000a0f90a800182838d8004240703400600813a81001974800e082388001e3b4f6400f40698c4027e,
  0x80018d0cf6c0800e04e10c000a08116bf00045080a42e553800160ba2ac01560811eab0006f0810e19a214003844d7c400c07b7334000c080076d0aec4c803c026c0c0006082957f000068805208049df000e4c8018085a655000054803640a65801109589180028081e04d0001688012081d33b00014480240800277016d34800e06a2d0010008b02bd0000908126260574027812a534004e08003010cdaa880fc080022300dac081f8080121f00e770806401f03800182a6198006608007cd11a06c800823735c003c0ca804002e08000492dd6f880e0036d18011a08044ad00d73c800c030fa40046113e50005659d08c00340803259004e0c80660800a7500525080320803d79000d3c80960817d890003a0801608008ef276c84804e08009251bd03880ba197d8400d40800fe9002f6c81840801d5d0372fc802a080010151c660803008014990012008018,
  0x80079dcac12080640800e274759688020080359b0345f8832408003a11253b081a80801afb00c78080380862495000070808808021e9001e0080020ddf24002e05496000180808c6f001a1080140800b57003e98802408005ab792d0080a60800425080045500816d0092080006d1d53d082ac08305ef0003b880f401fc5000b4d0f3f8005425e840006cbb11d800020801499000e0c801c1cc71c00502a57c400e86bd1740110065fec003012b014001ccda064005a3840f000c62594c40222080564d001080800806fd700012634cb40012a9d1b800340801a9305c1c0806208002d708003a900a15d002e080001708002b320f2210038080068521fbb080d6083fb9300057c81c2082f29f0009008008133190001e120bb4003a0800047239c4082be0802fcf000e0480080800359094084802808007c30d67f4801e0dd478004a08011050090dc803608a80800366811ac03be,
  0x80002b0800049c6de3d00b608018f508c0e081c0080003b080017f23bc210044a939d8035e080069d122c94810208017d5008178805a0800e3b006984800e08001671652a88016813024009074b5cc00480526d400c6080028d0800301008461000601ed44003201b23000362b538c000a0800083080009d4a1ed10018062f40006290f5ec002a08010931a3288808232181c005008004cf00e234802403ce3c00be0801a7b000cc0806807f270009408014b10062e8806e1b7de40058080756b006bf480ce125260003008023ad02264080ac046b78000808001bb0168b8824a52e08405180a5a7c000614c6a80004076b00007e026c04007a029630000a02ed4c0012817f98001808008ef006c7880120800e5d00137480da0800a933d0cd0804816c4c0001608024dd00b9348080080092b3cb39c805a052ee0001604341c01020800013210cf08008,
  0x402534002c33922c026e0339c0022e080572301a72480b48a279c0042080153d0020b8807a299f3c000c080276d00fa54802457274400060b91f8001e0cc208b000004805e04bc6000b608061b501624c835e080014b0174d881102c5eb8002e0360240008080036d054214801008026650008f4802cc6d4fc000c5294b400520804087008bc88026080127d002684807614868000780804261031350807a0800709091c94812008d7afb00001c826808027c100063c804a080364d00045880c4bed850007e3b5614000808009f5017384804c092838f000024801808017a5163f4480e609691f9000010811408031090008d8810008007b500c4688044080004f080013306d3a14046080023b029b74800e088887f000068803408004c70033308012080013d039b7c800601a760002c081313b00023880780838a8000a0801085001614810a4cacf00024080151f06c628801208005ab2fdafc801c,
  0x24664004c080038f00dee4800208f7d0001008003f19a4490803808016b527d88080060806ac9004a9c8030080eb090011a48034080003b080011bd3f7ad002c2a7aa4002808013f90029ac80f0080148d0e61b4807e0805315005b68811c608bd0034c0800cf1002e38800e0809b9f0036bc80340e916c00060801327002c88803250071c0046080039741935880680549880012064acc00420802795049d608078081cf2b000c70803608025cd000eb480a8080136900b8c484080802c230aac84802a01c3f0005e3c612c004844019c0048715dac00029f24b0000496e3b800320804fbb00158c807008059e3025d6480540800ad9002cf4806808010f1155894802e08003ad025b90800605283c000c080061f03bbd4806e080011908002ab00da91000c0802335000d888010373548002a025e3c00620800025a22b0080e834c5f0022808004d5967b608012444234001a080224b094bc8800a,
  0xa4d3ec00340802c1704223480121db2c00006087414d0000cc8026027bf8000613abac0004081714d00096c800203a97000280806bbf000300801802511000a208001010322bc8084080529d02105480302587bc00b4080244d0a72ec801808015411a178c801208006170af608807e080028d1c7afc800c08000b310737c817608053fb0069b8853835e0f8000e080096b00c53c80240801c0902146c803408004ff00a2cc8026080069d017660803a0829e8b0000848002080016700f2f88016080279b048c848014086249b00002c81420802b13006390800608ab88f00003c807808000950288fc803608009f700c52880240929a0000e08018eb02a22c8094082021b00072c80b00800c6100f4e4808808a7a4003228119801c65bdafc00c00812509000384830608046d30026d080800800c11005e7080c630d84c003ccc5aec0052080094d01a598803808009070d0ca8804210eeb40046144c48006e,
  0x16f968006c11c160005c0e792800523570cc001e14bff8000608012531d430c801e971a00002c05dcf80262c4b69c006c0935a7500003c8018092f99b00000c80963003300044640ce8003a080007108001eb035215068404a1840036080042d024e4080480800101080042700ddd1005612fdf400120801c81016a60800608001a500ce3c8064080092500858c8044021014003c3b18240048cc611c00060804ee900041080340247c80026053a5c0082080275f027d0880680801a03042e0880a8149108000c087f289000080812a080023b033d2c800c080711500366c805a0804eb303bd6080420836fc10001a48098084f3b10000d483a808365c036c0fee3c006c084adc001c08001675bc0d4803c08008596086dc80020a8f68003408058550005d0801e23079c00060800fa7593e68801e080006b16b87c806e2c44d0004808002e3807ee081aa,
  0x801ba709f56c805e5be9f000e4080a4630010688050a8428802d0080397900c5a881b0b5f3180070030c48001a080022d018b8c805809de84002c080098f00f41c805a0805a85007958802e08009f70ab2dc802a080002f080032b057fa9001e3d110c0066080019108003290413a1015008006fb01f14080a4081ee1d000928804801ca3800f408034f1085800800608c634002c2daa2c001604da3000a8033d20003e08002cf01f75c801605740800380813b290000b880cc68f3f00024090180d000038802e0800737153d2c80421a0ec8003e01fd3c06f00b60ec00d808000fb00e97480240800a8b096c1c8022c3e070008c0800a93022208803a080664d000324800c9261e4003c08013431a78c4801aa3e9e0001c5bd028000207de24000a08001a3145b90801801c86000120803577008f7c805608016cf004db080280c63c000660800773007134801e,
  0x95c49700001c80060800b9b002888800464ac7000426d69d4006c08006df005e5c80203c59140006b05ec8001e080c347000fdc800cb31c64008a0803f59008f20804009b8e0003608090fd00465c80aa08000c5022fa083340800083080028d04ca5903f8080b8f70003f8809a06abfc002a080075500e100801808001c18573d080b40b5698002682999400240c4d44006a080299b091800800834d0b0007801ab00003c0805bc90059a8801c08002390249f0800807da40004c080a543000798801a081c05d00015480a80efe3c00ac0801ce10013ec800808cc99700001c802208006f10115688084080066502aed08012080035f019be4808a491268006c080050b00fba0821808021fb00bd70806c0d95380160a3537800800b54d800641a7ff0003c08018b9077838818e0802e0d00062c80a0080044f003d2c80440642a4003608004810049b880640800e71028d40801a,
  0x40ad0001e0803f7d00063c80300800a7b07ec84800840a8b40036412258001c081387d0032a080020801a2f0cb1a4804808507110000448010080002917891480d407258c0406180001118dcf8807e08000c708000d3049a4d005608000e501a4b08042a8ef44014e08002811a8ef0809e3dccfc00520800fbb024150806e08001b7077534810008000bf23ff6480801edb44009c083d7ff000574803005cf74000a080fd7b0007688096090804000c08137e300063c8018087607300014480320c02300006081ad49000e148006086dbb300002880b245393c001ab47a00019809d227300001080101c5b700066142404002a080062f0061b086fc080038f0537788030081eebd0003d8808608029ed000b4480ac0810a0f00068480720801fff006570802a515e14003e7c3d2000061771ac001e080e25b003d58801808f9d8003a089f3370000b480c6025128000627585c002c,
  0x80008908000b5c50f29000c3a23c00062674a640006080eacb0009708028088c02900012080260c2c6c003a08001670cc7e0800e08026dd0060ac8012080f001000da08076071034003c01b1d4001e100008319f500805c08031ff0004a8802e1a1b1c02c00b49dc0204183cd400faa8f9f00020080029500bf90807608013690a5444800e0809a75000dd8801e0c3254007e08000df6d1530807008000970489908020031cf001b004e290002415a298001e080366b036bb480660ce1a0003408003f100850880060807853001284806e675c500058229320002a0b96f400660800277080042701bf0100a8080017b02fdf0811a0802cb702c9dc803808050ed00a48480400801ac9000e7c81e60800ae705ea40832008965cf0000808112b4d3740008080051701174c80940801f0d001b3c80029178a0001e04e50c004033e7b400fe04bc8800106512e8006c,
  0x8003ad15a82480a40573ac005a039d3000060805e1b02984c800a10563000146b7f38005203ab0c00e408005772075c4802008006a300308c80461dc1f0002608004492fce8480a008070f90146f48120080165504089c85360801cf3000868806c08092710008c080180467f00006033dc400a80800c250309048010072324002c042424007e8cb1c00172817bfc006e08001cd1be300803003dee0000a07ac34008408002d74c305c807208008f9009c60800c0800107124ff880180802e5b003918800e5226bc000c0804ecd001b4480480804c5703ad9c802e5f506805dc0b2f8001380801e8900fe10801456fb58000c33481000a808000a308ae80803a02a48c002a08000e3013038800252039c000c296a04005e8227e00278027830000a3100740026101510001808dab91000020807801ccd0004c,
  0x267fe4001a085b24f00008080066c63dc008a10009490132a080240b3052f00000880102929c8003807163800c6b85c4c009a2aade800020805a67001d0c801c0898a40398082946700087482c402597c00ae08013f90a13c88010047fb8000c05bbc0007e2e9554003e080115f00b7e88078080032b004df8802201a54400360805f6500a068800ca2b430002a24f03c00c008024c507cfbc801e080026936ea00803c080a4b90007c8802c0800a850092f0800ad1e17c002c081cc0d0001ac802e08003b9232ed880867a08ac01e608006a100a010800408057070005e887bc0856e07000090801208001df1850c4801e08004c703edf080141c40a80018080266f02b618807208027e301abcc800a0814a2b003060800e01dd7c006a0d76d0000c314e08000c121440007e214c8c0048080001712c30c802608030850115288088111df80006,
  0xfe3f000160800b890134dc801e081736f0000d88024080001f080043f10eb4100445fd7480024081458d001c108040080008b080024b04c5f1002008012b90052d0804604958400ea58455000540802531000f18803c080079d62925080600800eb70fb07080f801c18003f008042b50073a081ec0ffad8028208006f73aac2c806a08001eb080036d0078f1000e081e97f0007b480040800e4b000f9c806608000290800071ca9e01007a08035410022fc801208014a1002648805e080021d08007cf0086ad00060800aab008ca080620801d7501f9fc8004080788b0020f4801a01b460004006ada000200dc360001e08007090058c4805e380b98006008000d3a8fd38801e1543ec00440381140082080003b337620805008756c700004081b008299f30002208022026e5c0042080080f005178805a0800e0900375c81f88cc69400de046758006c2aa6e000143dce9800340782d0008008016d300121080161a59140138,
  0x80a6cf00a080802c08013570412e88222080d88f0017e4860021bbb4005e08004eb0060488006086ce590000b4800e09f80000045d8a78000c08008ef0311a080a208037ab00108c8002341b2800041b42f0001e08005a72ea85c816a081ffcf000c80806c10d13800660be7e4009a039258002686d9ec0006080077300329080040801c2d00dff880060811b210001d4802004af9c000a08028bd0016088048082faef0004088006026ab40050080010f1cfa2c803402b1c400321b83200076080037108003c70055bd000c080b821007b0c806e0800f1706f400802809afb0003c080037301add8801e080012501caac83fe2551000138072b90006ac4d48400f852a89402340800905042fc480340807beb0008f4800813b784003411fc9400126eb6e0009c08011c3007cf88098cc71a8005e0db35400144135e4000a0815b690003008008,
  0x1072fc01e0201b44034c7d1fe4015e8797e8002a021ae4001c0800aed059a3c8006085d8030000c080a4080d40f000278805208001d32ecadc800617f868006e0860b2f000064807608000c1d31400802c0801f9d0014d8800c08491d10000b0802e08006f7002f94809e0800b7b003c688010080092b080095f001de90024080067f04e570803c0836895000078802c028e40004e080274d00d60c801202a80000460816fa90005dc82be01d6b8042c02e86001680801d39027150801408270eb0000c8812a080019900ab0c80de0f8c2800260800469004b748004084d0ef0000fc80260824ecf0003e88012080814300bb248006049a08001cc9d6b0000808208e7001180800c0831a9900077880949216c0006e02fddc000c086b0cf00004480100806fa30003cc802c08007515caa4c804e60b73800360886ac005a1992c800d00801ab901f6c88032080d15d00081480c4080015d0104048006,
  0x767c0000a09e81400720803ba5000d38800c080085f0220b0806c0696d800ba080006d020cac80682088bc000c080014b9a01b4804e08005a711a7a080be0a962c000608402f5000138803009a125f000018801e116acc00f212bc7800580c79f8002a0800ed501baa4800e080bd190002688028080392f06cac880060804fbb028284804417fe84004e08004ff00b338803a148f4400480815515000834801e08002a5233a48803c0429000026080417700208c816869043403580801ae301302c81080815e0b000abc811c0adaf402b0080637d00182480140800119085534806c068534002408d6dc00220804bf1006600800653c3c400c20808eaf00197080840800a9901484880040801e010c966080ba080083f005c948032080015d0800265015569001c049290001409c71b5000008800408070c3011e2080620807b2b008084801c172a34000208000c10bf72080640800e9b06853882f6,
  0xaa51c000a091d8800d20800ed160fb0480c606ef2800e43c522000388a0970002808000a303c4e0801a0800e8f012b24800c2d964400100d02cc007e0800481020718828e0326c401c8080149f018e4c80329e25b80072080682d00055c80720ddda0001e080235900185c80246d606c001e0800209080033d006f21000c0813d8d0002f8804e080c437000d24803c0808d710074e4804209502bd000010802e080049d08006cd00344501c4b385f4000c17babc003002a8cc00a008336400ce089c08000a0801e950107648066048be8004a080332f01d96c805a08165b30002b080582b51e000a8080577700195080120801feb026db4800208015412666c880520800eb700a4dc80301497cc00080801a5117623c805e0800665004848801a080009d080016f03532500c00800a9710e1f480360800d850019a8802e16f5e4026601de30034e080881b001b9481ce08001fd0121a8800c,
  0x8400800a808072250086f8802808018eb03baa88218749b2801f8080001f0823788004269d30004e08005cf118a648036080034704d868804e21240c00060db660004808001d3010d108026080074b5b64d4805e18a068014a0805117001c8c80500802ba3018244801c0cbdcc000208002cf56b978801008006a3034c98805408005a7072450801e080de4011a08000593979e08018046cb0001408028df02f6a8800608032f3038b8482f40b13640190080058f01cf5c800c08013bb00b214800202b43800c4c1bc90005431ad1800240803e6300f96080c80800a6f02df5080ae08014a10047ec82ca08004a90075e0808e4e1fec0008086c9d70000bc802208001a50431d0805c08393800b214151c00020c1510000a24fa14001e8a6f0000ba08000ad08001cd02342500662223c0014c0801d2101dcc88054080cf0b00838080165837340036080db6b0005b8809e,
  0x5c87d000140802b6f09297880d003b6e800680800347197e88800608004270de6dc80700803143005604800c0809c67001a4c80200802ec1036a04805e0e4378000eb49c74003c08001d301fdcc801208011ab003200801cc9109800500800bcf007ce88054041680003a223c74002608000d32d5d408028045750004a0f7a8c00280864283000084801a082fb630000b880480805107018e48800c08010b1007c70807e0949c4001808006df1ab32480848ae0a404c0080120d02a6848026080a3a5000710805408345eb00041883e808043e7019f38808c02852000061e84d4001008145cf0004bc805408079a3010b54801804422c003c080048b00dd94802a0800df30c8b50801815ae60001e08039bf056094801e080d9b5004ab8802a0800779004f74800e08067e5002bb8802477a790002a0e9f2400c6080550d004ab080700800283028dd0819a2a367401c008000d331563c8032,
  0x8063c10003788018080280701f72880e61c1464001ead16700004080080f006eb88038ce3c38004208004190eb964800a080063d0044a0802c2b452800100800277a2c1f88044d62fa000300800427323480802a083a4510004848060080191b003ff4804013c0740042080d405000a08800e0801ae30059fc807806ab0401b6080043f13669080dc08003d72d83b882fa08002952a8364812221fa0001c85c91b0001808045d900044080760810223000b04800808c324005408065e30013e48030ad23fc003608013670a64308004ad8638002c0705700024267d78002e1e0c3c007e0fde300054080048b003528801808003f5007cc8801e0801c451b03cc80788c01b4008c0800b5101ef0480220806d3901083080e41d24280048080035fb1f7f88354458b50004a9f996400160821b0f000690835403e598013208036cd0518dc80020803b53001d608028,
  0x80c2a7000b2080640803161001878800e0800d5501736c804c0386f4007e607b18009c050cd0000c657bb8003002b818007214e29c00120268b0005a084c64300036c804e0800b2d030a20803218cd9c000a0800233080024b00a7590026cc799c002e08003ad0088808096b23f44001e08004e1058f08800e1620d4000606aed0004c2023f800ae01b834017637a210003c08016a90159b88082080263f00107480241a7b640068067d9c003c080f115000bd480420ca880002808787150000908024080c4cf00070880127e594c004a01d170001c0800b1b04cf6880120708cc002408100e100036c80f803cd54001c0484a4002a08008db006cf08096080003d080042d03af15000608e5eb3000048809c4fe96001980800f0d01f4708344085bbdd000178801e08001a308001f70dc72d0088745e24015008002654cbe7c800c4c5f9c00de,
  0x802ac501900080780804b770005f08028080bb4b0003c0803e1bcea4001241bea00022080050900defc805408015c50014c480325253b00018080de590005e080240ac9d800163e484c00d45e6454000c080006d09463c8118028cd400540805e3100032480e0080069d01a69c8058bd56dc0702bd4ce0004e09fa8c005c6e3134002e0803e0f00753080a823bf2000021eaf64003008006ad04a9b48064080e31100161480060c7788000e07fbf4005215a9c80008105d28000a080309109de3c803e080f7870003e88036084342f000044805a0802527016268801019a898005ad0cf14000819cb2c008460a7d4002808023ad07290c806e92b990003008004cd0071908324030c08024605fa5c00cc08003d106ebc481503cb764011408b1fbb000014800404f194000608001e75ebf7880080802543040618803c,
  0xc832f800e68f379400060804253032e0080600807e050016c0802208002cf32e2fc804a080e71f003fb8801008899890001088074356020001808001df019f70808e08460c0296080d387000c88801007e948003e8f07dc00540802fe7016e34803c407a5c0010080044508b68c806c08051a300078c8114033aec00e68303c0018408011d100f7c881e20a336400400807fc90078e4802a08001f308002f9025621002c08093d7000268803008005db094c48804c3cf330003208023c90b0e04805e08000a708000ef14c55100240399a8002c035f5000e408005110c3c0882c408085db004dc08034080019127a038811c1731a0003c0b3e88001c08001b102a93080a8080049d080060d0041a1006608030290098dc80060dde68002a08050ed004c2c812608143230000d882404f6fc8017c08004813c07308108080cf89002d20805a08000c5044d34803a0800e6b021858803c08003df00c9008066080abc1000ad4801a,
  0x9fd08001e507774000e099130019e08ae2c300001c800c20cb64001c080b40b000534806e4e08c8005e0802bfd00db0c804e0802209000690803008578bf00003080140805c090009f8802e0800f0d0011dc80420304f8000c3d2bd000420f183c0066bb1ca0017008000e9016dc08252080033d64ab1c80e40800a930125fc81ec04c36400a008026f5002ff4808c080078b00bcec80529afe00001e0800bb70074dc8054081ca7d0004d48018080026b070674806c0808333000a8c801828761c005008009d9036b5c80b803179401b076c3d4002a0802443000ae080200800c3101a920803c06dac8000408065710002a080544c4178002608018ad00512c801e0801efd05ce90801c922338005c0800a130305c082800803cc70030c080f208005930245bc82560800125151ad0802c0803dcf005c388064080144d00fed0801a08006657439fc808e2db34000965e8174001e,
  0x31cb000900800185039090800604740c000e080148d000f68802208001cd0ff264801a08035d5007690802803f6000002696cd4003017216c00340807ded00f834813808021e90191ac8530080041b00a99c81300e9ba40018082382b0001bc800208001fd36fd30802a08541610001b4801008000c5080040f01ee7d0074081a8f700160c8022080e1e5001cb0800e1e5dc4000608003590043e88118121578002c0850755000080808a23c0bc002a0807835000238800a08012cd1000748038080037101f8dc8060067a6c005e1d0d78005c0801cf304bbe0801c01fde8005a142d4c002a0736e0004e1e7494000c08001d300936c807208017d503697880e62132bc006a0372a8064e08001cd0154748018086a18d000054805a08016cf0aa53880600800a636941e8802608002a14b2aac804c062f4c006008002a508006470059f5001a76f390000c08001370c2908802a08008cb135fd4802e,
  0x8006f700b66c801e349ec8003c0b9b90003c083ad650000c880540801acf0150108030091d90006008009d938fe70803c0800d690080688048087cf80028080002b19f488803008004b1152cb88036080038b0a2984808c2957a401baa0be4000900802921005d608020080c1e7001ae080360814b87000184801808000ef04790c80220800065044580801a083f1b70000bc8036080012508ea60804603fabc00aad6ee00003a53828400a2080059901c6c8833e0801eef0023a4801008002330251dc801a0529580060064a7800940804337002130802a08007ed0b50a480621860f800845d2230013826ad0000f60901a7f00001c808276f23000388b2820009c08000650800067023fc9019e08001f308006b90091cd002e03237000720281ac003c08001a30146dc801e08015d7072bb8800e1b60040016138030007806900001800806a8d00ab0080428e5e040036,
  0x822aa7000800836c0807525002158803a0814b79000f54802408a31ff00006c80f20803383051ab880f4277560003c273c18003c0518d0001818738000b0080087111ae6080063819f400120ad35000100860f61000090846e08035b70040d480020800017080007f7d311100340808ee70003a8803202522c002808003b90941f4804e0804d0f000e8880260800b1b13f334802408007ed03cea4805e3c361801e20eb8ac035a0800199030b50802208bfdef0000248030080230b055cbc800e080fbc3005810801e080356f00a25c805802639400920c82a0004005736000aa0d598c003c0b79573000004800a860640004808032ed013710801e080485b011e148050513674005804193400241785fc02a2080038f041a58803c3d942000120800a57036b148082080025f015e28803e0800e5d00216480b2080051508007450057a9048c080004308000c536a201003c080071f13fd888038037258005a,
  0x8005d500348c80fc2eb05400300801613003b7c804e13326000140326680034080ff9d000270801e03108c0014ae569c001c08004639f29dc80a8128334003c24ba2402400801d9f041b44814a63bc88005a309534003808061cd000d0c80640801aa706462c800e080061103131080065c0fe4006c03c644000a0804e7900c528800c0800a390d6b0080fe0801ecb0059b4807c28e4bc010a203a68025632711400080801b91031ccc800c05beec001208024f500370082340477b8007608127210005ac8014080467f00092c807e080394d0169a880ca0573b4001e0818eab00142880861f643c006c080020b072db480480800bcf0847fc80304207f400be0a7b3800da7223ec005808019cf00186c8090083db4000607a86800780800427050dd8803810e77800be6fceac003c080116f0471b4806c9ac2cc0056,
  0x801733000f8880060a6c84000408028ed0b29d4804208005db0a7df0800c080af2700019880d83d5858000e08014590026a4802408009ef0038e48040085d87d00006c800808007571d248c800a080004f08003d7084301001e088f7a700003c801408019790018ec8076084daaf000030806e4d599400fa08003470064e08086089ab3100005c80a608e80c900004880aa2f1a5401c808007c90044cc80880447b4011ab4b520005a080a53b004c14801a08016f70019a881320804205025d2c8006bd7ec800f40800071190560803c0800acf767ef881464c0a2c00963e08f001740801ddb019f18800a080089b0020dc806c083a54001e0800061027060800808339a900013080360745240100131ea4001808000df0542c4807e08c796f000048801e01c95c001e373a4001080809e8f0027f080ec8cf038035208339130001ec80420800151080093500b491000e0805fe30002b4801e0805aa3027c088018080d29d003c98800a,
  0x3ee7400c62098200390080006b08001d3078c01000606723c000e039c58001c08009fd030ea0801207443c003e0881ee100010080a20804d9b01db1c8102be419800b401a9b0003024d970001242329c002a080043f02e56880580cf948002a100000b08000293791dd003008aa4a700006c806e04a9c800d28c868401602d1f2c013a080027700bc60826201cd9402e208004097ae908801e081aadf0000cc807e080110b001da0804208016cf12ec1c80360802b5501557080fca64b680030083794f0002b8802c08018d90059008030850160000c08005091517088024080017f029440801808018350010308006060334002409d690900001c800608001b74abcd080540804393002758826208005fb21df5c802608278e100038880125e42dc0012080029559c9308018080121d03d780803aa7ebe4029609802003c00549a0001002c34000de3bcff4000e,
  0x80013d080044903f035018a7a87a003800800685047720808a047b0c000402444400b030859c00ba0d9390000ad8c81c001a0801edd0038188040bb072800120800d2d00153c803e30d17800460803857002c6480560805b4b0244f0806c080f941000968801808000bfdd7448802e080147503b9dc8018080160902f7548102082fce900007880da0212bc006a05e590008a099218d00000c80ce37a080002a10e17c0016081727500030080141dfd88008a080fc970041b480f408002d70d3e6c8266022430040208021e5000814802808149e9000bac80360965d0002c08100f1003e788010197478001a080247900861480120800c730047808058023730005c023a08000a084c669000054803c31911c00920947a8005a080d3750064ac8160080b747006144805c080fdb7001e1c807008002e709cb04802c080100f0015c480660800eb928ebc8807208002e31a851c8154,
  0xb2a8c80032080035f007d548010080477d006ad48050ab4fe4006a03714000e608008cb007184860608014e3020c4880b2080051545e304804a06113000363080fc000a4ea5300020080290300c530804e080a97f002144802a080e375000140801608016d300dbe4800208081bb00e7d0805eae7f8c002c145c5400161151d0002c0800cf731fca8804608002832415b4803c14b95c00a22fcd30001e080082700f474811a080977f001bc081d608b2c1b0000348088081240700404480600c97a4023022ae1c03ee080beb10038b8802c08001af024230c01c09c03c1000018800c08272e3000360801a3deb2c00460811d0d000d2080620b79ec001015ba5400084e4b2c000a0801d7b0110e8808a2bc80c007a01efb000120804c73000884800c01a954002a1a5580002e0800161112efc8062080021d025a6082980801bc50374d0807e08004b104a4b48020,
  0x807d630021e4800226e9b80030039ec8001e0b566400285ea9f4000c06b09400721042b000500809f890021b08010116f70004408027730106b88004080098f10a100805608320b30000ac801608004630044e8803e082c7710003bc80a608000ad021360805018dcc000284f815000140801093012e3880340800427c714608048436050006c1779d8020a05ea7c018258ff6000049f46c800200c62980108244b88001629780402780c136402b06d743c004a080036d44474880061adc2c0004081f47700024c805a0800d1f0023108044066908000c08325c70001d0801201e52400a21157f8000a02d09c001219fd10009c02020800420800ae76b74ec80720802507050a3080200800dab3f5930809a0800185b0309480320801ce1009ab880462cf28c01b608004b1013c80800281e4340022,
  0x801db3005fb484e408057050002dc80c008291a10005ac800e5d8b780052084fccf0001a48044080045d2015a4801e3b89a0003407f87800020855b47000194802a08f9e000060800b7b083f2c801c1a2be400020801639012f988046180000d4a219481020a7e98007e079014000608004fd236b8080ae2fba4c00240803c6b000fb4804e0800095080035f01df41006e0807f3d00f814801802e2a4005210002ef15e430808006bd7000ee08001070d6164804a165920001c080258d00b448804e31743c02e497f4b4025808001150fda5c83fc0800e710c53b480040227dc004e02f568002a08007b534b72c800802cb7c004c,
]

theorem S0 : RSFrame.seg 52999746000000 52999746997754 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010041040404111550515414015414100441441401455410514541050411511555415414511455544555455551451550555515515551555415555551554555554555555555515555555555555555555555555555555555555515555555515555555555555555555514555555555555554551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999745991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52999746000000 52999747000000 52999746997754 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010041040404111550515414015414100441441401455410514541050411511555415414511455544555455551451550555515515551555415555551554555554555555555515555555555555555555555555555555555555515555555515555555555555555555514555555555555554551555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999746 * 1000000 ≤ n → n < 52999747 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999746000000 52999745991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999746 <= b) (hhi : b < 52999747) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999746 52999747 RSData.cov b hb hlo hhi
