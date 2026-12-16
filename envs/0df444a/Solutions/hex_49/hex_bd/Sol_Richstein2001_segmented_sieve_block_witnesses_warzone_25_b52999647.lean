-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999647
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:26.874118+00:00
-- url     : https://prove2.me/submissions/f3f487f3-749d-4124-b838-0fec90f5be1f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999647. Every even n in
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
  0x1257a800420800d3d49869c801803cb34006001df1c00500802b31000a0c812a090fc004f2036e04002c08019970021ec80d2bc3920001cac23a80030080199900d2d88032080019106346c8016179148000206c074002a08000a3192e20801008013d50210c0808c4719b80052080059f005454800208002a50800397007e8100280800b235cfcd080720804d9b01b5c480020c35c800400c0858001a080226308cadc806609094b700003880ba32c03c02b8143be4023e08012791191488014c3df40000688c6cc0012081b89f000bb080600b00300048081aba9000140809a0804c33000b64803285de580006081fec00046b3ff40008068ecc006008051df003be4809a054e10001208acb400320509d8004008008411185188024ac0bc00008089125b00011080040863a8500022880f60805441032d5480840824589000c6c951e,
  0x800b3f00554c8034565ac400420813c910025808062025b6401bcce964403d009b367f00000c800c080006708000c109b8d5000e08d73000541349d800a60804b6d004824802c080993b0009f480721a6a4000fa6cf4ec0026080076102ad008030080033d00ad608010080130700108080320ddfe400401abd940068049ba40238080038b0bd72c806288ce38002e093cc6f000024805405c84400904361dc00d424a8dc003608752890000e081c6585c6c03800497bc00603be6cc002836c8ac00180800dcd58656c80560801df9012398800a09d8e5500000c80140800e95007a0c801e080e46d001c308006080bee7000f14800a0e8530003c312f1800a4dbb4d0005a0800c91561b24808208000efb61f18802c0800377020680811a080443f0124e4819008016130015548036080044f0066c0804a3cc7b4000c0800c7700143c803a080089f3e3a60803c,
  0x102f34048005ecb401ce0800377008308810e0cc5bc0094080031d05affc80da01c25000820801a7b0b29448018341ab400060801505000c3080667582ec00c00801fff0018b4800ed65098001008030d70127f880120aba3f300000c801e0cd5480014080131900d3a080300b0e00003a3a0e84001a09c43a70000088028080f17b0007c8801e0806c730042b480d20801ad702eea880720806bbf0214a4836c08070e5000ccc8080083a14007e0800d2b0533f0800c080009d080022d0497c900120803127000634806408049550023348036100002b38940080260801e4900b3ec80041438ec005a08001fd080040f025ba9001e3e65440006080b201006090808a08033f10020ac80200ebc1c002a0f00b800be08149d50000fc800c09882c002411c7cc00e6080903100e0608004175ff8009e3ae1e4005802763c012208001070a61a8800a16dab400a20800d79013cb08032,
  0x1857ac0012080c18b0066d080281800011a4da80801e080001d0d52dc80680800a810a7b6c80b4053f9c006c0800923001f648012080036d04db7080764cb48c00140800b9b0067dc80280800443cad574802c08018d100a05480700800257040674806e11f8180054084b65b000070800634072c00960800bdd124268802e09269400120927ba70000188048623fb80080080062f0052e88060080c1450002988012089dd35000034808a080098501b350808a068c6c045a0375180092080b5403d804a2e4004609c9663000018809e087c043000154802208002dd03cdc8802408003f518f9c080120806485006e7c80a24fa9e80032023a8c000408006c50867e48008068a9400062be770000c0803d37001928802849bee8002c080021d080038f00d6d10004080321d002f28802442a740003c08005ab007ae8801a084ab0700008c80703e68bc002a08000fb11cfa0809c48cee80032,
  0x8004e108007cf00335d002201af700048080166916ad008030080e8310074a080480803ae1015810820608072cd0083fc83220804a23003840803008017950146a083fc17e3980014080035f061b4080dc080014b01e6a88038d85f48001e0807b350030a4800a080073708007c3002179000e082cac002833d92c000208001c902dde880040613b0008a080303700b2bc8078080580d00c69c8032026588000c0fa9f0004208001c104df44802a084ae800ba251cd401b401b204007808018fd00cbf48038080044505a514800462f364008008637cf00005c8084080675b007324807e119f9000f40810a830031f8835a0800a13003d8c801408001c90229cc80061b6da00010822b4000440803b4500b6d8801c0f78000050080a673006d6080c60495740010502254002c053464003c02a7b4001e6293980016080127d06956480c26c19b800ae460c640054,
  0x800d8500c5dc80aa0801e9500335080823897cc017649da80002a093bfc007c2e911c006015147c004801bbf400020800bb700326080120801fbb003a04803cc009bc002e080074514bdb880184cbe88001e083f27100006c807e08021a100ee8080020801a35002a1c800408005db04779c80a49ecaa400461b14a000202a58a0011808007eb00af50808c08093550048088016080d9a50001bc8014d4746400460385c8016e080349d06d2fc82121699e803a80800da30097a88132081cb3b0003d480c001f844001c080072700db9c800203e518002a14c3fc002e0800515120a988066085b59d000174800c091f69b000024800608056b1010d88804e17676c001a087e68003608032c900537480100805d170008048008314fa400460802c230148b08066080080f0ad8ec8030080120d00264c805c6e7dcc001257c428001612d7940014,
  0xb6a94002a081929b0002c0801c080a9eb001e7880260214fc00dc08003a112ca4483440804859033a3480060803ec9002d5080040e5db800080b98180030677b1800280803cc701baf88036080045d01a9ac801408002f90332cc8006080280d0e86488054080092f00bf60800a080fc400180801a110072e480540800107237e64801a08000c108001a5020b4101249cc8b8030e08029bf00106c805808371650001a4800e39ec300018da9ae0002a08008c33dbb84803c0800a1f11155c810c53529c001a08017b906f8c880a6ae270c003c080356f047e8c8036464ef801bc0831a7500012081a408000a31aeba8806866a6580028080128f017d4880c014a858000808032d1003338802a385f1c0030080074f0da07480420804fd902d4d0806a0800e17006b4c835c060fdc0012026ec000240dfbb80034080009d6f0630800c08003a105d1f8800208f3b3500001c800608002f96466a88112,
  0x809283004e848318080092b0055bc81ce168c18007e0806f3d010d4c803c52f29c002008002cf0491cc804e080a22f0032c880540800c890108808058080107312de30800c0801aab00202880d80800eed093cd88084735900008a145e9c000208044a100284880100800c8306ec88802c5cd010000c350c3800065a37b40018080298f0051948012080026945c4d880c402ca30002a0803841031e8480bc08059f3010084801e0807ef100a7c8801e081bc85000344804237b9f8003a4bb8a4001a0801d9510c400808405a028012608702c015a21e6e802240392f000b408000a3033958803608000ef02c0bc818c080094f0382c4809abb0050001e42a71c004408112eb000334804808037a3000cec808808001e7008394805a48cca800ea080909b00719481c4080d0cd002aec802e08051df00474080c00e2d4000260800137020ddc807c01eb340056080bdcd000190801e,
  0x804919011db480c2428c98000a34755c00060660a800843336600074080348103a808808408044650003708004c8a3a800180805197018e28806e9951d4004601d0d000240800f5909f258808c0ec530001e0800b8901364c804c08003a102f9048018080095f0103d480240850953000294801208040eb03db00802c16ca68001c0e1690000c0800e3b5dce288044082f31500041080360817701000254802e55741803fc0800e7d0746d08392053f24007208015670749a8803458d9a000480801c8100dcb08024080bc8f0019f8800e0434bc00c4080071f6f003c810a081808b000170801208002f90246a4802848b22c00380364dc00040ace38d00000c8044080036d005b548036021f1000123b6ddc001001f74c0042081df990000a8804404fc60001c08003e502fb98801408024f50732808034080009d08001392d4609007e94077c004a080013d04338881a2,
  0xba7a64001a0800a93009d6080520800035073f8c80e40803e2300375c803e04715800120e251400340801f7b149b8c803208001e71bf4b88072cdf414011817601c011608029ab05fdb881600800b93001cc880e0d5254802e02e0ae800f0080024b458c28801a0bf5f4002808013af03a944800caf839c000203b558001005d4f800a4080206515a4e0804eac2c1c001c45f72c000e080051700a8d08030080be5d00959080160dbb4c004408111ad00362c804e020080001692ac9c008cd36bc4000a01f9f8003c08002514101f080b40802ec10008588044080003558c3c080ae3b5c0c003c01bd6c00540dae240072080004f089ba080e2029db4008c117cd405f4023b640010080002518e9c4803e0800bc30fbe00801c0801faf0a1bc8800e202e1c001c080045d057d14800eb65d48001c080085f19e8a0808a,
  0x801951001554803c0800c83007f44800c0817cb70006fc8042080016f230f108002080416b0347748018080790100d68480120768c8001008001b70c7b18803804acf80046026de400e00a0f24007283dea8008a08106310008d483de0815a570000c880280803cbf00331880304036c8002c08226810003a0800a0807f3d00381c806208008db088838801c0d2e70001e05583c001e23215800540802ce300129080de0216e4002c13f49c001605a87000020800065698b3c801c082a4190001a48068819ed4000a0800427017190805043f93000304b917000a631be64011a080025739567080c615ecc4002a019f50009e0721c4003c08005d135c59c805e9d7d00006c0805efd01d80883000f952800ea09b4e40014080b4c1006d84802a83b2e80006da429c00460802f75028140806877d9d000960802e7f001c1c8058,
  0x8edb9f00006c801a052fd000540f35f8009a0d1d0c006806aeec00d0080059f021b4c80e602b9a801ba080033d0155c481ca303c700004086e9a5000048800e08190a300013c800c080640901741c80160802923011778800608317ff000264808c08007d301b6bc8034080299b018f9c81881a198c0100080065b02792481be08324d10003108046080ac57001404803008f0a01000024804236732000020960ba3000014803008182b70005bc806a08085a90001c880440800ec3039b608010607c800024080541900e2f8801e080012508004bd014875001a081047b002288800c01e170003007495000e4105c5801fe4a1e5401240800301c3daac801e272dd8017c08000b5080022313d99100a035caf0019408010b1003b7880762ac8c40066080062f21ab3082760827dc00720801d87001620801e2a5ff4002c08000ad180af4803c095084001c021e94000e08a6d3b000040802e,
  0x76978004074f4d8003c080078dae5b80805004b3a0026a27eb2400280800b5732535c80bc15a01c00360343d8006608072f5014edc83ba98c468002208004631e0b34804806c7740006080a207000bb88020080103d0069988016080539f01c704801a022da8005222191c003c335c6400960e51d0000c6f3408003c080187f194dc0802c0369b803e808034c9007f68801e1e060c001a080172307c708806a8e182c00aa20a580002808016e50112b0800814e3a0001608002e301629c803008037490005348056080963d001df8800a051204003c1b0a74001a0800ae50b6648801c9bee30000216196c0028c1d2d40014080194901f7fc800ac748e000260dbc74007016379403cc08000ad01b45c80420800bf502b338800e2535ac004e080038b004e208030699e00002a0a445c0004,
  0x800d2d4c458c80180826fb700044480a4a3234c00840807dbf0010cc80b401d7f400823c71e80072080a3e700144c80180806511014cdc834401d6d402201a95bc010a02ead8017a0376e400100800b9b001f74801e2e3a28000e08003a10087f48010d36614004a4e1ca800b40803c4304684080344094e8001e081f83b0008c4807e08000c50ecd60804a02deb4004e082218f0005b0800a01f8e4002608006a3002350802ab64f8c00460b9430002608002cf218cfc807003c24c00ec09d34c018a651c4800d4080094902557082c208462050000b481c4d6dec4003cb16364000c081e4b700014c801008000ef080011901ee4d00321a85b0001c08001f700fa38803606744c004811ca54005404bf6c005a0802e19027cc0803809270f9000010801803b1e000480800c5f022e70801e32be8c00540e1dcc01da,
  0x8009350fa278800e080b4dd00016c80340806d93000e0480320800251009b608018080156b013fd080640812ac7003438808c08000ad07b470802808013eb117e40801a080abaf005a948036caeaa0004008005fb0059a080445c168800409775c8007808046b10300d8806eb8492c00120805435000368803008036370708c8802a08011690038ec803a116e80000e080b141000fa480ea0803be303031080180801ead04b920804c0801d89013758809cda7ed0001a080043f0917e481560809787010330853812e64000242b85e8000e6e9194003611a6d0000a085473300015c808408001252677d4805a080b795000c6080a40689c800cc08001610800185010841001005bf2000240b368800b01a77780040027c4800440801ff300a1f08024080c1cd008e4880be0801efd08eb5480145dbc14001808193090005cc80100800985262e3c801808005510059f480120800287a4c220800808032350082308016,
  0x53ea8002a0800dc705c69c804e58a4f8012a051f840002080a11b000fa08168080bc6f00041080120742e4002a080195b02546880169f369c00ba08004cf26e93880c20803067007b74857a08000a30800295040f810050ad92a0006a01dde4001e080001d10b5d08030080037105913080360266340012862c20004a2925ec002209f448f000018801802e1b800ba12eed4008608002ef0d3c8880240e6ed0002408076df00035880900427b800d258b43c0022080201b013a40803808000c508000fb0456710028061200000e080033b02228c800a0890b09000090806208002bd016fe48016cd88a00026080180702829480ae0806227006328802212b2140056477aa8005e08001390d6dac80740625cc034608002bd029aa8837808126f7001338800208071f500025c81001ed88400381c8514002e080069d2d27d8805070460800220800aed0a58648036,
  0x801945000f30811c28748802dc08006f73e6b4083ac080010d0344e8c0242a75600026081198d000224801803ad24002e08117df00040880960418a40024080058f1b210c803230fcd0001c20e93800020c337c0054104504002a080187f000988800c08cc6000b40800dab02a9288064081073f000210800610b36c0042080007f02ffa0800e30a3e4009a08001750253b08044065f18003a025b24003e08005d509d5088004395cd0003608011e702fa3c81688b12a40068087a8bb0000ac80121023e0011808004a300ef108126083c1c10003b484500392f40002080004f08000c5a7e5410054138ec80036024c4c001608000890366008008084da070000b0802a0323fc00120801c2d001eb88066080201100ab2c801e0239b00016254db4001e082f29f0001c8803808c37e5000068805a03f0a4004c08004810098dc80421418880050,
  0x8a92c50000c4801e1780a8003c1247500042080031d00805c8016303a800092092929b000044801808021e900356c80ee080137b003570800c080032b46585881282f066801aa08033c1001d2c80300d1a5c02e208004250374b0800a080245f000924800c08008f91229dc8012080174100d7a080260251cc0004085c41f0001448030080d4810062ac801e021750006e080de4100175c81420800151446910800208005e774d8b4802802e9440018b5338c0084080033b054bdc804e08008711c240881be08125470023d48040080008308005bf056245000208000c705282880d201eeec024408002a10fbd9c8020022634017e08007ed0f32408132080258101b06c801e040ce000180801421001cb08014030478003c0801f970011b0800a195774001843e15c001e339270007a080b495000cbc803008024fb0031e4800c0801319115d8c808ac90df0002a0335cc00cc088b5c009a,
  0x80e8e500027c800807596400109d0284000610abb000380815f67000aa0805408100330000f8801008003134d2038800c0800c6d7f1580809c0800d69001bd880240800151037200808a6689dc01e8534b5c0126021670024022669000e408441d90000588004081a43d000480806c4d26c8001e2d32dc01020802f0b008e98811a1dd6fc002a0808f8d0003608048033ed0004408097150083d8803008008cb03c668802a4f8004005a03de2000304c4000004809922590000108010093ed0006801da80003a1809fc020a13eb2801320808cc5000bc4827008003a9344f4c80ce03de08002a03afac000a0801c99011850803208001af008f84803008bd44900004c80181d6dec00660856deb00011080640803a6d002778801e033834001a414088001c080006b539e8080020568c40094080025723874c801a080078d013220801e,
  0x800409016c50803008030670022b08020108a900034080645d013d888006080092f005154801888649400604cd5ec003c080f60b001554802c0440440082080363b0072788062721274022e1ed318000a080006d98f184801e098f58008c066e90002a0806dc3000c2c802808007273123548030080059300533480cc0800ed101b21c831a08010b102d5c08046080055101d15480660800e1d0065b8800210f37c00700804c0d023694802c0800fef077ecc80ea245738001c21fde0003c08008dd01cdb8805a0808a79000294802a0ea660000666da340036395ce8000208027b90019948064080769f00090c804201a0b8001e02f97c00de0800b471da4e080260800295025f6c807608002f5080043f00e9b900cc080654b0078308170080156700299081da08007c900435480360248500088051780001465d9580010c32b980026074d94016e1507d00082,
  0xc8b624006004d20400400dcb8400060802263005838802408010c1011be080300800a810033c0809208019db02b6fc82dc080c59f002d8c8012047bc0005a0801e8f01bc1c802e080095f001ad0801a08000b3080042701bbd500406bcd24005a5d7ae8001879e558001a0801a5101ba84807602a2e800240800b1105a330806608004c1026bec802a0833337000210804208044ad01f7c4804a0a24405000008802e084914100006c80780458ac001e1188f00066a09ca40036d1b30800260d51fc002a01aeb801e608029ab00bbe485b274b478001608012b9356b8c80360800f0b2c1cf0802408011c3005d488030080041900397880189ff6a800485fce38006e0945c4002e0810d8100429080140810015002788808408016e5021580803c0805387013e08802e0806f79001f8c803201a34800601986980088080161507a328800c08017b31c98608012080013d74f3c48066,
  0x481a7c00860ab9e4d0000088058080038f015108800208051f701a4948016080c46f000318809208000d34911148016072ac8001e08000678764d4802a0800119080048101f75900300801e890062288032a64d04000a1d4e700038180a40005a08014b10014248072080a0010004b880960800e4b2216ec810608026c90152d0819a0800593336dcc80d00800fe9006a748012395d7800540800c250185708050c1961000b8080518f0063c082a20800f0b00dce481c201ab2800420800a61002e0c804809387b10000148078080004f04ec6481260521a8000a48d6bc008a180000b189a80801a09242a3000034801642d920002a093ccf100000c803cd80d14002a01e30000a808010a500a6b080143a6ac800880807f430002e88054080136d3450908024101b680048192cd8006604af04004e08002b3410cd082422364f40150080006108002c503d79d004c4b5604009808004b14c7ac48078,
  0x25044019a07652000180800347012e50800608043f1000ba4801208551ab00004080164da6fc001457de4c00ee107a90025e08895c90000548036394e18001a01e9bc00882a1b2400200e85f4002a0800551b14b708012088118b00001c804c08017090038948162045e10013807fce0025e08105250044ac8078191e14001e0800359359d7880726be5b400260800d2b004208800608011a500138480062783900004abbc28005602c2fc0012080130d019418800c08180cb000b80809c080077953b8588082080056503d98c801402f60c00580851c7d0002c48014336fdc00360800eef00cc28804e28aec400ae080d2650001a082c408017770020d88114083c1b1000070807008001070519f08090094b1a50000308068080244d07b260837208500c000408001010330b4802621daf8002e08000e9080062b018cb5001e37ca10000c08000c10a4ad88012,
  0x80002508000e906764d02dc083b0750000ec80761ca0e8000e2f4f44003c08036e90255f4801ecb8448001808d3c8004c080081502658080ec7d86d800a212e9e4001c62226c001e065c700086080c0370032bc802208002a540d220806808398650000b08264344bb8005a0804609038ac48004062cac001e0800779005f10800603b2ec001808039eb006024806e0800c25005e78804c06cea0007e08007cf818544801407295c01a8084aa40092080051b00ae3881d808fbc80138080fa5b000138808a08007ed003b7c801a080ae2300022080ba080d1950001948012080087100954880105f0c28002a080055d00a3d480204f9ce40010080089b0050f480e615959800cc081c361001bb080de0802e7900177482ee827128000a08023830019d480060825baf000078801e08000ad080017f0428c5005408115b10000fc805608a9207000028800c0805b4b002d108028395d6000c6,
  0x10c5100060080018d089b10804223d3f400462374e000207153a000162e7a9c000e57e2d8004008002e3005478800c08017cb0144c0801a080002b0800883071fd5000c08020ab0022648028080199300569480500800115043d9c80580823da90000b480320804d6b000410803a0813847001104802408143cb0002f4804218b910001208001c907ca0480480804e4000c9266c400120800cb90012c080300800d2b055b60803c03b1a800360801ab100c9b480800800a9f00eccc8118080002905b5cc8162068b9800180803a13002958810808025b1006d088084080028d0138c081584e16900310700c5000aa045d7c005808013d9007c7480780aef9c003e0861703000080808a0803b030006a4800491d34c001a086bcb70000508034080033d12af6880202251580046cbeaac00142959f4003c080075153d4cc80300bf60c004e2522e0001c08001e708002930083e900b6,
  0x7fc9dc005a0457580004080074b66da10805a276534002008008e1120ae4801e0807d9f00d5a0802e0802173000924802c08041cb001b3480189db9a400220806aa30015d8804e080001708000a34100dd000e08019b50013408010558de0009004db8000ec0220d8006c083a0c700007081862e9b8c047a0313700004080003d2d58688048954048004803a0c8001408001df08005d500e0810016a243d400360812eed0002e880860802fcf001b64805808010f1045d44801e080115f1f5f90801819b0c0008a1a1294009204fec80004020e80000808003a90050f0801e01dccc000c080582b0006ac8034510f84004e08004e12040a8804254cfb400ce844e0800060800cfb004fc4800a080131909ed1880300800acf06a6c88056085b23100004c801c1345440260080064900376485d005bc9c00360840fff00003880580803145002f58801e0ef31c0116,
  0x80052700933c81980800e7d001f2c800c080023900c5f480742c3e34003c080147500289c80a6082939f0001088014064a90000abe3734000e080037307fb408070080003b16bde08030080139f11be00808656f54c0066677648005408030cb000b80817e08084f700083482dc2898240006080058fc990c0803c080013d00d698808c13f9100022a4ba1c00d804d22c001ab15b580040cf7f98001a082146f000124801208010c10308b08030088a281000050801e08009d9396ebc801e080cc8b00101880d0024768011a0809acf0058d4803254ef20003c080004f130d08800a080020b080028d02f2750002c1a6f0001e091ae3f00001c800c1ed7fc001e080004708000fba5ec010004080083f4d8698806e0804445010ebc80a2080052900caa8804075bdd800f8054ab800820805e8500cedc834e0407e803e40802a1d00600080920801639170f5c804e0800653856f40802a08002957a830c8030,
  0x854b350001308094c1dc5801640a34000022081180d000144804808deac0056080855d0002808004080015b3e0688809e0f21f40006080615700029080340801247012b888120080257300484881c4080060d6f6d00801e0662ec00180811e1b001fc480a00802ff500699c804e080036d52cf68800266bca400a608076b7017c28812c19a550003e0801e3d002fb4801007d16c039e08004690046a880066358e400280800419060d74806209da5b1000008802abdb924002a690890004c0802a55001008800e06c80c004c60bf4c0048080008b2cfb14800235d250002404ffe8002808009d9016368801e01a64c00484ef4bc003c02ca24002ab437e0004e680844003c0805035000f3c802a080101f00d66880b00800f53003c5882702217b8000a02d7ec00601f362c000c4efad40080021f7c0180022e4c00a0,
  0x800047623f2c80760830a0003e080003d15f2d4810808808a500001c807e1338c800fa04b654032430ae3c004e080254b097f808008027dd0002a15d7ec004201ffe8001008009ef0037f8802608044bd003e3c80a00827ac300006c805c0807d8d002584804c05a99c006e0801f0d0062c0810c0811b8100040880180802d4300c3a8803c038d0002180801bd9000ad0800624c55400100800bb7083b44803208010f300104080ca04605c0002080016708004fd018e69003c02de500112424a04002c08026cb000a1c802806ed3c005010ef4c00e4080518f0221b4803a0800b9b039348806608037f70006cc8110b773cc008e08000e306b8808080080048b01fe80812a08297cd000384812203a3180058080028100ec888068081e38b000718800c0806fbb000cb0804608beabf000054801a08086e9000cd0801201eb8400900808f59006c04815a08000650f3ca8814c5b22000108,
  0x801c8b001edc800c0803383080014806a08011a506f4e0805c065f68001208008f901d414802a081a885000410802205a054003246db58003008002777e107880160221c40024080047f7ded9480180818f4900063c801863249c005a1d40600048080a1410028508048085479d000180809208304cd000a1c802891cf5c002a080035b05d2288018065028003208028210023fc80760806a2b00136880260812e1b00277480ac91b6b4008c0807ce50005ec83d0034d1c02840800b6f01adac802e080946d000ee880c008008e9069ca88032097cfc0040097524006804076c002e08001c10fffa8804408003013b99208084ba6b78006a03366c00080803605002d7c80661059280046d3136400149b6a2c005401e55c002e0800e5d37a190802a08011d1175f2c80d8077d24006809c844003a080004961c308803208001150334dc800c08066eb019afc8030,
  0x4849f800380804973000b6880040800133080026501c4a100180a821000980a528001361a6ae4012e082963b0000b8800a4e8724001a08170bf0004f08034080052701e258805a0496ec00200802bf901709c8016233e38001e1354a4009299d38800040800115166080831e4a2ecc006e0800035080063d08e0290046086b0f9000054809208017e1025e08800a7ac4b4005007e1f400a208136c7001040809a037bfc0050bde41403067cfea00024104998002e080064920e6bc806c08098fb003234802a0ee4d0001ecaecfc00860c6398002e01faf40018212a54000808b8ba900003480a80aa794005e0816bfb0002a080304acdc00008080015d0e58d0800a08001b1012ad4807a0804ee9004d18814a0803191018f8c821aa6c02000320cda8c001e37924000180802501007ff080be086b08900009c801808092d500e76c850c,
  0x80504701914c80380803fcd040a5c8036da54f0004c080a4570076f8806809d6207000008802e0801ec700174c8042080003b0552a8802008cfa8b000038800c117110005808002e3018840807a0801a3f0e7ecc8028080123702ff3480b021758c0084209fb4006a080132712d74081100e2ea001804032a000fa09ce7c013eba22b000b008001a50170b080360801d23003bb4800c6ef29c00ea312c2800400422280050080090721b968808a08196bb00187480ac1a97cc00420f7f38009c080074500405080180801b6500db00802c0aa2e8004c5798d0001a08009f7015e2c80a8080075100221c8064080060700561c803008000253c7f4482960b9d08003a0920040026598dd800548acbf0019808000c718a06082e602a44401340806fa3000c94800a629d7800180800af300f6a880360c3e64005608073bd002e30809002e490004c,
  0x283dc000408018d1131904802a05bd880062080521900046c806408000250f6d2c80488e803c00260838fbf0000b08070065e50004a09d36c00dc0a5cb400a423a8b4016008012791ed50c81b2b4b5e802f80806c31003708803808007450101f880840e23300196aa33c4000608000c501d8c8803608016f700f3248036080cd250002408002069674003a8d283800080887f130000c880c69f079c001606ae0000320806ff700cf44803408092cb0002348006451038010808000c107d388802a080020b080034700a075003082248c0060192204001a08003e503c070801ea4f53400400805a95000954802c08000df0302fc8066080055708a0d0800a6f4044000e54dba000420800d1300598c81e6202ab0012630fb2c006008552ef000104829222002001942a0848001c0800137b1fa80803608000a7080037101f3150006084cf6f000078804e,
  0x80159701046c81e60803d3703cee080702157000050080f9e90028a0802210000891057bc801408010733443cc80222000003770990800608005818848bc80360806a7b000498801e0803b7b004e548024077b2c009208041f900a4b082640845505000088804601c104021208009d9004c7882382e9668001e01f2fc00122fa0d800200800bb9041b18807202d95c003a0241b000561c295c011408004c70220e4807e081ca690000a0801208024d9000a54809aa76508001208010af0048e4802ca5cd0400300802291023a7c800a05f718001e03231c003803bdc400160ef4c000186aec9000540800f29618828813206945c06680800e35017fa480aebc5e3800405a32b8003008006f14f35a8806e643034001c081e3a900180c80060607f800080e96a8001c08001c921edf0804a74329c0076a97250001a0814a010001b48024,
  0x8005db8d951c803007db7400d470b4fc026a0804d81009e3883a8080166f0137f88246108ac400360800ae7001de0801006108000080801eef00aab0802a08356630005b48040088cc29000054801a5834c8000c080014b1a0650802a080189d00133c801c08035c30005ac807e3e7be8001e0800b5d0088448006080f35b0001808014460a980010080848b015978802a0803b11069bac80120803be3013ec08066080302300224480240800a6702dcb480061a4720001208017f508f78480660800ed500309080720385bc011a6d5588007a33ddcc003a08392c50000f080fe149abc01080806d2700370c824042cba40270080006708001e71903e5016e080089f36759880302c33a80034080016702226080126e01e4006050595c001e08004fd04f200801a0800a85002be480b20800025080020947a6d9001204f95c000c080db91000e64806e0800059069cb0801c080636d000348804847e518006e,
  0x292200000206612400761aef50007a08002dd00eb0c803008c78e3000014800c084d2a900007c81f677b51800a43837b001120800883059ba483480719ac00080e0984001c08063e900a11c80060955c8001a5dd874001808006fb017d648006082718d000758807008046df0028f881402002480016080026b008bd4801a0800a7b0e8eb88040081474f0026288050086970f000038803c0830d1f00022080dc1249080050080aa3900170880400805f65016a28807808310df0000d884f2210c9c001408077ad00106c8040363fb40018080e02d000c24801a3f9dd8002a08029a7002314810e0803aeb06f0b880be09248b500003c80021014880030037c580022023b8c002c080368b0347cc801e0801e131292c0801e0891a6b0000ac80e204df400050081d9cb0000e0807666d9d40074080052918a1548046080264b0006c0800670e3e400320a4896f0000108046,
  0x2fec34001e0806449014aa0800c08003590800593004e090006082993b0000d48004cde42c0006121fc8001e08395330000548014402a9c004cb2fa04002408000e9080015b018205000e080bea9003518800ad308fc00384fce8c001606a2a800300803e33000618807a0edc440082080952100468080120800239049764805c0805747009f94803c0c85d5300000480284d4c5400123f8a18000e08011ab0c94248148082bc3d0001448056bb50a000363f991400a06804b4001a0a0b800048080310900a7308084184ce800ee01d57400c6028680010e05f84400fc062dcc0120080070905b1ac8020080062f056b6c8012088cd800780e29a8000c080692f01b94080047f684800aa8caaac02740800ac1185b5c80500618c400247b15ac00461e6408001474dfe000100803d7901c140803806d3300028,
  0x2f59000540800b990026f880ae02333c00780800fbb2211c480880801d3f07385480200800dfd00ccc480520800dc90080b8801e40224c0044d18e040018080037302cc5c8006080363b022678803a0800b3f00234c80685b463c00d00807d6300111c81340471ec0172164028003833c38800ba0801d09081b8c800403480c006c2de4b4037a080391d009ca0811e0f7a6401880800443161a5c8004080006702c4e48018080563f00036c800c237e7c000e083256f000128804e0824c79000fd480300804c9300f49c802a08016a90d1f68801c08011450014a0805a06f144002608002f941a520800408005cf766578801e0963ae300000c800819e13c001608014210374a0806631821c001e796fc800140800de7675b50806a0801c5504fd1c80320800ffd091ac880360801c2d05069c8010339bf4003c08f2d1700003c807a7b29c005bc080156704288880320800f4f1fbae48384,
  0x275c40003608002514cc3bc805008000ad2890dc803008010af02674c803a0808bf70001e0804e08ae04000c080289702b23c803e0a2250001c0a88b80044643bd0014201f7ac00bc037afc011e084a26100022882062c7d0c00ca0801639019f9883260800455134f0c80be08218b70002d0800c0456d8001a7e66bc00460ab318000e08003770f069480160801ac905ead08024080001d0800065756a99005008192bb000118801c1ba3b0003c0802203008028800e355054000c1b1984007808700f100013c807e0800f290240b8805424f2900018afa4200108080732b003490800a17eb24002003ec5c000aafa44800ae0811aa10002c48204023ea4003808c41d7000014801808021b500235480a001bcfc03c001a064007eae7518002c879af0001e080336b002d94801008003f500ee5c807a0275c0003c08000bf0286e8800c,
  0x80380b0088b8808408164ad0001008028084f9690001b0804808006f70aaee0804a0c9704007808024d70ce74c80700801e6d00b34c803e671140003031dc6000340800a930320b8800808b9e800840204a000124bb75c005e080050b0931808056747fd4017208005d1402270813808002b3012a8082a616af9402783418ac000a0801813003330801e08011ab05c12480320800c6d017470806a1df214000c0c27540062080164500c1a080600800fd30025a0800608031ff0017d480a008000891b38ac803016581c007a080001708006850f1b810004213be80056ad2f3c004e083553700031080fc1d1de8026e0aa9dc00c00a96440152d06dc8008a91beb4019e08068870069f8803a15798c005643fa380034082d55300096081029dbe7c001e0803121062fa080243e740800360a8e4c0032ce487800a208003f100a5dc8082,
  0x80067f00890c80b805886c0008080246b021dcc800a08006b90582008014111b38004e08228bb000164802409c584004608bfc050000a88074099980007808001150dc690812a08d9cc01823506a8005a6f21440010080015122941c8036085b14700019881dc068ec0034c045bb80026030d1c0046167310001e03d164003226c0b000580802b3101c98080180800293356a308012080238300113480ba0a7808003c9d2fc0002c0801fa5002908802e611c04001a081bd7b000b98802233b934003e0806c9b00048880460861e9d00021c80022aad08005a0f78a400129bb09000b2bdaecc002008014330382fc804608076db012c0081e0080136d001a40833c155da8006e08021b3001244808808000973ab6fc80240643d40032092ef0008208003cb0ee7dc800e093c70019038f010001e01aa6c0056,
  0x80109d0079808110089c98300002080600800a97001ea0804808027730206508016082d21b00048c8056066e68003a0811f59000c24800c08003a900bf7c80200802a5f000fec802a080683f004c88801c0800de7233fa080600807c69005160800e08eb44b00001c801e080198110bde8804808016f900141880ea11a70c01141175140082080a5a7003a68815008000490844688066088cc45000114805647ef60002e080e8eb00177c81200383dc012e2950e803e8214b18000608d414003030a53c007ab24198001e083b7fd00008c805a04d698003408003fd219720801208000490c7f74805c0d033c00460800fe90126a88038856a1800840800cfb5c33c0802208002871a24348014080062b1196548022080006108001992cc071000208004270056cc80400800133080023301b35500b404397401d60802a9d00ac18800405b170000c08006650351d880140800bcf168eb0802a09a814001208005514336b88012,
  0x4c2c400b4082887d00005c80040805e45002d0c808c08001c1011fcc803607e700013234d5e4006a0488b8021205768c00cc082355b0006c4809032dca4003412c4a4003608155800060802c57038d6c809c080ff7f000294803279adb0004e506a4c00222acb10000c08001cd06f8e880540800fd1017a908068080084106980081d203dbcc007408086cf0001fc80220700b000900800d0f01e8d0835a0800a930485948018028b8400261b4c6000e80800b1103ba908158087c08500016080480700d0007c0296e8008c971b400054023378002a080051b01794480960800ac103cc58803002685800160802c1707d33480300803daf0072b4803c0f0324003825eadc01b6052b38000a081143d0008048024080337308b47c803208045490019e8813208021a102998481540800aed0017f480b408198830000e4828a080153d01a5f08148,
  0x88ff47000048800608004074ea3d4800e0808ddf000bc080f4080220f0030d88084180002f570810803c080052f004e18800608032b70005dc80320804c0f007dc8800a0357b401ca64bbc000dc0805c470009a881582390080042080a9310026b4802e08011ab000ee8801208007450437dc8066080b7d1007b1880560805855000c1c817e080006b1803608236080222504d804817e0804b0d00895880900803b45001728802c08001b70de980801e039b3c002e5a3be8001408009f70052c080540800ad92802b880060970c4003c8aee9c00b20459f00012083dbef0003fc803e07993000160ddeec00300813d0b0001bc810aad32f0007008030a3010ef0802c0c84e8001e5eae24003607b910014e035eec008c071cd400c4084281b0001d480ba080049d0133e081a40805a2f000918801a08008290a5f14804608003fd4a7b5880a8081933f0000a88074080e3c900106080183a3930007e,
  0x6ccfd00024080058102be688018449e7800647567b0009015f39000b00b37100006203d0402160f0328001604b12c001408008dd0036ec809a08087cb00225082ac0aff98002a08021f1011a6c825a081c1750001308078024080000a01ae74000c06062400ec0800ab52345ec804e0da0e0000a08002cf021fe480060800f530450c0803808008bd008ed080400826ca1000450806808023a70b1500804c0814dbf0002b8802c08027190e1df080ca081405d00029480a2124b78023602bdb4006a08045d90021a8801a71bdbc009a1e8310001a080c25d002f6c8036080138705b93081361aba040042080010d932100805c0ec858001270ac24009a283230002c0839293000068814e2f400c02423b9ae8000444e2f0002624ad14001001bb1c001a272e9000607e455000300800bc3070a908064,
  0x8000c50bcb38808a03423c00320803a67042c80801838b390005a08006fb730cfc804e2e6300009a0d97940014a44e840054080c293002efc800c0800c412754d4801c0800449066f5480aa311cc8003c19156000b80808819002bb0806e08007f724b3bc82460800fb506d19880b208114d300033c819a227a10002e4eafec000e043478001e08f811300002c80240e25ac004c087414100006c800e080097763f1c0802402f48801a8292ff801a6650b6c00160800c25736dd0800878bae0006c09285800100800d6901165880240807be90144608014021bd8000a0804f7b001a04802002ed84004e08005d50a6ce8804063a3980114941e2001c20803ee10068c482462a195000200801ea10012d0803a08023f30d830c807e080139d139c20801e096eac1000024800e02d5a8002a75f944004e080548f01fa48801c13e2a00008,
  0x8011c50064808048088fe8b000030806808002a1018b208142083c76100012c8002162a28001c0803a6d029d608002544b7c001c0800dd5002e2c800c08000e908c8a4804808058c100129c801e6798c0005a01f79403780801ce10018b4802608e20cd0000508082a9716c000e2799b0005408122e70000e8800a080009713e48c837e080143b02d888807a0800617009f1c80360843b8005213589400800804339001eec8006080567101b038800404cf20003c02d4f800327a900c007004070400666b5bd800500804e8b003418801c04b00000140800e3b0053488018080671f0005088060080326b010ce8800c01d39000060aa734001e1de3e8007c08507cd000390806ca935a8002c08005b30d92a081180800089080046301e6f1017008368f90000d084120807859000c3c809c07551c010e0b317800660800607043eb480143a445c0030b6e9640046,
  0x8190f70009e4803c09428400080804bb304303c80780829c9900073c83ea080b6b30002c880060a7f6c005e08001010800503025921002c08018b3004f58800408000f108001a3078601004447b5f800942c8950007408005093e8ad88028080064d00e118806c0432c0007808be11b000030802a080125323673c802608003fd080041900f8f1010c0250f8005408018e50046b08018080090702d0c080020ef7f4005a08001671f6af8805e41e26c02340805fbd0009cc80a228a820002c0800cfb00b2d88028d74348000e24f0ac002a4ea4a8000a032424000e08006bb00a31880a00bd618006c08000613e19c082e4561728026a080023300dbc480302b8a34005231cfe00054019f080012080146f01706480260e0308000a0d52640036065118005677eb4c004e0801ac901c3c0802a2d1d9c0012082278f0001a880ae080153d0bd80c80accb24f4008a,
  0x8026830010f880320243bc007e0b7058007808006230143d8801c08003f1005880800c27ecb8009601f65c0044083674b0000ac801e255fe8003003e3780054295b5001a20809c2300168c807e08004a901f110801495f0c800542bcc60002e08051f7004dc480c2591e80003c836588001c08002830595b0801e080388f05067c803008004eb00926483f2074b1002a408dee3f000018802408000a301644080500805d05003f2080121db1b4013c08000fb1f218c800808b84c001e917e58001c080058f00d200800e08003c70065d4801808019ab000a7c80060beef80028085de230001f880060568ec0068080293f00de6480c40807939001734801208010fd06e13080c20807eeb00613c801c08008bd024cfc802c0b4c2c000a08dfe31000018803c0800e8f005d9080e0080123702b2b081f604536c00e00800ae7002cbc800a0804505002c7080080800a7503e0e08016,
  0x36118004c08000e3324030809608132f100018c805a08007730cced0816236927c000c08000a708002a103609d000e02d4b800360800d8b002464806021d304001c19bf84004208020270008d0806807cf00002e080003508003b3068245002c080153700901c803a0cbb38007a884824006aa3ca10004a0671b4009c083308f000074837c080305b056bbc81c408006a154715c800c08006f1003e74800a69de1800a807aef80014080a37900d1e0801008010bb40e00080b00f78e0003c093a18001208017c900248c80280801ad70665f4801e04a0b80074103990002a08001f7013114801e08000950d34008040080132d06f7808134c911f8017e14ce8c004e09d380000208015cd00184480049db294005c08e5ab10000148310080144d03cfcc804e08008ef055200800c08000d303790880aa292934004e080985100045880be15ee8c00968625f00024,
  0x24eaac00281fa36400362b0c08011cdda7100012080c8db00035c82aa08003fd0049088012080059509a164850446eb34001a08000b31f02e880289f3be8000ccad3d00002080457700412c80047b1bfc006eba10b800546bd76000060291640004080038f2eaa0c80de080016f11ab10804a08030fb0013dc801e080017502ffc0803601d4a4007805a61400300800a9fb6a3dc80820800d8d59da80804e207a5c00e601ccd802f4080c93d003730818608e7bc01f208000ad2987c08028370590003808004273bc78080040804d33004f68801413021000880800511059040806e0801741005a048124080026505e34480c8257a7400b813d6dc008c08005f30fb834801c0800c110016ec80603793ec000c08000e90c97d480184ac514001e59ab5800540418e0004a08002dd021f4c824c2f98c400406e50740086,
  0x80007f0da5e0801e0803509009a148038496ef400720801475004030800c1562d8001e0394f4002a080716901bcf8804208043a504807c800c0800821148e44802837b84c000e282520001c0804e0b002748801205015400140804b6d00213480a20d44f80030080007102a0f8802208001c901875c80800800b47002b6c803008000830800097394cad00360801565002bd8807608742c006c084433900012c8110081127f0004dc84b60800c0b01f0588228c099c8001c0862be1000030801808001a50127e0808a085ba750001a48050a23d340082080004904c15880180801ef7015a9880a80837e8b000048801e4cffbc0008c94a8c003408000f1080010d081a5d005c080016f15081480400805ad300036c802c0803cd100d4cc8028080006593a53c805a026ee000260c23bc001608003b90094f8801408b9179000040801c0bb0f800260801c8d001bf4800a082dd9100028880720801a23094ddc80f00800d0100375c8020,
  0x61e55c001c08151ed00027c8008080585d000ba48082069438004808507fb000228803005c8c8002ac4374c006c08119e10001a48020080084100877c802413844c004608008595206f880a2080201d0015cc802a08083210047d080380800133080028d0561e100160f594c001e080013722bca8806e066ea40046080003b35a75080200820b9100013080b463bc3801ec0806e7700a390843808010b1002ce0806a08000e501818c8026084000300008080160800095084bac80840348cc002a080034703bce8808634456c000a082709b0000a8800c0486c0001405e1c8003a089a0750000cc800e04d2e8002a0801273094b4480b208003c70355b0800c0816f690001f8801e69b8a4009c08001fd00bf0480080ba3ead000004801e2e1258000a0800287008184805c080122b00184c80b808000b5080011b16ff75005a08002cf02b698817c0849715000070805808003cb04fc20836609f1c1100000c822e0808065002f58806c,
  0x795d800b408139310000c08048080786100069082820800b9902877c81f208000d30aa1188008080008314cf38806608018b3025634808401cfcc00120806f3d0008c080b28a0e34002a0803c4f004e48800e08f1640004100003586c0c48020296e7c004ea66fd8003c080049d0745f080240807f15000bd8801e42d97c02ec0800137071ff4824c080036d22b12c800e0e7b00001c0801a4d045168800c0803fd3044cd0801a08000a7050d5c801e113b40000c08088cf011de882d008009a92cf428811408011e7311ae0802e099421900000c800e0801c5504fa08800c081e87d000550802249a6dc001e11c4300092081507900233c800a05e8a8002a021fb4005a45f2d0005c080753d00065880d60515dc001e0bd7b000e62e832c005208001bb07da0080b6080020912d58c801c0800b23002cc480687622ec02b60802c170013e0805c23bc4802023e79cc0140,
  0x80704f000d08803803743801080800b29c5e078801c66d9200012080a6ab0001a480260800d4f020930803409da58004a0801849000a54801c08016f70055d480141afe1c015a098d60003808010bb0010f0801e100000bd240348036883e0800ba0801a2f0048748162024d30018c565988039c0801f91018680803408000c7015d38800c76a400002ad08e4c0096080a649005e80807ea2dd34009608016af074658800e0d43d4001c04728c003008001010bf694800e0803941000db8809c081b3ad000370803a087752d000144803601a0d0005a08001c908004cd01d54500560800409015f10802823694000180f50d0008408027e30caf68801a08e4d73000064806608e16fb000038806008004ff0092788052069bf400140bed8400be69d98000625a1364008e02ce2000485585d000500800f4d0013d08106080097141fcf4805a01c8f00144,
  0x80366b00088880380935daf000038800637d704005e0800ddb021ab08066a9e96c013a0595300024080018d0ae808805e02499c004e0800ad902f1308032080022d0140ec806a2e81f8003c0890cfd000120822aa8d4a4032821404400084535fc002e0e61f000361456d400021d6d20000a07cca40002042ef8006a26ca24001e080048b9a0788807e0803491005e1480da080061f339dd8805a02968c001c08036d1009eac80440800a210048ec800a08008e104140080200800305881bc0808208000c703986480f2c4913800a208075a1006e7481440bd9f400100883a400ba0801039525af88012080049309738c8006591eb8000e40fc4c004808008bd0059ec80360800329005ed08118354000021608000ad1ee9f482a008010c9001eb480aa080340f000dc0801c0800755103908800c0f5eb00086079bd40006028e380040,
  0x9468dc02fa663f28010e0bc944002808005f3c69d8c8014037d8400161962a80026a6d434000c0414d4001c08016eb00ecf480020856e6f000188800c080059f82fc60801008029e300d20080620800d874a80b48082080013d03df08803609fad4005002596c00100804a45003774808408011ab0681b48158080032b00d8ac838e08038470427c8800e08008db0062548022080071301d74880420804dc9004ee4801a0b9fe001020801ecb00439c800ad62be800500800bb903726880162426f40006c005d003a40800409019df8805a03c8a4000606fde80006080771d000c04804604b5d000560804f750005b480161becb8000c082ec1f0000608032242af40006086037300005080160802add00a86c80060802149003b5880cc0800edb0a5420803e0854e0300020c817208064ab00330080ce3e524c00fa0abf9001b8915a00001201ffc4009a,
  0x8006cd08009fd00225d005ab13c00005408015bb0144a88008070d78003606fb8c0058195174001405da940034bae88c00180800a57014a0c80362fb50000020c43fc005804a8a4002a598a88008a039e4c00669e82d8000802e7d8004c05a8d0009608013670075cc8074905d34009409bea40074081d7730003ec81f8080332f00722c8078922d5c00be08008a54cd85080560810061001984825e08271750007d8804013660800aa067edc001608109990003488054080033d009ae0816208011ef204ffc801a082a6d100038880580802737001a58807808000bf080011b016069001208000714dd744800c08006fb033474801e0804f910071d0807e1e600c000e080230b001898803a04626c008c081dab30001cc8066ac56e000060807589000af48054083e8bb000434802401b5540046288348009224c58c01965a9fd8027e,
  0x22db34003a080181d18928880140800de5009c5080104b4e3000b094fb10001c026838003c0801b2300108080980805d1702ae90800a080680900326480f20ae8aff0000088142029cc4001e083180500022880600801f9d0a3f988018052d88050001eb3800fa0818e59000fe4800802048c00be01ca2800080af8980004c534300008617c00006a039f2400680215e40006022b10003c031258002408013df003bf080300801ce1000f10802e08060ad019164800682c5780042080189b003b4c808602b658015a08036ad003f0c8062d06cc0002a081d7ad000dfc805808211370004148020a6601c008e08000290db8a0804e08071c3001fa48036164a4800f808004c10800823003609040208003df05d4648180087e96d0000d4826408140dd0008b4800aa6ddd8003208003cb0041d48046080183701e1f880120807187003d5c801e44f1480042,
  0x67a80001c080eb85000eb8804e080092300c6fc8014d53284007008036e90714548006043bd8002c04d2c00012080d181007f1c800a88e438002008014cb2300988030085b88005e08000bf08008a501a2750056080018d015e00802848f21000200800047080004f061db100e808035770800a0804208003ad00db9c8026023710000a0803623002f04802a080686900052880860809a4b0001b480220804a81040488803e08009fd023c6c80404366d4002c08038e1001a24800a0800b030621f0801e4a2d34008616197800280805a5b000468812e08073610018f480760808233000390817408005ab003348801e08000e9becbb4802608008f5091660805a080259d09751c84ea121c68006c0800003080060d51000100500a4ea0002425a3480018d9da08001062c8680006080006b456fb48018080059fa178348006080739f01c9808030061e6000d808004c102a09080080803d43004d608030080017f049c00805a,
  0x2392f00034022e48003001f6c8002a058fd40180c7e7bc033c0802141071ed484020800f4f3c73f8800209894b5000014804e08010b1291a78801621d4640026049f40001008e86000549837480006080055700f00c803228b9b8001e084ee0b0000bc8024080606b0002bc8012080095fcf62608016080321500963c80300800d8d518e1480146a2e2c00180caf0c00660801247005990801208001cd08004a9019265002e080021d0d5150803e08394e10005b4806408261df000924804442d0540112739140015e0fe1ac0196241638001a66ee0400901764a400062c5978002e08011392c3c4c80f22f3888001c1e2d00006207df2c00cc05c5fc01000800f31014454800608036b9003978802608042b500ad6c801c08d353d00003c805001a84c00340800d2b09345c801e089bb0008c0213c801422afa5c055a,
  0x801537008910800215e384005208002771a302880300361c800d40801dc500662080a008064db0053a0814c080019908001cf051e190022080074f004eb4802a08023530b1b7080323b801c005a2ee578000401f0b0005a0810e1700033c80e03d61e4000a03d308009c0806bdb009ed080260801615051dac8024082bf55000194800c08300d10004c48054080c54100019c828e3a526000fa081ec4700051c80d408001cd0800373008625015c0c3b3c006a052068001e081edc002404185c001438408c023a19ead80126083e7b30001c480040802e5b000714800c080010706eb2c803e0801f0f001a30802a151844000aae1f68004e08002cf0066b4802a04de38014008013911ff948802808033410878b880780802795001f9880cc080003d08001a56fde01000e0cd64c00285843c40024082a84d000a448006080726700954080068b5f2400080829ac0010080006b0667d4804a,
  0x85b11b00003c80e66c8090009409293710000188024024e4000720eac0c001e0806d5d00462080247aa40800243e1750008c8cd1d80048715c88001c080121f05dcf0800e08020290007048076080011901468880060819583001aac805c614a040004c1e96c0060080055d05bfa480a421d08400d808003ad003fac801208006df003e008024695f980028095a9b5000018801a08002bd02e6e4823e16e49803140800095066e508276082a5b900067480280acb35d00000c80300800e7d0599348032039850002210edec0038080326f016f1c8048086284002a080b91d000478801808000671847f88082080016f080037102f46d005a08001a3080031d009f31003ec18e3c0052080038b08003d7014011000cca138800360808cab010314806008185170011048056132e00004e305d44008808005090058a4800e080a1ab0052b881440b4f10026e08000df080013d451fd5031a0800e5d0012a08028,
  0xb17280004080279d001bc0801a415ae40004957a74001a095930000a1d6d6c00140804f91000ea4805e080011916a59880200800d0309c6f8804e078a94018c0800ce50399dc82566c5328006c1310a000624117b4023a0da82800cc08004eb031bd0819808002f5013420802a1422ac003a119478004803b29800420800ed1001f1480020805c2900be008046080017f55788c8068068bac001e0c36c8000408001bbdbe76080380a732710000108042220c54002208310a3000468801e0859e9700006c804e0373500026059a4c003a26a6300048080002508001193f93010012080b657000204809c396f2400360235f8007e54222c0024176d6c003c08006df03276c801808030d705628c801a091a78000a080b05100a6a480d208002939ca860801808001d3080043f01f9b1007e08015913265a482840803a31000f44831e080204d027eb0803a,
  0x8026590093cc80320347f8000406858000389e56d0006608091f9000e74802207dd000050102860000a28d6940144080056500d1948018215394001e0c0d38000c840cc00092080a2c50028dc818699d6d0004e08002510bce04802e081178b0000d8800e081b00b00010c80040d88940066267a0800181e6708002a0809463000b04800e09ddb17000008816c085adcd000030806e08a33a5000034801603b6280036080fd3100518480d807bf0c006601e9c0012e7dac8c00601551bc003c0800139039d64826419303c03f03e5d1400460967f800203403a8006443a6d00056bd880c00340806f1101f5cc801e04bd20000208011450078c4802e5e2840000650187c001819b08400020c940000343efef803120806faf005f4c802408000c71176fc802408032c901881c800e,
  0x290f400a8080417b0048b48006038a60000e0800e27093c2c8040080b4430030b4802405343c00240e352c006e08001f30bad5880060253b4001e08000c108000fb6cc19100522a1044008c0807b350002cc806a919500001e0802f4d02ed34803c0806f1f002dfc8002032258000c0f56b0000a0800653002fdc80e408168f100038485180330740172080078b2cacc080ae06300c0036081bb80030080043f0035e88008195a18000c244550001601bc54001a2ae290002808000b30800137056641000208561f500024480360272b00024080632f000d48805a0963ac0036303998018440bc60007e15c324000e083d28000619a984007808019510026cc802e080044f0558f0800e0803167002fcc838a08385490000408234080094f019088800c075440005a01fbbc000a08002650cba48802a0800c6d01f074807a1d80f00022,
  0x81767100017080340805c4b001ab880983e8cd8006c1ecbc0001e325654008a193130003408001331c1808800e25249c0042080bc41000b188046085166b0000b4805c0804c8d015f348154080337f062f04807e1cf80001da4b8f0400980b33ec002e6f6e4002d008224a50001e080300f4d40002c3125f8000c080031d014570800a01c8fc003c08018fd044eec802601d908001edc7d7c00340809f8f0091bc81ee08006b90032f8800c07f3a00094080201102e0988038080b7d3000158801c034b90000808000b37d5f00802a08250370006ac803c080013905251480840803c1700065c813e080bd4f002230831808005fb00818081da216c1c00be0801fb5006210804201be4c003808002650bad4c8028081b64001408008ef0037648028019f8c00023249b0002804a040007e0807415008a9c802408043a90025a48006488eb0005a,
  0x806d7b00ffec84300800f31011c4c805a080089b004038806e2d78dc008a04bf98000c0800c83345580803a08018f506ceac80560d0120007201ca540036080c019000530803a08012370024cc800c08c03e90000848026033ba8000c08008ad001be0811e0801c99019c2c800e0806b5901ac08801e0fcff4001e08487ed000110800a0ae65400441c7ec400220801763186810803c7c25280042080002508936480a2080335f00777080fc01a4a8008c01bf20003c0803e870028a88064060d200044080006d16590880b4080f19300025080280fe760034e080007f08001a51777ed009208001b70cb92080120d946c0078be21b4001208005510277188066ab649c001c080006118441c801e0340f8004a035474009a69ff60003207801c006a0800199095898831e08096a70085ec8092080010f036c0880a00808edb0114d88068062438000c0c67600018,
  0xc71b800205756380012029e9c000a0318c0001208012cd0a673480080800a670155b480062fce000054080051b30cda8806ace58540054080201d00204c803e08012c1209c208054744fb8006c0800ed5217c60811480caf800220a97c4001a080194906a6c08006080100f003e14805401aee4002a080023901475880d608010910a89b480080802ce10ba9a48060081ac99000374802e4b7f2000500806b89000d4081fc0b00e8003e45907c05100fa7e4000a304c38003c080014b1d5ce0802a080011501844480260800d4f25850080405d5880001e1191cc00080802cef062edc805208016930023d0801a0805b2500993480288db724003c0880e8100003c802a0804a410081c08008183c10000c0811ca50000e8803a08003cb168a8c800e08068b1004fb880900802be7001318800c4edc70003a02289c001808081bb0013d48128086b8e500016c81e0,
  0x803aa90302d0812808005c90f9320813c080ee490023e88036080b4c1000354809064d88c005a1f64580024080bdcd001ce0803e08051a700170c80ea08013af041b10801c0801b0500085880480b6988000e545cb4000c08005cb00521c800a01eb40000205662c00b4081804100014c800c1c0ea4003a084768004426e1c0006c286a980750080042d005258808a080065b4e0974804c080a1410007ec802608004e108005030033d1000a0800059042864803c0807b4f00150c8008080135d003afc80121d1e90002e08164ad0001bc800808003b3834a0c80525ec5000006080220f12078c80120801b3b000db080389a4ce000280807b5500075080723298ec000c02e5cc000c23511c00b00800841002df4801e080089b005de0808e080085f08e6d4802c1b69dc006408008f523973c80ec05c8b4011215b0e800ea0801615080b44828e0801e01007d8883ae08000493df4f48012,
  0x80040f03bbf8802a0803a5b01c2e480061d3f58005408073c901314080542953c8015813a398004808001cf0437c8827044c45800340cd5f0009e080123725dcec800405fa9c004408006174ac89c80160809805006c18809c0413a0002a0800425003714802a220338001e08015050a9d348020d408fc00360252d0004008004cf0226b0805001d5f0001608003b90d2ccc80428a660000c0080413b03eb8081c80fbeb001bc0800d4f053e68808c08041110015a0802408e50df000068801608001c90ae114804a080289f0089c8803a24870c001a08001190674908060c87c70000a0366cc007e08020ab044520820c08001c96f0a88802e089469100003c8008a23df4003608077d5016eb080a84c7de000e408008e901e8a88016068fc4004e63d4d0000c028578002c051ee000dc0815dff0000a882425856640030080022d00d0fc80ca,
  0x10bab800420805381032974800a08006df133440803c0a7508005408001e7be88a0807e0800dab02916c804408022bd00a57c830689dfb0003a08000c52d8d54804e76c800007e080186705c4e4806e0824f530001488040086145700004880140800b2d128a8080be07c464000c080edbb003264801808013690226ec8026040ed0001c0802db5001ba88050080008b338d088016082089f0014ac807e08005657b6690801e0802851002de4801806a68c002a080088304e3f0801a43455401ae29aae0013428fec800521bba8400aa0803ba700eec0812c0800e87262c5880a008037f100c4688044080c06d0005e0816e082d4bb00005c804208001f702d640803a0800823003f3c80240800c771ae7c480381af1940090080110500223c80282f8524001e03d7b800a8080003b080038b12cee9004208026350008c4800e080c0370018e8803a080314b000564802a0807d4d002d30835c080c8a1006e6881021596a40016,
  0x80024b6d8bb0832accfdfc000408048a1000c2480a8080020909cc84803602209800060800647a847c480360288000036080b39b00b4248074081685300079c804208002cf02aff8802a308c2c003a01cf20007203846c0018080263b00efdc80180809e0b0053948002241b28001c082b415000060800208000a308005a7049fc5000a0801b23047e0880180800fe9012978800e08004cf12c93480300e21bc00b873584c012203b9a8015a583554002608041e70009b880280801087017aa880483cbb0800f8080142f01cc4880ba01b8d40010080f755000474814a06f4500180146f7000ce03a46c0048080127907efd4800c080214f0089b48088080004912f174801201f9f800ae190524001418d9fc001e08002e31dac88802e0809c67000f54801803fa2c00ba08015c1012cd880a4080067900229080e4080aee3000cf88022080059300351c80b00800821003d048216,
  0x8025730c219c80180505bc002408006410b607c800e08094a50003688034080580008a6875dc002632e6a0003a080021d120aec801498536c001010000a701e954801208005c9031bc08014080876b004e28808e6940d40006029a900020042410001c0ee81800ae94e2dc001808125f5000114858201aa7803662000007c7d5d4804a080d7b30058d880640818dcd0000c0805a081afa500015c801a080358f0623f88016082216300029480262586a000040ea408004e3f393c0008096ac40006beed6000280800047080020950d271000803cd400024543028003c0809c4d003580801e0804121007eac8006080d199000338802e10458c005014b054001e0804d81000500800c0800a21058358803408021e500c1808068080015d27ea50805216218c00620370a8008804f69801400800da30036f881d401b4f001d8080b91b000ae08068,
  0x81afcf0000cc805a084e67700006080141b22a800c00812c2f0005488010304878009e08012b30192f480600801c550041cc804e0737c000060812ddf000194800a0e2620001a103a84005e0a1490003e0aa4ec001c871944000e0256a000100825f15000fc08042083c5b70002c4807208000f10800223026dd9001e09cdd4002c08006a30079ac80a20800161b90800804215769c004002802c00b4080d0690018b480440801c1300380c801e5757d0000c99c3580022080f1ed004b9c801e08003f10062288006131bbc00180800a99012c6c802408531250000548006080179b1d4e58813a080364d005eac81f27bca70006a08002f504281c801ea72a400158051730045c546f88000c1fa2c0000a0f3534001208225310000d880721cc32c0030080002f0800047229945002c8c063c001008044bd001824804e080315d0024f08056116ef40004,
  0x800125012ef880e47def40006008000c1061c008004020fb80038080368b01a70880061ef9c4001c0b262c009c0800b89450b1c802c0e8aa400460a34b8000c1f0b30002a0e927400b61a963001300a3bf000cc101bf802c40800da3003ed082a6083064f00018c80544b85a400080800281360ac480520800347091ae8805608081190011cc8028080153d135e64804a032ae800600867f8d0001d88054aae6d0001208a82e70000dc8052080025f056d48806e061f7c002a084242100036880220559a400380800d2d05233480100800239080094f006505006208433c70004a080d2585e140006340630001c08018ad000d68803e7397b400d09fe6dc004e4e0c00001208004a3011c7c802c63a75c004e0800dd306858880300802b27045b18806008072a3000ce880c408019b101f2c0864a08007512257048046080001110000c56a96e1405a08010af09cedc800c,
  0x80a7150001cc800c06311c000a08022a3000ab08012080015108002dd00ea25002a080033509709880021fd5f400428d7ed0003408007bb00f588829a080babf001f1481b208006470358708042080048b01b28c800c0863e630001cc8078080017506a8ec800c840dac00163ee1a0001208003050f4224801a6fa538001808137e7000bf880460802dd30005048012271488001e0800727004e84800c0800481143cc4800206193000c4080a8a90004388086082571b0005e48046152c70001408015cd01a7c880ba080033b01246c80be080006108001390599e9002614eabc012c18c844007c2997fc0060074ae4002c0db38c00c007427c003c080009d080011b18178d43e408192890000dc8136080042501f9c8807209905a900000c809004e3e400020800191080033d0140f1001608003c7004e5480da0800a3d3a9c1080ae0800a2101249c8082080166d0562b080184b9e40002a0800a670259a480180ccb4c001a,
  0x801343010568803408041330012008024573678001e03c8040050080ff4900013c800a08007c99053b88150ae4ba800080b39afd000008806a0293dc0060080a4ed00570c80ba0f02d0024871d280004e0801b7314c2b4802e09c70db000018807810eb28001808002dd0690a8803008000431074a880de08071d1000234800c085af4001a5f6e0000b45ff2a8003c0800233092fe0801c8fe75800960803d0300114c80020800529120d18802a08001b1014e9480c408c40c006e08004c703bc008174026408012008013451040d8808408056b1000eb0803610dcd4009a0800abd008c108024080116f160fc8800614f0dc003e74816000f608005270f631c807c08027c5002e74805c369b0c001c08006a104ba5c8006080033d3da8808024173aa8004e05826c0030083b7bf00003c80025c5588002e080002b056b8c80540b4ffc009c29e5cc04d0,
  0x8008db146e94805204722000086bcb10000408001cf0248b880020800f5900bb7c80183c23e400a0045654005c0800463013f2480a00804a6b0006cc802c847e4c001828a78c000a080017b4fc20080d80804a2300b61081940801a93007ad882f8080157f006138814c0f19a001e40ba5e80104078ad0000621578c0048d9651c003002deec000a08001b1111fc0800c085e021000198801a08be16500002c80406badec00268c67e800d6080e07b00051c80081dbcc4001008009230bc7cc801408033a1000a54800a080024111ca30807801aee0011a0800b1100fb7c809e70cd90048008000ad08000d39054710084210a1800645503e0000202b064001201d258001c08074b701950080cc0455b800060804d9b0280148030088aa8b000114803e040d80004e0806e33000224804601cfc80072087117f00005481fa08014e700f580800c,
  0x80df550074e880b001d618057c07c310001c080006708001755dc349002ac39a4400240eed64007e3bdfc0006e0801159001ffc802404c84c000a080017b14575880020225bc00120801d99038360801208f614004c080041b004d4c8026080efb300021880124cda740028080163300fe4c803008080bd0004d4800c8f3cac000e08000f126a0b0805408019c70009588036024dcc002e080004908000e90c9de1005c3fda18003a76cbe40020080b40d0007e4800a08008ad002ee080e408004eb01e8b8807408014d504ee508022c2867400360800dff0015008006080325d038e4480421139d0001a19bd4c003a08024290016988174080201b018f60806c0801327002dd88104651e0002e613248c01f8559e6c00621415800096080430702f204801e0800abd010708801e712264002e028f80002408023090017888014748210001008016c30017708116,
  0x214d001ce18a2440052087eaff000030800e160e5c00340802ecd000ec48026037220001603d194007208007bb00729080a80800371162f008008113c300046239cf4001208028df0015c0802c097708043e03878c00ba3f9d8801986099b800760802965014604801e08006cd00f960800c031f08003816b7d8002a362af401600817e250000fc807408af8a100002c806a08083570053b8801e08afb40054080017f3885fc804209f12000247825f800546a00b00014d12d18001008034d3005e38801204a6f4008604b428000604439c003c9642d4000a0802c59028c208042080fc37002fc4801e3347a000140806e9f0006388004666f900018214a40000808002bd028e10802a0804c1b002f24806c18aed40084080123712dab4802808008e900f90c801202c088001808003df0208688378,
  0x801e010245b48010080050303732c800e03143000280828c6f000e40806295f68c0016083bf1d0001b080067d0afc002a0800c410194108018452dc0005a080008305991c801a0d4c38005e080856d00716480d2080266901a6e882d6049e6c0084080007104b114801e0246d80008078de8002a08118b50041fc80240e6e94002e080002908004a90cf901003618735c00d27c6e30002a0800053080026b03645d00a818b87403305bf68c001408123c0006101698001603fc0c000604ff80000225a954003c0800a85003584804e02538800241317e00006093904001824db04003c0800a933e95ac807e08001a3012890808a08015430769ac8204148d0c02920801a0500165080d801cc80002059704000041181880018176e08002008002d70a5c58802209cb04006e2d6f08006c35be100030,
  0x803fdd00072083122513dc001a3a4cd8005a0801b410e1cbc80360828ec50001888018080283f0a358880a008008bf016608803656a8dc009e080332b000910800a08001eb00e40c802c02e8dc015a08000fb7374908068099b0430000208036081761d0014bc8096099448007c08008e144d690801410000136adc9880e408002090082a080940801fbb01c2d880aa1d0224005e08013370ae97880140acf40001e326204000a080018d08b4108038080d387000580806a8ec134000810814c001c039e04000e08012312c5ca8802408000e3041f00807c0b539800b03cd4f8000a080fcfb0004ec806c081752b00060c800e083466f000220811aca705402d021d78c039c080277708ea148186089f180016080155f005334801e0800529134160800e51d3cc0028095d5400300902bf90000248026080d15d0004d8802a080033d0dc9e4802e08014b108a018803602cd9c0050,
  0x80069d0036c48156046990000a080006dd2ec948026070df00040dd0d30005095a070003a03009c00660803ae502cfd0802608374810000ec800a4d433000060802cef000abc800c080222514b20c80120800653002c288006024bc400741446140012362ed0000c0806ee9003638800a080774b0004ec80a8081054900059483b00813d830001ac825803a88c00f65dadf80052291f6c0018c14d0c00d8080427d03f084801208527cb00003080246105d800120800c7300174c802a08000a708001010185d1007e080003d080055103f0fd0090080553d00423c802408523850000b4802c080b14d005a74801808028310023ec800a843db00038080064702f1808018051f7000540804531000a5880120560a400040932d7300000c803c080092540a64c809608029210009a88024081b9190000f080ae08042f102e4f4803c16c3d400f002c10c00441f13d40060080224b0ed04c80fa,
  0x80a00d000f18803c05ed10000c080005904594880260bbb7c001608001f73b6a00803204090c0012295af801740800125042e5080220808c1d00fe7c8044037274016e088a3800cadcde4402f00472e4013c08379c0036080139111e47080440807dbd0002a8800a080a229000b04803e0e6308005808093010026e8802c18997000100801e01000870805408001af00b898810a4e44cc019c0805e730014c4800caca52c0054bc630400180805363000894806c105144002a0345c0006c24a338001e080157f02673c804a0801da5007d188060a4909800a801a8b8001e022f840072080049d005b5880162ae0c4000e0811fd10000e08010645900000805acb0007002ded0008008003cb18509082a48b948800200811ae50048588046080074512168c804a3ef728010ea5040400180399140390,
  0x8000254dfe8081340aa7aa500000880a29545240528045ba4001208000df0800101590721002820001000840e37a800243618c0000c08005772b68d88074085b0f30001c080340bb1e800a4080383500059080069999a4001204f5200004080011b034338809e0804a57001f04804e0802345003b00800a08026c3004c748038080009701873c8010a0404c004e0800925964bc0800ecb9fec00ee087cd9b000078803c08007d3048990800c07549800567a4544002808f8740054080033b07a4fc80620806ffd008a7082ec0800c6119e9788014124bd000180811a5f000ce0804617c094006c0800c250239c480260805cbd0092b0802e7d1b64000e08048190006f8801e121e4c006408000a3016b248054080002f05976c84164e4f600010081c24f00048080ce0801ba702c2048022080071f0f732080140800617018928803608001bb0281fc800608001b70ec8008042036d6c003a,
  0x801a891150b0802ca19cc8009c030a40005e08030bf007464806c08007b50066e480200800905040a6c80a6bbf1a000540290e80062287abc006608249f1000d7880a07bc888003e7b5b7c001208045ad0120688052064d4c00720806023000600804a03d56400104d577c0098c68194001e080416500172080460801d7500846c801213d4300096086b897000024805608012cd00c7b883640803bd10003f0817c1087880024879d1000220805a1f0002ac80120b1738006c0800b9902c670839078e010006c08024dd0dd868809c0801b6500216080080802ee700269080127e0c5c001208004d50ef078801e08017d500433c808808230b100045c801e08001c1096900808c4c06b80024080017b016c608016180000d63e784801208016eb017f70800808000e3080010f014ec1005a08017ff053fcc801e11179000f608007130302a480460879357000108806c080e6d500030080c0,
  0x1e9100028288fc000080800df309d730800c44ddd8000a0800a3100c51c800c0a368c000c61974c007208018ad011b5080aa080006b0327d480ae03f14000065ffc2c002226a2d0008c03b548008208088370075cc805a046260028a080116f0057a4802e080fd5500081080381c79c0007ec3d0fc001c03d29c018c0689dc04a00800bcb001c1c8004653bec0056080011957fb0080161000011080001d71b8e50036080070908008db001fc9001408002ef08d5c08018042cd00004023f5800260226b400ca64b8280110075e98026a0803d3f00946c8012080051b003070801c080517900067880541ab3b0002a0824dcd0001d48060be2b3400324acd38000408000b508004eb02b651003c09089b3000018801a0800e7d00161c806608017bf003538806c0800745507b20801c080470f0015788104080076d17392083b805edd0002a8ae52c0006,
  0x70466400243a14840020039d7c001e0afe08000615640c0006754c1000640802ab90032e880c608041f3002ed480420817c590002e8802417c1f0005a0801837014ea480f036b34c004404244c00281ec9e4002a1e2eb002ba023e6c047e023700003008002b3019e60800c155a48000c26b2300026080ca37003c34801c080ac2700bc3480140800883013f4c802a0800bcf0015b0805a08217ed00016480760800e090080708072080988100957c806ebf5970003a0802405074eec801408003b30042dc8012080020b00b9f08004174bb8002c080005323281080183c04c0001c0800463779d18804a03784c000439032400fc08031f709c9b4819a080259d00604083e8082acbb0000f0802621c9340046080004f0777488038514a180012db656c00a808006f111f33c800c9a870400640246b4004e08000ad7f08788014,
  0x80006708000c708b3f9008001e7e800820c04bc00f208018fd0346c0805e080018d00cb9485be0808207000e2880060801b591f9bcc80620834dfb0000f880240524b0012a080094fc05484801ea51620001e0b5ecc0026376a18001e0401b4000c080e9d7001fac800609da1b1000008801e3f8d2c0024065c14009c334244005e2acc0000141d5dd8001c08000ef020460809e080120d05602c803414bc44006c0398dc0012080033705d900800e1db9dc002856e344003803e644007c080046303e61c805c4c252c0054087c48f00007480880883737000024806cb1090c023c100754029208052c30199088164055b80025e0800f0b01235c8004bd609c004808000470d94f4804e0440d000380261a0000a0e0ba400080832ff900043c80120801337350f48805ab9efc4001208001e7855800802e080011906630c803c,
  0x10a39c003c0801cf300bbe4801c080035b080049d00f955000605ca9000120803dc100044480260bd92000780804337025f3080524bd344000c080d03d0021cc802604025800344c80c0007808002656d7f1080300801915029550804e10665c002a080004f0bfa0080060800e3b04578c8122085864b000110807c08003ad1d4d98800c562fe0001408080bd010328807899302800067261cc003a0a01280024080015d00e1c08126080030501d58c85700849cc00320807c49009b50803a080098faa4fe480780682d4002a46b5b8006202b7e40034080055d0506f4800e499bd0003c2f44e8002208004ff0116f480024b16d000b8080009d08001df01e6010050080010701a6e0806c0800a1f07e9b8810e0800f4307106c806a0840e350002e8801808008bd06d278801a08000bf1dcd2c800c08076db00026c801208095270001e8800c741b200046cd8da4006802bbd4002e,
  0x156ad0005e080d7b30012e4801a08057a900082080160c729c00265ab798000c08036230353f080240720b80006081daf700014c804c1f0eb4001417686c00124bda38005e0800d0f003f24801208000650ccdf8801203390c006e1442980024195d90029202c58c004e0800aab00843080da01c0e400ae08009255a176082c208003f513b1d480aa080984100eb5880a04e0d3800020800ffb003c14814208364ab0000c08012430cec0030080766f00663c80f2a64758001c0801693000ea08006080410b00750c800e0801df909dfe8803c2d53800036051184002e01ce18000c08040df009420809802e67000060802197024f44810003d10400420806f2f006ea080660955b6f000024803e020588021c095a1dd00002080220803a2b0045b480480802e070ab324809834a644045c0800bb7002c5c81c808037a300266c800a0800949399000801a,
  0x974a4f00002c802e0592e00018c5c6d000180800035080021d0474c1000c08012cd0b326880660800bb75de8bc8066081ebed000510809608004fd00ee8c8056080025906132882ca3e8f1c02400802881013de4800a066f3000020802add00070c801007404c004811a24c00081aa8e400520421f80030080467b0172f8806e080102501b3c4803408001af08001fd0c06fd0030a05354000c0800281254874803c0439a400327c4930006c0800503087b38807e131d74000a508d8800ea08006fd00c234800c0826c0b0001a4803608014b10070b08074082731d000b188012039fac005402cfa400160801367286fb08030ab0330002408000350566b88060078e28007e807b7c00780801307002a6c8200080637101ad1480d003233400c62327d000b662fc8c013001e804019a39fbf001a27d7bdc003008007cd01476c8036510a800038,
  0x8043af01903c806c86813c00ca0800d01004380800c080763d006f788084080034700d920801a08012b307b6c4805a0801871025be88054033850013008001c91362f082e402dd78012c08000c11497508096080b1b90009d48052080004708000d30c1981000c08060f5003828804e080032903438c80140800751018664803c5456b4001e0800ddb7d6090801c08004e101345880240801a4d005310804a0805ed900653c81243ccc9c003c080a5530026ac80361d37900024080139301231880800805c05018f988028081482b0004f880a217fd54014003d43c00d294e8500300080025701291080d8080013d011600801c35aeb8000608002a502fc7c805c08007c9090a9c800a70dcd0002a445074002608003c730f7f08078080009d04f6a08004080035f02797880260801edd09e48c815606b86000d20803a4b0004048024080b4770006a4801c0800eb1034ca4802a16c7b800c00fcc4800240802f410524a08092,
  0x2bd94c0104080340f001bd4801808001672577ac800c05927c000c194d04002a08055a901cd38803a0800ffd001ecc8008080601100565480f0082a0a700008c800c03ff7c001e080373f07e070803c08052190008c88048cbf1c8002408000ef86c0e08046036a74001208162c70017d0800c21c168001208005810133d4808c08086c5005e34809a08015c1000a98803808cd6c3000088800c071b600034136f080012076df400320800f4f0cc01080544d3098011803322800563fb11401b008020e70374fc808e080028308fa3085d605c76c00060801147001fc8801a08001eb3003048004080009d35ff64802408005173b42648012080023905b6b080320346c4000a08001fd2160a880540800ed5503c7080140898411000068803c1a3210001c2d5a78000203319c0094080030102c40c801e08003df06bdf0801416ea18000a0800bdd00899480620d48d000a2,
  0x8072800220800cc70fc8c4801808058ff01659c800c1a76240018080007108000c701fd35006c08043eb0018e480300800ae70155f4804a175420017a022fcc0282406928004c0801619000ff0805a1282d4000e034e80001c08007e1002298803e038d94003a5234280030053868005408002e725b5108054039168005c033ef0004008000250800029133b31000e3c4d1400421da2f000880803bf502d3c08014080028d142468803a08012b5064c1480d80457d4003604dc5800ec03d370013201becc0172080013908002390a48f9003e0bd697f00000480d80a312c015ab6026801bc063390000e08004eb00e5648012020f30002a08004550bab5c80100800ab501f8848078080d4050033b480728514d800080b4a28000a08000df08005a702790d002a0805eaf000cf0800801bf80004006b700000e08154ab0002ec80523e79c0046e,
  0x8336a900012c800808025b10121f48010080e8af0004148024080017b08001cd0c2a2500a40801f990140ec80884f8774006e30bc68001c02db10000208062090074cc800c09e30c0012033e5000160802e25016e3c8030080163d00a53c8026081de8000c080c7390003208012c60604008208004ff010ed8800c110ee000fc1c20a80230080947b000568803a080059fae3c248176080015da31f188012026f3c00de080745d0009588360030fc800a6c37eb400380801fa50028dc80f00806b8900ce2c80120800aed1e3608801008010a50010f880180615d8000c08008e9388ce080ae080421f01cf2c801a0821157000eb0803408028810026b8800c4bdf50004a0847a170000a4800a0801e490e11f88024080033715e3a080069b7c240090027c84007e080017f00c28880180800101086bf880300507180008083e3350001b880a0080344500331880620809af700028c81da08192af000220815c,
  0x8114070004748032080115f00188880a21aa9ac000615423800400800ab50043c8803244ec0c00067540780024088d7af0000e08006cd533400220267300074097821700002880522b2edc0002089f0430000408054181fd8006402bdd000b60a1ffa9000014806c0989c9d00001c83300802fe7002ca4844a039da800120848af700008c800a080031d01f86080120800971492084805608003d102fbf0801c08024a1003768803c0241e000842970a8003834ae18001608005fb039dbc801408002e74323d48010080d925000ad4802c080045d042604801c08009e30fce7c80180805fe3007f74804e043128023608033a30023e48084080044908a8cc80520800083139e0080a86dc5900044247bf800485afa7800640801183033090803e083e3390005bc803467953c036047b7040188a1764c00a851cc74000c0390bc005408005b314b7ec804c,
  0x7026c0018208069d30004548076080058f15471081be01b3a4000a08002c5c6aa40802008004eb0057808018080175d0ff130803a080146f136c5c80120255a80050056b58001208324cb000094801001c0440072023a3001a008022bd00079080f608001010af5648136080363502302880bc08001190270a08046a5d2e400060800ae700acc880180805fcf0004688038077a6802f43f8cc00094b98428000270644400048a3f24001a02ae18001c082b7ad0008a0800e61a0fc001c3db60c00ea08000291f6cf88026080006107684c80ac070fa4006c080009701da3c801432546c007804c33c00580806631003ffc8026080352d002a98812610e01c026e080061f970ec0803619fd6400180800e1704d4fc80920a9b80013c0811f63001bd883602439a800b02aabb8000a08018d9001e9c800618cb580018d255980006,
  0x3a73d8005e08007cd0795b48006080121f0174f080500591d0007e0800b0300a34c801823759c00048884440012080011908001f7017d19002cb29700003016c120004808005110fb510805408023b10c2a5880060e9f54000402fdcc008698c8e8001eb78e4c006a080071301c4288006082a0950000e480bc080dcb500275c8174dc62c4033086b5dc0384080011901a14480042928fc002608085a5000850800602fc2c002804c4340018080015b0173c4802a08008690af4d0801802520000420816b41000bdc800608113330002d08008071c6000a00205e000022e68dc0046189570000c027eb80002160204001c01d82c001a67c82800600800161016c7880060803b9b0295f481660881100018080032909bac082e40b1bb2f000008805a0bb1e4006a0806e9f00dad0802a081eaf300012c80aeba09c00180,
  0xdadbfc000a022350000e026f8c00c01b307c0054139394001e08088510030d0804608058f10199bc806e080116f00243880400800b570103688042080526d02148c800ccbce740086080091d03bc808024082decb00011881420802d65000ad48050080063d007d6c80101d721c0078080057711304c800cce0f7c001ebc061000f80800f4d05eb408154080105100673880cc0802ce9000a80844408016af0f38288044908150000c62bb9800040802a4f00d5f0802c025598000a08000d308001b1014995001a08079b100b15081380800bcf5558c08012c7b0c400cc31d854000c0d9034004c0803307004efc801202acf0007a0803be100c4f480120807a5900596880662cafec003c0800e3b0013248064080003b0800059151b85004e0884a43000030801e0dd28c001a080011b07ef80801e080a59d002dec817208001cf01b1e0815c080013908003cb01108901c2080ed4100033c840e04cf6800f8,
  0x80096b0053d080260a940c00b40800c910090ec80340800167503d3c80380c79fe3000004801e08822eb000158806408005ad02bf8080020804e17019744804602fdf000320802195000f64800a080276d07672880140800b99652070810c08010c900d938850c0316a0002a080169707db64801008004a901f58480c80803e1d000584805e1b1e6001dc08001a500cfb8807c0800d030084f08008080055d0042e0804608156590008ac80020506b0004c1bd728004a08bbd4001c08013810030fc800805a664001603bb5000541afd78001a08000e55df8a481120801d4b0021f0803208011d71e39c4810808142b100146c82325a5a780186081565b00021c827009cd5c00260a996000100800b2310b840801a9bb09400360f47200136080fd0d0004448002080018501d6f08004080bb2d000eb8802601d21c000c4fa5940004080836f000e94801a06aa980058036e58001a,
  0x670a04010a080d7fb000890808208060cd0016a4801408121e1001d0c8258081ed8d000afc865a080080f7b9a608036080448302d4dc803408001f3121e0c80180812b570028a480240800943047694800c654cfc0062088855b000028801e080673f01291c801c0f62f4007a075fd0001e08008f5001cac809a080017508005ab010561001e08003ad00749480261be7b8000a339c8400e408005db016a9480984e2d040016067920001808011a701e630800c08006f10e4408802a0802519000984809e0f3778002208097f7000b64804201fe0001d61b6d5400580800fb50625a48174080184301cfd483a40802cad00a52c802e031bd801dc0810963001c60807605a71400448f04bc003c096ea51000014800c08001f32c9a4c800a23ba880020173378004038302800386831c8007202564c0004080024b031ee4806c08505630000b4801201d910000c0800025190ed88084,
  0x108698016e0801d9504274c80300800dbd0010fc80a608001a308d2a08042411f8400180801df9083574800c76875c006208254f30000708034b823d800303470580020081188d001888800c6fd690001c080040702fb98806c08009890017a08162172b9c0048080028300cfcc803c080101f03a8fc800825912c0024080e66f00037480040801c270012cc800208010912e52b080360801af303a10c80900800e0900d54c8082080a49b00036080ba080132701842c84f808004a309ae84811a08000831687c8802004217800a60800593006edc80200801a21061bec8042a9137800281387f8001a0801ecb040b2c80541fa5c4007e080ff0700079080040f06d80056080f69700025c8030080aaef009b74803cb2052c00120803f3b039760803a08009a3071dfc80420807f8d0007688038080060d73a5788012080041b00727c802801f17c005c08024cd003fac804003db2400a808028210c747c803c,
  0xa29f40090064f940004bd1dc4002c023aa400be0df0b0023649feec01cc05d1bc00a208021c106f1f8804e2e250400240c038400600800c11a3794c800e8657c800060854a57000064804608004c7115350802a14bcec001a0816f1b0027f8801e0bf58cd000004800c0802a130b246c807808016bd001964807209034005f40800779175858817265fb14004208000e90bce50803c08002770487c880442f4f50003c080009d03c26880840803e05000430800408004eb139668804a5ad0cc00240c30c40004088ddc0024080006508003fb06b22d007e080063d6c54c080620847fc002e080178d001260800608001bb041a84804e08440210001f8802001ca78001c0800d4f26a18080845fa378001e0bb73400140a649c004c07b78c0050200f6c017eb3c52001c4080055d05744880600803c4300048881c6065b7401b2,
  0x1dcadc0108060614013808027b30347a4813e090063900003880643512a0000202c5fc00360800599002e30801608001cf080025f00b9dd002a035010002a0820d71000414804a0800a75bea828802a08000c704c52c803a0800551002b80801a01b104000a0802a6d000648801e1570ec001208000e508000ef011a79003c08006530048608104081e611001a78819c080008b0ef46081f26605c4002061cf94000a0833f850001f880c808029d50920a8825244e7a4026208075fb0027f0809608017a500dcd4801805e53c0026051658003608009590407ec8042db0b78000a080024b01101c801e08014b70095888032080b4dd00017c80180801b7300581c8010080350903069c8050080a5fb0019b4803c2fbf8400280800b9315b97c801e0873c1f0000f080080808c8900386080a008000fb0550e08042135ef40224179444019002418c00aa932c2000060815b29002764807c080006d047e5c8008,
  0x8003730d82a0804a0810da5005254801028d184000606e9a0006e08002b301082c8178146ff4002608010a5005b58801e0c41f7f000004804c1fe09c02e208000b503bcd080120800b8dac9a7c802a0800329081f188042080007128b98480540955bc0110c1ebec02ec06a47c00142869540034080002b10443c811401eb040002081f0d5001028802a08004d502af2c801e9f7448001e03748c00780800a310018148030080170f000ea481140802b3f023e84805a0a3b200040216ea0001a5b253c00340e0b1400660802203139f3880a20ac30c900000c804208004cd32523080d401a258001c0b0130005c08011f50ecdc8803c08040f7014660801c0800761008d188096080033b007f4480201b787c00a01ac844008c042b14017e0cfa3802c608006a105e69c8042355e58001c081a8b70011a0802c080359b00054880460800a9300480c80ec,
  0x8007bb657d38803c2014b0003c080074fd7bd588002080065b124904801cb9ff040020080010f0800233013025001c08088eb009f5480501013cc007e08018d9161dc8801e0800089080010103f2ed005a080ab0b0003f8801e081fe5b0001ac807e0f3b6002bc01aec8004a080124100301c8042080005908002bd03f25101cea192f4026208001d300855080600801db30b19f080060d4394004a08005e7023bd0800c080975d00ff28808a042ddc006409b4baf00000c80200477ac00122a1cd80016062f34001e9082b0003603561c0042080006d0794a0806808001cd1a4f70807c09e47800021604cc0160582aec002a6468c000181821f0003608008f9001ecc808a0801bef07e8108054080119b253728800ec8172400961c382003600846a9f000160801208003c7124e7c8012b1ba2800040210f0002a08040910006e48036035550003808016970e7da08040,
  0x80062300409c80727d94100028080052f003780800e0806d5d0105ac80f0080101f00280c804c48d3ec0012037638006209de62100001481120dfe6000240800287dda3d8803e8cd28400300866d03000104813eb3fa4003c606741400820801051048810811617cb34001e080134900c818801c080b49d0002d080127ba9a400140e030c0022080521f00b880800210dddc000408004bd04aba48014080148d005f5c801e14671000460802c170039cc80480801d4b0e202c807a08009850466008024c2aec8006a0800b5d0383f4812008220810005f4808a100001d2d28508570081a30900057080f00800b930e0670800c02ac1800380de5a800c614d8d4005483cd14003008018e50038a4801208003c700d2708006080431f0029fc801c081e5b100060c8012080018dcbbc688014270100008a0800b1100548c801e03b570004801df6000c0080026b74aa60804c,
  0x7e5640005ab1eeec000208012fd15432880120800f59110b9c803408007b500804c803808001c1063e848004080263502352c808c039124004008005cb087864800e0800251006cb0804c4481280032080918500bcb48072080269b03fcb080600802429000790801e2b3a3c001e08006a30351c8800a0804c7f01c7948020880edc00360800b89007268807e080326b021304809608668c9000050808e0b84940032080222b002770800a08264a90002ac804808006d904092c810420328400ba0ac2b0004e0800aed27a064817492122400ee080006708001b71b7e91003208003d100df9480641d8e3c004a080116f2fd470806c08054f70007a880a008000c70800779016e19009807e098006a080f7a500036c82dc0825b4002acc514800960240b400980835b9f00020c809a0800f29052098815608004b1005ab4806208405df0001d8806a08bae3f00009c80268cebb8000a08688c000c080c5db0047348074,
  0x8029bf00098c8094350afc009ec03080002a08020b10039bc803a080366b0037688068083398b000698800a080163902007c800c14c91c006c08002cf1998fc80120210c0012e08069b5000494804e0801607004ee8805208119cb001bcc8104080022d0479e481180809b5900048c80d4080076101fe7480a008007eb09e5bc829a08000e308003a9059011004a9d26ac001e080493700d60080580803923000ab080021a1604001c03c5c40012080094f1dc130802a6bc82c001e080052701d460801a08011a5050edc80786234440088080010f01182c806861d23c00ac080187d00657c8062080002f07c1c0800c08031d508a4a8806c0a463000ac08001b700c8288014080189b021430800408b9f170000188062081101d0000f4804edb20680064080305b0140a0800c08785800ce0806c1900200c80b40837fdf00005c80060261680030080bcb7008ac8804c08024d90a0380806608640c01b014697c050a,
  0x805b1f000754800c2dbc84001c17cacc0006d94f280072207954004207c2f000124bd7040078087d46b000054804808039a1005574801e08038ff000630801e0b0d54004e0801297091908806c080cb9f007080802a0806d0d00062480e60802ba5007ea0800c0801a05002f78800a788454000e0288c80016080341b007314800c0a61ac007e088679d0000d880a209bb2c0030aea26c00720802ccf0071108008081f141000640807008000e301fce080020c5714001848fbbc001008277cd00006c808a080683f000378806601a1b400060801597042360803c08004ff025e188048048ee800840da970000601d40c003210000e50adf20807208a56d300003480bea3044001ee06361c01b408ff4c01f40800c6d00307c80820802f8100345080080800a99009a00800a0801c99015d2c8014083649f0004cc800c0a78e400900818d5b0021048054,
  0x99677d00002480d4080012509d7a4802408004190154b4807208006d9005620801271e75400522eae38001a6fb3b40040080254b000714801e031ae801340801cf3007d80806605a55c04aa08233dd0005e0807808339130003108022080134f002b74801208002a508003f50163c9005a08001a5046014802a03bd000048080006d03105080260800223016a24801c0800d2136edcc803c0801253000ce480545ce65c004208024af01dbc880ae0800035061734808608021dd0569208036083b93500031c8046080040f063fa88006087613b00002480060800b2307a13080c80a934000880815e3b002fd080140805507000a28801608017e108067c80302093c4001804d69400084cde04004608000bf015870806008001a3026eb080420800ae7006bf4805008dab2100002c80ba0d90a80022080aa1500540c827e249788006c08008710080c080b8057a500060080098f021570805a080c9e300012c8036080201b004050800e,
  0x809fb30001c48046057c18017c13445000d2033b9c050803a2840030097cd40026080100f150cb080480ed3a0000408000ef015378801a0800815038b6c801c29dc9c001406c664002403f7e400541478bc000c02047c005205c688001403407000b2080122b00102c80502388f4007004b0fc00240826b990000cc80660215e80138086f3070000a8807e02ceec006805f78c0184033b940408080094fca106480b01c36540034464b1400800c6ed400420786f80090099de8000c2d1ea0006c110d680060196618003c085f44f000070800a080006d0bca24800e08dbba1000020806608008bf001cfc8018865a14001c15f894001208000292e7d1880689b798800180226e8002e0801cf90d22648026080f2230002e0808e7f1ed4001a08004930045b0808e,
  0x8914ad0000cc801e0800ae71f49408312080006555d43c81f808030910008dc802001f0cc004053f5a4001a3827c80066081d575000fa4802a0800b7b0a2688803017b7f800063cb1c40022d0cd28009862c4b800360800d013dde7c8028081642f00036c80140eb12400c0080b131002d64812a08004d502da8081d6083ea61000544801008003df0040a48038871144000a324ab0000802aa6000160820ad30000b480320804807000370800a1f46f4003203b038006c080121d0eecc08052080872f01278c801408035bd026c3c8616a4f508000e08004d5004dfc801002697c001a51d0a8003c0802669001820803a08063f50011048012158cb80050635c68003608009050263fc800a13fcc800128318040050080821f000f34813202708000e808053e90044708120032c70001e0d347c00020855cc300005080280800dfd0c13e08086,
  0x31b00c011a027330022a08637cd00004481260c58700018074e60001208025b1002abc801803da0c0010080826100dc8c80146c373400126d7420000457a308000c08080ad0015c0802c08007370044a8800a080a74500993c803642898800080800d850cb9f8804008001f7326e68805a0800a57002604803c03cabc00ae569250000e08005c90669c480420349d000840808ddf000f28823e034e0c01be080016f0372d08058080015b08d300807e08006492d21e480f80802f8101d38c801e080026508004270072f9000a080c0d90086dc80060814927003198805c080003b0fb900801c071148003608011e7002e8c80980a1354008808073df00021c809608003d112cff08188080741b0003a080dc080e1e50001c880662802b40036080043f076dd0801a0802b7b028d2c801e01e680001e5ed2dc004e0848c0500006880060487f400a2080002f055d4880dc180000bc84ba08012,
  0x800239080028d00b0dd008c01b334001208022db00eda080ee6349bc00780810b8300038483ae022cc80080090268002a080bbf700987480341faf94001408004a3005f7480300c87555000004809402c5ec007808026d5008b74801e080003508001010b5c210012080044f00fd8c80187ae2e40026078c80007208264070008a48004080099b00393c80de08002ab0056b882a808006fd007328801208038c5005fec8018080022d021de4802e0b404801e60814d79001bb48378080a0c900714c80081ca08400900801997011f548042080462500fe38802a080813b0068cc800a1a2500001a556b8c000c02114c008a08002230bba208070029040000e89567c001208004c711578080100796e0002430e3580026055c9c001e9197300024080440b0055b880ae02faec00a664f7a002c6080dccf0008cc81720806c670012f0802a0800355068cf48020055004013c,
  0x8008332d4170807433c058009a0804561038a84800c080135706b93480086c5f9c002e080af6d000150806e0832b2500011c821c82a37404e402cb14002008008e900721c801c0da124002cab613c006a080112d0031b0801e080534100083480020800c5b0085108094080847700ecb8804a3d4bb400960221a80004b52d20004a49165c000a0ad2080014130ed000a608000b502058c801e08000f104f2788006080387100090c8044080098f001b1480d20e4a3000b236e7b4005002bcb401de03da70002c082ae4b0000988426728dac001e08013f3001f70805801b0c00002132724000418e4fc0024ccbcc4001208041e7001998801a0806b9f0095b4801008a549300005480920801b41002ad080c00850ac1000350809c0800977003158807c17af60000c0803a150327d8803c35cd90001e08094130090cc81dc98303c0040,
  0xce4d5c04400802a2f002d5c80c4086f7c00140203e4002e080028d177870806808096c10001a080b80801d6300093080380430c0006c7ae618000a03d7f400089d58140070080044f01c914802a080001708001d331635100a8c5e140003801cbd0008219485c0006ca82400008ca7ad0001c080033b01669880180462d800500817a3b000fe8800408000710b2aa0802a0800c3148e61c802005e564003408006f7002a5480740800b89210c8c813603039001380810f57004020835c0801c4b00c388815c0a6a9002bc0801003057fa8801e0f88a400440808159005dbc802866153c0014635af40018080007f080021d03e795000c08237d1000274804008003cb080046900f6b500360800097052578803e38dbec004009017400c023b3ec0020080628d00031c80248f85c4000c02d1f4003408403c004e08058ff000348805008006f7002e1880ac,
  0x8003734c7590805e08126190005c4800c08003c701cb9c80080567bc000a080467f00fb588054080d76b00405080b60813927000de48154081723d000c0c802c204d34000a65187000020300ac003a274de8002013c38800163f7614002a080044f0710b880a4052390005413101800960800abd00c8cc8030080f6dd000104801e08208cf0006e08052087b479000024808a2c2158031e083cb6b0002f480144d444c00a608060850009a884f2ac227c0084080001f07da84805c08060cd0019fc803068e36400786d4fe400160804f0900bb68801808000110800025844489001408693eb0000808006d5e9e4001008008dd0d913480c0080151704eb94800808079b7002a44801828d93c00461d0568004a045d9c00060856aa70000688030080186701284880a201b04c009408020a1003e4c80f808003b9003ee480840814c1d0000ac80120801a93000c808004080878f000498807e,
  0x1ded8003c080cc61003140804c099267d0000188020635b2801bc08461000ba0806179012e6c822e0621e0000c08000ad08000e907ee7900160813fbd000774800608001372c1c90803c0801e3d01a5f88006080006120a4ec803c046e3c00120800bdd041df0801e083e03300057c804e2b8978002a0fffcc0152084dd8f0000a0801c08057770084788084080014b08003b9014fa1002608037ab00297480060b54bb300000880241800005385e80805808045af049fb081080603c001b0080258100eee0801e73fcd4001207fb0000b6b0b394002408001a303163c8072080017f131a8880100805bb10062e8805a031a4c00726d10100014037ce8001c1676d0005c156cf800d8082ca8007808000ef1d28388022741c0c027201aef000660854e9900004c8078080543502ab54807e082745d00069880ae080c06d0007f480a008332bd00009c8336481d7000140ba3b8003c,
  0x80059f20c1c88096080adf300616c813ea4753004d4108a78009a0a5152b00000c802401e024004208000ef0b57e8805a0801f67030a5c8032080021d4ccf70800408002590676988086080325d007f5480160388b00066082e3b100036c809c7eadac00e003cf04008e4f5ed00014080009508000bf8f283900a8031b38004e0737e4003a081716d000e28804242399c007432c0bc007c08000a303c114804408364810007cc809c080a543000f34815008001b7c6b66c81f004914c01f408018c7001d9c802a0c8548006ab42d6c00140ee244004066f11400120c51480018068c88003caef3c0003008003fd0de1e0803808001150800287029c51002808045e30028e080383ef630007224ead4007e0802eb7003470803608005c90304c4801603c8e8004808002f903fdc8807a2015b4002e0800043038658814c3d8f40035e1dac0c0026,
  0x801ebb000db481748a0d8402b608001c101089080060800b1b003114800608021c7000d9880020804bcb008884800c0807cd5000c34802808006d3008a2480c808390bf00037c801c0800bcf1712ac80146e16f4001c430e540080020974006652d5280012635b6c01543bf5440068aaed9c00822163d801140800a8501abb08066080d9570039e4803c0802c0900111c805008065f3001004808208598010000788048080024108db88803848f448040608001bb073cd4800e040360000c0802501010e88805a08024b50436e4802e18ee0801440800c2f0050d0801a080087110967c802a08012bf0d2188804c0b96d000322354fc011e5712900132b0654400b6080332f021fa0802a165cf400b2080026b01cff880c060ffa80032080789500fca48022080230b00c180807a4bab2c0054086e30f0000a48040080387d0012b4805608002f9015868803a0b982c0026,
  0x80017b18c11480140c4abc0036425f5000600801f0f0112708028080000d30ba008006080061f1dce14800e0a9199100000880060801b2f01133c805ac2fb28006c56ac400052080103f09683484fe0800aab73f7a08002080105100259480c614b2d000060802e5b0b71dc806a041730005008002a10075d0800c3bd4a800960800347049d0c80120802897003c28801eb77dfc00180802a6d02eae48010080076d004d1c80360800ce522cad0800e05ac4c006a0800083027e4080c835b9300018049d8000600800409007f408030037e2000e4b8a03800041a115000060dd43c003c08006d90407f4806e0802e25028a5080521851e400140800ffb0775b480660802d49005ea880180800d0f00146881a8a2d63803305187d800020564640012080077908fe7080dcd4d1f8000e02f85400060807ce50010f0800c0805f090005c88012a3f4840018,
  0x80675b00755480120abdb001a6081370f000304802a0803a2b010670807279418c00c40d4d54001403f88400100461f40012022cf8000208019c700d99480ee08032d1003a3883600800c770283c880060802afb000b3480ea155e680024080023b00b790803c08019a3002bf8800e0cbd740012084e9c70002a88030207c2800901f3418006c43e9a00046020634017ad37ee0000614cfac007e8079d8005c83b520016608004cd2eea8c802cd19a4400a8083e4c00600802cad000fd4801e08005d50800679005e3100600800f4309f1108060b6b9d000480802753091d6082100800f6702a1c0830002b3c0004c080074b00dc3880060870e8300003c8012383ec8002008012cd024c98805e0815c3100140480060816d330015908008433a60008e08005b30cb994806608002770800287030df900a20217d4013e08a078007e0800377022e9c818c,
  0x2c244008c01e0940030084357300006480ac414b7c000c0803a1303132c805a08044bd0011a08036081092b00068480189cdcec004408001b101acfc802805283c028a08003a93c7af8800c08004431b3a40803a0466a40044080634f00cd4c802e0801bd71344488108033318001a0803fad0005cc80100821a3f000a8c809e14064800520800067055e24801e08002f5080046900610900449b0620001008008f5007d40801808002ab0ae5708042221b74003618df2001264356cc039e0e3fc8002e0d02fc00260802d0701193080308d185000e808cac0019a04d03c029a08bc28000606052400600800b15367d248070071cc4001e08010b10c5f70802a0800f6b01379480900304a40024be0b6c001a511a80003c0804dcf004cb88016082ceab000684804805e32c00060263400068080020b0088d080581b4bc00096,
  0x801b6b1d637080620b9804006a0809103001458803c080006d15c3c085960fa354001c058224000c08006b908cb74807e07456800720619440026080ea89000da8802a4e9f04005402aeb4000c08000df30657480120806791018d6080525b87a400320cb908002a0800853060e0c80a008032290018e480206f0ac4008a080658d00c250801c08b4e8005a0813f030000b4801208001372348a0804208243890003b4807e080025f037aa0829c0828fdb00095880e8caf698001e48d17c00480801f0f0143f4803203e9080078080092b2259588016086f3130000fc807e080917b0013b0801808005990052e0800808162df000650806c0843c3f00011882342ec990018a085c4b900006c8108080281301146c805a083d861000198800208080e10003dc803c0804dd700052c800408001e700fbc4803208000d3048370802a0803491004e34800404488c006206235002d00812b6b002830800a,
  0xc017000180801231384340800a12c81c0060083876d000294803e021b900070080dbcb0001b0804a08001fd080028300edad000a1e4f08003c0803623004ad0802a080019121ebd480020822ccf000358805808590800268d98cc00780f208c009c1a056c013208001f30121108180080328d0011b080c40800301074fb880e0080067902489884b62348e40036081fab700071080040801b230019f88024080008b08ee6080620803f0b0554e4800a08053ef0049088026080007f0dc56480460231900030080224f0006f0801e080016f104cc4800c04f59c005c080017f080045500db050012080035b0375a08058080004f08005cf06f511000e04da2c008808001850870fc80181b7944003002376c00540800ed5002dcc803001d364000220b2f8004e1494ec004208035e707e89880a00800eed352878802c5c2af000ee080008302916c81ac2d596c000408006a100a7c4800c080024b009fcc8006,
  0x8051170240a0803c1da0280024589d60000605828c000a14334000486240900060080103d000e70800221affc0052080258d001ed88096080035507ce548012034b48003c08000e91ae50080860806cf500a594811e0812ef5001f6882d24d2b5c001e08001f3016fb880280806ef900022880440801da50aaf00802208000970800823024bf502ca080006708000a74d43a900de0800e5900989480aed3d670001808008c317aea0807e081825100060c807867667400500801d5d0016ac8082080061f00f7b0800e0a8d9c00480534440048743f14001297cb10000c0803fd3000a58800c0dbf40008207725c00140f75a4001e080037300cec8808a0802803040774808208001b7047340823008005ad002e608226081394f002a0c82ee080006516f188804408051d3028af08030080091d0052f0803c08000ad1572f880241a3cf000b4282938000608007bb0029cc804065f8bc0056,
  0x32277c004a0824d61000440801008057e50020a0802c08afb17000068800c0554b000786c41c00108a9e31000946dce48010408000ef10bc8080580800a633fb01080020e267c00160886ea300006080f62cfde4005c08016ed02439480340566c401ca72b600035a0901dc00340d6b9c005a0801d53003c308008d7b5e000220800dd3002acc80320800119d253088018293ab800c426eec0003c08000c1206448806008007090e8d288048080135d001758802408000e52fd990801a080dc5100115480822da038006e65465c003c081333d00100c8010080003b08005bf0400750008080e84f001a5c802e087048006e080184d001d548058080d20d000b6481403e8b74034008008e1a74ffc80c80e3384001c08013bb065bd480b4096791700000c807e08003fb009960823605d3ec003608029a7016448800c080050b043f3080460256d4001e02bf980044,
  0x80177b003858802a0800125080036d04be4d005c080796701343c803001cdcc000ca5bbfc00280827c550000e4802a08147790022e0804a2abc5c03c4080230b0a9944826a08009850516308048080050b870c608006cd8dd4000ed956c8001e048794003c2bf7fc00240839d5d000074804c2c2bfc000e2c4a58006a027d7400a40b20b400403ac0ec00440802b3100ef24803608034450029788088080016f010158804ac72ee400120802ddf017290802e1c27d40006438048007408019db15d2e081ce081d9ff001714814208100c3003f00800e080010708001cd019f85027c2115f4027008001f700997480280a97ac007e08001250ce4c0804e08069b300d0bc8012081cd83000f008012080cac9000444802008007e11777948040081ce650001bc802c3dedcc00700f7d6400360a8678004408080f50001d0800a08568750002348024080062f18b004805a08a6b3b0000608006,
  0x1db28001260c5bc00e808015c500fa14809e0809c35007498802e1f7cf400920808285003818801605a18c001aafb898000c431ed000a007701001ee147cac00ba08000d3031c40801208013f300117480361a1bf0002457f72800ca080018505265c809e08028db0c3bc8811401e170042a492c6c000c7bd4f4002021e1ec0012028520000a0809df10002048042080061726d6788098044278003608002c502a3ec801c88b9240006164448002c024b50000a080150b01796480a808001f70094d4808a62359800e0081f609000d5880ca085209d00018c806208003d1018a408012081b6a1000334801602f8b001b8080ef93000100806a08021c70fb4e480143c697c01d808039790010a4801409095c007802e66c00160800097080033704fd11003e01ce34005808001cf080026b02060501c438eccc016c08004639d02fc801e,
  0x62a3cc00a80b190c00a2231cc000200428000028073110002408000ef080031d02a6a9002a1728fc003ca5efc400143650ec001e190f780036080440b00129480360800b570054e0802e8af9b4001a08016d900f55080125ea0cc00401101e400b4080a57700462c80089e195c00ea0800f5b530120804e08023630306bc8006b8ed580066820c6c004012a68c019499147400060a03d3d000008804c09f060001e08004fd0031ec80860f9a580102083d55300023c832206f75004320d58340020b3b154001616c5c0003201db94001c08013270014dc80020804f090004a0801208001392c63d48022062c88001a0800d850b032480120800a9900ff20800c089e801000028801208032c901eacc800c0801b31040a9c804608019cf142080801809af50003608024dd039834805a080041b0c1710805009cdf0000c,
  0x1b88400100a9fe1500000c802c081e4c1000ca48016080021d117ee8801e0922d4000c0800b1b4ac9c480384b662c00d21c1ea000180811401000290800a080425b019b9c801a6cbf68004213d69c015a0cce70003e08039b30003f480b404bd4c004c01eaec00c008002e7051234825a62c98001540802c0905224882221c47e400de084503500025880c00bcf58010e0800b3f298044802608001a500cfd0807c0804b49003858801a080069d5b6544801c0815f2b0002dc802c02dc74001c02178c000208099910018b8806c080063d1a8ba08012080004908000d30359d5001e0776c00036080f5fb003004800c080034707c65480069fa6f0009608000a30dafd4803c11443c002a954b08003a04b99c0026080021d00bde8848408000e50678308240024450002008006a3002510c0480802ee7004460805e3695dc002a080402505c4908014acaff8000a,
  0x3d342800501b78b800fc0800acf5a5c3080d00d4cd00050092dd00010471ed00044080016101fad8816e1cefc4035808053e900e2d4800e08000650800239024381000a082c75500005480420802d6506f378801804ffc8009232659c009c0800a970a1284800c4e7024001008024b501487480180800bf5003aa480247cb09c00420680e80006080085900459c802a029328001a0dbdb400fa084471f000060802c45e88800060356d4001665dc90000e0801693002f2c806c0384ec00285f2e24008a081e955000258804e34359c013a08008e10107c88082080fbc3001fd481700801d1b017f84800c01e6bc000a0800f9502b788802a080025f08002ab00ab0d005608007791bc8a8800c0895ed500008080840800745024a4880641a00d0002602f7940016080048100cfd88102081f8910000cc843a080bf4d001c4080824aff34000e5e6420005a,
  0x802441030c54803008049df00527481b629128800846d51b000c802ee800184b1a4b80020114ef803b202ca6c005605e738000408018c701a8e08002081d82700058c800c01ec8c000c2061a400060800089080032b026a2100760800aa9001aac806e08016ed0b49288004023310001292070c003601ea8000082605d004800810e770004d0801008014bd000c30801e806a9c000c0800bdd05880c803c20c034003e0802c5700fc9880be0800a21008f04800e120910005208016330043bc8030080833f008b14805408023f3001cec819a01edf0026a4ab6cc000a5e26a8002a026d84009804b68c005e08004454ee4a880066377c4008a08002392f4be88006080147109480c801803d68c0002051868001e08013910e13ec80461000011c98340801e703fd40032096f11d000020801204d0d4001c34812c004e,
  0x25c7e000644884d800788f4288008c494e9001ea0802ee700ede4809808005cb0043548016080028108004090061e100a8080463d00135080207bb5700010888c9000480800f534f266080f80800c5f13f150800a7a0ae40018085c3110000cc803208005ad77fdc880a8082159f000148813877a988011e0801ca50d1ed482fa0800f07017cb8800c0806bbd002880801e048984000e100015b027b48807204c1740012a7fda0002a13eea400101431cc002408005c9052df4801e07468800240800ae701e1e0804a0833a3300016c80d80f768401ce08000b504a50082569a57a4005404f98c004a0800e950016d8803c08030010849a080700800025080002b065f410002043bdc00d81fd9ec00420800c0b105d48804208049d3002f4480ae083b309000338807e0833a7f00006480ac3893dc002647ace800180800de5004d18804c213540007871c9100036,
  0x44e96c0042080003b1174c0819c13e43800f808000c7080026907e6f9038e08000d30446c4803c0803dcf02bc14800203848000100838ec9000060802a0800773035e4480180800049080045d048f9d00120800ad902c238802605468c0048d27b64000a838a280084080148d002640809ebb5c6400a808000ef525274801e0808021000208804842c0f800340800fb50042008024465bb8004410543000160804b0d00111c80086debcc00480802e57000e24807c08001673d21bc83b4543384001a1fc870009c6a4ee80042082a109000154803c08010a300c79c8066080020b080028d02dbb100480800cb304a6c080d60292a40032080249b03b990802a0811be1000244800a0444a800480800b293f3f48809608000a7080026b130ecd00780367bc006c08010510068c4814c08026c30090ac80580801e0700128481880833b93000124800c08317c00460800989d33908802c09c41000360803e6300055c8012,
  0x801ec101bb24803608176f3000b78801073210800060801ca30024cc8054080327700354c8032081dd2500026080280800377006930801a080427d001504801208003011345288070c237d8000c0801d710048c08032b5cc9400160834fab0006f0804a08002d708003ad00d9f5004008f1cc003e0826db9000f2080cc08318a900009880220802681092bec8032080089b9deca080340830e2d0000a88012080baf100117c802a0800acf03e100803602399400720805f5d000f3081be1263dc001e07332805740800607055e30802601bb8c004c0b8be4001e02aa50000e08018851d456c80a60801a6b0037f8804a08005a7026aec8006757af8001e63f73c001008026cb009f0c802408006fbc8d264803e559ca8001c0b1030008c02f6480004080035599333080241dcce8001268c58c0054066dd4004ebc214000842249b8001a0c760c001e01b6f80042,
  0x80037708c900800a08001070bc8148036262f80002a08880fd000054809230a4a800acd2a8f000780808e630006c080f0261720000c3e85a8001a4bbedc00480805dad001814816808a641b00001c8012083268d000050800a080012501a25c801e0800347014dc0802c0801b730dad588022335b740020084289500008c801208005adbbf0408070080007f070260806c05fda800060804c990011f4803608020e3002f1080b0080763f00151081de08031d5083cdc84a4100001719fb54804a08000a708002bd0b3de900100acf08000e0802f0904304c8022080059509ff78c00205f0140058081564f000c0c80ce3a7f080010138558018e107404002e08013431bda10802c9707f8002e08274310000cc80547e64d4005c0815221000424804608003b900de30800219fd6c009c08001c9060aac80340808af100a1f480e054b914015007e374002208007bbaabb48848e0802f810312a48054,
  0x67774800a808137cf00052884860222b4000c090aec00481efe04000829d5ec00ac0800a3901dc1c803edc1350001205b82c001608006170f300082e85a8df000ae08028bb01f08c803c0a13f8300000c802052930c0036096c70b00001080360800b65051fdc801208032b30028a080163df884001a08b99b1000040801008007c33b3220804403684800de0c3b0c01900800493086064824e0801bbf088ba0801c080058f0040088012080470f008fac800e08413b900006880720800581005f74807e216d28016e080003d08000c584ddfd00fc08002a5080036d01bd0d001c030804003e0800d1f17b94080880801085002310808659f69c0010080063d00fb64805c0800dc943132c801608001f31b68a080c0128460001e08427df0002c4807208004cd05d300805ad59f0c000c86cf0401ac0f941c01362b46d0005681659c005e08006fb004098806001c2a800a4,
  0x80124702394c8036556f5000ae0800e2f314244800c080417700b7fc804ea0db80000e0688b4003c786f64003a1a1af800200802c410010e8800697f084002802dedc0006080024103dfb0804e080351700e0ac80ce08033ad00753881bc0811e2b0012a0800c0801d1b0017d88022080011b3261fc80247234ec0012080083f00c1388024080051b010470802c81842800c4b71170002a141414014c684d3401e608043c701a09881b00800c77010388809608489f100008c801c51bed4000c08995cb00003c801201bfd80060080283d01d6888006297a5c00080799ac00640802467004cd480320819729001c90806a080055778d83c80260802327081170809c08005cb289a68805e0ef55c002a028008000e69239c0082080276d02b7b880d2d2216c002a873390005005e1f000cc02f33800361fc51401600266c4002a,
  0x17f73000800808e1f0014908028080006708001cd300b41003e08004cf017954804c08000171391c480662651a000380300b0008408e82f50000288028081e30d000078817a13f464001a080f2ff000a908040114c30004897c0200270461a0001680800bb7004410802c20219800060800ef9003f2c803002bd4400d06eea4c03c8080134900a66480ac0811ec90037148068721eac00220415b00014080c12b001268801e02dc2c000c101b0c00183a7a040012080017b025600801e5a1e74006408000fb08d90c80120800d130571988014720790007008031730021f0803c0784c80096080017504b81c8110057bbc00d00806971000a2c803e0812f010001f080125678b40006080038f00c2c0800a025d1c0086421ca000160450cc00500802eeb0168ac84e634559800d8025e5800109dbb8800140809257001450800a,
  0x803fe9003db08038131440006407a568003c08005c91e228080f60baedc001417f96c000ab74788000c2ca540002a03282c006e123eb0006a05a654002a0800709009018809e0802c8701b29c80ca09307800ce126d6400282cf2ec000e0801f9700e9508076c75eac00081a55340082080003b080009d22c6b100061bf1440078124aac004a2328800034031d58005008008db20091880660800eed61550c8034081e241000bac808c07124c00060726a0000c080eb6f00026880d00362b80492249fb4008408044bd00087c81ac080156506c64c805a080224b0014f08028046e60005a0848f9100003c8008081f5e300014c80420a932f700000880d2062f24002808022b701479c8008080382100547c802a3ed340001c08000df14bb78800c08005777ab7d0806c237d68000808003cb008228800401e9000078,
  0x8005950083e88020c28fe800640800f670057008014079bc8003c08bea0003a08032b303f21c801e08e410000648b07c002c096e3e500001c80ca09aef430000188012943524003c081e9730008dc8006928710007a02e7fc00281755840054080cc9b003a148012026d0000aa080283d04aaa4806a080001d110a18810e97899c02e801e06c02fa0efc880060025ff8012c08005a703b6a0801808282d900021080543aa448001a0cc1cc00300847c71000034803c03c25c0028070b6c004408154d900323c80a81617a40066080e6ef0010b880dc587af000504c8bf0001c08b488005608027950022ac80040805aa30118a4800e0806c05000598800608001150800593022e1500421027a8000411d75000022b2b2c011ac42d4800660807f1300027480c60800347004b80810208006fb0cfa9484ea08008510040c8803c,
  0x804c0f00c0d8802c0804dd7011bf080fa0fae540012084d203000078802c06d5a0005e0803d210068048042100001f080007f147ba1001e08089110001ec80ae0539b800682547f8004208005150050fc80040801733000f5480480807ba9003c9c80300800a210f351c803e0800313004940834c08006b9030d98801408025810014808018080303700059080343f0378000604b12c00180802fab000ad4800e08001fd09dcd080288e44c00182080187f159a6c845c08c2ac700001480a20800a390140c0802e08001151b3a5c803608025ab08c0b8804e080090701e834801201e198000608df6c000e0949683000010800c0801915005668805411273000a601b1d4001e0800257759978801402bca00028080016705e650800c08f3db7000018800c08017b9013da08006a92b1c0018080503f0079ec8008080e03500310c80346ebd1c006c0a9284007e0217f8004808000e901114880320c5c24008e,
  0x8000e3010bf8806c3c7450004c110988006c70bd80000c0287e800560801bd902d8d480725f3018007e0808c53006cd480ca0800eef032b08808a0801345035124805a08007e1029b80829c0ef60800960806b0500b15c80540d27b4002e08000a30800593027379009208027ef0012bc80300800abd02eb3480ca08005fb04020082fc13425800be08007c907bdd4802c135fd4002e3127f8000e0211ac000608000c5080030102d591000667ac6c002408003e509b2e4801c021834005a080835700e4f0806608000590800071038acd0066155ef8006c02b20000cc0800b571e39d8808a0800ce501fb24800808014e701714c801208113650002e08022038d54001214dc78028e08010bb003f6c800e08264f1000680800c020be800d6080229d0029dc808c01c724011496625c0048058b14011a080080504ab18c05a1f8244021ac156f000b612155c005e,
  0xf9c5800a808032290027288070042e58003608011ef003144803e031f10001e8235340076080033b00eb688006080020929166c80263e5f700030080c5510005f0818026b45003e4080013300c5f8801c234750003c03b11800020841cc900053c80040801bd10122ac802c08023f3004d748004080058f061f14800808083d7005ec4801c44cde40048083cc3700030c8036080136d007338804e0550d40014081830b0000948010084151500006c800e0835d35000478801c0282300020080074b102d7081000800065108bd0840a0800745006d84801c35db1c00020817e3700026080460800359080040701104d004e0800f590679088084080076104c410800c0800409146b68801e449a9c000e0801619033640802a0b1bfc002252534800a8c1bb88006008000ef0626288138114a6801622fc7b4002605d6b800065ff7dc00220800ec33a7658804e554de40032,
  0x4aecbc01f808002bd054f84844008008ad001acc802a7a3098007008000c12972e8804a0828c37000094803408010f311592c802608333bb00067080220808ca700eb5c8020080894d0129ec804e08001b708e610804212966400161e2ee0001e083e9710000b4803c080151101bc2480300227ac00de08012b30bd1508020093d5af0000108024154bf800ae08017b3001e348006081e3d7000160800608ea0c001ed609b800d2080e92d0004cc804c08318eb0000b4817006ddfc00a008002d70300e480501a851c00ac0801a2d003174822e930e5800e0081aa11001be8800c08060e9019970801cbf52d80042020bec007408080d70006c4800a080052f19d44880920800095080011b088e6500285cd654010e080092b0dd38880147595e0001e080095f2146ac8052081900001422e788006009d80c7000008807045d878006607a19c02b43246bc00120800107080040902e0a1000c,
  0xe47f0046808ff3490000408018080075579025080580311a0002a01ee94005c080052700de7c808a08008f509c4408010c03a200002094e40900001480220800d3f005bc8802c080010f5002008046080201d06201c8072a1ab7000620800ad90088cc808208013d502acd8805a0800065080009d0662c500b408002e310e384806604cf20003e47701c0022080dfa3006f608128080357702059080d010000b50183908290069350049e0c704c00040804025007f2c800606b1c0001408000f1080010f02bb39003408020c3002610806e08016690225ac801633f648001208016ed13a4e48026398258000a0806997001d4c801801cd1c002c080025f02275c80520800b476060a88032175b4c00340beb84007e080395b02d8d080500800e5900c970801e080413500d60c800a0802fb305b1408054080064d00271880b608026ad001d5c809c08010b1003d048112025b9000ea0ef70c00e0080092506b8ac8010,
  0x808f4b001af4800803f61c006a080227f015960809008012290507008002d0a8f4003a19f068002a08005110203dc80080800d2b6fa90c802805e80c0066080161925c12880e01ea2e800dc1472d001b809787b70000208028080069d1f0e3080ba01fa7c04bc04f2e4001a0800e35006a70800c8fb3a8005e154aac000629103000840801e250a02788044035d40005808009d9103e3080361c1a54000808000f107158480120e9470001802f0c000240801d2100107880ae2157ac00a20800883028d7880760a0df4004416ee1401aec175c80066080006b84e034803004ba8c000e5c0fc0003c08044f9001da880062f7e5c0066080067f01fdf0801c080ebb100412880320440fc004e893e7800400800cc7001cf8802a8fb44c000e08024b5003208804c081bda3000570802c2da82800a21e295401c2,
  0xfd7980060080019903d828815479c26000ce080293f06e8b4809c09b8015000014805e0a4550013a0363dc0466168450008016bfb000580806c5f0018608020080071f09b560802808009f55dd2f0801a080133702aed48064080283d000f24803e48a4180004080119b00a170802c1e9608001672d1ac0014086497300017c80120847c0500044080160d3f2c002a1563c0003e08006d3036fbc804e0804a89003058803a02ca9c000c0800757061254806608e465900003080960813d1d0002f48072182c400098080005305573083de0810b9b000334838808001e7026ff48014080cad9001b7c803a1fbf180098264038001e08c079f00004c8028069144004a1425e8007c08003a9011be08006080d0ab00033c801a0368e0001e455d64003a08001c902241080a80800b7b2fc6a0801803c6f00060080018d110c10802c01bc08000a2f361c0060,
  0x817ec30001f8803c08010a30209a08026080079d019ab48004775a64005408004fd00ba6c800270d5a0003008028f70096408024046328001c10fbc0003e33f37c00223d11000050269ce0008240c95c000cc30d5c01c21845c00018065f700146040bdc001c0821fc10001148014058d3c000608d818000a8a6e4c00320825253000160803c0803cbf0234b8805a0802719045ee4807c080179521cc54807a0825e5f0001b8803401bea0003e13474400ae0257f802da050a0c0380080134900674c800608017ff022fd880520800c251e87548026080037701a60880460801931008f348044080009501f76c80160804eb300052880aa0800a6f53ac8c80220873ceb0000c08012080083f2760e480241fe18c00065d48a8007404042000340800083128cb8805c080010100e1408064080074f1ed158802408013df0e619080963c00b4003e,
  0x80019903c3488026081167700019c8060080021d08006f1007a0d003a955428000615873c025a0812ccb0000c8800a080017f02187c80b4080442300e1b4802a0800b032ec3c88116919c54003a080138b00187880ba300834006e0804f85002338801c2409900056080055d09b65c801e6e4c580196249dec0024081386b00038480cc0801cb500132c822a15512800043a230000020800f530d093c800608483df000050802808019ab00492081584bffd0034608349c000c086354b000054820c2fe4bc001808015f701ddf48010082c5a300032480380c8644004e080006d08000df2339c900820e5464002a12e280006214f7a400663d355000220c5cf400200800049069e74800c0802e0d0023548028225a2c0006037b7800380800e1704aac8805a0b9d74005a0a2220019e9521fc0064716724000c0802d43001cd4801e0800b65055cf886d8,
  0xb2e4b7000008801291d02400340803457001524808608008cb0bc120807008000df19398080300898e00006080092b0030cc806004f1dc0002035650003a082b9b5000834800c088536900011480840800e3b01b00c802ccdfd8c01d80874ef700003c80a4082a8fb000ca480460801b6b17da208006080033700c3b48032080c8e300145080480dce20005808000f108002d704eb1101ac0812a2d0010e884743d9490001019b69000182033a0003c0d85e800e008002dd0fb6d8800c0800199011dd080060b1314001c08009f700a4f480d202d76800020808baf01435c802206c4e000ae8dc03c0018115854000808001cf012494801891e87401140acd3c0082080109328f0c8804e41a264002a01cdb8002a08259ff00089480305bedd40020080259d02378c801c100001f080004917be85001808101ab0004bc801e080023301f260801208011054bee2c804208046f90018a88138,
  0x80002f0e9d00801a29629400060803b210085c0801c07ddd8003c0800f31006ff0802a08037a303fa5c812215de9801b6641c8c00060800b57485e008012045be4001c0809a7f0008ac80a2080074f1b6ea0800807cb50001c19af8801140803df3002b5080f006543000600801d5d03d1d0800208345c00421507180048374c680052080142f0013d481c804233c028208006112fa300803e04039c0034085990b00009c803003684c000835850400360837ce10000408006080067918e23c8072042d7000303abd90001c0800097046de8800e08040f7005aec81020811b8000a04f83c010e0803be10345488008061918000c1486c00060080013708002b302e281026808000430686d0806e0382cc004e23ed98004c11bc2000140800e27022688804208007b500c02c80885fe0ec00a401ca44007e0806a670059608054,
  0x1b57c0044080085901e5d4803008007cd09f86c808e186360008a0807a5f00ce0480a4046db40042080b32d00c1c080cc08016f9003bc880e402d3a001b608011d10090c4801c044f4c0060080008b020244801208014e3032a48804e0801e2b001f2c80202bb5a400700812ed700048c803804db340016080060d0a8f0080f0080044905526080200800047080006b0492e10114080cae50021e881a4207650022e080a09d0005a4801001e2040056080b1dd0015b8808ebd15cc000c05bf8c00124e78300110c3d150002808001c103888080080800a7b004c30803a1470e4004e08007eb10a460801450742800f60c7abc012608004cf005b0081d808003470087f0802a1b29040030c6d02c002008902c000c080263b000ea480280802ae3017b44800e0809287001b988064075db000140df0180348081d5e500017883220ea4d4005a080016f1cf3e08030,
  0x1ac600216080e14f0017ec826e0802777000708802c222d0000220801b4f00228c803209d5841000008803621af9c003457ba3c008a6f375000262081cc003408080db005ebc8006080156b034a10802408026ef001098804e080008303b37c800801e67c0052086ba11000108802622c41400766f2b20007e080a37b00057c8030078e1c001e0c55c8002010000351169388024080011b0251c0801e217c940090081a96b00028c801208008271d6a40810c08038cf000e88814a04f68c00142a80b4012608012fd010ba082860800355227e1480020804bd9000a90810008028d500cbd08050080252710fe708130080a7450001b080980812eb10025a08022080258d112644805c080028100ad5c80760646c800242ea6700036067cec004a03c71000e2b3486400c215482801de080024b11d6cc801e386670000808002397188e08048080085f0077b080d6,
  0x802f4b01049c809a08003d102ad98808c361880005e080020902172c800c0b0ba4000e08305210008b0800c080f6530006b8805e080035900aa04807408080ff01061c803a081000f000720803208232a500041c803cc93b9c000624ea68004008028c10066d880060463bc00260801a510060a0802a0803b9b002c3c802474c85400224650c000440823443000cb8806a2e868402ac0800dc93059f48426080064d002f4080540808df5003288802a0801b3b012c3c8096ac98d8000e3cea8c00400c963c0098080127d1eb37480663ce90000280801145001cb08044080069d2ece58801e080026b023294803020003c00241d0cfc00182092dc000a0beb00002c01b1280058372a08002027b738004e045c2c013e08078bf0045a08078053330003401ef78001808007b5049248809e650ecc001011ec1401140801a6b01afdc819a,
  0x8022210f0ca8804456690000160801edd004ac4803c083480b00030c801e080481d002ee0801e08005fb0373d4803208000ef080020b04fd8100580807243000390802402a94800c6056c4c0042048c78000e0bb5ac000602947000280800011080004f24c001001408000591fd078801883202800c6650e3c00840801f9905231c80f66adde8009a0804133001f44818208006a39721f0813c0801f7b0014e8805a0802531001cbc80d8070ecc008a18450000de08001510c4fa4803e0411f8002e06fef40038080016117debc8064d7808c00ec082bc2100017c809608000c708002650176b100660800d85002b3c813e0377a800046f40200008042670000a08003b305444480d42eca14001e055f180486080052920094480fa0803853000558801251165c00120810dff00477080900801a170aec3080c02c6a90003008002bd0155108044080004f03aef88154080094d07d820804a,
  0x26a7800740803ec3000cd080e408006a1679c188034080001f4ab500802a080011943a49c8014b86f6c00280800f7f003d5c80141a5ffc0006080766300020080a65edebc0006080040f011b988062ca9f0c00400801ddb040ee481100805efd0018a480720800935001ee0807054c18000c0095a00004435d83800821dfa9c00fc08247f10010748276080298300117082767477740048080166d0125c4800e08004b10bbbf880180391b800340800d0f0019e0800e0802b13021ff4804c084328b00006c8008080438b003484803060ab1c00120b1c28000c0800dfd073a00800a61b69c00ea4b86b80014b06a70002e0838c410000b4802608003f1074d6880660800259007bd48108080b7a90001ac8028038c1c002404b21c0008bb36ac000c0804d410020e4801e0bfdb0005e26bc44012817a8540504081456300014c8004027a8c0066,
  0x50e70001056217000b4a3c368001a08043b50005cc801c599ed400209a6a54004e01c4e001cc09ab57700001880f208e93c000617ced80004d3467000780800a31065460805a08007c902b02c806808003e57670ec837e2d9260009c5bf7f8011a10b904001e080033b11352880188c7b380198080458f00f5d880342fc49000060a8f84000c0806c77000a748006415f80005aa9847400246e3184004e01df58016e080015102748c80660804b0b0003c080080802e6f0084b0804c080240b0011288042083c96100003c805c0455d40088080e1590004d480ce0800f25033190802e0805491000fb480f004f16400c60800fb501eb8880fc08000fb0847b0800208030a30321bc802a18a118006001a518008a0800f53002f748010080006703ae0c80500803c0d00b78c8024084b94300024481da3e8828007258787c0286,
  0x804c8d00e5d0826e08007f700906c817c32329402b204964800ea08001fd0330ec801e25ce08001608001513f735c80500800e8704e41c80280805f09003e9480840818e71001e2480300244140044080552b00354480fa0234a8003e080077371b54c80164c0bc0003c0802029001ff880963204e4001a0e7aa8002e0800095022644801201a6b8009c0802da102cbb08018096c00002a042294000e3168d0003604c67c008a01da10001e023834006408b8e170000b4828e0801093002730841408006790408d880ae0a056c00d81f134c000c080078d012714802097e1ac000c0c32c7300000480463552c000860316cc003c08002c508a92c80249ed35c004e0807cf7001eb88096d39184000a25ae980014,
]

theorem S0 : RSFrame.seg 52999647000000 52999647997532 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500411145500100451404454100450400011055440555550410410100004454010140110514011414114000411450411101010450540014514414545055504515110550414514454154545050415415150411504505154510514415114414150411101415454504144500411454504514400414045050554515414441154410555115514110451544514550510514555114154514510504414451514550544514005510511515510154554455555514515555555554511454554555555554555555514551514554550515555555555555555555555515555515555555554555555555551555555555555555555554515554554555555555555555555554555555555555555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999646991808 0x0 D0 7981 = true := by decide +kernel

theorem F : RSFrame.finOK 52999647000000 52999648000000 52999647997532 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500411145500100451404454100450400011055440555550410410100004454010140110514011414114000411450411101010450540014514414545055504515110550414514454154545050415415150411504505154510514415114414150411101415454504144500411454504514400414045050554515414441154410555115514110451544514550510514555114154514510504414451514550544514005510511515510154554455555514515555555554511454554555555554555555514551514554550515555555555555555555555515555515555555554555555555551555555555555555555554515554554555555555555555555554555555555555555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999647 * 1000000 ≤ n → n < 52999648 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999647000000 52999646991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999647 <= b) (hhi : b < 52999648) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999647 52999648 RSData.cov b hb hlo hhi
