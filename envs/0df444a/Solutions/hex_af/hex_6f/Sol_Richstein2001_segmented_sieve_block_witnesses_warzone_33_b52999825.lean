-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999825
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:26.658886+00:00
-- url     : https://prove2.me/submissions/eae81db7-bfbc-44d2-b623-22575658a43d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999825. Every even n in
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
  0x80020901647c8078080109302bc8c803008001c1c52e24801a080282102e66080ae951494004208007f74b200080f4081c69d000768803203b05400ac071f3400c8080380b00a49c801208028d9000c9880e87bf13800625970bc00360a25fc7000008803408005fb005ac0800e080127d001cf4800405cb8c00140800fa7002a7c80420804c99004450809a0d214405c013fb5c00b81654bc002a08007510036d88008923398007e080127300443c80181e4e7c00b408913df000034803668e5580046080364d0018cc800c08005950033848038080017b0800259080f5d00d6081aeab00019880620803119005ddc80460caea80008080159100a02881380802dc70011d8800c5c4ac00004080040703b568801e13ae2c005a080bcb9001128801e0415bc0066080c2530003c08008087d72f0000d080d606089400a8033054000802c654000a0508b00020080684b005870962c,
  0x8174e5001e00808a080468d0017f48048084473500003c80fec849a0009408000ad01528885a0080ad45000fa88032080450500078480481199a4003603e998004c26580000903a8f6000020fdffc0070c806c40008080008902993c8040ca14fc004e028950001e081473d0012b480120800ae700e970801e02c8bc006608000e90101888002699464001208002f912094080880800377020cd080b064a95000540b186801180806fd3018198803608000e308004c701152d003008080ab0035ac808408003c700498c828808004e100821480089ef824000653f9d8002408006f1101b7080224a00ac00242d39e400e411b89c01821424f8036c08002ab73e8808036080267b00e3cc801007056c006e08001c1071908801c0800623002be080240801c3d00cfd8804a0d58e40016080064703400880081f47e800780802e57079d988064081a6390003f08156,
  0x1c383800120275d4000c485fe4001222059800660800517a3d37480b2080025f0300d880c00f74b802e408004d50294a0806c080135d001708805a0760c400602ec67c001c01b75c006c61379400cc192aec0036080baf100018080540807f6d0002b880329ec20c0012038bd000180812dd3003d60801808007570583f08004945e8800b60800239018d54810c08001b70c84fc80b684f21801f81176580004080a00d000300808a0800137032244803008002690b6f7c808c04f564000c086ccc01923e3768019c08016f72766008092080018508003df01cc6500f00dd1bc014402b504003a080002b19e00080024b6304001c080075108916c802603617800180800f25001088802e0805abb01287c80ea0686b80030187ea8000c080116f019620804ad6d94400340811fa5002ae4801803cf9c002408022b7005fdc8096,
  0x80321700058480060800e5d0f7e1080541ad008005e2b5d5c003208b307b000038813641b56c0048080efc50020c480060800295234d80802001e4c000c6080023b0484cc8190080025111079c81100800aed002f1481c84e110c015a0800b6501533082de0c4dde5000004806a0f4aa0001a03a96c00400bf63400301001c400020802b99000d18807c08003f103b6d0809608013f30029ac800201aea0000c080e8bd00050880ca02f3f40078080074f177edc801e080006b022f68801a080016f0d780c8064379ac4004450dc3400225e19400008086764f000230823a086c1cd00010480ac12066c00262cb70800cca80800001c03d9f80014934ba00066082e74b0000c4802e0a3ae8004e080095f00339c806608000df02b2f080de085458f0000fc80a804b2940180083d44500035482a6a64b0800142b3ff0006093a8b0000c,
  0x87343f00005080a869bc80002401ce2800d6080019908001c100942d007ab00b58001608b14a5000084802408000df010c14826c03482c0196082bb910007208042080033d1007348020053fb400b42764e402a402fdcc01e60d96e00072080f80b00060c800c0804a7d011ae480502ec12400040809c4d000a748018098541300000c80140800293007acc801803af24005a08018fd00250080121c04bc004608000e90359d0c050740950006c06fa78002a0806f1f0064b48028180000723f49c805a02b9800014080116303db5880cc082bafb0002c08042080009d321194805e055680009c08001010593588386080176300284c802801fe240014c99b4400c40380ac04a0082461d000094801e0c014000125fd64c0016087bd00024325e78003e080d6ed000154801e51f1d00018a348c0000a07692c000608005030315608062,
  0x102c300042316644003e080e9e7001450809a089db55000024801826ea64003c08002a501b54c800e080dab3006028806a0800b291fb6cc80de08321370008e8830612b76c033cc2c184006c0800049318ef48050080045d01d1dc804e08025b100b11080364dbc84001e5776d8002a0877f4003035e21c003c17cf5c002a0802beb000ab8803a0800e3500107480320800a7b001b10802e03450c007a0800265097900816203457c001c03f24c00022dd00000640802285000af88014080eac70002f081f803e1e0002a671bb4000a0808e150017e880260807027003f74801608405ad0003c0810e0802af102a59480141ff87400580815661001a34802008c94db00008c86042ed40c001208f2fff000060803632d21c000c0804b65001014800e08016971e9040800a08218ab00011480729da2080006080524300048c8036021090007a0801e710568b48006,
  0xc8a6bc006a299ec8006e5c45ec007822fe44018a08008e10126a88036b1504c008c35e22c03d6081cc810000a882d00801ddb08fc88803801a7980012080189b033c8c80820800301cb8ce0800c0806085001ba8800e07f31c00366c2ec0009a080152b009f0c80120800bb70430f8801203ee74000c10fc5c003274fc4800b8358ed80038062638004808000350cf8d8813808006fb089798806008006d300a20885580821bc30002188010b548080006086f93d00003c8018080239503027c8090089665b00006c802a08000711fdf8880620755fc00de1927d800782ddf480234092ed000120800ceb0b9b4c8028083721100015c800c03fb640008083bf1700007c801208286e1000230800a080092302414480483db8c400120802029000ca8800c080a9eb0009308042080016100faec80a4a6e74c0078076a6c000ad213200078,
  0x25e030024c070a5800364110fc01d43f42e404ec22044c00420b09b800cc2227500006c625bc000208001190415a08048a833d0001608001eb59a39c802c04c8bc0024084626d0003dc80407bd9bc0068084356500010c8012080110b03dc70801202c97400360800d0101be00801e080973300040c8030081970f0000dc8018021e5400100e0cf400e608043330011a8804e0490cc00b809fc16900000c80d208034f1000eb88134080056500613080dc08009a90075a883a4086ceed00011082b00800097660f3080540801acf000a0880120802bf90006b48002908e00001808047bf0060b0802a080260500143c802a0832ecf00026880340804a0f000cc0800e0e44dc00a2080085906d2e080540804b7700ea58801008007c30056b880980803821001808801ca54dd0001e180ccc00140f7bd400120e286800101ddac80062086abc0024,
  0x8011ab018100807c0800a75018e88803608016b51c38e4802449071c004e0806295028878800c08016db005b208012080970d0006e480740812805000b9c815608005ad006838810e080015d039cc481a208040f9014268806e08075bb002bb4800408008bd712b2480ba0805bf3014310800e099bb4006a315e4000780800851020eb08020080528100a730804e4d2c9c006a08002b32154608008207170000a064494001a0802d43072878803405082000a2080232700bed48002082a2b1000698805e08005d5060c5480665d9210018008003f54589d082a8c431c004ea06ab5400060b4420003857b23000180801f39068a40803c03327800060800ce503d3fc800ab09598005a040584000e081b635000098800a08012bf011934802a2b3ef0003e5a1e740042080010f080017b033191004608006c50041c4800e08000ef02865880243c1e800090080047f01b2e080120811640016,
  0x8238e1000a908040080083f0045f0805a01e36c003c080319f07caf48020080ecd7000254800a080ec51001a70804a097d0c004c0807ebb000bc483920e6ec0002a316f64000a08002955fbab8802066473800120801ea1024d9c80400801e2b04020c8018d87164014c08004a902c86c8028080013301110c805c1b046c00b408011c3003eec818c0800b8d01e70c80ac08001b7080031302727d00da080134500185880ae080624b0101ec803ac0bd1800980aeb96b000008804c060a80002c080210d03b798801204d42c00460802629003f48804808015410023b8801e79acc4002002f71401d48e892c000a08011a70025b0804828d2200060024720015608065ad01536c81a60bb268000408016cf0071a080020800971001a2c801208001f702259880160800e9b032154800802020c021c080b9f90001e483ca08021c1046ef08056089b01500002c80102a0a44001408010c10bbf94801e,
  0x808369005f0482cc9e26940424080de4d00033c800e0804b6501d9b0801c0253c8003c08018ad07e540801227237c001412fa4c00060a50580012080efc3005e94806a08480070003f08006640f2c00320800167052780803008b6ba5000020806608002c500653c800a0494400038080031d014d7080040808c1d0010c8802408001d308004cd014281001808362f500015086140800c891ae208801602f49c02f6153b50001e08555c00640802011001c5c801e081ab000f0080004308001f35c805100180800397009fc0803c761418000e08da0c0042082875100015880464a034c00441901d4000a08008e996228080669abb94005a724e00000e08078d901361c806608001b700db8880160804d27031a7c803802900c001608000c50800259050911001e6fcffc006649456800aa11af7c008a374ba003d69dd73c002607118800642fe8600008,
  0x80138b16cf748044b00c9c0022080098502694080500895bed000020807014574000060800241080047f017cdd0032080a37900019080ca0807a590073a48060041a9c000c080030508003470132cd005404686c0042d7b8d8005c080a65100058083360824fdd00032c8036080f06b0001a885460800e7d2cbb1c80be0472e0000620b86c0026597d78001e024104003a769698003608115a9000234804e01da30002408016ed0c4ed8805404fda000080800329784d30800c0680f8000a086dcc004e08000c7052a58801208013af004cd48042080015b210c60805a08069c10002c48012313fc80002a4dbbc00240800649716b64805a080089f22cce8817e1dda2c0012231d38001206c90c000e85d348001c08001014b8d90804a08001df00798480040802f830007ec80320db490004608037f301c4f4800606c1c8020c0800095251f0080ca080efb30052bc80c0,
  0x7f5c1800b40800049279ea0802a080018500fc24805a0802e190022988006089e34700003c80180800f2900213c80320800c6d0328a8801c080007f066180802408184150001f8801e1800b40002080cb63000208802a38353403c608015050f1588826408015830036b081c202716400c60800c0b010b40802808004eb0037b0802008000e36793f08034781bd80024080687100c9008006080275300126c80600b4c6c001208006a3089430805416a7180048080207700283880125dffe40020090d4c100001c8004080631d000a448048199434010e5d4bc0000e045c44006a02661000cc0806d3f01d208800e324424002869890400500803be300228480340803f5f0027248158282ba4064e2df508002e080050316b84c804259f718006808139690007e8800401b9c0000e08009c701d974801e4db1a8001c43d550003003d23000861ebe0c001c,
  0x52d27c00640800a9f00264c80540801697007944801a0801d75028318800408000439454b0805a1b52440024080035b02229c80060814c6f0019c88098081dc5f0006f88016081090d00408c80186a26fc003c08011390022a4800c080004314d354805408032a7000a44803c0811e9100188480c80891f5d0000ac801008000f108006d90116ad003005e3a4002c0f0f1c000a15de90001a08078bf000bb48010080160f024d44805408018b9009f5480480819c13001b6c814c080040701a9cc800c08a997900004c80c431833c009008008290268ec80424d3118003c5c625000801f7ad0004c0cb74800120b53a4000601b1080032080051501e584803608009a90034d880648aef7002ae0893abb00001c847a08000f17be68080120800a3901284481ec0c4874700000480420800053601d0080460800095080018d0411cd00500256fc0040884724001e080085f00e6b8804a0805b4b00376c800a1e5d300054,
  0x60c9c00020800509a119108120100006737d33082320a25c400ce08000710f901080760800bb700138c800e8cbf88005808000f108001750556690018080079f00337880120c810c00f206b1a0006a080090704a2a481d00c18c40046080059f2a64e0805a03194400140805e0d0003448046080a7230002888080062fa800306ae5780046080078d04f2cc803608029a701c860809e779cbc01c00803871002f94815e5871b8007c08000ef015ab0803661e0e400b6080006717bf88817e0f19a4010a0843d1b00003880520802a65085aac80200bae5400340800d8105bfec804e5035e001a0029d20009c167318005e08002d7005e2c800c78d1c4000e0814a35000838803a08066cd00695480d40808cb100019c803caeaf5400280805d790009e4801e788cb800ce080004905367481f2080046318aa4880162b58f40086080060d00b2608012086eab500005c82a0,
  0x19e24001e562ae80012080088300759c8002081994b0006e0801808036110027d080220884c71000024805c080017f00a03c801c0801241199854803e0804bdd002e40801678e46c00560a3a3b3000008802408006cd02ebe080062ffabc003a080154304e06080180806dcd006a5080745b49c8007208009850a5c2c804604e01800440593300040044df0006825fdc0004c248118088408016bd000d6081140804ec102a5a88054023030006408001bb0a0f98802c080020919d830800408172b70009a880140804417012800802e16d9040024075f0c001a01b78800283c7ff80012080037101f854805a0810cd500420080240b68f8003014d8e8000c0800a61012240801406f9e800100820309000f7880a204c74c006650b308002461eae000080800277061ed08054080018d024a8880580bbb4802640802363009f9080449fb7f800ca,
  0x80242900081080140803229014198801e09fcdc00660800f0d00b24080f608048e50033a48040080062b0087248054080060733f3b480a40801871006c04802808009eb0016a4802a080fc73000540800e080015122b77c800407002c002a08070f9015af8802408000170e7900802008004cd00db40800c0485d800040817f5f000de08042080014b01635c806e09e54000f0080082901696080f408082c7000828819415631000b201e3fc028408033d300055c808808001bb068c7c81ee080697100eab880040f8fd0000c0802bfd008b38808008056b10227d880221937f400200842e090002148036061498000c08006d9528cd080302c5750009c05d8c8001c50bb00004e3c657c00320804409000a0080a04419c000200802597037d80802806bb500048248fa00176031724001604738800662973fc0080080050900781487c60801b3b10f1d0804a0e651c004c,
  0x286c8018c08067cd004ce0804408000e50285888100256e480144275d90000c02d8e80008081fef70016d88016021714000e08206590016608018080008908000c102249100429bb19c00760800239080064d00dbc1007a08739990000c4804608005bf0ef3408072142f2c01940807e7d0025848006041af800185cc468003a080b31d001af4807a080568f0004d084260800cf10029bc81c630fb28002c1ba9a000840800f0b000f6880720c7bd400d8080025103f24480120800083237fe0801c08009c701303880720800c77041094804e1b7428000808000590948b880667a0ce4000a243d68003c05ad80004408001c1081a8880661fd7c40042081d839000248800a080a3ff00789c800c084e11300003c80020af85770000088070460908018c115f800134cbc81802be080409101078481b008001fd46149480f008100fd00460480b4080cbdd000634806a0800b7b06ee208018,
  0xdee48016e048754004606b4000074080294701b7d8803408010af1559d0850c7babf80012080630500163c806a01a8e00002080021d00aba480041cf1f400560800ae502a1e88004047820003ca2385800060a8da400141763e4006402001c00b4114aa40086080a58b0005f881481b658800ce310ec4005e08003fb0801f08008100001335b600805a0800de500a334803a15490800f2080598900042480460801381004f3880080803a5b046b588046051ec4003202bac8007e08387b30000a4831c08004630250bc81d001acb4000a1dfb800014080fd970001d880280ec118000608008dd38124c80480802ff906d6a481ac0297ac000c08026f507a5648052080277303d0388074b409b00054083a00d000158805a080281f00bda480060873f3900002880840801433002200809401bdc800c608007bb003b348098080073700db748112,
  0x800a995fe5008060081eac70000c080080806f0d005810805a080b9b7000afc81fe01e08002b80801d091c11108208080013d0a9e00800244ea44000a080024104e8b8802a38b4940014034d74003c0f9cc4007e0bf2b8003421fed0002a08040a305a50480202fb0dc001c081756d00222c806c0800f0711f454800c0348e4006008002230158ac803c030c240006d1a750001a0a1cd4008e2d33c00170080332b001ae080b8080386f04f050808c6e0978013208021b500a0dc85ac0808ecf00031c80600929bc005e606a200060080047f00b2e08018080040900c63080440831d450003e880280800f95006d388012080139f00ce64800c029004001e40db20001e21852c0048080662900363c806208000470b8ab0802a08c569500002c80ca0800377012f18803c0802ecd004d70817602fb94001e9b43e800600800f470164a8803a217d640056,
  0x34378011a071f3c0076080a673000e888036a10e2c00061000065080006b0785a10018466cb00072084088b00005480e013a2c4001c080014b1a13b4802608011830038d88042091bac03420801c4504280080480800acf004f10802804f920009624f5f4001e0800d030019c880120800551002b448066081f555000078803e08004490e818c805808011c302c93480020809319000248807008004ff010548800802ac98005aa4485c004c08000f108003c703ca5d005a080013908002a104c5a905060819dd70000c4800a08013ff2cc5f880387dbc4800780809c650023c8800c82e7f0001ecb8c2400ee0aaf2800960691a4015c4b6b0401da0813ef1000ea0803c091ba8001e08009776caa4c80081000013c523e4801e0800511003520804601c6ec00140800ce500a244803608009ef0b6ec080a808006a102ad30807e08038210045f4801e7b1ca8008408003a108a610800a08579bf0000b4804e,
  0x801e95002214801208010e703d6c8801a50453c001615f1f8004e01ffd400cc08001eb9fb3648014080273703f56c800a09327e10000188032020efc001208052c7000460801c252c48004808004cd0038b88020d81bb800240806ca100a5d080602224100022085e56d00008480560804d8d001e2081a808005cb34821082cc0800b5d3e1de881d4033430013c0800709006d0880d4052b70008e082277b00006c805c6ceda4003a0800be901171880024090dc007e080036d025aa880040808bbb000f60807e166854001833ec04001a080404500640080303ec7a00078090e3000700d2c30002a0800e871ff2b4803004158c005011e41400b80816baf001b0c8054082a0bb00032481a6084b480108080b051000158815a087815b00012c81400b890c0016132a0800482b1e0800360801d9900081c801408037010757cc80840805ad3000b2c81c2,
  0x2473c0034064c44003205e3a800580807eeb0155e880ce17161c01b60821d790000708070103770009004a610000678978c002608065b900186880124fe73c004828f04c02dc2e5efc0058080060d065d0c810a038cf8027a17b17c001213407000300cd1d000c0080009d08001cf04b691004a01dbf40006088fcf900005080281d574000685264f000d00803f0b00237080fc94add8002c0800565025600804808a35b9000050800aa3497c001e0d5de0002a2a750c001e080051503c1b080420803d33000594801e0892305000090808cd84a98000c504e20000a13e354001208001dfb4f2b8802c4775b0008e080011901158c806e08051a70008a8823a14786c01c6080025902f1d8803e15f11c001c08244f70006fc802426c994017632bc1000b4083814f00008881ba08000ad08000c1109b5501bc,
  0x8004bd1699f0801c147048001808413830002b8812e06d9dc00720d90180156080141b013d6c824649817000600802983000d10800a08006c51b366c80420800089121578813a0800241080062f00df6d00160801247008ef880022ef63400b4080047f009a848034080156500867c804edc2ca8000608096d10005c480b008014a100b14c8004080035918012c80420909f000124b9ec4004e0816abd0002d080900800119047790801a0800e8f006874808e082a2810001808002080587b00070c8102080094907467881d8083b7530000d8820c0294b000401e3330000608002390205a480060806e7b002b688032c9f85400e20800a3976269081380800301103080844a0365c4000e08054370002b0800a080a1050005048062080049300beb8804e082298b00008c80302d5b4c00243a6c0c00060806ee300df4880a8080007f055c188028435d38000e081737d00079c801c08008ef034c74801e080008308000b36a9c090062,
  0x80032b01ef788014080351d005c3080521b83c4003804864c008e0800cb312f660804a08007b57880b48040080036d27f714819408093ef001c048042080033b1fe8e0800408002e7007e48800cc4e5400006080082986f5748050081814300017c80540802069022c6c8004080095f0095dc803605392800240246f0007808011c32175c080b00805ed900ac60802202fbec00660811fe3001770821e0802b3d000b84831cd15f44002a146568012204962401bc097e940010080134f0093e4803c0800fa3034404801204fc50001403c688003c7e24b0007e0802da9002284802808023bf0030e481280800b5d0201ac8028080043f06ed8480de0a15f8002402b680002094dcc0004805fab0004e0815ee9000424800456ad140018245574011008049b50044d4810c2a0ec401940889bb500003480161a8ef00036080020b0f264c8014081bbb700034c8066,
  0x80084117325480180800be901811c80100eb0440018582da4018808000df0800577011d7d000404c92c0056081e2a100009880f6081311500080c81721800d80018024ca80144080364f02eb00806e2ee0bc00480800ddb0814348004081b9910002048012020c2800c808006d99e8178803c42a66004de406af4000208004cd00dde0801c4446a8001439d840002e01d3ac0176051938004808001a51b9ce880302f658800be08001010646d481320804be5000d6881040818afd0001a0804e19663c003a0d5570001808002f90179a0800808016f9175a50800a0818efb001434801e32ce80005008353330000e080281d94f000385e05e0007208046d3044ca48046052c50001a02aaf40126358330042c45233801b0043e88001c08001eb94944080487dcbb0004e18d044001208313c300015080900800761009b70806c,
  0x801d7d077f3c80220801c4b000a208012080020b067ee4813a08046090023f8822e03769401f00dedd400020803209000488802a080039708004550111f5000a080011903e820801208005f300c42c800e8037a0000608082c7000f14800a080bc8300ac80800c073cc8005608218e700020c802208002831fd4188006080089f0093b4807a08017d5003598800a08064f900eb14803e0803d97000788801e0803b530018bc811a08059e300cfb880040800d8700795080022bc6f4004e08009f52ef5108004080268f0139688030080015108002d70433c900664841dc03d2074ce801c20350ac004a080349d0076a0800408007c90276a8801402f5100054080075718137880420709940004bfd0fc003808010b10057f482500800e3b3324e48086099e8c30000208030269600003008269270000a08016272a6c011408363f50000cc805008068c000c080048b0aa0b4801e0810d27002a08800c080046913e640804608007b5003d5c8074,
  0x87ef10009608033eb01629c82eea8b62800a4567b00003c08001b70618e8800a08030d70011dc800808013bb071344804e3ea4b8000c0860eb700017080c60e77ac002a0800c91001690805214ccdc001a0802ee7002cd8804826f678001601fca40068080771d00041c802a0800095087668801e08000df08000e513b58d0040080d9a90002348056081aa67001c70812608029c301ad14814e0800301008c5881580800089166d3880dc08006bb0038a0806c08006fd00b0b880c62f2aac01dc0800c6d00509c801c0e369400260233c0005a457edc0028080002f08000c111a7ed002608005ad009b90801e08026d50011b4803c0821ca7000fac8016080061122a97080fc0801bbf001b48801204dd3c000e0801a3f198d48800608f59090000148022061c0800062dec7c001847720400e65fe70000600802a8303aac0845416e288011c21a760001c108b28005a0804ac5020db48008,
  0x161f20008408036e900e3d8806c0800e211372c0805a08001eb01aaa480460800161028c80804a080ebb1001154800a080010d0285d88038082068f0009388078af6c48005a91ac4401f2080141b029f20801008002a50192c085d008049e5006de0803003b4c000123dce540048084df390003fc80185591f4002c080432700af0c802a081bf2f001e50803c08163070002a88004080c8ed001290804208030290030fc803c69f5dc00621de79000ac0806c9b006c4880021e3f8c003c02bb34003008007eb579964807217a038000a15d7640012adc5e000420803103000e94803c08003a101ef24800c0801db7001914806608011a5012e40800c275238008a21b9dc002a08148ff0006c0809c0e9fe8000e4da9dc00300861c8b00002c80881f295401f808093dd004ecc80120824ba7000258803c745590005c0820a890016e8813c01a1c0011a0800035080003d1b240d001e,
  0x19ae500164404db800d008004fd004ba8800e01a92c03fc028bdc00342b080c00300505bc009c4b185400b00800821077d74812633f9e80004080a70f000480800c080b047005bc88012083686900048c800c0bdfb4000811db3c003043565c007633b790001e08014d504aba4800c084f6c00844facc4007a0802897014a808040080029307b30080b4869058001a187f34001208020e3006440813c0305b8000e77024c00120a3318002808007e10063d8807808007cf49a4a88012080177700135c80660801d7d0920b8807a087d8c70000c481c0080007f7b384c81ec081b96500108c81a410b78c006608002c502a6d880ae080a2430014f4801a08002930282b8804e08012b307ae6c81ce080045dae9b30801808000d30de40080180d7e3000667da19c000408004c101b5c4806e0f2420000a3a830c0060081415b0008948056,
  0x8000e9055f20800c02500800322cdb8400fa022290001e0800551486a5c8002080020b2918908028082e19f0004e080565a43fc007201ad50002408003d101ab4880700dcb18003c081511300069080900804d5100a470803811cba000480d0c70007008046f9001bf080084f4ea0000c179308006a07e7d40252081bc9100021084e2033cdc02740d91dc002608004eb003ea880180bbfe800180805387011b78802a08045410058ac801208000590478008040133c80000c1f468800080802a2f000698802405f75000280800d8b17b44080a29247bc00260c9f10004208066cd0002cc80240800053037b2c8040080010d0800293014a6d001e0801ef7023598802c08005f30a06f0801e084009f0004cc80040cb964000616ef00000c3dff68000e09730c00b2080238f000ee880240245a0003263994c007e0643400208,
  0x21bcb0032801af40002691fd9c00a00801a11011f6480900808d5b00422480c601a568017c0800f17425810800a060c8400724fe2e80024080092f18cdb080620806e3301e0c4806022156c004c0811269005334802c082edff00025c802408246bf00015481de55d7d80014092230006a08f9cf500005480563ebb100072d24acc022006e19c03de19a6100006080125f03a3d4805a0798f0002408243f5000258808c08097a5000370802a080aa47006ca4804203ebd8002e080062b578ebc807207b738005c0800b7b0015e080368019bc00044ce50400020a2e1800340800013080006b37740100200860797000040802808018eb01b57080ec080021d08002d7006a19006626cd7c000c11d13c009408025e104afac821c080062314d1d482f004e0f400765b03680032081e715000754803063813401a4080106904270c80e40800eef0b9ccc800a,
  0xa2bec00640800b8d007374814008006ad00ce3c80400de84c023a6efef801a408000f1036b7080d4080dfc30001b8801c02a45000180314a0008c0800ed1008698802a08355b70005bc8006859198004808032b70020d8802a084886500004481486b9304003008005a7815b8c808a0805219001ec08038255910000408027770436c88036077cc4008c08003050072a4815008000e90aa6bcc00c080341901519480700809da50009b4820002c21c00ba08001a300d778846208071d1000cac80420898d000100883e1b000150803c0857f65000048801a0873f3300017c80461aa798001208018d1001a648042345e10003c0804bf7007488800665facc000c241a34001403152c00106dcee4002c0278240184082cbc00c6689d60001a0f3f6400360800115013e8080880802b9700f3f0808cd99ef8002e0ad99400620d11580054,
  0xfd23c002a2d1fc8005a0802ba5030a1480b401c3d400444424ec003ad180b0008c02df3800a605307c00320690e8004008003350127f8800262dd9c008a080016f08004fd00b051003407a418004808000530800083035f2900d80800b47016d58801a08004a9008c6c800a0800f534b31e0800859a8b000160801c4b03de9c80420811cb90001e08048080181d006e1081be0373e4000a0800cc701d700865008000c703f92080782a677000f43266b8004a2ba474000a081efc1000720801e01a64c0012080040f074b8080023d8be400280fcbc4000c0f510c00540318cc002a0802327138468801ea661ac000210e878002808001eb00a998802602d7e4004842c9dc00349cc3b4008a0f0510007408df67f000038819269760c01544bdf5c003051bdfc0024be88c4003608064c9009048801a,
  0x8037c9005c04801808000e314de34807208060bf0071d0803208065ff002edc801e05309000160894b4003004c13400ba0829f990000908098080487901022080fc0800259080026b02c6490142319eb401460802291000758851408002e708002f5029311003c44572800263f78740010447a2c00080daa7c00a201d638000a7c224c002408000650ba0548002d3007800a008274150000d8804808012cd020778801208068d700af5c807e083f5cb0000d8807a0861dc005e08119530002888038307f780012068d4c006608002b34915d8804602178c003c11bee400261891a8004c37cd700012781104004202c7d80140178eb800ae8fd65c002e777570007e0550d401ca261280035437191800280802cdb0108a8801803fc4800845e8d5000080722c00046080075700366c800609ff9a30000188006,
  0x46db8007ea2afa4002c0804ee9002194804220e820002e0801b59005064800e026528001c08098150003f0807e080074b02a05480200802c7700247c81421c005001a037303000ae080183b001ae480a608030950220f8800e061574003408087f7005454801a17ed5000480809fc10001c0819859afb000c008015f700365080460801253001974802a0823a8b000570804e1872b4000c080c9530031d4806c0812fcd00024c81880801381064d2c81621ead50004008051a70032d08098ac33a002b8080da15000910805208001bb02229c808465478c007e0800a99012f4880300804c15026208801e082887d000c0c8060061b54001e597ed000181341c0000e05f84c000a0801079001350801e1bf48c0128090477300001c802217694000320804061001bac800a0a7c280038d32e980018050c78001c08051c100177080260bd54130000048010,
  0x23430004814c700015e0801cf30321dc820408bf915000014802231f9380030081c675000198802a080063d28cdc48024080cee700459c80aa024e780094080179500588080900801a8709f960801408083210008a880881c9ba800980238e800403619c800a49600b0003404576800180808d2300022881ca03e11c001202ab200078b57c5001721b2f4c00661430400002080405d03f074806a2fb278000e08dafc000408004b100408c80900241d4007e080d48003808029210e2cd88162080107904eb54805e0434e801f408000e901e35080780833217000220835808014592db5b080380241400004080092f008e3880064575fc005608004b1045380800a400ac400020802eb1000a1880fc2d6f7000880801df5004ce0810289271c002a0804e1d0021488044082d74f00068080e8080040705a2d0808c15335802b0,
  0x55a408050e2f604c01740801147002e7480f608000df0800119581809008408003cb017eb080c0c9675000f6080009503681c80026bf56000060818c010007cc800c0802f510010cc800a080033703f9a8803c197df0000c030078002637957400300808eeb00d47480100855b4001450815c001e24e2d8003a72c0b400028a6ad00042080393d034c4c804896d5a4004288ffe800240800119010cd08102752a64035a0db178000a081cc5100021c806208085eb00044080d202126c01e00825ea700013480720820cb7000598801607926c00720302b80002186d840022080035900daa080420801ab1000ce4809e027be001860a0cdc01c8b724f4003a04cdd0001208005290052bc8014080003508d874801c03f9fc002a0c5418003008086e9002ef8800c12de0000480ea810007e08079f7000e948072,
  0x820f2700014480b0a4234c001210a150004213e51400246ad984001e374f38005808012310116b8805008039290067a8807e080072704bcf480180800fad002fd480107a811c001e080037114cb508024b04708000e1cbc74004206c778001608002ef03174c86680e8c0c0042027e780126025f040100080042502c8a480781c44240002ba75e800702a3a08001e4e750c00081ce40400360800ad9357d1080720821301000afc80060805c0900626080060399f400181e9554000a08005db095af080260842edb00043c803a1605300018da6520000808006bb003c7080165d462c00140814a4f00038c804e086fa5b00002080242566b8002e02253c00c608c0cd9000030803e0253cc00360800455035578800c096410000c1b28e8005208035c3003c54809e0de7b8001c0801a1109a38080bc,
  0x8be9c00da08000e30c3a28809427009000d808006f700b460808a8f2f74002408007376c192c800e0821b5f0000b88006080501b006d3c8072887de8001e02827c006603a5d000a00803bad000db0807e100001d4af574805c2a60ec0076080043f00e79082e203a4ac001a0809215003848801c0ee560009260add40060236f7401c6080103f16be7080a2080493d0053ac800e01b5f0001e08c024018c08013d503f8cc8012020618000612a784005e9e6df0000e080041905cb64803c0801115000d1c80243a59dc001808017ff052e4c806020b30c0018098dbc003408040bd024c3c80a8080083f08496c800801a32400541bc83c0172225b4000a80940341000030805c0800f1702297880b83746e80182080059f02e8bc8010080004f08002f9060055000808002b30214b48018172afc00580cba8401563233e8002a,
  0x64e2000040802d8900ee68802a080065b1189748002071600001201d704000c3edff4002a080bbcf002c30800409066970000188036103af400d2111528014a080eb0900501c802608023d500282880a208019b120d674800c080013d02f20480068928d0017a0ac21400360a3eb0002802c7600006020c64006e08010a307881880340805c4d003b108188082d00051608138470001dc813e0800713009508800a080033b032964800c0803fd3048c3c80060aa460003c08004450ba018801808289af000a688008055858003a087c3a900003c803008006c502b61480540814d8500222c807e08010c9082650803e08018b31b1e1c80760669a80020087b7a3000118801e01e53c0016080091d1a4a2080120811fcf000b7c800c0b7b9400200803f3d01b6a480240801ca306b56c803002178400b80800d8b023ebc800c080052f006ec480442062f400fa08000a3cfd9088186,
  0x800ffd0212f080a03857700014087514900002880160857ee70001d480c808154010000c480103622bc00f6080064d01cc80805008010513510e0815c080125f005fa8808808007510083e8803c0775e001a60910b402ac080189b000a6c8348080222500220c8022816f18002c85c9300012c38e6c001802c5cc0028781cbc003c0800d21617994800637039800269becdc009a07e5880066080014b06b19c804208002834d72b8800c08013eb2e5e4080440802351011c38803a080348b00078c809c0617dc00420802e1f06a42880120800f07003dbc802a052ad000962632d400140811cc50006a4801e08005d109a60080700801fff040aa0802408000a303eb68817602446c003408035a10036e480062410f8004408005810050b0808e08008a50072248188096765300002c82500992db1000024843e0808d5f006798802008007bb05c068803004238800180800305c359c8803c,
  0x19f6e8007208003d1006a848042080080f0067a0802a08000470beba4801c08014e3133be4804a0800827900680801c08001f30fb838800c2bd670000c08039a700517880180800223014328800208000530f53d4805208149c5001ec080fc04b7c801320800b5d005154803013efe40020080f0d30006f4808208001510c3b408020c02c00004208008c300f1b480240813f49000854805e080085304aef8803e080003b08001bb082925022066b34c05945757840002702c70003c0803f7d008f18801c059ee0005c084ae9f00015880420713cc005a0801f99054dd0800408038cf0020e8806c06baf0001245225c003e178c30006c6c0458003008046f9000dd8802808129b50015788018098c28008a080006108000e9105d750080236d1c000c0f80d40058117dec01b2080f50b000508800608005bf0031e480280801f4b0287f48002084a58004e36884c006408028bd000a748002,
  0x3785c000708da560000c06d1b8004e3f300c018ec4ba300028080669b0003c0800802e7b00022034d4c007808004a30084b4806613a1900056693e6c008a08017e90233f082044977880270312f8800340800097849ae0809e080e9ef003b5480041d967c00260800883c7975080ea1e0634006408271210000e48008080029302be5c804c1d1bc40042080b9930001f880140800da30ef860807c080048b004e788014082355b000080802216215c004808003d1006b048030080049300a83c8050080141b002c6c807008012c10418bc80bc0380e4006408007d3027a44806c080440903512480cc0aad10f00000c80bc0800ef900371c80ca4d5050024e0257cc038a19f5a000a80b4c5000880803ee1000c0080785baaf0000e080109d0a8f8c800c05c60c000a115d280012978aa4001a080703900d27080580805471009e4081dc,
  0x401dc0048081d34b0000fc80740807c69004e0480840613b400300800b1100af6c8064100003d11d5f4801a032cc80078080166f188f78809a080025f1ebcdc81560800b470100688168080a9370006188374080033702c140800a08052db0003b480c808010a3011b64806c135ea4013e0801a1700e6788054080032917a760809003a1000040080570b0097808008213ef0001c080bc770023888006039444000e204890015608e1fc0004080024b05352c80c607d7f000120807cf700e394806e08016090014f080400dcfb000380b00e0000c0800e4b001eb88010177588000c0cbf7000300815079002550809c1acbf8000608fe44005c09c86c001008099cb0004d4843ac612e0026e063e7c002a080fd99003630809008c02050000308032c6e1f40006080703300dbe080360849267000034806008c5c4500004c8010080ee0f0016bc80964c67880014,
  0x679f280084082ecb70001a080300800443029f808010b3d7e001f467f9d800b805578803da08002e3010ae4804c883f8c022a1a4e98000c08a0de1000050801c0802e2d0010f8802408c8b0000e0801979003ba4803464c7c400180800abd01c704801a08316fd00011880123ec8ac009a08025f90009f08008182680009a231d440030040194001e080048b007050803208005cf0078348076080d823003de08050080116301c340803c103df80094080beb50017a08054080c1cd000498809808025d900bf988006429b54004e08001670170e084e60869f5b0001ac81380800287018e2480b24c1a00001a01a21c001088ddfc009008023530020c4814611560000040949c8f000018800e08c8bcf00002c803008002cf0abe8c80a00800779183684801e08e800001e848d8400362ff3b80026080015d08002770a7a3502261de74000480811317000ed08006,
  0xf250c06644f770c007a080016706d03080781b4a0000106a49a00024049d28001e4d4a8c005a0802405005c2880a808ab523000018800211fcb400600e3ddc001e038248000a0884ed700003c800ca0c3bc0044080010108001bb014b050040080146b08018480600800b6f3009e4800221b5a00016b759f40012080002508000438ca5110042080004707e1a4806e0805d4f0084b080040803bc300079880620ab55401bccedbec001c3e244c00da080043f012e8081fc080d013000288814c080fe570034d08166085da79000054807e2e7bc8002c19c13001189cdda000900802605002280803808155d7000bb08174080833f010bf88018080134501de28806a6905dc001e266448000c08006df94617080380c6820000a059f7c000cbbe144001208003d100f390803239424c001e948610002410014800764348bc00aa,
  0x455340050c7cf84003c08104cb0001e4801c0e89a400e604850800220800fa100773480560800989001dd8805e080010d13ef54804a025d9801b4299d300038080082900c260800c360278001c08117ad000a50800808005d50050c0804808013c3072290807c1a48b8001e080096b0aa31c803808028d5070364800a08010fd180df88002080a39700295c803a0801633055500801e0ea45c00a808002b3d2497483c2288d90032e08098870002f482400b124c00080800abd404bac801008e8e4009c080005908002232c3d3d000c0386dc0014d04b54002a0804109000b08803618bf7400182ea3cc006a02c4a801400ca838000a082cc0b000054802a080006708002d70f12c1001e0804ce700ec7c800e97a938003a09e068900000c806e9c3758000c309700004c08325630007f8807a187ab4000c020b9400904441cc01360eb6b00092,
  0x1b8700104080314303bd2880100800d13002c58805c0801387008570802808000a708000ad05b861000e1b27dc001c0800a63015e4c80120874d6d0001688008156ae800d80802fdb03638880400bf7a80084080052f002ee0802a3d434c002006721c0004080032912e25c80780749c400cc413f6401be080189d015d0082220cf8240130082379b00008483cc0d8cfc002049e244002808000e502ebcc802a08000890c462080066a0a04003e040598008a025594005e084aac5000108801a08c9ceb000014803602408800100811cbd002b98803601cfec00080810ccd0033d48042082742700006880064d5fdc00101edee400620800125080033b0190190060080195b014798803008001df01e59880280803e6500349880320802333001d4480641e1c44003008008c395d2c480440804531000544806a08007130235808330080000b5d0de0802608036350014a4801e0803a150154d88022,
  0x2bd8ec00620800bcb4a1c7080240f3da800060815a0f0000dc8082080025f0153d8813402591000040aa358004859d85800440277f0001c08006851fb198809e080d50b00032c82f808071630139a480b008072ef00982c803008018a7004b7c8046080042d004500803008002b3025620801408010513a806880120c3a9400220800269056af0806608034550024b480180a2d74003e08000c798c948804608016ed03177c81f4a279ac0256670ed80018080045509136880140803d75006da0807604ade4000228e9d0005a0808a7700259c81601997ac00f808ba26f0000348352080013701bb2880260800e3b54642480180bb40c0006082e83b0000a080d20800be901061c801c138894000c083047f0000b4800c080125f0097ec802003d90c000a080014b0a65c08092080cd3d00141480161dbdd0001a1b3f4400a20802285003778813839c2f8013e4e2d5c017e,
  0x80046995ff288012083f8dd0005dc80542407a4005601bb20003008081a70002c08024080050901df688042080065b305f8480ee080079d157f6882040807dbd014430806808002f562dbc0805a9dba64004c08074ab00402c8006080916100025880140819b17000140802a0812a010021ec80460800f4702c820807806beb00008222860000a02952c000204ec6800427b46c4001e28599800520867bb900012c81ac478b5c03ea54a6780034080d53700213080241688b8000c5293b0001250565c001419a8cc00cc0803d1b0025dc809603c560003a0c87e4008608031ff002aa080106b5bc001f40800101026cc8819e02c78c00886f1ecc000c0800517006abc800619a44800240803e4103792080120800a8171e5fc8024bdaa7c000e04289800880800dab2aa7b881049832000310081a0230002a0803c0800757002298808a,
  0x8040f7000408801a05e384003a083cec5000300824c0800593051a688018080236b0011e8800808053630066b880700805e0d0013688500475148005408001cd0caca080100800a9f00f1808044080082908ce28808e02d42c001a355a4800224504740014080092bb8e80c801c080302900588c805067a1d400425623a00004080008902c0e880740801115035630801804acc0004208003f1a3857480b40800c6113cf9c834808001e70156ac80040800445066dbc801e12d500000c188a18002606b2e400889c7dac005a021bb8011c0912e000ba6c3a0c0004086e14700005480120800ce3501900804433b5b8005e0338ac002a080327b01315880440448a0003068d080002803b790000c05986800e6081ff99000e6c801e08001bb00d910851a5edf34002ccadc9c00ac0801a7b00e67c802408005cb003a5c8018080107b0266dc804e,
  0x3b22000a20803c1f0055148026038ff00168080a1ed004540807008001992fce20819e9a055401769cad18006a0804d8d01218c804e16bc18002608fb9c00c005443c008208002e702ac7880740800641321c1080160804243012da4803c1f1ea4017a3925f800380845563000068801c0818d45000090806604533c00380806859000334801c08034bb007734803e45a2e0007208001f77d65ac805884ca4400060800f290090c081fe08007eb00305480720804c93003ba08438057810002608010792088d4800c08028db0168d4806c083aa4001e089d8d1000028802a065ad400640b8d64006e0805e1b001d80804808004c10058d080960800607021344806c080049d06112c80c005c4d400122b440800d05fd138001806bd4800062e557c0036082449f0003008024080024100ecb8800e077adc000663137002207f59f00054,
  0xea53801440800ce50028c08456021d6400420800b6582be50803408030c70460f882760800bb708bf448026036290005237131c001435813c00240802cef000a04804201dac8002208000597376f4800678c048002608016251ad90480460800e710972f080800860da9000190804e4c696c000a1a80800024096a68009c09510000f0080016f080024b021de10032133ae4002a6110a803ac080003508000fb13edb1003c0800e950365e8800c08050b7001080807808007570aabb0808c2709c8001212aab4000c0801ea101073c8064086f4030000548018080059f01bc6c8002086767b00014080ae04489c01f80378940072505d30014a2e2cec01e61bfc70000a08037df01beac80201fc55c0004080055d0038c4807e080010d029a18802c0800bfb003d008042080044311b26480160819b2f000090802408002f506aae8807408271a3000da0801c08032f9005fe88024,
  0x2bb838002803c228001e0802a6d00c41480123d5e28002a3951cc00120805f09005fa0804e7944e4000e02414800e408220310000a080c059606000820fbe440006084c945000090801808023f300cea0800808003a10104508004327a980006a378d40018080a5d9008ea4803c08020ed0009b4800608018b9025d28810405b040011a12070400a0033bc4002646af000160080065506dd4081e6080c02f0041ac80d407bd54000a28b3d8000e080b46b0092d480780801933000ecc824a3f0f48023c176fe000100800e9b095e80803208194890020cc80060802ed30086f0802808058f1027b40800608002ef00a08c806e080042d080080f003cc9001e0809f9500017c800408001df00cda480f6080101f00d3688030080308504c218801808008dd2170988042080098f06d41c802a0805e2d0003c080320f0b54002a05bf28004e122fb40072028f580060,
  0x8604d40078080122b013574800a080006708002512758f9008a05befc009808000e3080022315ac8500840bfc6c003a4ab2a800cc76f0b000365501dc012e080c42d00020880d2080ec6f000f64809a01e9f000300800a8505f6d082420800d8503c2e48036080061f204b0081a408018c71fb8388004b85f900042138b94003601dac0000603218400300805633013d648006091197300001880420802a8904b0cc80141c54f40088080235109c2ac800c080adcb000624800c0b3cc4003c2abc04005a080086903201080545c6dd8002a21744c000e1762e8000608000ef015cd480b8053d0c001222f0680044080112d03ef30800408e72d50000188026080199306f5fc803408658370000cc81d60800b15001828821079e308025e08be1cb00009480d208042f10148a8804008001750a1508801e080025f00edb480a808027c50d6d9480200802cad09ffd4805257a8480008,
  0x2173c005a082e84100037080280801867016da080080802db30b1eb080ae47e7cc00249f8834000c08009590a495c801e08020291582b880b40802a55000730800408275d500010884e21887ac0046083ba9d000318800ea204940046081aebd00123080020342c40094089051b000024820c084552d00037480ac08003df97635c803678400800a408013190623608006095374007810382c00220800053032ee0806604efb40038080281f000ba4800c0c05fc00480807e790009ac80220b1b28005408001eb08002ef03357100060800a670025d4809608274e500088880140da090019008001c90a185080e6c8a2cc0322080002908000e3703141019e080015151b4b480300802a5f0053dc805c0804cfd000cdc80100a9ca400320813a6b00011880180800e7114aab8801c099780024e0801727007f0c80761fe168000e01b58c0018045bbc00060d7ba001301920c0007a,
  0x8006f100eea4802a4444680066c239c40038080137b051bcc80100802a730b37fc806c07aeec00200800a5719d0ec80100800685259f2c802a0803a1300aa70808ab5584c000e08004d5006aa0800408008bf523f98800c0801e4d001e00802a08001a30af494802a368748001808004c1043a28806802a4d8007829faf8008498c120006a08000b3080017b01bfe5002c03d31c0024125ffc0018080ec4d005b9c8012081b4f7000388805a23c914008e14d978000660804c00024b61b8001c0430800020557b4000960801cf90008bc81cc080166f00e8ec837a0806ac900617883640801ca5061bc0806c0800151088b48801a081e0790002248022080083f0099f0800e0803eb90022cc8064080edc5000bc48008080082100b504805208003710234188024080074f014df0801808000b304b7208008019eb0001c0807621000288803c080032b00516080020bb97c000c08039a104ddac8030,
  0x80025f08b6fc8028092bb1b000024807408020a10285a480540801af306dedc802a080229d0006c88058d87c380084173d3000500714100036048ab4041407765402440800b510df26c8192039ff00006081f5890000b48066080019101951880660800935017274801808050c900228c8002af8e080030d2a5b8000a0800373047ebc80aa08001c1007f90801e08060d90045648070080006502f724809804474c00586de53400865381c8007608089510001ec8044080b993000d348018080fd0d001c1c80060deff800700801c2b00d7588044024b30001e037f64003407d10c0078083540500011480ce0800b11016cc0826e0809199007bfc816a080485b005d108510039ef0002a0875c770000dc800a08087710016f8801e0800025233994800c0801b6b0014048012798150001808000537d3b20801e1b39e400080800eb100ae1c807808055d9001094803a0801c2d006db08012,
  0x81ae8d0002fc818601dba800160805e1b0013ec800e08020b1019030800a0eccdc008008013910025ac801c0800fb5387cb480660836e7b00022880c808261cd00017881c20801763000a34825808340ed0003c4806a19836001320800bdd40b00c81700801a7b000b6c802a080f2b30065088028335d18003608001af011e14807a09a1c800160981a2100000c8020080ba0700041c8076526380002020e3c00046024e1c004ab877a000640225a80020080023ba7d1b881660800599015d2c8168082a277000414813a34fdf8006408000490323408026145ec400120801a2f000a108004394c6800923b4f04002a080d0ab000eb080e8084a45300018080922c1bbc03d00811fd1000bac801802e434001a080e8e5000268807672b48400209beffc002e0800269481c5080800801849005cb08004083bccb000048805a08b1f4006626c0e8000e0aa7a40018,
  0x862b1b00013080340800481010f68803c080230912c870800c08176270005e880060803bc30486248036050d600030278d0000260bce6b700000480cc0800823009e4480ac080032900bdb480ae08004cf003c188072080007f0f1b54803843c814006405d7ec039c11c0dc01c451388c005a080034711f708801008002bd00fe88809e5b990c00dc0c2004003208081af00de2080ca080004708002f91ef4ed000c1af85c0008080521302335c809402ddbc0032c8150800f4041070003e0801a4d00235c80062258f8000a08080ad003d2c8012029f10002093341000ca0800b650021e4803202d218005814557800f81800007d079f880fa1693bc00d403e83c004805686c00de08003c700bd7083280801541081ae0808c0801c19036848807608039910093e4800e080100f0163c0815a0f1734004e080035906e1308042489ffc001ac02768008a,
  0x10ce6c0002080052f0327e0803c345628000c08052a5007e708030553ff001380800ab5021f408004080152b0112f8800e080031d004814800a19834800120a0794000c080061f0974ac80320805cbf000688804608037c9007fd480da444b98001253dae40042413e00002e08000c103a2b480c602f808010a084b3a100003481260b25bf7000008807c08005bf012540808a080128f0050dc816a432988002e080401b01eccc811a30cf7801802b9fc800ba18ff2400de080178d009e2880421c2f540038057104003cbf305400721047c800de02cf24008441abfc00600653fc00a60b1d6801dc0823263000140812a0832f9300014480b0080ee2100016c80a80801b9d00086c81b0080059902fe94801e08032cf0009a0800a03f15c007808001af047a848044367184003a08028810259e0802c082c03f0005688172080191b090144804a,
  0x80044f034ba0800608349970005bc80060fae5800543104e00072c1b244013608057130060f0808a08008db2f3a3c80020811fcf001a48801c080032b005640803266934c025037914c003208022e10280a8802e04839c01b209c229b0000088046080004f08000b30c12fd006c080c80300029480b4092396500003c8018080dac9001df480380b2ad40030080167504076c80480801e7100215c82e608006f10fbc1080920820dc500046c821c0800239080025901db05007257ddf000de080906d0001dc800a0ce2e0002608000df08000fb01e4cd002e080002b184878c0020802753000e248040087114006c04fa94000819319c005a082bdcb000a7881fc08842a500006080320814ebb001084804808c47f90000148036056840001001bc60003cb57c28003c083782b0000f080a8080cc8b006f60809c08105e30006d8829008000bf02c858802203390c0090080289f008064812c08003df01500c826c080a1e30007b480e8,
  0x8131dd000cb4802403c0b4002a47faa8004e02c754003c081352f002bd480c20804d2f000850802e08001c1009e34806e0801ce10014788004739d700024786b580026080390100d5ec801e2baf80000c0889ca700002880223b9b8c00360806791001848805007301800ca7232c40012080003d0e7c60803608083a70018cc808c0802635061c0480c4080102100354c834858110c04760def580028080008b0b209880200252c800a02b5af8002610000617a00bc8016080222b004710806621cda400360812ae7004068800e0808db5011504801c0800f29001914805aa2a530006834a380005403bcd800180b5a480006080504500316c80100845fef000054801a080013d08001f7016739001208003350267bc80242d1264000a058b4800060805d4101a4b480bc0a69c404a2080002b080003525680100540803865000888808c0f6dc00060080babf000b808030,
  0xa1483500000880402958a8000608001f77493dc80120b16a8006c08000bf01e3c0802a08000ad080025701d2150060080fa0d0008c480240805c870009e4800e2840f80040080049d6a41a88026080dd15001ff4802808046e50025bc8050039b0c005801ebdc00c008012b900279c804a08051a10029c8818408077e100024081dc03ca4800cc080267b005e308358081800d000cc080201bf080001c08004453bd4c8803203c4b4009c0800ef9003a9c814e15549000069607a4000e08001cd01ae588022080009508001f314598d00323ecfc0004c052428002a0824a49000384805421795c00266cb62000ee033054007208287450002a0804208074b9006e64802c040d5400360822c2d000958805a98b1cc0018035f6c0012080480b0032f0809a07b21c048e080161501090083540ce3a8000a07a5ec001ace849000600804ded0007908012080018531b61c8034,
  0x61848013a0803455000614807e3cbb78018c205580015c080620900a79886100acc3800480417480078240af80014080078b209200801601d9dc003608016f9007d88801a093361500003480041437fc005a08005fb0108a88006080e80f000abc800608084050045608030042c00001a0800067080006d0854b5006c08010910032748042098ea01000010804605412c00180827b3f000084802432147400860803347015560816e0801d53000a848066080017501b2d880047a0eb0008a0800943d7664c804e0800af300a500805a3898d4002a0800c250288a88014b4d55003f00803f7900073080d20a06cc002206b208009c080068501ae50806208b08a9000034806a07a9e80042081792d00021c800c1218cc00483c8b2c012808f71dd000014824628ffd0001008528350001508048167880001e080cdbb003d2c80c2080075700a040801008000c5034260802c,
  0x2dbce4000416257c003e08185f9000ec0802408005f3002ff8805e0800de5004b6c8290083175f000794816c0811da1000d1480f005451c006808013ed000df480b40800e1d294f2c804608008c3004da080200a7120038e080817f001554801e080038f0d2ac8801e0807c93000294808408aedc00022a3c40000608024051135648052085aa3300009080080813799002f80808e080205103ad4c804808dda4000e4ee33800340d04d0000201a5e400160800655014ee080440805827003248804e080769f00067c838e08015971a6ee082766cb66400c20804723032db080460805a5b000aec800677bed800366da76c00060807f5b00c1208018080094fb06eb08060280000308000959dd9b1401208049e70018548002080046930c1b8804e0344d4001e080074509a7b0803608073f3015f34804c08002510b4bdc800e0802bbd004430804c08145030002b8800e085dd3d0000a48070080636d004dac801e08001d31bee80803c,
  0x688e90003608002332624048054080979301077c80ae080132d02d30080209ca4c00022080089f152d3c8018080aa5700152480840658bc0032024be002ce080023b05d45cc206cda078000c1a5b20004805fcb000b80800617016b60807a080013d04694c8048501c74000a080161b00547880020800d810cf76c801c63632400261243000040081a609000180801808011ef0185d08006023e44003608080ff0069d880507014c8000a0802a9d00e97c82480800529080294802812486c0026742598001c200000720604080aac2185401d8080217302a86484825a2a680024085d245000050801e5d1dbc000405046c002608003e508004fd0077e100a6080127301119c804a080141b00130080640804bd90009188026080603700f24480520800ae50043388008033068005e08121e100068480240828c07000c6c80020828fc10000b0803a0349a40080b1616c003c,
  0x80061f00fd508002100003b08000710fa275003a080055700bb9880d8080028700a6c8801408005cf694940807c08031450450788042669a74003e080040f011a088028080cc19000348803c080074b01e780802c080244d126478802e09eebc017a0876d7d0001388302235d7400240800fad01779480b412121c001c080008303c71480321a0a580046862d040084080586f00045c801a08944000de08000d302591c80608d026c00d89eb69c00ea08000e908001370574c1027c01de58000a02928c001e0877e81000108802c08000d3080015138b9610060080892d000860800a0f8f7c00240fd8540012b4c72000ae0801f510b0b1480420800371168300805c5f21480252198c4401da0db85000e8080024100cc60803208039fb03398c805208087f70002888056080127100205c800c0800115080015101714d000a0800199023dc080840fe1180008033928005e28f95c006c0800239080037300d8b50012,
  0x1c30c00042336dc0024080069d004b0c8072081295b000c188042036354023408000c7154f44815e0538f000ba03e17c002408083e700ad8c80d00800a3927e1b4801218b19000ae05d0cc0030082f54f00011480240392ac0002080030107dd9880ee08014a10043ec80920800623015208804e02554c01062d426000180662d0003e0801d3f005adc80e809bfcaf00000c802a08000950b63708038081f09d000aa0800a0817929000a1481523e8f18005208002cfdc0c44806e08018b30fea3881082130f8000401be100086080275f00128c8250087157b000054800608023830df638808a081240900027c801e06e8c800e608005bf0069748010032b740072257f5803ce0813dc5000314808e080079f85c74080082b3870001c0826579000f78803208049ab02b4e4802208004a9053f108030064ad0001a9cb62c00240801c5500101c8006081178b00048880ac,
  0x80045d02cf4c801208133d900012080780802dc500309080840811a3d000ca8821c03ec10028208002cf08003b900a3750312080001308000ef2892790042995b8c00260811a950024588016080079d305d24801a64f2f80054185f50001208324fd00005c801e0834c730002b080240806fb5000308806432ebc0000c080033500d638803c080139f0400b08050080556f007fd0803008077000180809509002680806008006558400408010374ca0001a083fed7000154801e080b107000230802808006d900d7a08020b81ea000a6bc8254002a080010dcc4200806202c824002a051248005209eeac500000c813402d71c02a00821fb30001e4822604a61000aa02a344008e2d006000062e5d74004a09b240012a05e76400da08060bb000578805a02074c00dc08345b30000b48036080002f080015137c56100060805411003444803e08009c7003a5880280a6d58005c112bd00072,
  0x2bc3a4003003de24006208002d740e9f8800405e2c0006e0801a7b0a04fc80280509f4000802f4bc00a20807f790063408006a26bec003a08001b700d140803601c4ac000c01d694011631e850000a080d6ed0001ec807428b71c0006061e2800d22889dc012008009d900a4d4800a050b5001380800b2d0017a081fa05c65c001e0800d1309fa108016080100301bf0c805a08085fd0001b08060266430007a080a27d00044c801202d068002803c40800d208103e50002f4804835b434003602509801be0251fc028c02cf04006e08021b30027c8802a081c8fd0002a4804e416458001e1ff60400e202a7c8001e01ecfc00a404af14008a0282d000c608002f90074b4802a08000c52e5b308004c84798000606066c004e0801297001140808608040a300b7bc8006080d7a1001b888052,
  0x2b86e8004c84e250000623a09c001408012c1001fb4806a08008bd00e718804a08014a100c884809a0801279249d80809083eb60003e0ba3a5300000484000883bc00a408007c32dc24483c605adf0000a05af24007e08039cd001800806c08004070093d880441e3b6000280801ae3003cf0803206dd6c00160a9a4000800801f01001f40807210e5ec000a0802149019cc8803040fa58003008015250dd9288030afe798002408005bf009de0808c08000c7080032b02f499001008001df008688806806836800283285a800241b0e4000020802273034dcc8046080d36900015080980800c5f488e0081660a4e2c0042080015d039390823c08005ab0056688018080210d08c948800408000830afe008072027b7c00022646b8013608005c91c0d1c801208009e30052c8809202dcac014e08003df01255880660504cc02f608010af001a508024242b78002e,
  0x73bb94003608029d7008d30804a08037a30583b4802e02e38000240805281004c68801208205570007148066084dc8000c08011e700cf90808037901000340800fa10059b880600800c910266e881d008050ef001b68800c0800b993ba610800630d75c0084080597500082480120918dc30000288016080e753004b5480e40800071c9e154800c0806053001d64803e0ce5f0003a08001af0a8ce4806e08c935300004081724eab6c0020080c5a1006334802e1e99c0005a1b15fc04da1760e8006611bd1c0056080080f02f260803c080028107d758807008040910051a8800808045110013d880404d6988008603a36c002208002770089888188080172301a4f880cc438800007008000df080015b04cc210072094a94011c082354f000314814e0aff08004808226b70000d880080845361000368800c0f46700018c5a680005226fa0c003205d3b8000c048fe0003c,
  0x8c01540168080017f1851b4802a01e6300012080043f2ae3c4803269c418005e0801b59008274805420a27c005408064f9000e7c8062080371b0016a880300882ef7000068806660daec0028359f1c0062080024108002a1022319006609182730000148048445c0c02fa08005090054688220080189b0018188408080002f22daa8800c025500001e42644400660574f8003208006c5006ed48010084807900003c805a080064100ce40808c080c56f006ce88054080032998b30080228f2434000c1e0bf400120800a7f01b780803e28963c0004085839300009c802cad92fc000603e348002408003a9010f90808a0801163039664803c080094f0797bc80520800761c1aca08176097703100001c8030347f8c00fc080044f00a864806c01b19c036c42b83403760807cf7008dc0801808006ad0a3b3080240803c43045918802432c580000208076df00091480a81153b40028,
  0x2dc7800247ec63000062f34fc004e08002950d20a88020080034704ece8807c082899f000c90802c0bba78015c080008b0347608384081a2a30001b880be080044502673c803042f3b4004201eb28001e082b55500006c805092872400180800d4f0612dc80401ca424001a08092bf0005d8807e080187d00b404801e14bd0000100801b41113820805c69654800100806e330097f88042080207d00431480320807621002aa080ee08007f70129fc800c0551dc00549eeb9c0042080008b4f3e00809c0800209009768801e3bbb54000c08001b75870c480980801d5d002bdc801e080501d00680880400805aa10009188078080014b01e94880140a921000d2080281f000e3c819e5cc5f0023a0800565080064d0033bd01320825bfd0003f8821608062dd00461c800a27f4c8003cc37b00002ad6bbc400140a7be4002e3b0448003e4741c400160801d21003a808006,
  0x736040028d30b6c003603cb280012104f04002a0800373012ba083920843aef00004c81f803c52c001214b3880030358268000c08006bb02783080648cf5c8005c059990004e08003730439cc81b005feb4000a08000fb0298e0806608000df080022301329d0042081191b00393080b6085ff3500007c802e31ebb8001e01d01c00380a5c1401da0801d3f001718800408009770034208014af5508008e5affe40090211854000e08001c1011320807608000bf0b59148012086154d00015080380809d01002060804c08001af03c348828e71843401820801d7d0069c880400800f4d015a0880440802b3d000760800a15e73c001e080050b02ae70803c4c5498015e10532c01727d7c48003008a741900007880084582280018080020900ba88804e0800593256a84813e08005bf003ec0814a024d64013c08004c703b874802c27f1cc0022,
  0x80112741175080f6572fc4005a08184c9002670801e199b3c0014080f2770004248072080033d718bb880180387b806d008005270041e8809c070c20001801d550015019ddf00018080064d5d6d20801a085d17500002c80343c2cc400849d9c14000808019fd11e7fc800c0e64ac002a080119b02cc00808a08007e109d82c80129796180004081b865000cc0804e07d01c00840800b230135e480680802cb700b984803408034bb044124801404504c00400791c4006eb75da00040080071f00dce0800c0800191022b7887b608e4c4002ca35f4c0006044b1800180800f47050e488006041cec004008000710787a4804a15ea5801b4080004316dc40800c532fc80002059a640030080f779000cbc800c0bca1b90000048028080398b05666480ec234874002e141b28002c0827be70002f0806004e4100064047e38001a,
  0xc94ef4001e0800f29008e7880222ef9ec00a40800b030018048042147548006a2cd324001e030198008008994f9000038802808045550075d8804e18513c006e08003cb007d50804008000e3012e10801a0a0dfc0012080005308000650b2449000ca5de800016054384003017901c006e02663800a8035f1800f60c16b400a60800d1f1626f0819a08025f90009ec80cc4f63f4001e0800e09002a68856a03f91c005208088850018f0800c08013df00b4a8803608000b501cddc8018036174003e9fbf200004511c9800320730c4000a080019136636080246eb6c800420801517008fac802a208ec0002aa7310c005437476c001408005b301fe2c800a080292300d0c880ba097cb9300000c80421000049212190801420dc58000a0800751985404805480880c0036080022308007cd00abc1000e08003973d99b4804c080011508001df0432fd007e,
  0x80015d02cfd08014080075500a6d88006023edc00480be56400520801ea10008588080080060d143048808408005cf00bf20802429b8f8000a0800f5b0023f48050082b24900012480600809041003a5480407f1ea4025408016e501a47c81080800f95001cdc802e0800191398a30864808006f7175e00805a2765ac0008080063d2595a4807001ef6c000608dfc8d000030807e09ae6c0078187044000e080624b00fe98801604b47400080802f410084ac801008001752ef2b480080842ec9000044802e08033fd0757808038023cb0000ad6c71c00542f787c0056083af990000b880040829bdb00006080de0e040c003c08042e3025b0c8002d209c8001208001cf0097cc80ae06f868007e080398303f304800c0d03ac01540800dab0abce48192080022323c8988102081c9d30011c4849e08005d12f2f68809e40f00c001c08000b30a5dd4802c0b045c009c08044a1040d448018,
  0x80048b3ddb74802a080028d06a8608072027bac00a80813265000684806c021ad4004810d55c001a0802b8d00679080360800515005534800609299800700807f8d000258800c0800859cdd6a0803e13cd8c01f2970840019c08002953692588008080443f0198c8844411e210001e0b841401081fafbc00a208003470091a080d20805a5b004394800408046390253a480540800b1500336c80240ac1c4004a080014b31e5b080040804ac501e8b88048080e203000be88068080cf3b003d48802809108810000188018440c5800120800251080088300756d002003155c00100c50c4002a063510000c028128001e080060d00ab3c80a85a218401e0080340f014fdc83de080017b0800223016171016808001bb0f2580803e59c3d40076046cf8007a067094000a023a9000381f2920000408090370002888098080059308007db004649007c082496b000f90807426be68001c,
  0xbe69c000a24ae4800020270c4002a3bff20001209ac7c000a08797ff00007880780803095006f18805a050334002c080a3fd0083fc803a0814bf10003788006096340f00002480480800059028e9c80540b41ec00bc98701c00160816ecd00093080547561080096038e5c005a02593803ec080b7130001f080e8080017b00e22080180866d000020801fe1022c5480223e8db80038084bf850000c8801229891c00ac0c3dd40026080425500ef50807c0800d81064998800811ae18002202d6b400780801aad00e904800e04cb98000a0803c1f00ca2c80020800d5500e9c0801c08c4a80038080024bdb3908801c0802267000720800c078b28010a080095f1c8a5483460d75f8003808b6b33000038809008b068300008882be080635f002b848022029868002408004cf1ff1d0818816d6000046080458f00561c803008000ef8d22148030,
  0xba7c000660804f2d00124c810c08007616f36b480c819490c001808016a90079dc801212a058000606dd3c00103c4ecc00380b408c00764e8eb0001417e3180024357e00000408000bfa798f880720826ca1000b948020080299b000a84806a18000058bc800c018080004f0ee59080684abd0001cc315048033807f6a8011887ebf8000816dde800dc080009708003c704a10102a808009072f7dd0802a0949cbf00002c80246e9e1c009c48034c004008007c35f9e74808c123d540048080946d00085c80040805ffb02642480125c8458005a68a57c007e080c1450027188002065a2c0028023eec00a209954000422c186400cc08010e7008394819a8fa55000340801567000dc881220a24c401fe04c768015c082e02b000070830008156590001908016080010f1c8534805c08004b1006ecc8088080783500b0f48008,
  0x8db69d00001880300802a4f00f8e8800c0557a0001a3f7b740004080007f2b0c7480a80805d65001a7c804858350c029c08045610003d4800408007791af1cc8024080280d014dfc8002d11d280088080495500604881f8091785700001881ca080020b02b7b4805208008cb7d1d8080b62c8204004e109a480010080b8670001f8800e080434f02bd6c804805fee402880c593c00524754e8007808013f300db18800803eae8002a0b9c107000004800403ab3c00140800427004c0c80106d032c003603bfe8000c0800049532f50802c13cb38003a04e744003804db9400c003839c00b20800d2b00759080563e07a4001c080159101d1cc809c0d56cc00660800139020aa8801408a5bcb0000a080180813c5d0003b0802284d41c000608001d3027a20806c080059500e7a8807e11ed7c0432080015d00e4a88296028994005407c7d4002a,
  0x8002e3297e6480260800d3f0bd218802a080083f0153348016b3e0f800060ce964003e0598f0000c0800e4b005588807e0800373cf6bec802a080073703b1388012080e33b0002e4810229dc8000c0167b000070080264b00b8e08008085f49100023082dc080881f003cf885708c2ac80022086b50700002480181fd2ec000608005d10207a8800c0801fd3097fe08026080099b01099c8048080007f08000b354cd4d004612fb88003604ea14001e080002508000652963d1401208003373fe5a4800c083ec1d000084800e0802e3306c9b8807008001af3b1ac8803c0fc12000622e11bc003c03c97c001065a9cc0006118a28009640e69c0030424404000e081bc9b0007f0802408007cd009bf8802208023e3003e3480780802dd301ebdc802a17d9c000381e0d7000120800cf7002fb480e808712fd00003c80bc0c52f401320815d13000200800a080134505bb9c8030bd8664005a,
  0x8101f50008ac802a08005e76a140080380800b5107eb50802a0816bb90015a4804e0800f5b00d46080de3a09e400160802273000d38805a08000c10800151013b250008612f4c03ba055580047a080007f0a7e54804e7b6bb0004808001bb080023b04682100220800c2500d46480120805789004158803c0550800024135a0800660819de100012c803608079a300e40080081fcc10000a18600c006c08019ab04effc8026132fe80066080052701d984803408108af000f0c8008079f040058050874007808334970001d4802c8154ec000609a528f00001080540802fdd000c8880460800f4300294c80380843efd00023c8046a7a84000d8080016112bf70802c0754880040041bf800ba080146b0e726484c4080a5770001fc81ae0895bf70000608114cc589800f6080c37f002b5c804401f79c0022080004f08001c93d1e81003008023ad00096080020802363004124802a3ae7a8001c0817c5d0006f08096,
  0x8345bf0001c480182498bc004c08f8bb7000024801a081159300318880169c0ad4002408007ed3a25f4800c7e5784002a09fada7000018800208012cd024f448012036700004e0800c61001f7c804e090e78004c08003fb08005570055b10018080142104ad0080200850ca5000140801602df9c008408004e1161b448060080305b00111c80f0080047fb0787c8008080f5b7004324802e080003508e98080320801855004d5c80ae0dc04000040800de70027488008080f077002cd88058083596f0000d880720803b590101dc870a082b9c3000100806a080078d7aa2c4800e080141b008ef08126080c72d008aa4802a08008c3008cf0805808000ef08001b111d241004a0801843048bcc8016080022d2316008054080be93009ac880025fb1440018c345440012920b00005808006f708a57080980800599005c6080120800eb90174448030179bdc00640800139222ad4801e080107b3c27a880240295b000180c52e00024200d180042,
  0x55956000320892321000064803008036050038bc8018087838f000044805a080268f0009e8804e0c5134007608fb011000030800608000a7080041b01f08d0008082b2d900005c8060085f4c70000ac8006080022d1d91088010080fa5b000168800e0813ba30017ec8196080b93b0001e0802c092e58008208012c101292480c60802e370288d8827c0801645001ec083a8080be8d006ab080ec08007f7acc85880360800b9901f174802408018d1067124802808004810dbd448096080003b08000a70c6b89000e08005990cf8bc8088080059500369c802006ab0400e20800c31004ae8802a0801529005244808a0800241080033500b3d1000e33a2bc005a080074b704300802a080093500703c801c08015c50018fc8008084fcf700008c803c08045c7000e74803603c08000240801c4f0076e88046bf124c00660800eb900a020803808001bb130cd080a64cf014008c080f4db000824802e2a7dd000cc08f476f000018857e080336b0094ac84780806283003414800808436450000bc800c,
  0x824d870000e8814a88993400820800eef002bb081e6874bb4019202394000620801dc500481c800408005d501a15480183802440060080021d00728480440c3b54100000480060a3ae7500001080400fd5f0009808006ad0034c080421513b4017a08024790091d8813c04abb00018080ebb700012080686edb900034080f9e9001398803648fdec004a0800c110d0208826e080aec50003b48060091a21100003c804e3a7790000e0d2e3c004e0758c8001c7dae4000247b2838002c08005572688208250080006d2a8a0081ca080bfcf00216480a608000b50800463043c2100389096b0000c0804db10005f8800c135080000402d3d8000e93cdf4000a043ea800e674164c001e08008bd9b0ec08042080f8d10023548028022b0c002cc60ea4004803b67400b40801b83001e4c80a808001255f6b0c80b40801ba70661b4802ebe47480174,
  0xaf695c00c601cf38044c1b7840008a0800a610259f481360800bb738a54080a8c00090006e08003d1068e64800a100002b08000c5087d8100201d18c0004e3b523400042acb34009824918400069ce9600030080045500400080240a745800461ab07400182e0a34000208001af07794880a80800bc313ad68804008007bb00349880080b2958002a02d7b40012080013d08001750604a10022826aac00ce0808189000dc080460802267024dec8384081676900210c81d0080564b00110c805a029218006a0b18dc00cc0833dff00026481501446b4035c0a2b82300001480160807a110047e8800608000c108002e7053d2500060800679009030800808008dd0064408024022be8001e0ee39c004c02a264004a5139d0000a08004cf0078fc803e080028d04a380800408115e7003e2880380820f05000848803408010a50020a08080080014b0136a0813e5f43ec016e,
  0x29ed000040803277039df8806008942c7000048801a1c11a4025205a670004629f76c00560805d4f000638800a12afbc0006045588009e0802e250053cc80163a6a1000180ffc60001857ca50002a0860f6100021c800e208340006a023ab40018080026500f324805a08012310030a8806e080035b05b474803a144e8800b0080150b0092c883de065f44000a4eaf0800668870ac003208018a7078fc8807c080060d8aafe0807476a638002808010210240188030081e0490002e8801408013ed000fe080d21051f40016080008b08000ad77781100320802f6f00e204801808029d70090448018080160f0015ec80820bd5e8002a08022db0a80fc800208003b3014a7080586aef0002340803c9700196880da06371c0096080007f191db8804616ce54000c08001cf03222c803008002f500f5948060099614500000c801a08145bd0001c080580802f83001cb08156,
  0x930531000014801e08000bf0f37f080360634cc002819e414003808000c501edac808408277eb0004848010591ccc03265385700012151a2c001208110c30006b8801604820400121a3f880050972c280018564a48000608aafc002808000258c30ac80481369bc01f22519580008817be800e20800815089c34810208002870102608092083d22900005c83e4871a6c0012021d70003401fb1800240800167080059301ffe1000c7e80e8000c080dc3f006d5080560807edf00169480580818e630014f4804a026900015c08067df003278823a08000350b296c806c03debc001634c2900078080033702bf20802c080328d048178802e080912700021c80260201a00004081857d000198814c0258400004080281f001f38800608001bb080039701565500423e497801047c7fe0037208005bf002bdc807048a674010e4c76400068,
  0x7bcd4400020d2040003a0809883003ce4802a080c289004098808011c648001c080006708000f102db4100960d904400364b4ea8003608f3ac0024080586d02ca6c8042080033d029a9080200815f9100187081542c91a8006c6e631000127df16c005622606000820249e4003606f510005008002f5015fb080d6033bdc0038080031d004f84800613cda800120930ec00763695e800e4080eedf000390827008002830087308146147e140022865c200030080015101cd4080900800455003ba08038080127d01955083100804b430007b0806e5197b4004201a630003004ac500018356260003a4130340018ddba040042bb3cf800900222a8002689ce540006080473901b98080c008002dd1afe008054080c0130003288310244f08002a08008050eabdc803c2f169c004a08001330420f88006,
  0x80330700b700804808005db080094300309100920ae164001808070a5000644801ed33d20005a17cb0c001003582c008621970000ba09e0715000014828c08138ef000954807e1c29780308aa4ce800181c73a8006a031e5400360800b15045a08800c08008bd0f2760809608001cf043314805a080002b08000ad146401002a133aac01460445a00106083066b00021c80aa33a54000300802e850036a0802e08028f70164dc80bc06a6b4000c0d43fc00060884ead0000288004c1e72000500268c000a6040074006808074fb00a39c8042cb7aa0000a154e24000245bea8001008001257bb988803e8019d4049606b640000612ba9c000c28e42c004808118ed000b4c804a0800871006848819e08ee5ad00001c800c08004b102cdc4806a08013f3001b30800c080074b1187e8800c085c885000060805047d80001c80287300016,
  0x8091670006e080460800a81322ddc802a02820003080802ee70049d0800c59f5d800641ffb300014037ca800180451580030673a3800780863acf0001888028130548000c4b5d00002606c794003c081461500245c80ca09ad007000018801a08038050436fc802a8ea7e000280801dd700e910803001f7700030028a1000500802d1f049c7082ca0800f950458b4813c11a5f401100800a9700602c82bc0801fff05e95c805436cb7c0014053734003c08003a900920c807c0800c7776ad6c8002088e6f100002880183dd398006a7cea5c00c008007ed001c74809608005811d6aa880e4080025100af50803c05c50800200a13c530000088016080141b1d037c80300312b4003e0f3a300018ad9aa0000424e598005c084c8e30001a0807e02e70c00ea7f2df0008a0885e6d00005c802808000890588fc803849649c005e,
  0xd377500040080004711d8d0800e32e85c0052080004f080018d0aacd1005a080050922c2fc806c0800f530cdf5c80205ba66c007c5a3e7c00442830cc004208009ef0ac540801008016cf1fab2084b60800425277be4802004eae4044407da5c001e09e7357000010804c0800665114c48800e081054300030480402803a400320800313080041b008ca9002a080089b0950ec8036828c98001e080034703736c800a89b5a8008603a424000c06cd0400461423c8003258413400045bd094002673bbe00012080122918289c80280dfb9c003605d3c000140808ec70002c8800408576b900003080200800d8d1f2f70803408830210000d88060080132d00c0d8801808055f30076c8805a4d496c00120376e0004808042e3003c90806e0e6a5c0016021b28001e19ffd4000608052ff00384080900800869020220818607385403b6081e7630008088024,
  0x15721400b46ca87c0004080010f080014b0b81c50012db1098006c08058d3001590812008009a31a9670800e41686c004c0807fcf006a44800c07dd0c00c005f844003e080006d30948880548a8a80001631671c003e08150010006f8803c2835a0001608025130c19d480c808c41c900007c800a5d465000060802a1d001fa480300299f4005a0800b8d03f270801ac904840010035bec00a439c2bc0004413664001a0809a1b0045088012083835f00023c805a08002e717a740802801af7006980260c000460808ce90003fc804408145d9000c7c806a0800d01003708804e28094400020d3aa80076080ae8f0003e4804e021570004a0816f510001b4807608000ef01af1080020da3e400400800223080028702e4f50020288854000ab4f70800080802ac5002128803c080026b367e10800608c7340012dad920006a081012d00024c803e,
  0x46700001e08052150276048016080017b08007b500aed900140800397519910802804272001bc0a4118008c13a77000460dc614004e0800c912bc0f8807e1d0e2c0098081090d004844801e080004908000973cdc01000a0801c19046dac80542c316c00aa04bad000420ae1b40012080f0cb0001788070080022d0354a880500801b5500165880121bdf9c01da088209900007080820801d9500a86c81823fca1800ccb57bf000e401ac4802e80800d0f001178802e080015d1c3d4c800e0fee40001059d120000c0800bc331be2880f0556188009c0d473000780800481937e0080180dec9000800ce81000d6088bdd10000248044080077900406c810e08528fb00008080ca080033b00ae84803c08002230722ac804a080004fad51e080ca080116f067c8c802608001b100880080cc080501b0003b8802e03185400961902600014074e58002a0444940564,
  0x28208000408001cdb9781080180800b03096c608066080247d0ac0bc808608ba32b00006880360803af300083c80180800281022dfc803408b114500009c80560d298802ca0ba35c010c080433900ca5c80c05cb53c008c2241f4004e3a6558002e08003d7223164801ebb6c200050080819b00964081603a7280015c0a73b8001e3b96dc013892520c00c00fb91c002a0820cd10000a8802c081d64d0004f0800c4fa6c800ea02cc24000a3f4770000808013bb009760806002ec60004c0368b800b403dce0001a08000bf08000df4f4715002808004cf0471e4803e2ff42004620805bc9001b5c815a08003550353b88194080694f002680800612037c0022089142d000030801e08000adb07dd4801a04c54000221b7b840036080240503e2508060080332f06dd7081a4655a2802105d48d8001e080124700126c80442abe1c0012,
  0x279f840030084370500009c80a21e16f8004e080166f00183c8014391d8c0046259ea8003e6d41c40034034d94012208057ef00a1c080160816417000fcc8078080199300219c8056bee5d80022097661500000c804a7314e0001097bd80003602dedc0078080003b080e2c8068080729b00056c8006080b3c5000ef8801e080259f000dc480180800a13004c3c811e0800d8d004aa0804a10120400160802c35067560863e08139bd0018a480060a9028001622d01c00120800a7f005928808c0816bdf000970807e263bc4001e08016db0372e8801e646dcc006408297310006fc80ec32c7c4001c080230b0071dc801408001d306830c802208006d30c54d8800c0444600054080086903a938803c0800dc9023700801a08000f108001f7014b3500040800f31009e0480aa080215f00e110805e1aaf3c00300801db700ce0481b01fe90c000808389dd000064826a08c439100007080fc,
  0x29e87000460800059080014b0b4b7d001208000fb08001f7192b4100320801525014c9c803402ae0400260803ab7061ac8802a4052a400dc08006d3004e0c809e08033a305a0e08060080377f07d4e0813e08007f7093efc815a080091d0037b081c22e983c02f4314e5c013408022e50071cc801e080051700e62080100834c0002a1fbc9c00480a674c004454559c0052080b56900093080060802e2d002244801404a4f4002a083c7e50001b8802a01d5f400280813873000684800607180800b008014b1009e788046084b0fb00023480f80804b6500451480c021802400783bdd9c005a09d946500000886280800fd9016ff880680804c0d00e36880181ed85800ac08000d3080037301d01100020801d710633a48024086aec100014c804038973c005008082bd000454800a08017bf03d410806e080d4dd0040fc80063d3ec800240800a750341608004040ed8009c0801cb70073e08008123970003a,
  0x56fd8007001d9e8002608a91b700001c804ca48d1c012608023f90106c8821c0800df3162b40830208001bb00ee1c81c60800265006e708038080356f002cc080400807edf011640803e0804c1500327481ae01a7a8007e16074c00440800e270091cc800a08196bb0000908020081830b00023080180bb7200024425c48000c0800293009080801e019ebc003006f3ec001c082a7fd0000e4805408003f50b07cc80020800c6d00340080780800c5b48ea7080460811135002ff480249a0524002c3df384006a08001a3145230853a26f76c00b0074e9c01f008040b100a80c8002025088002e29c16c002a0db1c80048080018d01fc38801208000c10800265033b95006e0800089036e48801809d1df10000088006182dec004808030590019e480421d81a800060802fe7001b7c800602afd000220801a51003aec80780801a3502d864803808029ed00247c80be080ef6b0026708050,
  0x80a37b000518800405ac0000148f796800460806e290006248024040bcc0002080733d014f00807c0801a050064988024080065500f3c0807a99b82400340800e75048384802c080aa810003448040670a940044080015d015374800a08000a30d19708014080bde3009998809608188ef00026c8016080152500597080141158b8004608c533500002481040801b250009348058080025197e474837e08003f1006bb885600d1b280018d80c28001e04414400229bb7b800206b3848003c0809b2f000460803035618000181b27d00064085d42700004880600815b41001d58801e08001010609548024bac5c4000608017630a6f68805a0802f0b002bd4802a02a51000ce47f62c000c52970c00180ba6c40018080079d01195c80047f2504002a0801fff01a940801a1739b4002808061f100030c800275fa78004e0800313091f3c8078ce354c0012,
  0x803afd009150802a08013270048b4801e08065b90005408038138e50002a091a3c003a080500300154880980800eb9081f38801e5faba4003a080715f01126880fe14dae4027c080006d446b9482700866d79000074800a09f6c0001a2b40cc002206739800600913f800d2080080f001cbc802a080023b55875080480936000006081d7bf0009e48098080b2a90028dc80341a2a7c0012080003d5200f8801408ec10003a0beecc00240811e6f00018c80b0080b885000e9c8036080a13500915880104777c800300b45b8000e1557bc005831374c00c808016af00634c81ae08006d9002fd080265437cc004c08001df0083dc80380c5a44000a416838003608036e9008184804e046560008a08016e1006fcc80d2080069d002c88814a080016f033cfc856c2292f400100a322400080831aa500082480061d348000240821c6d0002388018,
  0x80349704162480226e5c2000060d1e2c000e080035f005a98808408007611747d0811e0801f9906fb1c80081259140046580398004a082f59f0009bc814208000df024c00838c08a4ed3000088816e078a240250080d3b10012848036082cea300030080900802a4f0ba120801801d4f0003c08004a30030a880380800bfb1ca8d8801839a1c8000c08000e50272808028a9521000240800b150018d880e60807b3500107c804e05ff80007e0809ca30017248054080134f02cd34800402805c0026b9241800360802e19011a8c801801dc8c025e8ecf90039c080188f2635a881da3ac8ec000a41967000800803dc9000f5080700b2e9000ba269f4c002c080669500028c80340800a390025a48008080009d08001b1021c050006080051b03190080645c548800184831f8006c0802b1302ed10805a08775f300012c8018cd3b84005a3ebf68001a10606c000a,
  0x800139013f60826e21fdec006e08001c1079a98801e08000b508001eb0369a5001608003fb0073808044042278002a0800acf2fceb4804608caabf00001880383b10c8001c0800be1005070803e0a97cc00225ef17000243a1bc8000e08bebfd0000748064080c857000324801408008f5001a3c80720800b8d9313e881147603d001e68f893c0004083843500051c80420804ea1002508803c0805bc900e880804a080121f130d24811e065a9000200800107146fb082bc579ee8031e042b1c005a08bb7800123f7b24001808007eb821b2c807408001cd0cac7c804208013810035f8800408119ed000e40803e08002cf08654c80660803121004cd880b218324c008c1e77ec000c0800469b9677c805a284d10008a1000011080002f15e08d414e082e975000900821223f48c0030080332b00536c80c4080546b00eea4802a084ac4d0001e08002abe2ac00060801d890009d0806a080e593000e94802c,
  0x469dac00ea1ced68008c0800053080016713e401004208179ed0000a4802808043b501c92c8024081dfcb000144801a0800119ace8b08028030660000c080250100382880981a9248003cc123a0007c0888f5100004881b00800097134ef8800205ce3c002e080408700ae7880900876d29000108805c0b32f000a8045040049c2626c801a603e714003c1989d400100802beb00c954801e63a128000e08001a308001af03e02500040816b170009b48002080848b0026c08066080823300ffec801008049b5001ee4805a415020005008008cb069700807c0986b8009e2ae1bc001247e298001608074ab0004ec8012043e78001e08064db000954800e081ecc7001a00807e0c58cc003608115570023988064080116300f6f0834e06743400140800199031c4c801808a02c0006081a4c7000130801803f9e000a8088ea5900005080d20800d2102dab481120801e010250688074,
  0x80337f03107480540801cf90100d48018080f79f00024c8014080fa5b0006d48066044c7800400249d800c26b6194000a050d90005c73b8d80046080ac4f00047480260800a7f002860804001e4e00012737db4002c01efc400f608003df006658804808092cb001498801c080243d00753081ce08015290035c4860602b3080036029bd4003eb6b2a0001e0821e8d00076c806c027464006a10219800240294f000140f56680022080091d048f9c802408001a50d4634802a08014e308b818803c09c9900038045c80002a08003d70cd1cc802ac13558000c080b400010033ae000140800ec33a14e880300a26fd3000008807801e8a8002208034e100702c8186080144d004338866e3ce914014a080f88d001828801e60cf64002a0806cf501bd28800a0801367013efc80120809f4300cf60801a06b26c00100800107080026504464d0030,
  0x8007eb0217448054080099b4382c480420218100006094201300000c80560800af33666b880ae3babbc002e10bc600050dabd8000f408130eb000198804e1e2bec00260f8e30003c08004431e9358803005382800400800f4f291e88805a08001993b1f24803c0826c5300015c801a0800167012b78800a10d0dc00c03036e403a445b824022c082b4ab00060c810aada4100198080163d016b8080600801229010340800408007d337e2e88012083c64300021c80080211f4001e080abfb00233880d80802329000778804008002331565b8800610ba74001a0320780016080013703360c8012080098900a848800c0d9770001a052fc400523bdaf8007208011a54f2aec80060800a670174a880803333c803760802c5708025c810408105e9000a848238080ab0b0001ec82a804475c0024092966d00001c80460932a000380836f37000070801c27e5380012,
  0x1e850001808001b108001cd02d08100127ad49c001c061974000e080046300ec98807808019b5000d58808408004250150d080280800e9b44acc0802408229cd000e88803c1de200006208006a3080080f00271501780808a4900974480800801b590023bc821408001a534ccbc808a1fe7b0009e080023b0a2e5481608d3774010a0800449003e0080d2080485b009ea480540558ec002e02f2680018a51188000601ceb4000208012970021e8801c080005308001e73e3b21009c08006c5002f2880740a0b4000166b47bc00440e9a34010208388af00009880cc5acb3000d20819ce500020c80463192c00074061348002e080023b0f3dd4801808119e1002d84803c08124b500018c80060826a8f0002b880126049a4003c0818b1500144c809608000ad080058f01a28101be08003a107613c820a08052ab00a0f081080803607000520800a1545fc0080c4373c000a080079f2e2198807a5b46e40004,
  0x8000c5102d1480421276b0007e33264c003c16fa94001e0800029080072709e34100020802c3903cf4c801208008e1073e88801e412364002a082838700063880240808e91001dc080361c9bec00100800269080033b03243d00aa4a5be000b8080850900ced082600800e7500127082800456f0030202d08c0082075558005c6ab310001c0800425092658803679eb64000808067ab0032bc8024138cf400060804243000aa8800401c620006e080251900103c8054080025900a9fc805808035bd00b70c80123d23a8003e028ec4006608000a7021bc08052080156b004bcc800e46e700000c0800371808e288004080031d005ca08032065dbc0058080097700e8a4809e1292b0014874b200050c06dda800fa08002ef07fbfc81e8026ca4011204d4000008080007f0800565034c11002840000034c8920c072080c85300186c804e08099ad0067e08026080531501a2ac8012,
  0x8318b5000058803601e43c0064080b263005b44802601a978000a08055d900dc8c80ae290fe8002608001c100efcc80e4080010f02303c83f008002770bf6a480cc08067c1010ab484800813dbf001634800a1090680018914778002408001a505883080600815b470004b080122fa624000201d7b8001e080e83d00170c8054080629b016e5c80040802cad0328a4802402ff4c0008080128f13160c801c081a26f001eb48030082692f00006c801e087c48f000030800e1b33ec001c5a25440020ac9f0c003c06ac1c010008579fd000084809c080328d003f24804208001158375e8808a080059500dcd4806e6405f80054a47af00156081b1b50007b48450080314b005d6481d20c228001700800133080015b012761000a06096c001270e5b8001e08000fb05d1ec80840804e3d005814802408121d500066c803c080009502f94c80020edb2000480802485003af0801c5051b80012,
  0x800347bf44ec808008004071142cc83700802ac5010e24804a07233800760801b3b00a17c80140801091324b3c801e081c975000118807641d45c003802ea6c00420240b8005e0217ec002408129b50023dc81260800f0b0015d8800e080b43500085480d60d389000ba080cad900212482cc08470c004208054fd0044c0806624d4a40028080164f034a4c803e1b42b80022a0758c000c08003354f18d480e62dbe00009a050964013e41b83001e8080006519348081c008001a3008d008014026ac8000c08019970008c0800a0803ad5026cdc807a0680980034022b90009e080413f01f82c8046053358005c08050ef000310818c08d89fb000028801894e5d80082080060d2520fc802408ae1a90000b48048020cac020a0800d2d02c118800802e98800300b844800340801a89010bc08026080043f512e6c803a192000000c08005c90039a88008,
  0x34e884001c4cd484002071711c0028080648d00057c803e0819b7900012880460804fb703bf6480082c4604006a0804291002da88014080e71f000100801608007e1616c8c80861c7db8000a08029870e34fc8008080f9250007cc800a080008908001a311013100b608004c747542c8042180000b464560801e08011ab002594841803dd7c02d6080014b0e2098801a03af0c0004080670300a5e4802408005a7a5ea9c800888102c0018046d3c000c1818c400060808fef0003208070080078b01a340815e081a8cf0000bc801e0a3a913000008803408059ff0004208008080303b0182308058080021d02ec20803c0877f8021c0804ded0042908008080015d10a26080420815dff0002ec8004080052909d71c8006080017b08001910cf679006201a42c008e0d0ba800500801139011ae88042080529301250c80a24a8a00012cc234e8010006397800683ebfd8002408008bd062710811e08002bd0171b48024,
  0xdca4c000c387e94008c0804aed00f10480223011b8005a27e07c003008017090285cc8002194cf000303e9b70004608047bf00c98480aa08064f90017b0804808003f500e2a080b808000fb00ff90801802eb0001b80807121015a3080307c7630001c082551900076880381649d804d408001f700f0a080f40804f490006788038039f58002808011d7005118802a08003f10416dc815e144cc8009c811c70000c0449a8000a0ca1ac002a38f1f00014a5cce8004c5937f0008408000fb015e288068080025f007ee8807809c37bf0000088018080078d55aba8806011dc6800300807105006f288064460950004208022910158f48056080249b000b20802808893650000908024080018d48a5a8802a06a79400660820d110011b8831201b68400a2bf5c8000f00800371022620844c3c63e8006008221bd00041880243922000012,
  0x2bfae40034aa79fc022208001fd358a40800808015bb1917b08130022ef0038c1138e800ee08039dd000444804a07f438000620476c001809322ad00003480a6074c4000780800e950041d0803608007c30039cc804e08007d3001c98801401fd600072103c6c004e080042d05ace0800c45d6180010080467f02bf98803603129c00560bd1f0003c08015cd1855d8802aa5f394001e0808bd9000bf8809c080138b005710803608010a319cdfc805a0246b000fac3d7ac0080080029301cda480de080c7d50002c080580800a8509a0b080300804f6700bd3081d00800dd502147082a008002f517aa10823a038d1c00420804bd90024b88022080287501d28c8036080012508002950c3a390074033bc0001c5c2a2800140776e00070b54880004a0800ab501a5b480100800d7919cf8c80544219740054080161900627c8048080c09100078c807e04cb30017a,
  0x40edc001c08000b308000c1017f35001e0800a312e79d08014087e3800301b8c180006083440f000094845047fec400360208300304080286101f69880a80827cf5000648801e080025109ec1c80aa080179f0fd658800a08007cf0081cc8032080026508002dd03dff10058080a745008340801e080003b08006ad0553d5008a0800035080024b098d310038080a3f100ab80809a077364000e1ce2300010080144d228db08048264a8000300801d350022e0807808037450102f080028af82c000c08009a9003ddc80060801f010629788004080006108000b30a9501004484ba980030080124726490880b80802beb02ddf8847c3ab8300112080b165001164806e08079ff0020b080300819d0002829be0000e408003350053e8828a3e5db400f40800925006d8c80b4145a94000843f34c003a08000ad08001010af5f1001e080006d08001856015e5000e0d170800181534780024083e917000080801c083d3bd00004880480945780026,
  0x1a4b04005a7dbe7800aa0801025064514800a0801ec10008708018072de000180800a130e0bb0806008001bb042b1080300800029110bb0801a69ff340060105244005e08006530217e0802008002b3080044500cb21005e0812ac00da080089b04843080a208001f7012ff4805e08003350069308006394b24001208000df0cab00804e0803dab00c33c806608008ad234e2880420800649003c0c80023d9cd000580801b2300cba0807404e0f8001c080029301df40846a7138ac022603e9a000420800d3f002034800e080107301a480803c0801367002618801e343c64002a08001cd0161d880a608010790d61dc80a80809c350087cc803e255620004004c1a000b0080002f0800139225381000a29960400c60826a97000120807208066e300c18c808024af040046ba27f000780a7580003608002230f7d7c802c0801fd302275c8042b21098012a08be2400b60800cb50a7c48808a,
  0x802ce3000870801e08000bf2592fc800201f190003c0b6f139000008801c080010f080020910c5c100a808052c30126308086924e44001211d1400018084ff31000070805ec84d5c0014081f7c900039480364b8ec000961a7e54005a0804717001660806008004bd01ada083bab4b3fc00fa080026500ff4881340805551030430801e0b683c001c08000a70177e480a20801ef7000ca880020816c9100019c801608067ab001668802408003c7435120800c75df98003008003594e8b08807208008e1024a448018080015b027b04801e0b1bb8002c08001fd080037301b40101d40f0b6801980818f61000428803406054000080805d3d013a30807c6d97b80024080009d08001e70482710014031e08002842031800748b9270058875df0000040823729000af8802c0d4ce00082060f9c003c08004090acdf4802a465690005410a5380032ba95ec00280809e53001f5c8024,
  0x8000a7319a70841c0805e2100150883220802d1f00671480140ac0b4001001e7440012532308001483fbc0000a0804613008e8c8018081151900126c802ab08f980018080585500c948801a0832ffb0000bc806a080037786b41080140800119024ec880042e68c0005008003050174a080545eda68002e124ca4005a08003d700b058806c027f9000121787ac01e8702cd4000c08dbcc5000014800a28b270003e100000d080005952469d402a01e260000a0aae44000608002cf0f4b0080123cf39c0054038afc002034a0ec01180639b40044053a44010008008dd0090fc812e08073e5004420857a0bfa8400022ccf780060082c7290004d8801642d31400441a3e340034a3c38c00a808001f35f29a4800c08174fb000b6480b408fbf710000248074cf61dc000c080565f00116c8012080f7f1000148802408136490010708010,
  0xeea10001e0801a17093bc48018182ed4001a09233f7000010802e080034711d924802008020ab003eb4806a08000830800097035041002401fcc8001401b830002808010a5062580804e080e42300015c8008080003b07600c802a08001f3080041b018581003c096038006608048e5001b34802402bda4001c38ba7c00504413dc001808018d900c4dc84e4261384058a081e527000a90800a080594500735c80240801625003ef480247b123c004208002f907e01880020a2cbc0006bfed1800060800b2d07a284801e08053ef000d10801203b0a400420800883006b388040742a8800080801ec700b248802201f56c000e080193300306880280801b7f00b2c8805408004c7241b0080029ecc0c007c8ed6dc000608000c101d778802c0816b77002320801618d92c00da080006d03a4c08252088c54f00007c804e080009708000df042b81005e87384c00120801e01006120805008012af0067008058,
  0x8016eb0030308038735400009a0801b310008c480140cda6b3000004808201a2e00020020ba0004002bce0005661e934059e08109c9004c0880b6089d4a50000ec80460cc900002c3f4168009c0804d8300d9f080180d79c0007c0809737000678803c020e500020d08e3000360800b7b015ee480640a04dff00000c800c1596cc00961e5b6800680800b930042588010080006b055cf8800c0fe250002608003df07c72c8096089cd8000a9263dc006208963eb000040801608233fb0001a4800e083fd990002d880644d62b0007208080ad0001bc800e080f115000710807008000ad08000c504203101f20803a6d006204800c080195100b91c87222549f0001c3935b8000c08001019e03408014a113c8001c0800a9900252080740839a4f0004b88018080a3fd004058800a083a19900048c801e0802ff900175880060256440024081f29500047480269c8eb800c4,
  0x800fbb05d720812e100c84000c08018d1000a4c8064083ecc50002ac80ce0800751003ec8805ec93a5c043e08000b3115a108042c0855c00300800a3d0027fc80140801af3001fc4806a0800fd9002a90801821690000a801e690006c0ae0a80038251f68002e080413f0005dc8002080159b020d9880d8086b2c30000e880061773dc009c08041350039bc800c1874d4002408068ef0013fc80ae08aba070000888082109e3c0104080ecd700013480a80800049de065c801208006cd02651886ae082844005408000c5342d9c8042022d90001628986c00200958c8300001c8006662798000c0800ae76a5a40800a0801639000ec48020070714006c2d7a6c001ea13128004e080010d080035900dacd003403d89c002a08030d103f90080ba080153700a98c8048080042d09414c802a3279d8008a08000131922c4802a08002a10081c08050080018d01376080b408ea480064,
  0x1f9ea0004207939c001808006070136ac800405031c000e05d6580082080366b01583480ba0803b9b034830802a4cb6fc003203cc0800540800dfd09773080820a8edc0044080003d0d6f84801e07d8b8033c0cadf001020804fdb0004fc8016b6e2c0003608095e30001bc801e18577800140800b9b40a9f0800a08002ab013b248018090e9400500c222f10000048046080e22d001c80801e0c504c003c08005b307feb480420dd718047c1ff85000d2034c0c011408084f700028c80220800a2147a3c08024022428002c1746a00006080042700791c801008007c36e769c800e0a596800240800e21019750800a506cc4002427e91c002a08000bf06f42080060801db3001e0c800ebc38e8000a080b14d001d1c80d89a25c4004808067270004ec8066300bb800480801f91002478809208ce1d70000148138081662b001984806a,
  0x800551004370801c080317f05e81880b62982ac00060800c4100898080180277f0001256da3400125dc6b800b802ec0800246702f000f20800cb9009044808a080029300b7e8803602237c0046080153d04d520802605515c000a2ee60000082c39900078080178d047900808e03893400c8080a3d50001ac80b2534f30028a09c5fc100001480b80867d1100005481b8aaca6400d6089312b000030805cd5f098002a277c7c003008002bd02bd2c801608c400d000048805608054df007eec8004098c3ef000024809e0801d5d00822880520801aa70ccc9c800609d398002c086bc0003c080a931000538824612d6b4007cb200a400240805aa3015b4c8006080fc59002490800c27b358014c2e24c0002e08001912ae7fc828a080064132627080040822b9d0000d881ee281d1c02d408006c52a215480200801aad03dc6c80c40804a6b00396c800e,
  0x200b4004cbdd32c00380812d73001aa4808208000b506ebe0801e08017b916c8e4805008009a9d3bae4803608002c509c818801808051c10394e8800a1184ac002aad7b40002c080058f2d12088036b08a4400660804a81017390808a08008c300286c8046028d1000b60788fc000cc5ae740822080602301a0d880360802abb039644801608002c523e83080542f7438001a2d698c00347a64b4003063b76c000e22f450006408340ed000108803c0803b810351f08008080433900052080a004b12000020805c47002ad480120800871bdd208803408000df023a90806008000e901a6d080260cf6a4003401ce6c0008080021d017b048046080107b02ed408074080091d006b688028080d3a50002288090080142f00f948809608005cb08784c801a472d7801e00808baf000f8880040800269808bc0802c08086c50067a884420800a8100195c81f208000113db300801e080026b0800757009f25004a,
  0xc407b00004080009d01a62880322dc6ec00161785d800541bccf0005a0384cc001e5153a0000e09fdac00ac080089b1fd2bc8032ca3aa8001208009eb0084ac800c0801931001f6c80060801f39000a0080160230340038080093509352c802e082a41f0001988032053b34004e01ee68003a08c80bd00003c8020c2804c051a080166f2cb260803c081a8e1000fd8800c08000470f69f08026080201d06631c800c073b04000a6120d80086027ff400e208050d5009fd883e6080b9630003dc80060806f5300e870800608035bf004e5c800c1e7a5c001608001150184e0805408008f900d7b880b00a4008003a08062d500fe1c8008080011906a0f4800c08307c100020c807001e7a4007208053e900c58880b6a3c0b403e808008710a5bf48036080076d0aa2b0801808005d1c464a0800e0800923003af480ca080024105973080440800e9b002c188064512760001a,
  0x53ad8030205fc14005a2462c000580801d1b006270802a0aebf400b4080007107733480020803eff003950824c08527110000388030081e58d00048881ba080051b62ad5c800c0815ba100114c804e4e051000740800da304b4b8800606c7c4001c0803437001044807e093ca8001ab933fc004c0942dcb00003c80120800455007fc880d2081a0cb00141c80a20802ba502e3b0802c0816f1b00044880222c6cac00381fe3040078089fabb000034804c08e92c0012c4cd58001a0408d4002208001e7afbc008060b7f6c0006e08010a5001804804002777400023d2020004e05d10c004608040a3000948800608008a50045cc80780c2ea4004e07ed20007e080031d0115ec8050046f54000a3b0490000e693cf400a813912400fc09d3540274080c17b000c6c851e4d6a9801ea17046c002a08000a7080018d0894c10038,
  0x8029e901c2d0802e08000bf08007370252e500380806e45002d64808a02fab00052cc5a2401440801cf3001434800e6d40d800240800b990019408040080cff1000fc0823a4fbedc005008016bd000c2c801608000710aaa00806e17fad4008401cdec0048182b0c003c0800ad90425148022821eb000560c462402940d924402f84dda2c0056080142f01c1608004083ef2d000108801208019490011c4803e080adff000808801e080824008a0802033008fa8801252b5fc001c08007c9036da4802008003cb04cedc80400dfb84008a08113bd0003188134023e1000ca080059900413480f00522e401700274fc005e0800a7b00a5c0806c080309506d1e8806c085dde70000f080b60ff7540058021e94000e8769980024080116300a0f0801208128cf0037e48082080040f19e978802c080020b2dcb90805208045e300150c8026080d4ab00062080ac08008711c2ee880a8,
  0xa0a58000c080e17100018080e00875c8900004080a205a1cc001608015b5001f5080c8080cea5000a40801e08136db0008bc804e18c388005eddbe0c003c082960b00006c80543b2e9c00063c2700001a0846beb000064801608095890089a080260800f53006cd480820672f0009608087a900468c82420580a0046e0309ac001e026ff800240801ca50b8f408004080031d0c3fd8802a0a4ebc001e080004708003e50ab8e900260806ddb000cc48016775110001208c0c7f0000548074036dc4002817a324002a080017b00ac8080c0499200003c17c5980048216fa80140080098916052881c8080152909ae9880ae08039eb03349c816c026ea40018b949cc003835bb7c00ca2ccb800216173fac022213a3d00018082cf87000060805042b8c000225f55e40086348dd0002808000d303786080080802063016b708030,
  0x828df50000d0800608023dd001d84801205120000061ff6c4003c080048100a21480ac03924c000e01a00800820801a7d04bbdc80121691a0001a6a100c009a3bcbc80012024edc004e0249d800140260b0024008004c7028f10828608000490632f480c80830a400220416d000a408040a900054880220801bef00126c8030080044300e5748014083dec01120801aa7053328834408000e3016f308012080122303a7fc801601e1e000366a0d1c005408051b900081c801e0808b0901131080240802ecd02d04880120800dc746a63480420aec600110080473500064080480a70c9100001080a2081a94500032c80960801471007340824419c8d8024e02da540028080022d013eb4806c080064d69fcb480740c008c002a6cc8480028080042503865880120e3f4c0038204dfc003a15f66000088462f001621c0b94003a,
  0x80044f006bc480626f0d7003dc2888b800fe5b65d4001008003770a1d9c801208041650020e88014180d70003c08006df0031b881f659964c018608000e3be0aa08036020e140014081651f0001e480040ab84c900000c810e0a2e88002c026590003c13461801000800ffb002a18807a08002cf0365248058358614001409131c005a039718000a089f0f500005480500827d2500022c8066081c4a1000118807c080374f00102080ec08f4f80118080020b0270d88026430c7c004232a8c8000a082f5c002c0ed5d400f0080283f03a244809c080fee9002a7c801804100c004637f158002008072ef0043a8801807c97800460803847000e1c80c602c64000f830bc90016c080b33f0005b8804e1555440078080018506c6cc80420800359006a0880241a5f20013208023c503c834812ec3c460048408001372e01e88014,
  0x2ed85c00ec5de8e4069608182b700020080409a60800054080129705deb8802a080b0fb00036c801a177af0004e141b0c000a3cb0a000240818c07001c38803604602c000e25ab90002a080172704fdec8006022b50000a080082300396c803008009ad05e3d4800608001eb1c2db0801e35db7c001a0801c33069c80800408032ad004458802408001b100b6d08012080be8d0002f4802c054a1c00e424c0d400284f5d4400b60381b0003a08011a10010a48050080031d03b59c80d608479ed0000908132021b4c00c60970800090080038f4348e0821c0dbc78045c08055d900b910803e080011b023974800a0259e000080800c2f0078d0805408124b50000e880121e73b4001847c0a400126370d00006080d6af000184800408007f751dee4808c027c94001208313010004608018081f2130001308010080023302085080540801a5100d1e8805a,
  0x80024b41a1b080380800de500cd0081ce073d6c01ba0836bef0006308008080015d08003a10103a100100823147000540801e08004a31b36fc80380802c690b1b54801e080047f236c18803607ca2c00be0934537000030804805d660003c0807ba900f7f8801e7183ec00ae08007c904a250802c20bf78007208000670d6dfc80060879e8002209e94c004e0800ed5006b58800e080023b01e9448042080268300f7a880821c9ddc003608018c700d21880600ee36802f60d1ec405e802f6fc004010000175cd72c803244d238000aae45cc007e080fef3001e78804808051df005238804e08003f500f4ec801208a455700001880240b1ab0001e0456e4004a07a8400042081ccd500082c80123d00e800160840d270005ac802c080102513e79480282763cc00561eebd800641199d000420bd9fc0020080021d032a5c81140803aa9029e3480a2080181d007b20808e,
  0x83a35100027c80ba08001bb02350882c60803a03000f04805a03af180036909d9400281613c40008083f29300033480280801741001284800e0537e000a603800400cc074544001e080022308006f100b5810036883134005008009a90ddf24807c085b3d900009c800605c6d000660800035080006590c75d0020082b57d00059c80dc08002094616dc8042080018d080055700d5a9005a024954000c6043d40036ca2d50008a22f314028a17862802f408063ef0102a080ea8ff8b400be20253000060806c5f00042c8032291e60000a080e0e30002ac8074100013702d9ac8046801be8007e0a440c000e08005094b2d8080220803ed703702c8024080a493009774807808065fb00078c8054080092f004b24826404923c006201cff0000408007730ed5b8800c4293f000440c68980006080e7d70005d4803401cee403e00818af70001b480847c342400be,
  0x25f8400407f14cc01da08259210007b0810e0a5ccc03b410818c00180248f4002402b23c00365cd498001a086bfcf00015480183db794003c08020330007f4800a0a64b8004e2078dc00660800e7100c6f08056080035f00c81481660c2b6800c008334ed00007880020a9234002a9dd80000300962e0005a073b44001e08006410091908060411ad000100804cf3011d9080783d19a001aa080008308001159e9f95008c08000e908001370480bd400ccf3b0c0024024424004814d1c4001e0800d8548c808808220dbf40068080bd1d00020c8064080445302db4c80fe080a7fb008ab0809c6c46b8001808003f583fd28804002fec8005a08015410056dc803ec29158000a08037a3000444800611a468006808008dd28113882b608d95400380801af300103c802e2800005aa6c70801418d738028205c9b400dc,
  0x29514002c08bbdbd0000a4810c61650c019a0800e1d057d2880480a7cd03000008804c08011fb0176d080ae03660c002a925f2000500800df300bfc0800a0736bc0096c1c680003008002bd08004ff012961001a4945fc00782ecd9c00e2289248005a082fef100006c8054b1dbe400b00803a27012544814e08009eb0061e083feabb404000408018712868cc80061329f00066082df7100006c8014a7b5ec00461215f000201a83f0002808000a708002b301df4101ca08021350033bc81d46c956c0120c13b5c002e755fe80036080431f0385448002080033d03a8b8801808003b9006938802e080044500fc6c80360800115041880802414818800180914779000018805a0800137bd97d48008081b5c005a05a1d0006a07647c002a2005080008080007f0510f882d0080735b00240880341eda700012022f5c006e626e100006,
  0x8026b300f36c801a2be3d0001c080004958e67880126d743c001e088cfad000078806c0751e0007e09a5c1900000c81f208188410000c080443b03a8001c06d80000545d8c580048dc7dd8003c0221d0004a08011d1002584800a0800d21031bd88032038944000601b1a8003a0d3adc004ea3b678002004424800100f7d88002c5d7130004808008bd023120823e04d70c024e0802f7d0010e882ee0804bb300160c806008011c5000d9c800a0800623008e38803c08054a9001f20804208015291767cc80140808365002fbc801208009350a8010803c080293f01f3488052d9b444001804820400300803ebd00d34480f20b47c0001008013af0da160808c08082b100089880ca383db400b608024af01b248822e0845c0100029c80460800a8100b16080082be35000820800abd7a3eec80140864d7d00026c81061aef68001a0999af500001c8064,
  0x802a2506520880260800871031e34814a0800e4b0101f880a00ac698019a092277700001480a0080235101e30c805c083e491000074802429a6a4002e0d3ea8000e0802285001aec8052232698003c08000d3405c90800c08064a30037f8801e095e8c00240800049035424800e0853423000038808a08022b7000eec8076cd4028001a08728f900005c807e0800b031b9298800c4caff000b4027ba802a40802173000e4081b0080001708002694ca5e10116080215f0011cc80362f35d8000a0abd9d100000c811607f23803b8044478000c080095f005880801ac6730c007019eda4006e0ef4b0003c0803067000f38800c08013270031008042023e4c000a084bd19000078800877e0a80004703530001a0b956d50000048016160350004812ada00032080103f015fd4802a6191980028033858001a080042d08e2ec800c2efbdc05b2080047f18f9e880b2,
  0x80317f0004b88064047760004a01d56c001001b20400a40800a3daccf3c854608004c10066e8800a6ca4f4000c0e6d0c00840b175c001a08e476f000010802a0800a990036ec800a08005990065b880027f363c00160897fb700001880140800f4f0897d0805438055800e2060ef40030080071f001f44807a0800d2182e070834e0dfcdc002a0800551012640804c0800bb70071588006098dbb500000c8042080343703f8b8808a083340700008480180807577002664803c0800e7d006f0c808a080006d1db0c880ea8d71f402ba080004f080035503928101c082b90000088cb97000163b147400802d58f4001e0804f49008008800c080020b014a50801808037f3003440802e0800de5248fc480720800059030600801224072c005001b944002a02ef48002e0814c1100012c806ccdc3a4000c0807af901539c806808033d30005a4812a07231800fc080038b13d28083b4,
  0x3b0ec0016080015d080025107ab6900a2051d14010a080138706e8c086885240d0004e08222e900038480080800265b82a6c804208397b100020080122953f400460805c89029970801a0800fd33974e4802eab654000800803b7100a6c0803479cb18007208000c7080010d04e985007208002692bb9f0808c10d9080076c31374000804ff6c0036038cf000120800623080064d005bf500180801525000b3c801c5bd94c01b008005651dd90c80140802b4b00df4c803c0d9574002e081315d00034884c2223014009003162c008c28cba4005209fb4df000018800e0806713000a54805408008e9019f0c800a0804bf7004b90801a15ba2c001e0a8580002e08001390b6f6480a4080094f0d040c8024080118d0026248024080028d986f5c8030080396b001e5c801608003b908006cd004ec10062080d873001084828e01a960003a080013712474c80540803a870072cc80083a6954004c13758c001a,
  0x30f94028e080a29b006208800a0f6cb4000609440a300001880722c540400a2100000b080001f17fe81005a0ab2ac000c01eb1c004208005c9008490805a76a79c004a08058c1001bb8801c080d900026082527700056c806608008bd13b1b8831638b1ac02e25778180006080f8d7000bac801a3fdbf8000c275f90006608003fb06e52480362a2fc80066072a2400040803d9100e85c8026080431f01535880461063a4015014202c010a0833539000088807c100006d43f740804808008c3002a3080140800509008048803c08150430005f0804e0800d55358de480728e8ad0005219e3fc001e58a8b0002c0800a63013748800a08020e3008c04801408c36bf0000a480040ab8a7500000c800812712c003c08134d7000104802a080919d001958806c08115010004608030080020b01c180800608069710092d48072292bd000186d71200012080067f55715c803c,
  0x16b210005a08011c5032afc80260979f000ac08008f91bdff88006d67c9400560214600024c74cc8000c0801951007640801e11854400280659f4005a0800f25010c80806c5a75a8028408105d90003a0800a02154c003608017b3006120801ed98ad40074080ddcf0001e480060221500030087e1090000d080220835fe7000084801e01cd1000f003a7d0061802af00006c080973900e448803201b9a4005e0e5db80044bf9f8000063b3054002403a75400240800a1329b954800c0804d29002e6c80120800f950da228801e08001cd1f84ac80120858573000068800a0ee38c003c0dd0ac001a16eed80024080059521a840807008063eb0053a0827e42b51c000c0c7c51f00000480a808001b72d706c80280803aa900f5648078080017f00fce48014083632f00042481ec0c96931000004803408002ab01bbf480440802c81000f448174,
  0x80930b0044b0802e4987d400a81562f40084080037103690c8242090fb8b00003880481628a8005402afe0000a564534001e160d1000440802881000a18804e09a72c024608009fd0467e0847e1cebf4006008002a50539c4800208014b7004e20804608001b76e00dc802c0813d57000b84805e020280000c080267b038388804863bf58000205d4cc00280800bdda0764c801e080673f01e228802c070510002220fff40080080044f0036c4803c0836cd300080c807240ea90007c080064705f568800c053ac0000c080bfad0002b8800c0219f000320bb3240010080127d36b42480260810283000740800c083a3570001188048080385700e1e8806608058ff00038c804606774001160dbfbc00880816bb9001ddc815e08007bb025bf8841a0802d65034cb481ce08046d30007a8808e22d754002405d4ec00180800853005a6c804266b5e00018,
  0x4ee7c00ba604b3000080801ebb00d58080a808002a505875081680834bd70000a0802a04f8f4001208000a70e0d58800a0293c4002c080a543007c3c80c4080017b0229d4803c0317040134082c05700009484840801fa507bf548080023b4c001008004a3013f44801a407228009408016070088b080a807fbc00066080cd3100624c801e0802bcd01dc888008095e4800220a61ac003c09873c002c0c507c1000004806a0802239037bc0808a0c41ac00260a582000520800cb9001584800601a8500002086050b000064804602a120006841e87000545483480264080003505dca0800c082cca50001488178080630d002e0882fc08003d7005de0800a081574f00059480b6082c2ab0000e080462714dc00180800335080035f0211d50128909e5c006a08007610e9700809e0801237001594800a0879c73000030800c034a5800180800e9b023b98806c08001df39e7f08020,
  0x7898dc0086081a05f00097080f00a7390035e080023b1805ac801457d07c00404ef5f4000608446e900012080783baff0000e080834d016e1c80460807a2d008328845606c06c00069851d0001801bae0003c08041b7020ec8800e08013df1158d4800c081195300047c804204aa10001244192c000c082daf3000bcc8004080268f00fe6480baacd2f8003c67d4000080060100002e0803bc3009714803608010a3454338800c61e360000e080059f05f644801208148c30018e080280803a31001b90806008014cb01bdb0807455afd8017a08029ab005344801208128d500163083b81ffe6000200806b2d0005e08012080bc45000e5480062f8d500004080233300526880200800f25001228802e0804e1703995480484d3d9c0006029a30000601fbcc009c0801319002cc48180080a74d00651c811c0804ac300194c80c409503400420800c9118d9688012,
  0x80036d00d0bc800e6a8298001603f954005648ad00001819ae90000408008835981b8807808014b729bdb8806808001750218c8800a05d594004451f82400040829ff5000da4806813339c00ac08000a709c5f48090270b4c0014080f5210001948022080dff30002708002d215a400342420dc00020f694000b4081d5810017d884e00801d891427f8832a080189b025c84805a080010d09b2908024b297680028080044902a22880f26f3844008e0801faf009078804296912c005a100001d590ac080200b4500004808f9bb3000010801c08000e504927880120403ec000c0cdcbc000c08001750188dc801a0802159000950806a0818d0900069c801e0805b1f0038a0806808001af04d0b0804602694c000c08019ab001464802007f0f400ba08093d7000c8880340809d3100d89080960803e6300198c8030ae8664006e22694800340a53c00102,
  0x8032b300068c8016080011b07bdb0807408190f30000c8802a02643400b4080138b1d43dc808a04d5580004086fe8900003080600800347019d70801286985c00020804205000a7880940811d35000a8081bc0803a4b041cb883ae08560ed00005480ea05f0e80014217430002426b208004c0e9d9000120802fab011eec802004dddc001235975800060805c0902896c8054147a54003c0803f7d00070c80160801dc5005cd0800208018d701a08c80240801a7d00311c80100800223007fd4808c02f78c0012080149f000c68801c895ad0003c08000b503595880aa080083f080534801e6ed2c8002211f46c000808218b10002148030053fd400460800089080011b0208c9004a0800fb306a0c4801e081e199000ae88006080051701363c80183367ac007601c8f001e808026d5001400804e080102b002074835e083b28500016880da08068ed000e548208032f7c002aa64910004e,
  0x2572801e85fe82805dc08003b9724810801e039304006c641dc400120dd8e800043fe970003e0a14ac007261bb50004c080068501e888800e0c66f40022080756b002ce88008068c680034080aa71002520806c0800bcb0190c880120800ae700563480188666ac000208028610041308082080368f010adc8036080001d0b9400806608090c10005648026085e92b00015880e80ea858001208009eb6cb0ac80020801ad7059510802a1c011400ee0801e17003840808c08008c307c538862e0801567009a14805c02ae6c00940800053bd69e48002692d58008269ca2c003208003054dce00806c219cf800300800581042298801808055b1017c08803a080b345001c1480305106e4001e046848000c1d4db00006080363b00d7ac80d4a05c1c003008021af00163c80ac050b2c008a3280b000240802ba5028ab8804432d9a000d2,
  0x34d0cc008e08a7b79000018824e2eb80c009a081a8090011b880720a3b74100000c802a0e4300000e08021e90b29ac809a0824b6f000510802405e2a8001e0800a9f0180b480786118d4007408027c1001b7c803a0353a00032080068300e7dc80a201ae4800180803b1b038a38801e504914002e0801ad50801908086080025f11faa4805e2830f8001208020ff000a8c80fe0806ef900a9a8814a4bb164036008001a500d40c838a0cf9a000760a37e0500000c80420802363016e30802a09ed5400663e9fd000241441f8001a080af33008fa48004080655f00bf4c803e032f5000220800257023c34800602b5c000020bd3c4003c29fd8c007808001c10089a480640214d4001208003d100cbe880022817f40024080004f08696c80ba041038004c0801a931b02108012053d3c0066b8d76000320800fa1165cec80280800805005d0c81da,
  0x244678003c0c5b4004a408199d50002d8800c0800301051f20804c04f8a8008c06bad000b2080202908a294807a087cc850000288016082402f0002dc80262f9860007c080065b005328800e166cf4002e080016108004fd00beb1000e06efe4006a54300000187a5f500006b123f40030080eb07000414802acaf4d000560d88ec000a219f30000c080109121ca08801204fe8400681ab00c001c023cf402a6080029512a5c080cc080042d00a30881500640c801c40800067d3c000804c08135fd000138801408024f50a0cc08024164d58007e0804d41000d34800491608c004e0802f4109ee68807a0801021025d2c81320800d8b0712008198024110001e0800757010264801ed39858001008001750116288078116898003c60039000440adddd7000008801c0809da900159080480800f0d015d8080440365d803820805b7900612c8068,
  0xda9220004e01e8340014024004004e02ba00003c0803199093628810610a0f40048d84584003008001372d477c805c16eac4001208c71ad000050801e566a440052027a50002a08196490004148072732b880074c07db0007608003f1a4988c802a49b9f00012db2ebc005a06a72802940800209157230864a08077f9015bec802a0631b8003614f42c002a0df4f800400c7d88003008017f300aa88806008063c501abc88066080141b10110c802c03d4a4000a080021d0f03f0801a8896f4004e26ba20000608220670002b4804210000c5030110803c080015b3d5568803c08011a51c7d20800a08c1cc001e08009a36d9e30803c08022730232f8804803efe800382eeb7800340801dd703831080685e2e6000960a2074001e282bf8003a194784007e0357a800ce080179b000fec823a,
  0x800eb700159c804208022ed001a70813a94d4bc00f608034e10781708036080eb3900112480240802441040dcc800404611c001e08002a12edc28801e08008693fc9fc805c093d3a700001c8018080a15300e14c810e08000f12dbbb8802e08008dd023a5480388705b401240bb5b4019a08000ad08001af01b771027408002cf0a2918803008001fd00706880fc080b5bb004290806201ee14002a0800059080015d133199005e080a2bb00027c807408003d714f12c809a08015290052e080ae24abb40060080044f003abc80260db898002a0802ea50201c4800408000432b27a4800e0413000028080c0b5001cb0803e05e474009a8d390000b605747c00540806b590084f480060800d21002120803c080017f00eb288070080049d01852880441c25000078082351b00019080220823a8900018c81d0389d64064c0800ef900f30c800c081543f0002f4800c080ace100831c801a63f010001266f0ec00a011b6bc0036,
  0x4ec3c000c0801e7100393c807e086587500004880020800b7b05e72c805e0b49780038080040700d0e8805e07f62c0042d15e48002608001cf06334c8004cc00fc01a0080d8a1002b54804008038dd00090c850c69502c004c08009f5a9fac4800c08004a30090fc80606f01d4003244601800100e1288001e080801d000e1c80420800679482e98803e26a794000a581c580066080070946c68c8008026b04006c08004bd0049ac80280800115080059500de6d002a3979e0003e0804e1d01ec2c80040800097022104800639d5900044082f935000068801e083a073000184802e080101f02a39080860e8a14004c1206cc000202483800b8080d9810001f8803602cebc000e0800b4714ec30812008002bd00b6308082080026b362ff4817a0813f0d000b88810e08002f98cf82c81922b2ca801fe08000a71cc71c800c0801cb50071dc802638f33800c0075a480082,
  0xc3b51802980800f43443c28800e01c06400a22267a801d408001cd021aa08018080204d0056b0800a0800b150d9f8c801a020e88009a0805c2f008f64803c67f0ec007a080b609008c38802e,
]

theorem S0 : RSFrame.seg 52999825000000 52999825998224 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100451054414111454415414515414504551451511541514414504100111504515514514504550414510114451514544050515511404414104105151554414444115510414415405515555414550555110554514555415555510554555515554554554555515555554555555515555114514555555555514554555555555555555454415555555555555555555515555555554555550555555555555555555555555515554555555555555555555555454555555551555555555555555554555555555555555515555555555555555555555555555555555555555555555555555555555554555555555555555555555555555155555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999824991808 0x0 D0 7558 = true := by decide +kernel

theorem F : RSFrame.finOK 52999825000000 52999826000000 52999825998224 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100451054414111454415414515414504551451511541514414504100111504515514514504550414510114451514544050515511404414104105151554414444115510414415405515555414550555110554514555415555510554555515554554554555515555554555555515555114514555555555514554555555555555555454415555555555555555555515555555554555550555555555555555555555555515554555555555555555555555454555555551555555555555555554555555555555555515555555555555555555555555555555555555555555555555555555555554555555555555555555555555555155555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999825 * 1000000 ≤ n → n < 52999826 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999825000000 52999824991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999825 <= b) (hhi : b < 52999826) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999825 52999826 RSData.cov b hb hlo hhi
