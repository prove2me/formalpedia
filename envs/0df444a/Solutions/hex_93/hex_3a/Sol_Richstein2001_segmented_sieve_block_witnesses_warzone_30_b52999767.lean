-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999767
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:52:16.122733+00:00
-- url     : https://prove2.me/submissions/6a2f7c0a-c816-4197-a901-ad036d4e0343

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999767. Every even n in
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
  0x13612c0036080300d000ac080040801d090067f8803c0a6ec000180800a63bde910802601d4d4002a0582b001c00800139072ab081040482380078736bf800220319a400ea0883c3f000060805c331eb80004080036d01b5a080425454fc0012037f98001808002594eaa58800c0800be900bf70803201fb8c003c3079f400300800a851719dc800a080188f0019e08092080c9c027c0452840114080017500aab482ce080009708001bb06ac8103600801ec10a23c0802a08000970800239031d7d00b41c51a4002408033cb0112ec8002804458000c0802ce9000520801e020b940012080121d0662c08006200b4c0018257ffc000c08047cb0028f4801e08048e50461f0800abbfadc001e0800557004e60802608002931aed24801e949c4800be14190c0002080b07b004f788022104f4c000e8fbaa8007608009353d0914801201cff81638,
  0x80232f0041948030a61a6c01e808114dd00492480c0d0a084000c13f97c004608255050008d0806008013670af1d0802a3bcf04003c0805ad300a35c808608000b508001cd02931900423b1e9c01d81d27640290083bbbb00011c8064ac43dc00540d09d400600801025000fe4801431aadc00060800d1f00dfa08012080089b01c474802810d304002a0804d510004c880600800dd5003a98839230bb4c01960802905016878800e0b6a04000608006854b302080be087036700003c803608015910209e880620807a9f000a348042080061718c3d0803608d7cc008a083326f000050819c0800d0f34d628803c5ff1c000263ed4c4004e0804fbb0050f8802499bad0005e08000250e2f5c808c5012bc009a08001bbbe9638800c080e3e10069308030080071f007b90804ea0eb640068a77b5c00a60800cf700aa2884ee020c8c000c3bfa7c0060033d9c003c,
  0x18dd0801b4080004305d570802608059170040dc812c0c568ad00000480c40225cc009208005d10fa820817e0800071080020b07299d0026083eddf000398806408000257e2610805a0ec96400300ad2c0300000c803813b6dc0012080a7570012f880b429f74000467358f400d808009a96237cc812e0802141130d08816c08002650721b080264b3b6c00100c8124002a08015c5021750801209560fb00000c80180809bf9001d64809e5e268000181000049d12cf08300080002f06529080102d2550001a29a6d4006c080023b05bdb48076081ed31001338800c027ae000bc04fb2800a20822a750012f481ba03f5d0004407d51801b013aaf80004ab7b00000643c71c0072080ba6500aef080a20800139233afc80e6302500003a08003d70055a4804805f3ac006c0806f8f00026481280801021007a9c80a8226814003a02ab7000080800241007900805e,
  0x8002cf09d6f88012b01594006e1b03c8001208044ad02faf4807c16484400d20802c23008898801a09145b700001c801e080348b004978809c052870026a26afec0114080014b2473ac8154080077300b9ac80ce066f5000240800223038518800411d4e0001e08a38e300002480421b972000360800c830098f48026080132d003f28800a080138b000dbc801e08003ad40b678807e0f4f14005a08000bf080059f02e2d901d60802bfd009dfc81868c6c500118073380001e0878d19000144802406120c0024080048b17d39c8032080002b0800083061c11401e080387d0034e4803c2ad7440082080110b11b45880c8073bb800d2080bfe3002b3481da08130af0004f080e2080092f42840c80a403a9f400820829e330007e080800814a950012a080101c1b80005008099290009a0807c080031d00be98803c08001f744dff080200800c2f002db08054020ac8011e0800823001fec8024080235302e4648176,
  0x800581005994801408022b7026f9c80340806ac9003084801e0800dc900ce40803255b11c000408002b30065c4807408d07d100001480e8085ae2d0002f4809c7c2c54008c08002f50800443009b45000a084339d0000488162129fb403140800cf104be7480be7d95b000020815da900298c80882107bc003e0805c0001816817000a00802e0d000b70800e0274b400400830dd90000548014538cf4026e08252a7000450806203905c004e080ac4f0070d080580800065080031d1082a100d801f6500008c336e00024a7f5180016080399103447c808602f060001c06afc80042bf5254002a08004cf0e3850801208001f707cc8c808408003297a5cec81a623b08802dc08000ad06e3e0800a080041900897c81622b5a380084080009d01eb40800e08005c9c3f73480ae0804ac5000fe8802405f38000cc0aa353300000881aa04d8f401ae0800043080006563a1b9000608139f100012c802a,
  0x8394d9000470801001bcf00020084ae13000190804e40e20c002203af50001a0949d2f000034806608029d701d8308030196a5003180593800190080016f0475e08212080207d001144801c0800bdd4602cc8024123bc4002401c9bc000c080a0ab00395480020800fa70021088022080570700762c8156080109d0056b8802a0800713003744822e080014b080019109ea490002081dc4b00064c80640800d03001404805608243a30007c0801e08014b7000eb4809c0800dfd04be54800409641a700002480681ad28c000c08005cb02864c8022261408001a080ecc900027481721000359156180804208000e3080018d01091500300b01cc001406e60c01ce9cd26802a6080fcb50003bc80e20801ad501102880ba0804bdd003a5c80320df07002a6080521f000cac8028080011b0d017c80680f5e0c001c0246e4001208ea4ab000048804823d7c8000e08018fd0830b4803c02a964005e086838001e,
  0x81eb80026080032918471480342ba48400140c6244001e10bf40002e0800f4d002fc48066081e8330009d8800c51d08000080800b9b0cd910800416903800ba08153e3002f94801424c0ac008a559a480060080d84d00545880cc028ee0004045a020004408017cb00246880040800ad9131df08060080062b0219308050080035b028e1080c008001a317f950808282dc94002a145c98008a9c8004000c442e8402c0080164f00197c800c06dc54039ab5f02000242a166800183a43e8008a05805c00080800833075964803c08001cd008ecc80962af3e0002811b71000021d68340046492f000054082d341000288806208004ff23177c807804510401aa0801231250ff08004080009d08006d901fcc900260801b47090fc48022080b28b0003a88006080095f0167c48048080130701d49c804429507c00280809b9f002ea4807a,
  0x80be75001100803ad49d9c0014080830b002a44808202b7a0003c334c08003210609401c208001cf00af0084da041444010208d74800120448e4001617f4a8001808036e9009be880300802c410951d8805c080184d01319080d618a4dc005a080028101da30800c0817b310007f8808403bdf0008c08011590048c880a208303c00240830ffb0001048040066f540018048f3c0090080183b0642cc8014080bd35003c2c810c080019900954c802a081268b002d48802a080032918840c803008000d3027e4c8014063374003a08139d5002418809e14c76402140803c1103d3ec832c080467b0003ec80ee080049d00924080140800f950129588148080307900583880cc0802f270005d080bc0822c370000c8800c0827adb0000e080280f6c300044080254b00147880c6026b040004205ca400420dd4900020080051b137630800a4df1fc004e080042742cd808054,
  0x8000e508001990168cd001e080082704c890828a1c183c015408057a10105b48162080042d012c9080140807c49000da88036083621b000484800c07f4b4007208119990001a0801647f7fc000208084f1004f308028032160005a080468b008544803852faa400481c74c400760801b250d3ec0805c080285b00b3d880300801ea1006308806a080396b000c54821c082414300024c80740803ff1011594800a08009430268e080120829813000324803808021850d654480ae084845b0000d08202080025701fbcc8386080fb1b0006a08220466920003e08001b700b98c8012081afc5000a40800c0a51b800301e8f38000433b34000120330cc002c2c1a24007c08001f301a934804846a76c000e78d1e0003c080085f001e58804c08007270c4590801e0380f4001e773148008c10dd80000458d5c80012080016112ef64808043588c000a080011ba574408008096d0350000108018,
  0x507ec000b2080015d08001f3014c7d011a318ca80018079368014c2301e0035e0838c2700005480bc06bbac000a217c08000e08111730011fc802e0a37a00134082598d000808803649ce1400d2bd4f58002808008cb004f9880240811bfd0015f080142ea04800600802b4b0071f880540804d1b00070080108c71e0001a0800c1117f0d48058080142f009624800e058e20007608023c5056c34801808324850008048062080d43b0004008078173a10038e09d7ac0288a61d3c0032080980000408051110016688050081693f000d28801c080017b15bca0802a08196210002648032027668000a0fa944009e0800a610161688016083281f000054803808002a1046fdc800c39410c009c266924000a080080f3cc7f882760407dc00b60a9240004e0a0d9c002a026a70003025fb50008e080079d005424804e080b5e70022088006,
  0x801b83002f70807e0df02c002c40c0ac002a080963d00c33880241a97800028086198d0000f080da08001a3021d9480400803dc100660c862c0800d692c75b4804807ce6400040801d750102b4803830dfdc001c66a4c400780801091002fc4800c08963ad0000848006027ab0001e080096b01b6fc808c081f675000b2c801808210730000c480f408e2a9900002481920387c00050080035501fea0802a0801d21000a24804c0801b4700360c81320ae2d000260800ed1001364803002d604000c08341c90001b4806c2c6fb40046487f38008418c7e0001e02007c00260800b65170908828e0807dbd00198480f4080428503d47c816a39ecc0000446189800500826cef0000b88010107e08000c112b6000021acdd4006c08002812e5a348076364bd80008080079f00cba8805a080fc0100562480b4101c3c007c0809539000dec80c06466ec019a,
  0x80016f080033d018a99042e06fee40024082a8c90001f4801c48d47c005c0851740036080015b2b0b6880060800eef01d3e48030080075100405480286228cc006002e08c0036088373700006080780801ef700fbd0803608012b3019a94805c3f78940018a2422c003c0832bcd0000bc80180800f4d04bc8c80605f42bc00ca0800061080008904056101340800c893e0ca880c008048a100da4880dc080006b08002dd11e2c100802cd0400016080004f161bec803619b1c8000e080a0bd00025c8010bb6cd4006808029bf001f84803608024dd00d2b08016088bf5d00006c8252080080510dca08398080cd9f000a30813c08044090121c8800843554800280802d890004f88014071cb00034080c4c9001ae8804a0802acd00928c8016111a98004a607894003a080021d9747008014571cd8007608038cf019c44811a0800fad0cb1a880440801609069eb0805408098090080c8804e538ba400700800445027804804e,
  0x80095969a89c80202643dc003c08303c100060480a8030f04000607fee80036086671300007c803408018670c3bf480140808329000cbc80dc0cc45c0012080008304f320800cd92588005c080276d00065081c8081d93f00040081c8080044500ef50809a02037c005408002331ef87c8030d7ab7c000e08004076837c8800a080260b0c13d48018360084005a081341d0011a0807a0bef6400042a3354005058d8dc00226a68c000988cd07001ba08010af00e3ac82063f1d3001f80944071000020802e082eee50003fc8054648fcc004418e44c0060139754000c080075500dffc800a080022d080082100a93900a289a654009801d76401da2a2e0000160829bc90006cc80721a5cb000123dfcbc0066080348b005400801804ce900020080001f080050b07ae91001805b820004c0801279005e3880de860124013e04a0100144,
  0x80042502c604800808839d50000f480240f86440006362b2800040432f00048024360000857335000e8100000dcb6880806e0bfd4c00dc093b2b900003c801207fcc800aa0807e6b00532480a609f5bb1000018802408008cb05172080320801e3d0ad50c80548d799c002201cbf00014084521b0000e88060108208003a0bf4cc0438080c41f0005ac8044057a94006c09f51400ca01c6b0001808002f92d1b608080028120003c057bd8001c080064d00285080980802c090023c0801cbdc1f80002080048b1a30bc80701179b4006e1f307800720801a3f001b4c80180800de75f7eb48064080373f01eabc80080f5e24004603c69000200803a870059f080ac0800061080026b070cc900b44219b000a808002410a620080ce6491e4013005370c03c20800f6b004a8080120811a1f000f1c804e0800a6f003340800a06abe40030,
  0x1f83000240805fcf004548802408000ef211ec0803609c834900000c803208002330379f0800608000d3080044f02b96d012a080006d0adeb080c008003f1019f508144081a6090000a88014bdd7e000222b176c00060a74f000ce1759e40064080673f0007bc80260349a0008218b39400900802ccf079b0c803209fb38007e08072950041bc800c96afb4059408015c5001eec80d80801b31000fac807c4f970400c208007d302b730802a080027700ba448058080358f003dbc803e3b6350004685559400086a0dbc000a0a11c00030080007f08001b12bb42100181c4a900012080058f831d448014492434001c04a0c400680806e9500937c800608001910228d08082081f6ff0001a4800203701800b208002690c27cc80140a2db4009a08000e58a547880c663d50c0242080927100e3f880d60819cff0002f482060800aab008a4081d808001a30787b0801423f1580046,
  0x1a28000389b7850002208000a70881048008092704002418d66c00520800137011670802c08005ab2798d8800677545c003c080074b72ca54803006530c00160803ae50044e8800e08001b10532c48030137c5400063621e00046081e4130001ec80a2683c1002300d025000660800955028b3481020cfb2001305d2b80006e094fcc0006128a6800040800d4f0039908008a4c98000ba1905a400a2044ae800a845b5a803a821c3380022080010f0189cc805c08000c504f3948070760314001e02577000300804ce1002fd0801e0800251052044800e084d1a30000b880760809da5003f6c801e3f1e30003e08007e1257854804208216b3000730826a04ccc402aa0800139055848802608002bd1b235c80180eb13c001608005930d9b6080605627a000300801f9900324080540801723010638800c08002839703808018,
  0x80474b014a18804408024b5018ec080b40a2008000a112e0c004a082e20b0000b0801e0711440064a9929c00540cec7c002007e3c4006c08000b518370c80c0431c8c0126061fa000300801a871838c080a83c0230001c080163d003dc880660800053080028304b30d00d257b688003008019970020b880482eeca800201ff9e80688080022d006b288012080246b0627fc80061b2d1800786dac58008c0865a4d00007080100800371058d10801a080003b08001510c22cd00360803e650018d0801c0806ef900b8f88030a7ef68000c0353a000080ee430000a8738f4003c080089b004d94802c0802f4b0335b4801c1259f4001e03b6e8003e08015bb00dd6c8006080059507693080b834aa00001a08025bd000794826e080017b00e2b082f408296b9000678807209cea6100000c805a08006f70072f08038080055d0c050081e4065f2802d6b6f7b40006,
  0x61c4d00026062ad4001e080019100efd8812a08056ad00bcdc80325fa5900034080006108000b502f50900d40802ee702e580803c020d68008a28bb44021008009a903a5648360038c2c03360864c430001a8800a324b7c00ae08007bb3ae318805c08000c7134980c00c080c547000178802e08013430010bc801e0e0610000c086538001808013930ef1a880540800709b381a080742d46e8001c0802ba30b37c080308d9d20002a01a46c000c46082400060a75f80032118064004e080ce7b005c78800408003d72a7c2080260803a270004c4800408000e5080041b02b95d001a080063d87d138800a1c875c000208007c300afc080461b9bac001208e8f0000c081b331000b2880840800aab0015f0804e08081a7007bb480261f1c380030080700f004f1881f6080051707496483f608050e3003150811402e068014408009ad6367208056081ac5f000104800c08010f341f0e4800a,
  0x76a62c00060656a8002a0801e8900955c8052080024b0a8330801879ef60005470e828001a6efa940034080001f080002f120535001208018670229c880485f1d38000252c19c003a080009d0357f0800e0740fc0018080177b02699c801608083b9001ba8808a080030513092c8084080017508001910119050078d08dec000e0841adf0004908010100770004e01f074004808005bf00288c80c208018d9000c408046080307908d12c8276094c3802de841984006608001190e5c408084660778004e3e52ec00ae08504000b408022e1004be88006080013708573c807c08007b552f2cc80240800d01161fac809e172d500160080006d041af08036080074b01c1ac80182fb614002a0800d69005fa0801408032e9000898804801dbb8000a08009f7003a2c800808038a7025e048054080430700253c802e0801c4b07e540803c080316d00e17880500800463026e588064080061f079c208048,
  0x815e9f00120480880805a1f02a09c800e08006850088d08042080139d0085e4806a33bb08000802f63802be01df1401b6080151106056081720808c27001c14809e0800e8f00dc00809a08164a1000dec803008085cd00168c801282c78800180800617004188800603ab24008c6e7224007c08007bb06bbec801e08000c10978c080060800515005514806208001a5048e3080100801b9101779080360a540ad00000c801808045f500678c80787d1024001408020ef03ed2c806c08010a5020ecc801c405e0401f4080015b08007eb00c2bd001e080149900d1c880520801c730065f480020801c1919264083720803bcb0135dc804c0e2f2c002a087c919000030804e0f2184001208000590ae690805408032cb001698802477e14000062dfef40092080a5df0018b082d40802b2703dcc8814608000bf18ceb4801808250090000ec8022081abeb0001c8802a0800185017dcc803008596d50001bc8056080340f013fb880582655d80002,
  0x8002a15e1c588002081681300064c802a085bb4f00010080220810ad700060c800667dd30002c080298300074880cc28dcc00232083cad500039c801203a6c800300371b800483d4aa8001408001eb085ea08006083a00300014c806a1254c0000e1f0ef400104abe6c007e0800af1333948807a080c6f100019c8010080010f12a404808c0802ec3002b7c80dc0804a450236ac80200df2dc00521137c000c6081f9a3000bf4801408024dd006d9c801e0800313dd7070801e2c7dc4001202371003e489c6f8013208010930285148028033a2c003208018eb044a708096078adc0040080402501e7ec805a08066b90067508018080015d32a480805608002ab00c22c80220803d8500a8f0802a0805a9500092480f00801d99000fb480542017bc005402bca400d4080338300143c801e08000d30b0158800a080976f00846c800c08043a9041cac801e2d5c400092080b32d0002748180,
  0x80253c007878be14004e0afdb80036080067f01209c80420800059080062f02b30900c808484c1000248809a0c5e8c03000879f0300012c802008027ef0e00a4804c08ab6400560800095037510800a080143b2a0414809608342e90000908038080006108000b3098621001c0804603018258803c080376107ee10803c0801843007d588038021ba8005e085f74008c21068c01420802be70546f080d40812a9900198880c604162c012c3284e400042a01bc00622c65e8000a0b6dfc000c6f4704001e080671f00801080080801eef001b20800a617e14001208000ad2dbec880305a4de8002a0801ff3005f64803e080cac30001e88006082274100007c809a0d3cf8022408005bfb14270828e12d6cc009c028d0c0246080881900e5d08064080bae3002568804202d9cc000e0807a59000518800a029634004e047928000e08009250a0724809a080022d3043388048,
  0x8083cb000c0880041063b0000e08001a303d13c802a080095900ad2080780801867003110801c0896f1d00001883a4081afe3001a9081f60803c6500084c812e01b268005407dc00002a65d5740052087738002402d540001a0801f4b0518fc80120800287040e088082064e840012080031d004ec08018080127344eb308086112d3c0040080468d00171c80aa08002bd10f01080d8080004903478082b803e1b000540804c4b0004b88034080001d140a0080122d5fc40036029970006201bdb4000a080002f052e18800205b354047408007bb02f91481ea080095f2227f8800804a128003ac28dc4000608033ad0009a88018b6e3f800546dc6500024113e6800420a6751b00000c804a08df6ff000010800a08002b3006f8480500ebdb4007805d7c40066080a72d0064a0809608b4c4d000014814a273620000a6e742c001e01e4b0001e,
  0x8a6a4002e1981b001384149000048080015b03c5d08006192c9c003e0803f7d001078800608000c108001b71325b5018a1c0ed8045e08005c90bf11c81bc084b0890000a4801208006650373308034080033b270af8802607af9c002a0a4068009a080e22b000e04802a185e20002c55a2b80042031ccc006401ebf4002c07d3cc006a0800dd3005cd08066080d8bf000b34804e0805815002328804e082c70d00027c80020ff1b800b401cca0003a080019102d984806001f9d400a4080564d000e8c802236c4e00060080359b001b6080c01dfe20003e19b26c006a080184d03e970834e070d9401f208004bd28edb08138080019100f360800801d2f0000c0824b8d000098801c080250100ea008014be6c5800e808f780700004880c8084c1a10001888006080018d01219c8034083772700011480aa0801a2f0158f080103db9f0003e118dd4001e,
  0x801c8b02cb8c80621431e0004c080026b023178800604d81400c608001bb08003df0378f1001e080574701946480b6080095f0c294882b20477d4000a1d21d000361a46fc0054c3c26401280802c87059884811e0804bcb0011d081b215d15c00cc52e62c001608019990009d8800e83f5e4002e60d47000300800d3d77a4b08002082090f00010480f4646e84006801e6ec00c40800ed51f4274800608701270001e0804808018d10156f0805001c150000c05114800460e4c2400c6080178d129f008030080028108c820839808004c100aeb080d201c2640418080094315c144806842e9d4000c0bb5e19000004807218f2f00028080048b009a80801e8eae14007e5d9138000803a6b8002a022804008a0801f7b00179080600800b51009c70808e080009574052c80660805d19021888801208081df0003fc803608e72ff000018808a09e364005c,
  0x6887d40022428f28000808046430010b8818618688400c608100c3004af0830c02c1e8007cd2d680014602d764004008003d100cbf480240805261002874801a081898500021880283a882800540984000042080a3c70001ec8026081ba010000b08016080c4cf00039c802c2b570c002e1115d0002639140c0124080102b0041f4802620ed300046080018d1ff254800608000b3080017b0f6439001e0800d3f0b5074801ea2a1a0010e08c7cc0072080fcb500036080069d9044001a08002591793e080963c699400462a33a8008608ee1c0084037294048028bb8400100805db90067bc803e0801475001dd88022080006506e66480a80803533016cbc801a2dab500054651ce801ea87696c000c029a9c00440286c40010080909d0003cc805608045f5004868811440f2e000720803a310004e4801c080336703fa8c8030,
  0x589e80000408d60bb0000188066080833f0073148008100d54003c4f4dec00a0073b0c016475d48c010c07424400384c30b400400802add029b5c8014059f8c006c0d6c04005a0814363001ae0804604f4ac00360805707021a6880780800c410171488014080914f003c108088080005308003d1115441008c98e3d80046060b1c00b408000df0121748032100035500b3b0802207538405e215a7e80014027ce0001608024dd027a1480080558d400120808e8d00b140806005a38000040835cc9000318802401ccb0006208073610039a4803c33284c00d29072b000600f391000f617782c00a00695c400560822f090000c8809403a950003e02a38c00166c7db8008465f820003808024670500f08084441bd8004e08010bb38345c800a08000430800095264fa9002608008330ebf34800a0800d0f3a8d98806e,
  0x625ab80036080254b0007d48024bf1da40024097d9d300000c800608002f55a726080445e1e4800aca995c0005a3e270400020801da501c0a880d80800a67004a18805205067c00143a3d9c001c4b65ac002a0800aab01c9808012080d3870019ec800608007cdc7a310806e082247b00025c800a0811b150002a0803608055d9018e4c814408016eb2aef348152080122b008138803c0801ec5000eb081480800e5711844081dc0a687d100000880100800d035acfa8801408018c11151c0805e17c16c00080981f4003a08008ef0fd980803c19255800663c776400f204ae78025e08001b1036614801e1fbee0000407b1f8000613fa4c000c0801dd70037bc80aa08000e37feda0812a0bdbdc0002080136d012d78800608003cb0084ec80220806e450006a88050029368000608062dd00041c805e0803145000e7081b608002f91c9f44811a080025118f990844c080059f0e9cd8800c,
  0x3113c02262890380008030358002a0bdc2c0018d7336c007c443afc00ae080061107263080060ad568900000c80743f2bdc00580804a8100041480300800455286e3c804e0801f39052b908068042520000a080023306b87480241ec54c001e080150534033880d208005a72d54548036080b91d000f18807a08001510cfa5482e2080c0130011008066954a6400182de0e4000a080002908005171494f10018080138100cb408092d4fda400460803fdd042ab0802a0808fb900aa64803e2774c0000a037914000c0800647106be480600c894c0018047d0c000616e5b800a808008ad3d83188194086141500026080e45da4a8028e08029ed0043f482eecc7b2000b8077fd0005411f1d80030466428001e080067f136e9c80189098ac001a080363b0481e88064080002f059100802a080d51f0001bc802a615b88000808016e10064a88010,
  0x847e6d0003dc801e031c8800280801279016ab8806801b90800820985a4006827d49c005808016d906c17480660800295cdd988849a01a2ac001208540000048b1bf8003229bfc40042066830005a08369df000044802208000b508001250654d90002173ec4002808001eb08001f30bda15009e134008023a0805395001484801c0800985164e8c8032080015d01b4b8806c0e98a00040080067f011220804803693001280b504000220237240054124bb4004206fff000720fd1ac000e0800607064130827c08077a700342881a42730b000d608001c91ffd0480c8082f5070000ac800c0eddac000a080118d011d1880060802e97002b5c80c008002a543eda480d2236238003c0d2480002a20103c005408445c000c70e5f4002aae93d801c44948d0002e160bfc003e046c8802040800709009df08156,
  0x21c30009c08000f1037c0882fc032180000605fa8c003c0ebec4003c0262dc003c0801d090dc3ac8054080a10b000c8c80360854bb10000b8803408614110000f080321296d400520804ec1000678801e080411101d79c806e0a7250f000010803a0496ec0008082d5e70004b48028082dc1f00008480560830d1f000310805e15be8c0158080026b00790c828c1e69fc02c0083f0530006148016080b867003fc0803076596000180f9690001e08003a9181efc80061b7698000e098e4c000a0804b31006c7880080b885800722d056c001c02715c003e0805a9d007610801e021c0400240bf4dc008a080059308006d90055b901b00800047080047f0a5899002a08008830206b4800ab725b0002408023830fc348800608474fd0001448068128d14013c0331140054080040900849c84080800e17006c0c80080800d8d10e1fc800608007378510c0800441bb48001a,
  0x8307250000748016080c3ef0001f8809c080028304eb10808c0800679048ff8804008001eb02f83880262348a40016290be000420807bd3001a048018c211740018047304003ca11edc007a0871d0700005081d80801ac9139620809e0e306c000c158a94000c083856f0004fc80100800be903a23c80aacc2180002808000613da6d080b40800185018a38800ca29330009e083c4210002bc809a08006a1211440826a080457f02697c8182179fd802e001d9b80014071080000409bd18000208009055b142c803c5b7c14005e083d7a10000c0804a080d8f500417480f417f8bc003e030248004e1b2cb400580800fd110e8348012359e38001a19cb2c001e08115010004b8802408002a108003f5007ee100969254b4003a0805071015480835408010c101e4388050075058001c080014b01da008054d4b03801ce02199c00e00812adb000ac480a6,
  0x808bdb000e70802001ff10001c080076d001f08802402b0b00054080025f0c1998802a10581c004e08006f70692b8800c08689d7000060801804a9100042080b6290027e480120800493020b08841608041f3000394808408003a90664f4808e080b79500847880ec0da86000648ff9b800540833ebd0005d0800c080e57500079880380f818800b4d2dac0008a01b5b400060835e8700016080464b23f400360f505800020801d410053fc802a080151700683080e208014e30021e48014047f5c012408ae1c007a02427801aa08001af09b684802e025de800f0084c0ed000108801808001df009f78801e055b6c00600800a8501b9fc800e0801c1300da50801e0463b4006a08000f1072cc0801e028b3c001a0572b0004e70c8dc005ab3af8004f2092d817000034803a3622f800260800aab00a154806c08155c00160801fbb0278588002,
  0x80314b000774800608926e7000030800638ca240018080169f011b14800e08044a1010448808808001f304d868800c0801087019d70800e080254b003fc4807608136bd000648806c083a8070004b0804e080035f1ffe8480420dccb00018080142f007b00801806be50002a0808f4b009834803c08000e9080011b0af4950162935340010808026350150f08042025cbc02ac0820593000f2480983699c4000404911c0002080d1950001b8802a07e91c0058080f77900012c802a0800239027cc080080243b000300803481049510806008001eb067b50808a0803979000a7c80100800aed0896648110080549d00a334811a49f208017408004451a60e081bc0835cfb0005d88046080187d00261c81580803d6f04df5c8078080bab500020c801e201040002894fcb000600802d89004e3080d258e8f4001805bf5c001203a45800363998f4002cba51dc020a0290e000be0800a63022254802a,
  0x255f000420910cb700003c80020800923250e58800a062a9c0084ca410c006c08067370002dc8008080133700170c810c53f07c00aa080ecd700153881bc081509b0004c082b80806343012d30801681df44002a0800059080015d06ea910066080018d07e7bc801aa97770001608002c51333ec8048025d9401640835ac70003ac81cc080b7d300648c80200fa7ec00a20806869007150805808005db020400808a08000f114d78c80120b5308002a13d6340032080011908002c50115d10018027e6000b208004ff63a94480780d20fc003008001b71c56248008080812f0024dc800a027f48001405b9600028021e1000f204054c017408295b700007c815c058f34000a0833c710006188012080310307695c803c083c36d0004448006bca9f0001208044c9004c148020078e840042020648001e023d5c037808033f101224480220800071187ae8800227292c001c,
  0x81399f0007ac80a605ad98001e0cc36c001208000bf080017f0337c90032069134005e156168002616509401f6080aa4700252082f43da9b800a4080a5c5002d1080460800bb707923c8030054e34000e0813c69000518801c048e1000d20800aab0017dc80121a092800300800199080038b020bc900380804c8d00b7c88010082a815000078803e08064090003ec801e2350c0000608011ab001d8c802abd59200018a01dd000540803bb700f6f8801801a0d800ca159264001a080085d0c28d080c0aaf45001740b48c95000008802811e128010403709000c6080118300847c8070b4e9f400800800e2705455c81b6080314502a0f8806406eaf000180a3800006c08001a5019bd8801e0803fd3010a1c809e08005ab183350826e085821100015c803c08008153cf93c805a0801d41004608803e2635c4001e08003dfa976f080189bb1c0007808122d10001708010,
  0x806d31003f7c8018080a2d1006214805808000a701e8ac80020801d99003fb8801c020760003c0800ae700502880f0080236b0007f880c0b470c8001a0538640070080032b05dcb4807203cc90005037e310001e08009ad0026a4804e2a1c58006c05f3c000ac080098908b9f8800c0800a6f0e2ad080260800089080010f09c2e50012080307d0326e0800c031f280124080006708000df02e981012802a8f0004008006f1003ff080080801c4b0255e0814a080183501a86c85760804f81001360804e08025430abac4800a01d4900018080014b013140801e3f3ce400560408b8001e08010b12dfcc4800a02d31800662377ec003c080013d080023301a3c50012071fa0002a08011690434f4804e0872f77000030802a144e34004e0ef1c00090080195b029520801a081886b0005cc80d208002b3008b5881ea080713300024c8020085d67d0001f480780800cf14950ac800c12a984003a1019b8004a,
  0x659964000618367800f81d190801fc077e20000208002877dde7480700800257b99814805a0aea0801040815f3d000100822001df4002cc9ca138000a038754002c08008f50d3e048018080187f0056ec802869df44001e080000399c600c00c080e23d002ad88038082650f000208802a08059b1003f4c804604ccc80026080025f29066c801c92a654009609282df00004880c807142801f001cf68001a022cf4003c37d264012467bdd4007e5d98e8032429f64000020800949d340ec807e08005290105408012ce78bc001601a4f00032c379f4003095a334000c09fe0d9000014802a0842467000340801008039e5012ea08014277ef800b805284800300a1478003208057a1002a94807808008db001ff4803c045074005e29a7e00344210f98000c3f8f8000303d14e00012,
  0x43c7c0004132c6c006c4a8134002604c690019008012d1003870800c08064010083b8801208016eb00d074802c0805dd30132ec80fa080028703235886740801d7d0d3b408064102738002c6ddce000061621fc003608203cf0006e8801008010390010c880b00801fe70089f8800c0a89b0004e7acf24002808001af035fac800e32d7a8003ab9bf440002281ad0001243e794001c0ffbf4002a0c186000080864ff100005080a008000136bad508048025b00000c0a855800f8024d18003a021804004e0804b6500112880a40b7e60017a81b1a4039610e980000a0eb674000608001b70b826080866e6a4400340804e8b018f2480620800905231d2882048471e0001c08002f50437b880080806ee3009448801e089e13500008c807c214a04009c0803d33000b7c801e2bd130000e048fa40040,
  0x4df97400160806521019d28807e0800445401d0c805a080058f0106f8810e1d129403920802d1d000a88812a631b9c013408005652d65a4803c08020e300152c803a080006708000890912010032020dc40028b181fc020c0c734dd000004805202bdd0008a01a994001a080085d040eb8803683c3fc008208000e301b70880026f79dc004e0804d8d025438801c100000d080003b38c701002608007db09ff5c80340c0594060e08003cb109690803a04ff5c002c12c964001208002590ab7c08066086b9c00584910c400720802dc506ea60807203e6040018080d99f000e1c802a08055c90159d88026080c9b500448c8024080204704660c802873fb24010808141f500063c81e208074390030408022230cf400140835ebd0001848018080167500282480100859b9f00009c800c080290303e094802c0802f51065a74805e0801b55000b88801e083877d000054801a080ada50001e880120800c895a4fb48024,
  0x80d6c7000274805a07bbf8003c0800449033bc0802e080078b075114801e10c0c8000608013d900182480a80803235000d2c805a031d8800a406f890002a0800a7bb9175480960801b0513d0908004d161d80050080dc7b001ef880aeab78dc001608002573f9ea08012080015b20bfec802a08002ab5c2248801a0800e7d01dccc80be8a4008008406e67001c4085970500029880124ca05c0094080005308001f707d335006e08001851219c08492080163d001c3480fc08011d70b4ff4800ca4c8fc0064173b14003208000590358a0800408088670001c880846fe370002a08002f911f13c801208001a32e55b880260286dc000a08119e100022880cc6344a000386944b0002208017e10021548024080112d0012b4805a024750003621ca44003002f90400020806efb002b608016090369d000024803c0800b9902211c80180800257018a5c802a0801afb0050288044080204d008dd08036,
  0x86c227000028806408ee90000e01a8e400301a761c00280a9d5ed00000c80240801d69045c0c80248c2284003035349c005c0b274400280800fe900489c801e08015c10097b080782b3620024c08380cf00019885ca08001cd03ff9c8096080003b08000b50545e900140800abd6b6ce0804e090a3a700001c800a0a077000120800d810f4f7480022a8cc8004e08009ad01994c800a0ad2c800080407d8002a06cee40138074d34000c08006bb003dc48036054e0000180800dd3005990808e0803745026de480060800c91291eb8802c18b390005a083fc8300007c801008005950104dc800c081507f0000e480240d00a400140800ce304c31c801e8f387800187e0a8800a80803f590094e88040080570b01c2a8801a07975c03eaa8bcb00490269a3000360fd74c001a0809f3b0007d080286095a00002097b8c001035b37400c8,
  0x86fb570001f8800208060cd0018ec8016080004908001510af1e900300802a01000ca880200800b470017a880160e744400900800ac10066cc800e0802b130319d0814203380400f8094a7f100001c8046085e2cd000150802608006070050b48034056c940030081fd3b0000b480120802bcd013ea880240800f0b018390802c04b088028c08000ad08002870709e101b0825cc000020800199013a5c80245b246c00340801ad7062634800808005d5030854801c45a464000298b840009408000c70800455014cb90014664ab0008208005a702abc4805c0ae754006404806c003008010f147dedc801a0806d2500117882ca08010af0037348570080e66f00175c80660800bb9006508801c08000432d096080360800e8f04ffbc803008f328f000024800203955000100800071083a908036732a740044081095d004c248030419e84004608045a3009150806c08002cf040d28801e752304002c0840145000094801003eff400b6,
  0x479d0c013408001f72baaec81081263d4005808048470225248002022840002e258e7c0038204e440118051c9c00a808005cb00b94c800208f27b300001080120800b993da1f48034080ccd1000624804e08003a930c588805a70a034008a0800295044700800e080049303f07c80100801bd10022ec80480326dc01a6080582d01020880600803c85000e3881bc080dcb50001d0819808003730a1c8082d00800d851685e08060080b69b0030a0802e0803929000c54809008005d5016ac48020080c3710003d481980806bbf000fc480ac080013974b29c800c09636c000c2cea1c0054080684b0133a480360652f8002a080094d001944800602b27800200c41c8002408207950002b080e8396de0012014cd60003e08005fb0051f4805444059c01c80826b49000064809a080007f0971b881b208037df000844822cb63e140080080854f001ba48088080425b000444805008ac740082,
  0x801a3501d034804208005d5033720802c23ad78007e08005cb01de8480120801d35067148804008002c5062a788006080395b02e65c803808003fb073c4c806008002ab0128cc803408008f9001a6480020fb20000a608003a900c1d48002021a900010081e07f000ed0803c08011d103cc48802a08ce49d00003c800808000bf080024b04138d000a0801c27027c60801e081ccdb00018c801e08687e30000a880c2085a1b700004c812c0817a8b0000bc82a655fa00005808310e1000150801827ada0003c08001c90800509008149000c0807633001290809c03793800300347280020035f4800fc2d5740037645da7c000c080005908004a3067ee5001e080001d2104808044690a18003c83398000481044b0001608caddb0000248006080009708006a30258a9002a08007d305f49c8008127454002e081213f0007c880240801ad50301b0810e0802e5b00120c800e738ab8001008005cf0040388120080191b024e88801e080010108001cd015d2d0138,
  0x80143b011430803808002090145a081c62e4fc400e071fe6400de083e9a700020881542071500084119e38001a827cb4001608002ab0136c8804e0d90d400780802acd064bb4803e080022d0134c08004080526100238880180813919001bd8803e7ba69c003a08001fd35c86883da069344003ca2a4e4001864be24003c100004f529d4480a20800e7112c2808384080048b080055700b8d9003a080c0b3002fc480a2059c40000808031f7013990800a0860317000054807e080003b1ced20801e4881fc0042080001d2d32a08032a0517c000c08047390008ec80340801d950038c480e6082c87500059080040821f7d0002b88006080819d007bcc8024080187d0010a480267d94f800360801511222994807608003d102c970807206abb4003204235801180800463045d6880e47bb070001207b264003e0803e0500071081aa0c17d5d000004854c0801ead00b4448082080074b12a6e0801e,
  0x8008a53d5f20808aca088c001c080095f5c92a4805402433c00064ac520000e0a2bcc003c160b44000608003c701e380802208001a307d6ac802a11b3c8001402c3c0007208092cb000df48178080253d02b194804a106988001006fc1800600802bf300106880e61a3eac012a0805c7d01a2c8811408bea5900003080920800191080028d00ec5500ca08013af00a69880f802cc6801803dda6801541322a000ea080368b020a54800e09cc2fb000010808812402000181530f00020081cbc70000d0801e0800af3034714806c05be1c00340800b57057f248068081a4e300050c805e0800119080018d0c98b90024085b613000060804a08005db1595448322081a7d7000888802610001eb01a3d48094080049d023ab4801e7b8b0800a40814a1d000ef0815a08082fd0008ac802c180d0c00060803bff00c968800c02afe00070059ac000081394f0006404b978000c,
  0x80029303dbc0800601e06c006e01e338001c080058f0133208062382124000408cc34001e0804e3500247880780801b250aaaa8803c080050b0735308008cdace0010c053e08018808733802b0080065321b448803c080024b00b9a084a40802e7f0988f8800602f6dc0054080ecbf001bb4805001e854003401dfc4000c08000ad06515480260800a8b037a7880120800595004ea4800c033d24001e080094f0d8040805808013070510308018080427d0080a0802a080017b6e7a1480380803ab7034e0480c60808f65002d7080a20877ac70000dc801808224810002b4801c08085d3002034802408001c9123aec802c080d0e7002b2480b40804fa5011e3c804c56b68c0060080041b67838480300327b4001208006a33aa70081b0080026b0091e0805ccf1fb804ae080023900786c823c0800cbb08b6e4809c6ee4d400120a9ef800181d4d28002e2af36c0084089fe450000b48002,
  0x810d35000868800c2622e0001c08011150094c8801408041cb0011008076080005308002d7072e3500a434a80c0310080018d19b4bc82de9efff0001c601c3800a4080125f019e508018499f400010b34ae0000810dad00016080738d0054fc805a08055ed00f7b080060bca840108099744003803b45c0070625254001208001cf0cc42080b4080009508000a796d099000201b79400065ff978004022957801e8020878003008007d30047d8800669fdcc004c05625c005c86fd8c05160801fe1034c308276c9b704000608028bd001d3880400b45b8003c080065b8dff008012cd707c00240222e4001403d5ec0016069b400014098c65f0000288028be9a8800a20800989074e448024912e4c0050080341b0443e480646d76f4002a08009250f07808066080042dba8a3c80320bb8d000660321140022,
  0x6d9a8000a08003590f98f4800e080357100a3d88034080534b032550801e08003cb156a44804401f6b400103b8344002c080477101f18c8046025c680006085ebd300015c80086061cc009c8d0cec0070081f7ff000fb481980bc904003204a7a0001e058edc007c7b1a9400060800ef9104a60801408007cf05b9b880100800c6d0543788006071e440026165e0000040a19b800428ae7e40132080149f00f510826a08000e504ba74808a08009fd00214880c21843b40256038da800f808012cd069a788036080eb6100028480060800ffd2af530801c080096b01eeb8802008007571e449880480800935001a98807e0805a9500ceec809c08827db00001c800408047510026c4801e080001d0bb410803ea722040064082a33b0001a480e008165b9000134803c082c70b0001848040080076d6b553c80f6059ec8006c0800a49003630825aa191c40010080094904167c8002,
  0x6ebfc00dc05430c0050867a840124080004308001df178a1d028e080007106bca0820a0805071000bf48014080446f00bbe4803c0ac4cc002a03516800349eea70000808dbe00010080055d0033c08014080100f005098810e08008dd0fbbc4822c08037f302db1c821608060cd0069a8808408004bd139110803008bf68900003080681a2040000c4d7bd80010080c06500016880020800dc9001214803cb12bac004e08c43850000508052235044005619f120000c08002a10c8618801e03fc6400720505e80054bcc4400004080050b010188802008005d10d30d8804208134050004248084080092f002d4c8034080060700252c810808013d900833480200807b170002bc801c1ee424002a080028300c82880b660c0f4007e1035400018081538b0000b08378180000d3909e08052080001d09084c801a08012310ba3e8801608204bb00030c801411ce8403cc082ff65000704802a,
  0x8005f300c6fc81f80615fc04e623a5e8002c22f000004c080074f002e38801a07bd3c009008018df047ef48060a1540c007620b938008a08005ad0a026c802a021900007a466cdc0024081a6bf00067c802a080085d005450801c0808b09006018803055bac8002c231880000a080421900e79c80620800115015568800a15cf840032080684b000230807205bfb4001e080625100289080540517580042090efbf00001c80a60800107368c888014087c315000050814e0800c611371b48026080004908000892c3319049808087170025e8801008000df03085880680802b8d00095880160800d3f11cc04803e09c5c000880802581041670800ea883e4003a244aa00078036ab00014080e1f70078c8802a080055d0030dc803a038040004a18422c011e080848b0004b08032080ddcf0066bc801e080069d27f47080660d1774002e084b4c70001088014080277f0027808072,
  0x1f31c000480801a230526f080360342d4000403e16c002402d4d4007e7af118001808002a50499388018d17f48002008008dd0247888022086129d000204803c7ea974005a08001f300c7f8801a085f4b300020c800a08ef2000960804b0702f0f480262188e8003a080006d020b5c80120800133022950802c0802ba300db288402072994002a01e460000a080016f491f4c801816bf9c0042895b48002c173fc0010c0806b750024a880080af7f802c4037f10028e0804681027b5c80dc080caed00015c801208003fd6310c880306cd9380024080122319ffb0806e023f9c0004165504002a22c9c8000e46dcec001e08005d5052660806008003d7013ba080940803ab701363880fc4731000026c9a5ac001632c508001e05a384000208025cf0a28688064080017b2ce380809290f7c400780800e8700d4d480ac,
  0x800aa90d5d0880b451dd70000c7cfde8010a08002ef019154805a08069b30005f0801808000290800137515d41004e08012cd00211c80880800f470027e4802008058270050148022adf6d00006063984006e08001f717f408801c08011a13d40d0804801a5e0004e0801b4101b44480a2318a80014062b100007826fa70033c080026500e73883ac08000fb672840804a0800fa3075ab4802852d3f4000c08065710067ec806002edc4000c0800d3d00d9d48020063afc002e12ec1000300839b290001b080060806a91000234804e2c0f58000c080022d01daf0801808003350310808036149c34002415c27c00860703c0001c667a88002008098e3000218801e03804400c602cd800012a4604400ae1e0b0001c20772c4007e08005fb13be808108080049d2fb6d0802a08233290011fc804604a850004e097106d0000248152080653f0055f08408,
  0x210d400580383ac002c2e49bc00580800d2b00dc14801808008bf03129c801a7ddb38001e140b040004080011900f804809208033730014f080be0804adb0021fc834828000037b8284c11c22e56c0076080008b0b0640819211bd1c00321351d800581e6fa800140df7e0004603af8c001408efd6d00005c80ba443f48007808019ab01d34880180803307005a08805a0804d0f02f4bc805802e374004a025520004c08000d3420e288002080035f00e78c800a032d300026125f84009a302f7000060800b47509f4c808a632730012e0d127c007220725000282373c0001408016cf05e0a886fa05be3c013457da5400400388440006080021d20d8d080060805b4901401c803c061adc0006883560003e0801db30009ac803ca95b54006661a7200022217a34006849954c000a,
  0x8001f3080058100d329000c08000bf02d640804606c624000cb8c65c001208001a308001df00f25900620800a6f8b9fcc80520800ab50a54b0802c02390802bc080094900ffc082ee0802033000954816201f02000de080199900f21c8012080c4001f808282a1000210808c0d6a7800120800b230014148030080b1d30001ac800618d71800100802467029ec88008080193101f7c8801e9a13a4006008002f9047da4801e1045c0002408037a9004628802a0803c35003b0c800a029cd0001a4b3fec004808000e30a23dc800c08041ef000434802a0800c9100326080240902a69000028800c0804897000400806a02622c005008002ef076fe4800691a08000b47e35f800ae093004029a0800815005648801009b118001408095f9003ac0807c0800527003b28809e0804fd900052480606a030c00a202a8c8000a080002b0df5fc80320801a21006130804003add000420666fc008c,
  0x8003fd007bd0803c082f5a5000388806c36c5e000546ed1e80042080095900772480300e02fc00340804739000f3c801408013d907bdf4812608014e713901880180800f0d0435c88064080e9a10014408054168738002a08040f7000b1c80240801c3d015c0c803208066010032c880b80805491009af88012081413700060c81b64c39980012247bcc003208035650094f08048080000d08000e318e20100369d3c7c053808bc1df00003c815e063c68003603305c00360528d0000a19fc5c0020082b93700008c8070344dcc001a08002f9b3b4f8803c060eb0001008072ef004770801e0a873cb00000c80500800599005c84803a080229d00084080060813373000c0c808c08a9f2b0000348066262730006c61a588003c080303b000700809008029a100fee0803408017950013088054080089b1ebf1080c208001510299bc80100dacc400026c1c18003408044230015c0803e083a33d0003148036,
  0xdf40c0028080004308000b303c9e5004208003732db8b0813e806c64002a0b6b2000da59c21c001815ecd400d208003d70080c880b208002810180248062034ab000d208030b9000f4c827a216918009e1bf5bc034c5e506c00900688ec000c0f51cc00200804a41000a848076080009d08001190f2b2100080806341002e30800a08005d50033b4809608017e1000990800c21a90800aa080161b000adc802a080024b0460d080580893a0005408004810790f880360816a23002a548068080b663001fc481320967480108998288001215280400040746f4001208003c73fef88802008005bf0383788028080019904c48880723579fc000e08098cf0014d8804802b9d8005e427fa400d20800f53002c58802a08003fd00b4b4808a081047b00015080ba0886785000024812c112104004a08121c1002ed0824a847cbc02a8080bcf300ae44801c08003054dfa848032,
  0x30f530007e0806c55006e6c802273a1f0001208006a10040ec804e0815d31000450805446b8280002100003530856c80b4081f9a900157481b4080023b0067d4826008005e70218d4809c0800d8b0013dc80400807c49001404802c0802011000cf4803a08025010962d080860acc840072080263f0055c080100803cf102f2e0803608045a300c1ec8096080089f0213a880544cf1a0008434b4c8035608001cd00db04809c080037708003f100a52d008802673c0036080298708272880a8031098000208150730007fc802808004c11a75dc804408009f71824c4802a080635f001cb8806c0802f6f0192a080fa02525400e608010790045a0802e080142f00617481f80800de7081e0481ca0bd880003a0802ccf00113480ae090a5000440876a4700002880d208098f500024481ba08007cd3663f08048080013d08001f70f648100ec0876b250001b8801208006a100d3dc800a1dcf70002a080017f40545c8014080d0ff001f5480127cdd700006,
  0x7dfe000ee91d28c008c080003b080010da63fc500e8714fb4019a08029ab004e888160080820700022880120acf7400606dde74005a0802ba3001c50800e060ee40016c9fc7800a4080c7750001c080540224d804440800301037cf0802e08001cf0129e4803e080078b005068804e1b78bc003011f62400220801c551ce5b88024080051b2e58d0808c0869ccd0000b881c20b9fcc0006080b4dd004528803a09860b300000c80a2aad870005008193b500143080402475f00042080264b003e04803667a6400014080022d5f0ab8804030d1b800ba033a74009008005d135c5a4805ad60530001a6f6fdc000a08001510bde588018100004929e788800c080011b012b40808c080080501a1988004080015b08002a500dfe1001e1818e400180800257080041b00b155001208044ab000e10800c0f094800060f357c008408025f9000ce4821206bbc001a87bd2f00080,
  0x80008b02aa8080300803dbb007ce0806808039a105b910801e05c5540066080121d003d8885920803565031c2c8008080082710f7ec802a1339400166445e9c007a02bc00000c2367f8002869f58800300801127009858802601ecd4007e080092b0c7af080ae1edbbc000c067afc003a081c6ed0009488006080134f00a29c802c080f35f0015ac801008012b9006fe4806c02034c002608014b70a546082261032cc03aa57d34002c20800de50020f480e408005d5cdeb34800c0802e0d00072c802462f64c002a1866c0002023ae80001039c4200026055ebc00060801021004bf88018083e057000298801e09350c005e030120003c0804bdd0020e88050080014b025b88804810d818002e5464ec00ae0800acf00978080140c057800181b72e80010205b18001202445c0026080260f000758801e07448c00de,
  0x80614b00a7c880300801073001d0880b40800abdc1bbc0815605027c03d008002655e985480440acfdc00100803f650020dc800601a040009e08003470c13c4800a34f47000148d3ce80022799dc40024072084001801b56400800801a87094bc4807808007f701e1f48160cfb1e4007e08001d302cee080b05e048001661e6abc002a0800119080016100f4210042080c8e7001a7c802a080044547cbf880120800115080018d01539d00d4c5bb44001e08002810f838080a8433af000a0086750b0000f080e008013d90018d0814809ba60002408019db003f188042caa34c001a080013909aa608270641b4001200bd0800006080149f02116c80a6080035b030828803c08038dd0003f080bc08006a305b20880e80362e8010802b4b8003618b01c00260820fef0000a0800a02b3a4002a0213d8006c027ba00078104190006e08052930010cc800a,
  0x802267054c30826c129838000a47934c00080809fb30006f4801c0800a8502ddec80b0085056300004c804e08099d70077c08042084f5b3000094813c09b2d400140a6f340082080b6e30009a8806c080013d5046c0802608007272a0ae480de0810a0f00015880340801091198e708026186574005807c25400120800bb90bc8b0802a04932c00500803a2b01133c800a08079d9015d38807a081c34300031480e42b5b9c04140800fa701530481f80800eef00b13480f60800cbb002ca88028aaf3280024308e500018080ba7d0020a080ae08084470019d480789cdbfc00060801acf1f381880740875a090000a0800a36f18c00080808fe10106ac8016080010f250ad0801e06c0fc001808008e101806c8008080156b0f293c8028030dbc004e0801597005c58803c0800059049110800c082d0e90000a8801e08038330384248024080060d002d248054250c4400060800101307c2080d404d7880018,
  0x2241c027e7027b8001208078ad015154804c235a7c0024302ab400bc0806a75000f0480240f6994002e0800061080043f046c090002080cc4d00368c803c0807e710002ec802848dcd400f84accd4006c081032b00023c80660805579008f48835a1edc04000a080100f0294308042a457c4001e080060d0029708030080931f0008d08084080080f147618801e0807baf0005ac8024089175f00003c820c080079f00751481d4b99a2c009c70ae9c01ce0803ae5000cd0804e3f6f0400280481bc000c0412bc007a0a9918002e7905240002025828001294b904001025418400300800a8148524480120800871188850801808015d70016e080185f7510000c1858f8006c0c14400042080011b1c58ac803c021d1400ba0800a3d0069f080c608005bfd1f4cc803e110fa8009a085afef0002348356044948004c85e3300030,
  0x805c47003674803c04db0c00d610000593de558826a080074500305483b6080008bc8b7788010080058100f6a880320801181075ed480ea07b730001c080034717f688812008000bf046d888032268eec005215e19000029a3bc4006408000e578a56c801e080044f0616f8802609345e7000014801e17ab60001c080062316f608803c84f1b0001a08019b10250c480360800a397b631080c008086a5004790804607713c00260807af900bde880cc1047a000de291f4c0144082d3410000c4808e0800cfb13254080180804c2d000b708014d5a26800960803a15000f34815c0bae2404a865b704000e601408000408002dd06a5f080083b7b80003c080835d0098f88012616234000a29ceb000020805abb00058c80160346e0004e0804e670075e4801208bec7300006080183034b000d2080bb4f005784800c0814ddd001d9480b0080022d08002b301048d0022442a70004e,
  0x805c3301675084e40812b350028f88302093a0c005e066c48000e080b8eb0001e4801e0800a5700d2708012adf2b400963895a0001823bcf0004003f8d0005a0800469021c9c802a080341304bbb8801805c718001a080068301462c8034080cd97000d748044041e240064063c54004a0800e2100107880180231f8000402c1c0000608579ad0000cc8024204654001e0817a0b001fb0801a080166d002fbc807008035d500f63c8110057244038208001eb00dde881dc08e5400054080f1e7001cb8806a0838a9b000264803850dd34004e0800e3b010fe880101c0e78000c0bb080002009994000420800df30394e480520807e730055c881a60c3fac008e0772b0008c080a937002528806008014210039f880180816c63001b98801c0288f000061cb054001e2971f80006080197905be9c801808000e9036da4800e080157d1c82908012,
  0x44188001608043f100077480600a63b1b00000c8002080aee5000a7882dc097c47700001080a008000832a6450801e0801e1300255c80020344500024080232f002cd8803c2410d00018023380004c0800281009858801825af28001a03684400040806ef300027c801870d28c0014049d3c0088510dd4002cb6f53c013008006839c10d4809e0802203015c208252080034702e21c81301855a401da17305801140800137023c40814408134ef00139880260276dc0090083f53500007c806a08200dd000bb88152080e68f0016b480ae08181990000b8800a5f433c00140818f5900012480160802da101ba50801a05ed4400280801fe1176844801408000b303f73c800c511a8c002a08000473d6e2880460800e7d01a79c806008004eb33defc80720800167054888804208000c742291c8012080138100d9e080aa5a1cb4002aa160a800ac085072f0001208092042d640036,
  0x3133ac0060080005908000b5293345006601db5800126d18fc00360800139210c68800408001cd0ebb60802a08112a900056480200242bc00661c690000b851b9d000de080046900882c80300801a4d004854803208022310eaf7080642fd19800ea0802239000c0c803e0800aa9159188801e1d5dcc0024082939300008c800a031560002608010a52ca6f48060080011b08001c11b7e0500424b9010003c080005306213880de56f8e403ae04acc0021008000d304a1e0806008007d30092208004080025f4ed7888006050e5c001809df740042080625101d478807a0805dfd0014b480700800b7b008514803c98b4c400120802911002e68800e4ad994007c0802fe70075548042080028d0235b080500b68700012080229f02879c808a01dc180334080771d014370805a08007c90023dc800e0804771014f80817206c7440060080152b002cc4809808cad4005a01dc780030,
  0x14b874004e01c510002a02cccc0040090eb53000054801802082c00062a7e6000120804a39005934800803091c0012085cd2b0001588052080af9f000c6c80440817ffb000134801e086f54700002080cc0807075016f88801c040bf0003c0b092800305e2f7800780800709008298801802245800b6080a4c30001c4801808001cf0ffe6c810606117001bc08011c5176ef880e008000b3014a588048033bf80018080071f0088d8806a0813e1f00021c84320800cf100738080260362d4004c080179b03e40c80360800397035e5080b6080134503fefc80065cfa0800789eb9e800b808014a1008f588008082f2db00008880b2178dc4009e08004a900891880481ba198002208a00bb0000cc8014080631d000454800642e1e000660846ff300011c80660806f61002908802e080033b27d47c801e20eef0008608ee8c0004080025127b5a480de4a24a0000e,
  0x80001f0d02f0800206d99c00304adf44003c0e84cc00b20804723002a90819e1aa9fc009e0809d9f0003e881ba08481c000c080ce65000864805671a7a003b8080071f0800737002d91014630e49400360811a55000188801002a108001e080095fcee02c807a08418f100011880220c183c003c0800493003f9c805a28c638003c0271800030080fe8f000720801a2386f4019005e71c000e0802fed065dd0802a0802c17035cec800a08013690c8ef88068081645d001bb8805a45df54027c9cf604004008010bb242094805a37ec48003ebe335400160800115080040f00e911007e25a934003608008590eb8a88048080022d00e1a880062432040068080a4d100025c80580805d13001254806e4953b0029e08036cd000abc80620808a49004d308082623ff400680800f6b00189483760ff4b000360ed21c0042080013703192080500800b9323d5c0805a,
  0x80166d00adf880fa080754d006abc816e0876a35000078808008cb083000038801e080298307b9ec800c0800f4d4ab5dc803645a7c800300808a0b00b1b8803408025cd0078c0806801da50013008024df000750c4da05ec5c00361055100162080089b00897c800c0800043040c148014080467900037c8024022dbc00160801c81015558805c15de40000608006bb1aefdc802808005d108007b5003265006208004fd0855a0800c08000b501e4d8803c0802303007f3080581dcb20004a7b43ac002e04df70000e6a9cb4001e082726f000098802a0801e2f000c0481020800191cb4a408240101240000c0800509010c488022080241904745480420800047080006112822102a2080f35b0003f483b2080676f000528803c08014b10227408036028f74008628ea78002e0801a51005484801e080c8dd0008108014034d6800240803c4f00a3c0808e06312c000c4e675c002c4f2724000a5fef200048,
  0x8003a901d2c8800c16d73000b6301e94003a9febb00282080275303c1bc8056080071f05ce60801e06509c00780802fb300676c8016371ec801fe06a824002c08001fd00c41c803001a36c00ca080332f00f300818c0800d8507af588008080048b00ad388024080700f01def080640800161a200d880080801d3f0356a880e405ad700078174800009a1dc5d401d4080b22d0001ec831e0804fdb00c28880680802e370983a88012080a39f00016c800608041ef0075988024b18a200064136908004a081ed150002ec804208301e10002c0801e0802dd300c8e4801e081f3fd0004b8802203a9a4002c08088ed002354804688b720002005bc600022022b6c00b608008bf015ef0804608003f500c06c81ec08018d7003b1c801e0c27f000740800a990051588078a42918006608985390000dc803ab74ea800020801f0f047c0c8018987b84004e08064010030288048,
  0x80bf930003c880a88c949800d00801357002e988042080017f0383f480722badc00014dd1248005a0802605046bc48232080083318f60085a8029ad0005208001390131dc80500804111000b2c80660808e250003e080600800185059a20800a06e7cc001413aa140010025f14001408001c9056c3c80460801a7d0080d080680800251081a0080160e829c003e0804b0d002f9880480d3418000a0808261002a548036080e1cb00376880b4080008b080035b0a452100b6a64e9c00341112c4007a343508003c0800577c14ce0836a08103490001bc803653d060007e0815f910000cc803e0619b8001ea2c7cc003002630c015a08000530583c8801a08010f115762480480800463004924812c0278fc00a8080f2bd00058c8016080035f050d0080660529bc007e08107d10055c881040801a5113259080ca08000a702eb5480a2082cc170004f880bc08005b3dcca20803c088c8eb0000388010,
  0x8009590026108042080e07b006e3480f208402fd000118807c2061f0026c0801d2100234880360800265054214802208015d7000d388012080d06f008d548026058ec8007c0363600030133bc0004a533c54000408519130001d4806009912a300000c802602ada800160afeb40026797aa0018408001b7034e18801211ea9401ce080325d0047b88140080004f1a2b38830658036c00be080738500d05080303e013000140805c51000b388042080015d080042502fe6d002812d164000208006d9aae51080520937ad700000c801e0801aa70127b08032054d3c003a08000c508004b103d8d90044080161b001ff08018046480008802ac9000141aa968004608000c7023d548270795b640012080413b01a928804e72dbb400020804d0f03aef8801812e2b800120825cf70001b480120800e2f043760802a04e824001063549c001a06d828002208053b90251dc800e,
  0x8009f70301d88012080025f05968480b438e2d400d2080289f06e4688082038cdc00901d50bc015e080d86700023880c072f7e8002e080023b57fe7c816811fdb40162701418003801b50800780800a93b3ce7881300c5628005a089f421000024801a0a31b0006c9aa73800420309dc000608146a5000d488052080da5f0001448078080050932802c812208000c51a5ff08124081ab370022988126080292100287481ee080474b02c0808010b1cd200002025d3c0016070770006ec99694003c08005db144944800c080034700595c802876cf2c003209a2de300001080f4026c58028a08370c700078480ca0803feb00168080180d9d10006e0801f75002da4809a0f36c0007e0803e41018c6c802c08243e900025c802a0802ae3005f7882820805c2f00525481ec080d9430017cc805a1f2fc8004c08005db0149108048080139f02b1a0800c274fc8006c,
  0x800e6b011d50800a2a6d2c00780290f40048085a74f00009c829059363c01060805b4900d6b0804e080023b02519483a2080f425000330801a08043c70003c48018080010f0dde6c80340800599476c4c800213cd200012080080f3ec95c8018080033d1800d4801008006bb009bdc80aa0800449091258800408003f121339080d809fba0001408004a3089fa880704bb208010a0803ab70028fc8028029a84007e08001510a8438804e04caac017408010e7128d3c8014080035f192aac80781ae6e40042080189b041b18802a094b36700001c81720802ce1000c60842e093844002e02281801320802d710008dc80500801b6b040e74804008071cb00126c800c440e4400200800a21012e0c8006080094d001d0080367dd644001008064f9001674809c081190b00357c8006080078b012b1080080ca820003c0994e800b42d10c000601ef080007c0800fa10c45a8807e080455302118c801a,
  0x49a54800cc1885f0000408008f54715b8802408081af015f008026080098501069c8028080399502cd3c807408001f7008b34858e59b0a0000408001c1486bb882121afee40004080060d02f7b4803c080009d0b5974800601fa2800240b32e000080456d0000608051f7004c64802408000d305512c805454373c007c08001510104ac801408000fb3f06dc8052080177708f610801e0800c6d02a51c80720801d890024f080300802acd0041d0801e080374f00063c8006359f88007e08002b30b9cf4805410f3bc00ba01c5f0006843a3e0013c0f013800060800a5738429480e05b810c0028080090500231c8042080062358ced8800803dfa800780cf62800280c26b80048293ad8003c021cf000860805fd500073c803a030810003c0800b990021d880b008425990004b881b43c51f000240800107061c3880200800fd93751588058335bf80014,
  0x8006536c9a08810808059ed00ba78803c084ec1d000060802636721c0006087383b00006881321c4c5c038ad00ed000ee0c1e84002001e884003a0808ac7010b0081085c529000b00800241074e908048122500001c0800985026508803c08003730062d08066100002f283b9c806c23b6d4010a0800a21032098800a1fe15c003202c7a000580814e2d000b70802408012970021d8800201a73400a008019310eaaec8002080078b5af4a080b20800059080006b0390e50026081830700013080361c1d4c01060529080074cf8410007642db0c00f208002d7080074b008c010504080e131000cb880c42c1a500008081ba3d001ee0803479786800300803b59002898800c0800bc32de880800e08005db038944800a08001fd008730802c4502a80016089c11f00003c8012752898007e0800fbb0027b4802c6316dc00180233bc006a7f7bb000ce08005ad015a1c81e6,
  0x1800005080001735d1f9002a0896c07000054803c2f72c4001403ba34002a01b4000042158e3401180800d3d33a82481920800b110688988038080a625006668800c08216910004608048d1e8b0001008023e3025650802c38e6d8000c02a880000a08b44c003808000470eff9c801cb27fac00060800f0b2bcf388018082461d000d68802c080009568f59080280812f31001aa0804e07b0fc00a2080047f00c900823a01f074010e09134d900003080a20800a9f001ca480f608007cf0ea2408210551fa00038080141b01ca908004707058003e0801d531035ec803c0587b4000c08150b900119c806608000c708002810321b10042080485900178480b454ed2c002208269f900006081025a5ae401465c40b0000613f94c0006080bab5000a78805a01f61c004608000b35386f880028fb03400300843a5100049c80be1968d800328d4f3c002a13d5a0001c,
  0x84ef910002a08030080abdd001740809e0d4a4400480806b27004994805808002230740f48036080006b080038b0ca2a90006080048b6876e481bc080210d005c6484e2080035f01cd50801808fff7f00002080dc080737f001128800208008db0061e480b208001c9080037103fb41002a480c24001408001011d833c80a8cda5ac001008627400a4023ccc000a099198000e0800dc700e0a480960815ea7002a10815c3c36880064d47ab0003208858f500008c800a08016e1000bb8800808000ad04b23880280811b0d00037880186b4e58002409e76001d60802803000c5c8022166050006608215c90001bc804208001c1010860862c0808d0100ef38805408031c3031120805e0800b57365f64805a0806a91000d50800e8012b400520c141000141019d80010082ebb5000168800c0804f07000390801208005cf07c614800e08007f7003bf08010085db5f0000f0801e11c1b4000c0a8414004803aa4c0042,
  0x1b4ec0054080080f17f88c807e21636000200812e001bc080eec900062881b6028e5c00b208002a500a578801808004fda73fe8804e01a9f40078ab8ea40008142bac00220596b8004408003b31a3780813c081157f000138809208030e5000844802428cdb4000434382401fa080336b000aa08016080296f002dfc8096081a5df000108821208006cd2f1e24800c0802fa50196ac801c081e53500033c802a08003e501a880801a080013901f34c8036684da000a608156830007bc83ec0804fcf011fa4805e08011a5001b00803c08007f70045a8805c080e6ad0059b0803651eca4003c1d080c002e0c1110002a080011b01445480143aaa14004808295f1000a9c800a08001df0bd0f080180753c000b008008a52619a0803c06813800a003e298007408004690422c08048b748100012023b54003c0807267004b1480a22d851001cc0800517011118800c,
  0x806b11011f0880844f2d90009c027598002a13f18c0126080158303c8a8802411a85000340823e99000b88801e08000a30194ac80080812bed00015480460801609008430801e08032c900155481084abf2c0152080014b01d7a085b0497580020c8a5158002e152814003e081378d000b90802a0807edf000c2c806408012470592ec801e12aa88006208003b9007e2c804e080090500e34880060937a5500002c800608002510085c080160800eef2a24b480261754a80034102ea0000c08edb650000488030c6571800240aeae00014034c48003c0801c0905dc808018232ff0008e12150c006802ad5400ac080003b080076d05c2ed046e08000e53873f080140801c8d003e18802807f3f8005008018130013788150d71248000c09a5a0000c024958000417a54000020ed9040012080377f03ab2881780c11b800440803419000f20802e,
  0x984600008a080022d00d05c83388df2ec046e080103f03626081f8080065b0cddb0800642056c00be307bd80032080438d000554802808020c300165c8006080058f00b59880380d5db8001e080004f0370dc808e080013708001d30503a10012300a5c0014093b84000a1764c00008081ab9d0004d080040807589001698806208c7c2b000064805208010a3086ac0802606967c003a08001c1114f0080607d0ac000060806a67000e4c80260803145002798805408054d1006ac0810608005d5061bcc800838d8b4008a549110010e03e29c0166b8e558000608005bfcc1c2c82a608004c1027a50822208001a5025df4810808003b3061824803c44574c00bc05d4e40018080135d00313c80600800fd10e2c84809a0801d3500c978800e022f0400820800107080016102b6990036414f3c009cd5aadc0014766ec400180801625001eac805207ab08002c033e30000c,
  0x8a058f00003c805008001cf0103c4805a080121f01f798802808002a10440e8807808000430441d8800216ec4c000c9da7340060067a84001608abce9000030801e31b1ec035a08000893539a0820c020db8007c08005bf03ba3080c2080529d00eb1c804608005e70030008014081ff190009f8806a2a351c019e0268f8004403f5c0009a09bdd5100000c80cc08000e30800517014665000e1f64f80024bda1b0004c080078d002dd8801a6aa464004825d98c005a0800337d4fe0080640800281009708816a6c8f3c00284aceec000e0832dbf000248800c0801df900532080f008000e901400080e8080151f004e30832601e65c000608000b50c74a8800603c2bc000c0804f8703664c8010080096b00450c811408003d701599c801a08028d9000a78803408005810a48b08038035620002e031b24000847f09c006a08051f703a1a08006080006103fc84805a33c7e00030,
  0x8001510e16608056021674001808076730137ec800405eaac0024080003508001250ab385001280181000ce0801297004d54846608dc8fd0000488014080010d083800801008002f541fbe0802a08082cf0017f48132080177b007ba8801a083512b000814802e080017f0a7238809e097d14024a0800aa900b9888026085c8d900016480480800af10f7d9c801065a66c0008085509300002c80480801a050b3dbc80040800d2d766df4808c3f7004014a0727780012080020b076024800a038ac000120801549090e34800c03c024004808c40c00305048ac00a21920900012568c8c073a080a6cf000238800a06b4fc009c0972c6300000c80060809d5b000420803c53bdb8002c03c710001e08018a70015dc8016080043f003d68802a76116c001e08000c708001a32d01c90026080477100062c803a080793f00022880720206c4001a4a26c0001e2e6834008e08005cb0133f8801e,
  0x80033d1c72ec80f6100007f05514086420800425081e9480028457f80006154384004e0805abb003f108078551e60002801f1100014080046303c8c880064782740004019fa4012c0c6dec0002080026500615880b8080033b519198801e0bf6f4002c0c5386f00000480180c55b4002a29ba90001e291854003a0800469005580801204725c0032085d53b000028805a08001e7010b448078191dc4008a080157d0145c0807c0801633000dc88020af49180006784fc400183c9a0400360800d13024da0804c08008f901972880740800b030380e08022080061700fa7481d6083aadd000070824a0801f8500549c826a08006d924a128802c05eeb000de08002cf09fe9c80a60800ed56dc24880620bd05c001001f65c001a882bb0003c08009c7001b0880f003a9a800d205b57c002a070ac00030038ea00004090408003c,
  0x4b7ae8003208e32210000748010083a1ad0002ac80320800359a3bac0807e08152e1001564811415f3c400700800283b12e4481c4049cc401a20805cbd00c930803808091d9000200801644ff3400140f9a2400160800061077280805a032f0400060800427006240811c080006d03e1c8807008000bf0592088056177b54000408003a90800595006895004208026cb05ac3080a40f2e48004e0800d2d07af3c801208000c5090448849e081320b000314809c080013d18cddc829808000ad13578c803c0b8b6c006008305dd000114802a081e793000f7880860804b5900c9ac8148080356501dbec801e080769f0002a08044080c3ad00435880a8103ac8002e080044f009f0c802608083cb000760801608001e71a24048032083d1230000708006080096b73a4ec800408085db000d8c807408690d100008c8084080c95f007b04800c37b0c4006c0800e8f028dbc802801a0c4008408000951703ac80180800397006954801e4a19a800f6,
  0x804165002d1480187abfc40054080022d00946c80dc588ad4009604dd18008c08001df01dc208022d41234009e082a8f90006e0800a08001bb080025106a0a5004e08005990060f080240800773cc079880060805ae500558c807a080773500ab58808234fb3c0066080046902c688805a2a9e94001202088000ba04539c021c6e63ac034ac8a14000400800745bd0fc0806e0dc18400542b906400360804c7f008b708058081af8d000d208020092057b000020804c08020ab021be8802c0800607005bf0803ad0850400200802467001a0c80640801f1b00168c80200ce3a61000004801e05310800060800a930067fc800a027fd8001e080035f037884800e08001150894808090acbaa000dc02fa1803269ab01c002e080118307620080140803fbf01c9a8805a1f384400a802ef940016080be15006798805a08005810b72dc803008028130035c4800c3019d4002a,
  0x801003008ed4801a0818ba100009880189a89c800100803e57004f6880c80841a6100012880060804e1700402480120821fa10002d8804801bf08003a08030d7006f84802a027f60003e0814cfb00064c801608001070f9f1880240809de7004650800c08001672115a88122080056501068480b4173864021a08013371d19d8824608017a501bb64838008022b700443c8036042ac00016080ac3900d4348012080010d7662f08026080008b1388b4805a0806f8301711080040800907020fb88024080021d17a2a0803ca6dbc8003206c304005408012232882ec80b4725ec40022d38990011a080970f00dfd4800208008e14ef358806a081814300024c807a080029301abd080be559e84001808021af09fb1c8054bd0ec400600a95f1f00000c810e0814a4700174080421d0fc4003208000a708002a10184e9006c08000c198fc80806a080071f0044dc80e626cb6000a808003a105d5f083307ab850000c0af3e800d2,
  0x11fcd80016080cb59001344800808002e706188c80181eef84003c0800dc900e2b480b8180c3c006e0219280024064b800028240390034408001cd3bdf088054080020b02b1008012082f1790002cc803a08055ed000708803c080075100b4f0801e3eca24000e28f0e8004e0866a57000044800c080264b0022f480300800af10026ec81140804eaf0006dc81560802ce1065d108468a37ba0000608017c90023cc800a5fb5c0001a0edf940052022ab8004e08babe300003c8018080033b04556480304fec2400980801dd70bebd4800a08080a5002bf8803008050b7006528804e16e93c00960800067025cb080a8033000008c08002e70f8008805a05f234003608005d174a9b880a801bd2800460800293080035501640501ce1049d001b0156090027c080144d051c488210122d7800563f697c001808114c1003d3c8024030bb4004e484ca8002e,
  0x803fd301fd5080060808ed3010414801e08000a70800527040df900040800347008be082d60800bc3170ebc832a029d60005008006b93799c081360806023000ce4802c080127d0046fc801e0703400018243df0000c48f5a80046080004f080021d11b58500200800dd305383c80100822a7500009c801e800970002a06c9e4001e0806d73007bc08062cf340401909ff6540164080368f00694481cc08001e7ad502c8062080f8b30003588136080026b00e3c481040814ec70000c48010024c3c00380800ce300307c803a080309100ef40808410a628003208029830007f48108080152b0c28c481f6100009701e258802c081dff300010080e40a9e0850000088088080668b0003d8807408055070146c08006080033701994c80120800aed7bbf508004080c4eb001d588066055a4c00ba0801c3d0065b880d21e936c04c8320544002410f374001208003df05aa38805c310b500004184ba8001a14710c001e,
  0x80334103a5e483080804c790008548006838900004c033a680030b9d108001e0927471000024806e2ff6b00040037530017c082778006008ca531000058815401b51001b001ae500072082f95f00005480629ed6c8004c0801e4f005850803c0987180014080092327da90802a08000c10178f4800c08070e5017a8c801e0446480048088e26b00006881b40800925c0f030805008013f31026b0800a4861ec002a01d4a800f21fc84404560eacf800ba46fc9400042f69040012c65a78003064bd38001e20475c00020832ab5000428800a2f2cec00f201e76000d60800287034bcc800c08006830175d4806604fb300006792c6c002c08002bd0148e48046080219500126080ce3fd82c02f808025cf020424802a080079d06900080020802fcf01c5ec801c0de8dc001803b42400240838fdd000294800e,
  0xb82c1c00760800edb05170880140800cfb074230803c13d228000c19ee8000d8021d9000548ad5e8009408000650800329075001000607770c000208005fb081650806408002d7015888800208009a306251c8042173120003cced8d80024087237900002080881da510039c080089b7ef4f8828834c93801d408000fb08006110140a1017a080004308007c3039aa500022b5638000c5ea09000240801bef177d58801e068c240006081eeef000340804e0a71bc003c4bb104001c04158c006e1cc208001e08b9f6f0000148054080086972ad0c803a15c3c00024080062b018be883260800dc7709754802e08078e5009510800809ecc000420235cc00420d9c8800a018b7a8003208017cb00d714806408006850068c480540444b400380805c8900080c8036054988004608004c10d1ab48038d51e5c004e0801b05180df0808808032cb00ba608102,
  0x819acf000814804208012cd0452e0802a034234003c08b214006010671400960805471000ba8804008108230001c8802a0efcac001208063eb001cb08008080008308003130757610028080100f35859080c80817995000c80800c061bc800a808000e90800337068b29002808135d7000168822a3f3e44051a08051d3001a40803008018a710bae080604a0520008008014210090e0805a05dcd400660800a39005560800a260f1c001e0267900054080007f1286b8802c08182530000b08012080358d00f62c8030080386f012cf4802e08008a5002190801a080317300445c803a0800313017a188086088770700002c80824e38280044083a38d000370800420935800720800fa1452fac800601d6b8002627c274002e086569f000030811a08002cf60237c8576083410f0006f0807a08010fd4fff4c80700a06bc01c8263f94002065c0d4000c0807f6300195480120800a1f9fc6d0802808095350003c0800e,
  0x80275503b65880140355600054080321d00f1a8803c48ed4000cc6ba6c801182499480026091aacf000014805e2b7790009e0996f400300800fad010e14805e0810c8d0023b8800e7fc60c0186a134d00216298a14008a080068500947080c6094b5c0040084f54d0001748026080015d12a4a8800a080006158a1248012080161303fc6080ea2d77f401740803d790003b48074080032b0288d4803c0436fc000408002ab06209480720295c80024275c1000a404d458004008002690725e880085c069800cc08002953af9a080041538b8002c08800000840806ebd00add880a61c839c039021ab3c0150080a5a700069c82e46a8044002a08036d100d25080a24f45b4003c08002810800515008405000a27e4000024032598002c0800e0900f3e0800a6b2764004e06d0b000540800af340ab08801e086c1c70000248014,
  0x80855d0077f0804203c25c0070b8a9ac0036b76c00033808010b100463081f008001fd09aa7080080800af30117e0801cb145180066370b8400441c97ec00182c451400e208211f700096080120807a9b0011ac801a100007f0cdfe88036099b6c0016080006d05a2d0805c369ba8001e0d36c40042046108000621200c00ea03cef80018083b7830000f8808408071c90008e08046080107b05d90c804202517000847523e802281e4788037a08008830d903480280800c2f01b1a4802c080a4630056748006ae7ab0002e0800407b8482c802a8419e00056b30eb4004003fd8c001e0246d800560823de90006748006603640002e08022850a800c800e080152b32df888054080019901916080be0800335022914823a08002392455b0802a080179503ac14801e0800b6f010c208066068bec000c083385f00006c80140800dff0014fc8046,
  0x2c84f801c60c3f54048e08000f102b010802808001cf008b2080300800089046b00800c08000d308000df09100900080a16d800100803ad5028e48804ac978d4000a030f90003008000c50728d0802a080093506d41c808a080006d08007cf024889000c0803d1902e4108078081a5e70002408128025910017208006b900450c803201bc08000608060bf00d97c80102800005481dac800e080819d007520806002e9a000160800ae7080b44805a7f7040000c08003c700b9e8809e094b90300002c805a08075eb00069880120802a2502f7c48036080045d0032f8821608020770069ac80a208000e3134d68814a0805da3012bec8252080215f006880805e0842dc00240278f40014285a4c001c08004e10034a4807e08001d30cb82082540807d530136d8801808000fb11822880168bfe84009608002c5ac71f0802a6ac134001e0801433029a60801249e24c001808005d5612b4c801e08069d3000d50801e0a146c0062,
  0x8010510bfa708022088148b0000848036080014b0d7760804e08006f7015c0c80b6c7f6b8001608015cd00c69c804208000e35b47a88008082cf87000068806430da100006080100f007c8c80aab9b2b0008aaf97fc0024080016f08002dd01d9750004082f213000aec803c080007109498c80601fdf04000e08016cf04974880460548f4002aa1aca8000e6c400c0106080006b4a9f70817608046250003a4844801c674003e098318012a64062c001408000ef080016702074d008a08000710f5968804c0802f27009b70801208000b30cc414802a072918005aa71edc00b0ba809c01204f9c84002204ea80007804ad90002a271a4c0008080a83b00ad54804c054ce4002c0800d0112689c8012057e1800462b3b6c001e08067df01e690801244a45c0002955ad8001e08070c70159dc80a204b3c80142081c42700135c8038a0ad3400ae,
  0x1b36b4005a081e347000510806049e990003c08bcc57000078807a040d9c00fa0948f000626423dc0012606e7800522022540026080095902d688800c1d1be00016080072747a60c800608c7423000018802c08009c723dfb0800c03597800a00801b3b001968801e2444ac008608011ab00989080de08016e5004d6c81ec08004254d64ec83be042ea0009623bdc400260800d3d002e58811ec2c2bc010e0802ab900e4f0800608004d50accec803609ba480008cc284800341a08e0002608f0ba700005c80309cc64c01203df79c00060805b1f00a9e8800a1a01cc002c080048b04c7248064020de40086029a38002e0800191017c4c801a8a5a68001201a7f400482662e4001c080101f0304a480300804e5f001464800208017d50046d8804c02ef50007a21cc1c05ca08010c9016d3881de62127c000e,
  0x193de8000c31e3900078080020b04ce00802008000c508b3c0803c7816480046080328d001aac80420800083045d98801a477814001e08001c908002ab01f529001c081d4290003f0801203deb4003605f1000036cc52bc002c08508210000d4800a0802a25000b88800c080181300135080ba2202cc002c392a34008808028670840e4822e06022800740802e97001ab0809602f68c04562d4988011e0801d2300201c808407643400aa01e6800012080071300314c800c85b7940010036c0c000608001b783a9d880780806ff7002538807e08007ed00a35c801e0800191015630801827c6c0001a080b22d001324802a0804bb300711880340802ea3036a50801e08066c50210548074081594d0000dc80b409626c003c0872e4700017c81da0858feb000308804608c0c07000024801a08002ef9016b880460805e7300120c805a026a4802c436b850028a3cd564004c,
  0x8009f50137408008853250000606b14c00240226b4001808005c937cd84801237a228003c080107315a3f080060bd74c00880801c730568bc805a080276d002640803008000e905e860809c0800515022908802408054f70002a0820464066801da0801cb7009d7486000800b93400fec8012084a68d0001808014080062f4548f8800a10d634003208016451245a0804006a7a00002027e44007e080a49b0055a0802808000df052710804a21df9c005a08025cd04b9f880180804bbf0160b88016080c6a90001a48014085b01b000104802a08063c500b0b080429e341c007e0892df70000d08024820f7800180826e4f0000e880d8020dc80028080036d00b7488014080378d007f3080122ca9c4000a080141b012828801a080f4c300016c80ea02e0f0038e184d1c024e16c6b801fe045c4401300805683012654806c94b27c00140819cdb00062c801808080770078948022,
  0x8003050ff1c480127f1ea80016094a8dd000024800607827000389a55e0005a03d5ac00240808ecf0018ec801c080a8290009fc801408019c713867c816e080010d2bdd2881a40251e000ae08004bd052034854c08001a502cb9c813e42b6f0004c0800e270020b8800686fc34000608079c900b040802008007270dd80080160802051000c24808a08005274977c0800208009d900437c80100800c25001fa480900800ae5ab053480060801ae3001770801e742ee4003668f65800149657a0000608006793e6854800408cde400388ea8dc001e0800337069aa080160c441c0012080014b121fb08012084e43100008480960800e5901c8c0805411a8e800a808000d321919881b0094218080001b2d8002a0bc38c0010095d84000e080009d080035903f3f9004c0809fc1009fc0802c3ae848000c3378d00030081814f000df08034080156b002778801a080011b00cf1c800a,
  0x8018c7091328809c1f20d000460801e0100a614803608000e91af118808c05330000ee425d9c00900805afd0008dc83bc0800805069e7482748df78c0002081dab30000a0803408001cf02c6b8803806f8c8006465a60000740e307800040800cb300d710800e026eb4003a82fc800102d270d400f0052c44002a08002c5007e18806208089db0005d480180caa445000004803c5bfdbc001608017e12a9990800ecd7f14001808001a308826480300804fdb00f7e4800a5c67f00206842da402500d3a04043208024a1011fa0804e91a22c001a08010f31472f0802208007570d8ccc804e080024b00771080147e37b8002a9e3ac400480272240028054aa40096896fb80032080811d00067480460802531045c4880aa6eb6cc0036080059f061ee880ae2e256c000c0801183009e2c804049ad84001e0804c670015a8800e,
  0x80fb47000360800608040670253bc8062065ab001ea02175c02ae08004a302bd6080e8080003d08000c516b57103c224491c002a08006f7133d98807e9fc784003c026494000c0b2d8c001e0984955000010800a060294002a08a09270000a880ae6bda7400680bb9ba90000048010080abb9003b64802a080002f08006ad08e1e900440804fff0063a0802e172ca400420803037002d00800e4fba1c0022548a600006080438d0011dc8164081960f000104800a0806b5f000d9880901060680008080e22d002d88801008002d74472e8803208171430000d480be08023c500a36882180803d3f0004a882b0080715900190881f4098020b00001081900808fef006030802412a5a800181a0ad8008007dcf8000c080009501fc60808808000e30462f0800208013490012d4805a9a1ac80072080010d01e37c8024080059500b1bc807c9b9d3c007219c890001e08b75ef000024801a182ce0006c,
  0x3d124000a0800bdd007bd880206e2288004808185ef0005a880161a92d401802fd504000e01d0800030050d20003c0800727010bf8803408002873bb74080c84e905000060d7a2c00060800ab535a12880060800283076afc800c53264c0058080024b0f9a74804e0800b9b005dd880020e018c001628c818003e08234f500009480dc080035b52cc5c81ac561cac0012a89508000407a64000f0167be000a87b5c700114283c6805600808fb30017088028080184d0497588092068b64003004dbcc001e08048e50010d8802a03828400121b0d60002241a54c001e20826000120807ead00a1f4805c07774c00f60317d8000c40c04000167b369c006608010af0d56788056022394008a24423800460800067b04c9c806608002937bf390803205bbbc00280549fc004e,
  0x23140c002e02374800080800b5d031cd88034080019901e300809e5d3f440156074af800642d741001400808a7700adf08078072160036a080142f009c9c80660800823050640806e080069d00277480ca0801ec500d05080060801b2507413c801807bdbc00500c4ea400820800b6f006390803808025cf00d280800c080739301ce5880180817f510008f881c608008db003ef48042128988000808e5a9f00006883ca1f3d64009208002c5320fe0819e09a635900001c80b4196bdc00a2164d08001c0813feb00024080300800463003660803c08046c7042888803208004c71f714c81680800989039f448046080040f0ff9d88018083b9230000d8803c08000ad080026505ac01001205525400020273e8002e08004e102dec48048060dd4005c19a4ac00220800223102b708036080e8af000144804208015830765008084080375d00778886c20b0734006447b83c000206f688007e,
  0x80461300f118802204935c006002c754002a64fbf000020801d6900dc54801e081278500017080a003f210000ecfc3ec0010080166f005c34800e08011f503e9a88010084bdf300004880740817ce700055080840805ebb0092d8800c0a2a90008808000351933e08018080631d0021f080180252c00056057b2c014e08034550004c8803608f86810000248084252cb4000e0807267017ed8801001b678000e08005270800757003915002491da64005897065c058808002f90399e48132080003552c2c08078080024b11511080061f41cc000849121c00400819bfb00147c804204c890004a080bd5f000374800c080442900118480180216dc002a080002510810080480803d6f0088f08084080a5d3006de880a6045eac00620802e190050d8805208093a7000384801e08067450061f880260807381000214801808011a500682c804e080170f0820a080180989b00090081d1c1001970801e,
  0x80210d0293908096d26b8400b408002ef01264482388c03ac00180415d400608a4e54004806869400b606dbe000040800313080033d006c79003e126ed400540a77dc00064ea77800224ac18400680806d4f0005a48010082faa900048c8056080474b02b13881a80eb3680176027fac027a080d6ed00082880aa0800d81019ed4821a0cdf5000ae0800a850020c4807208001bb023c7080380800a9f0015a0801e080aa8d006c2c80100802b3d03a7dc8002080069d0025c0802a0b56cc0024080dd15004894808e5a0d6800140800347028a6080125bfc0c004e0809ca3001060804005c6a000300e1b40001e08406c002a08046d3000ab0803808007730df4c0801608000bf6a9f1484800800c2501cddc803e1075d8039c08006f7318a60804207f2ac00281a5ac4002c0800e591bac34802403178c00040801981000e04810a080101f02a4108024,
  0x80016f0800199052c4d001e08037ab002e40801e080142f001b44807c080128f3e91b48062080042d0e79988064080110b010b0080060803c010013bc800cc10d040014080197908f534808208039fb000a50804a080069d08006cd0030650006074090007c08001f70f6f488126080282100ab9c81dcb9537c004c080043f004b3c8014051b44002267e27000ae081d7bf00123c801408002f908004ff0079dd001e02d590003608a28403701a280c035c1c5974001c080309504ff748012080253d066bd080020ef8e400040a4304005643f4680046080aa8100030c8002a8a4d8008808068110004f880b608004bd00409c80c03c5894001008d12c0036080001d080016137b1210006080766301331482c60800b65024d18801eca1b540016082296f0001e0803c28000034e1f38804a29f20400460358f8015025933801760800985005bfc802808050b7001cbc816408038c50459ac8018080467b019ff48012,
  0x39c50000a5fe47c00064b5010004408003e50cc54880dc08002e3425970826c03099800ac088ba950000c080140aebf8003648325c000aa77348004a0311cc00886fea2400d208026c90144f0801403c5a8000c08006230974f0800403b1a8004295667c002623e10800a202722c02da08331a50003c08116080095900b9d480d803a4cc001c080051704bd4480ec085a5530000a480100abd440038100006580cd5c80302f0c8400520805323000b4080f808051a7006410829e0802443000f0c804208063d9005fd080180803bd100e8e0800e02a9ac002a1154500010080033d3f3450801222c56c000208014b700a8e8805a083c82d0000dc8160cb53d400122d0ff00044081da4d0004288006120104004c08083dd000a8c809e0237b801b4080486d001440818208f0fc00cc080020900a7d480ee262f680026,
  0xf76ac02d002849c019e0982b8000a53b91400264bad38004201a65c00d608009a93c3ac880da0e3c9c00a2a8736000e809a350002c115fd8005208001cf08003df00a4c50020123e54003a080085320fee0801808001bbb037f08062023b0c000a080003b053e688024a19130002c0802987014998801c0801349354300803607b0e400600564b4002a0800653003d8080122b9ecc00300806ebf000c0c812608039dd0015308030c76d70001e03159c00180801169126c8480420803d330005a08086080a1e30010c4802208000b3015030806e080410b004d2c802e0c4ff800140edbf0001c0800067711a0880e436d17000c60801afb0009e4803640876800063a245c004814643c00780837b6700030c800808006fb066fdc80420803215003e488204080007108000c71748f1038e0802ea3000b7c803c06ad4c00fc0800359033cb4801a,
  0x8062fb0031748030693dd40024080dd7d001ca480122c0028001401f570022e0800305119324804607375800ea08001eb0fa6ec802c0235fc001608004252557b080500e44d000b408011ef0098088324080064d093f40805413e508006a08007bb0951cc801a0828fb7000910804024de90003c095b68000e0800fd107568c809678fd9000700b3f10002a024a14003c080044906a71c80840800e9b01d094801e6d03e00026bb4bb4000693239800160511bc00121000ab5002988807e1b3f840132084bb6f000078821e0a8f44012424342c00260800751d6c268804e112d6c00520857781000048815e03bf6c006a080009701cb7880382eeba800400800509182bc880363f114c00063a3fb0002442a5a8012003e65800a805f11800140825ef7000b90801c0800cc70084488032d079d40138,
  0x8001c900db00800208046d3002c2480220801b59002c588042b8bfb400544a93340008034d24004c3f9084026c08005bf0134e481e60284c0000a080004f0532448060041eec001e080dc75003ed080a20d8ef40042306b880060d782a8001a08000ef08001df05cc2500ee080010f011628802a0f783c002c0800fa300c4dc80a608008ef37eba0801288a334000c080079f1e648c801ec3ead8002a0819df300015c803e0801da50030f880060810fd90000dc8018144124007e08001850245e0801804cd30006a177f3c0200068cfc001c080904f00102c80124b624000500e8ae00084083c2a700039881485368c8031a0800c730abb84802a03be00004208123fb0025e480e484695c012401e03c000c09dc12f00000c804808022730017dc8014080008908000b509f0450012080098900734880460806df700194480500827fe30002b4815a08013812550d8802a,
  0x800419602b30802e0800fbb00165c805402a84c003237d6a800340810f69003660802a0802a73003294807e610950000e0800329013dcc802a06f6a0004605edac00ea02dcc0046ec8223c03541174ec002c9f79fc000608004550c91e8801e08039fb0052248036080009708001a502953100901b1df0003a080033b005e74808c08c7bc00760805a6700094880020821b090001048082080059f008610800247e8bc001c19e9fc00361cb4380044083f3970000e0801e08000c70800119023b6500340800e3500c4d4801a08001c13a0688801c02db70000e0800851096e44802a08006f10546e0804c5ddab8006e08010af004f4c80a802252c02040c5f8c0132080037700541080a20324440114080035b00509c810e0a22a8014a31729401da5ac3200034080071f064f988030080195100265880f0081572d0013088060ad37d8000608000e308001df0187bd0036,
  0x99d1402181f582403d8b42f1402086d217400086ff73c0052080036d0050d08006080538f008afc801808b955b000024805a08008f516ec0080442852180006080a1a50030dc800c416f54007008000ad02df5480300803f790003fc800c4acab400aa08002c5006cc8805a088bcdf00004480461288c800060b9d3c002a0803f3b001158803e12438400a008000290800175253375007e0820b9f0002108066080016102475c809e7c862800a00800a634cd028805602a76c00603287140028742b9c009008004c1002f34808c0dd44c050a09490001b603ab94000a080ec6900018080845af588009e0bc03230000048058080248501a1e4802a05c9580012080003b26e224801e0800679010ba8803208050530005b48004080035502bc5c807427392c003cce2afc014208088f30072a880480804135000d088032080038f01460c80362b5a88003c,
  0x87b6e000c057f9e0004e080467f024014801e034978002abdfac4000c080110b00151c803c1f4e1c0046028c68000606ba3c000208001cf00d228801201a99c000a050d90005c0800a4900557880520eb1340026081692b0007a880282e08d8002ca24ac000280805539008a308032080328d005c54803c5da864000a0c9f00004e061adc00260c0238002a0280f4004e080534b01c4a88048039bf800120814543001dec8096080dbcb0005c880041143c0064460000800060801e17041f74800608000f14c7de08018092b48f000010803608002e302422480169dde380194da6c500072080146b1e089c804c1d79cc0090080062300e94c80480802dc5004ca48012028260003e0c7204003a077850002a25478400140800257253eec802208001df0e35b080300a4550003008061f100393080ae,
  0x460d8800a4080c3e3001850800a0ed054004e0326400014cf2a88000a04f614003c0800dd50012848012080bb9700253880180800e35015a3880200804969000388800a083696500048c806008011f500ea9c802a08001990800287016e31001a5a67540064c1107c004808004c100b07c81c4081110b000a3480580800aab5d5ebc87347542ec0030080181d0038bc801662dc1800420800dcd02c40c80a2083573d00009080320801aff00b8ac80163f1440001408009590f7598800608077f9012c14800441e5e4004a0800d03002bd0801601d22c005a0800133011c10802a0800b295587d48008213a04000c080179b0c2a14801608024b5000f48805001b54800060c0a6c005e024f00004492004800580800a7501b6488044080266f0617c08082094eb4003208010c136e6788052080334100b70c808c030d540454080f5cf0006e484081ba5e40020245a640042,
  0x81b9170004bc800c080343701827c80020800acf12f41080a6080b4e50002c480fe327208003c26465007864c9fac005a0800a9f008a10800499d788003cbccb50002434a0e80038059dc8002204af04000e0811cff0003c881060803a310239f480060803a51005640807a080524b0335fc803a23f4d80014080254f00e3308004080279502b5a880c2080d9f10012a4801607c3f8002a08009f50093cc801208001f702e6808048420d500008058ca0000a080077358f8548008085954004008086b300609c800c06a3a400122e1100003c44fec80008080157f002008800a08003d702b5fc804a0802a89023c90801006351000120839db7000144804809c66c009002850c00b408000bf124aac847006645402ca0860bed00020080120800175080026b03d7bd006a0815a510000a880381479e800040800277080056500edf100680803fbf001240800a08132eb0019a480ba,
  0x84cfb1000038802208006550fc714809008021e500497480322caa40005abc29cc004c2fb2cc031813f074004a080a1ad0004d08010083de710000f0800808022bd05210080a00815edd000240821e281af400ca01a9700156083257b0003248050081e8a50019cc802e2422c8002a08007550216fc802604977800be0d9134000e02c7d0002e0590c400140830803000064802a24081800642b0cb0000c0808c47000378800e0353fc00060ad2d0003608006f100349c8066080029300db38832e05828403ce0805a3b0007008034051888006c0789c0003887cc70003c5dcad80010080244300142880121c854c00b08b3664004c0255e400e008025f7000d6c80120803c97014f68802a01d644003096a7a4001030c4d4002a0248100014080059f06141880761d82cc000c0803e2f01c8cc806c,
  0x8327010008c4801428a27c004c9695dc00360803373004050801811e980001208044d70149c48050081192f00193c8090080061f116fb48268a2cccc00480805bd500087c802008009fd001dcc8018080cd51005314801009552c700000c809252a5a800e4080082149234083d6080078b0312cc806608039ef03931880c809c5c800ac080004304eea08030080b53f00120080420fa28400720800f430a1d7880021365d40022083916d00009080200334f000546600b8004e0801e4d00394c80127f0418006601a68c010666543001d008054fd0006d080188b64000010100023300f420802c0803e8103026880342c8b6000740800d3f6d12a880540920a9100001080784f3e200004080233300f4c880720814fad001b54806e22647800c6080108702984c80de081d81300173081060801d7b006594813a0804c73010a30814208000530511448032024dd800161669a4007a,
  0x6861d4004008000fb00e7e4802408016cf019efc8074234c3400040bebe4000c1a7f8400c80eb5dc03521e232803140865875000220805208005b305c97c800c33aecc00a808008531a0a5480020275900046080509f0002f4807a5ae2d0009c08003d107faa881747f80d000160800151640dc480260807183000928802e12e2440138080016f00b694801e02c79000080804061037120802e08000e9018b9480140800fa100227c8010082d275000654802a08019ed126be881f209d47c00080800ae50928e4800608000a3080010f0f53a900f608053e902213c805e085aad900018081a0194740016c08005fb44305881f4502d800028022b300006080011b079a7c8020080b64006c06539c006c0800fa316760c802e03c678002408bdd001520807c93001b6480de0806217002990801c2439780048082f2a500052880025692cc008802c7b4003c,
  0x29fc0020808003770f8730801a0819e77001094802e0800b2d0056a080060e865c00080815fa7000efc80d20800097063260827c02103804d81a94a80068080f8270006088022080c3cb000204802402c094001808162d9000624801e037bf00060080dd6f002550800e0808a3500050c800c0807c67008d34810023e704002608345650007708064080007f02c118800c0800e27026f7080020800905002084800c0802635044614806c08003b900596c80be06b820002a08003e50af34480440800fa70105c4806c0809ff5002c7480823de348005408071e1000480801e0820cdb0000848122080026908005c900850100120800b890014cc81b40a8564026c080080f00d234843802dfac005404f084007029229c001e05c29800620804831002584802830252c002007742c005809f9b4004e4c60f8004a08309f1000764800a08177c70002a080380804c1b001810800a09bdfc0008,
  0x80023b0307f08016d6989c01b80800b2d008fb48042080041b0451908004253f38002608570b500008c800a1147980026094bf0300002c80400800a311f079480140803d91014bb480e8ba4ca4002c08e049500005c80820800c5f361b4880c0080002f08004490605b900505a12e8001e0800059793a9c801e1661b0000a08001e7097374801e0804555000d2080500800a7b4561408030080013d276b208034367d8801d008001010241b883781ff3a800f6080497300556c80280801c2b0045cc801e0801e95001110805a082082500054c800c0802a65092e8c80480806947015a5c801208006f70078f0804a20ae6c0012046cd8007608001af08f82c8104054344011202fd6001be2362ac00ea080052f002f908120080586d005ef0803a08007370152ac801e080018508001cd019aa1001e0800779cb4abc800808011a700628c80285eb72c0020080025108008cb006375000408006d900696c80069a8f300084081fc190008288014,
  0x22108003a08002096fe064802c0800b23020fd4807845203c001c0800115080037301104d0042079b9000680800083051dc0803a0811a730001a4807a1136c8000a080bdbb001f44803e080c1e1007f7880122b7a7c00100aca4c009608016bd004638802a080158f05b284805008000a320db2c8034082d599000264800c0243fc003602a94800240801fb5005c70801408005ad0e66f880b2080036d00d4ac8030082ece5000294806e08025cf000898800a08012d1004b3c835a037620014656a30401e40802629010974811427de2400da0805707000b308016025e6c00304410fc005c080015b01de9480040800815004fd480022427a0001602198400aa08000590606a0802e08002570218ac801a752870004227c964001e23acd000b8642f6003a843a670002009a5ad7000010800c4279e8005408d5f002200801dc50ea870814c4750580024,
  0x81208b0024488006080857b008a6c8072080490d000498801208136c9002cc4805461bec4000608019510babd0805008036530018b080300803a870030b0815008053f30007f0803a1fd25c01fa0349d8002a088bb1300006480e4080055d00c11c80220800b230024a885ca46c88400ae095748000c59ed400050080006b08000c5024d610040080a3730040e0803003504000660804633018234800e14d7180018081b271000238803c02bf100010035550001a08033ad008b3c80280800d792b89e480540800959105f8480b03ed7ac005e080080f72d728802408004a38f7a808038311d70001e233b4c004e0801e6d000778806a08006a3503f9480185de04c00ae0807e6b0048188020b4c8d8000408003a10a39b0802c155618002e08095b700117c802a08009711460b880440810cff000e00800a0803ca700876c80860d0b2001d4179be8069467581000123d45740032,
  0x963c5000407ab350000e0812e2f00241c806008474c5000044805ac451c00054897fe8001e080ae9b001b5c80ae2d76000012080035500445c8082d1c9280018080eb5b0001f880560f7d140016080189b00f390805c080269b005b788094039390000c22504800420806cfd0005648054080045d00e25c800808014450020b4801e0803d430078e0801e0807a6500045480600bbfac0010028cd400260800175601088801208053b9003a34803608026150049588028080003b1fc788802c0802db300c8c0801e0814dcb001e1c800a084c609000150802c0801cb7001358800c13fd000042898834002a080438b002ca8824650d1ac002205e008005a0a25af300000c814002bf9c00a6b37eb800082a88d8021c0800373005630833a9d96a400ec080fa9d00010c80780804e8b00031480420a7210001629cf7c00120e8f800030022b600054,
  0x80b2d300b28080380803c4f0005b080106d17300008080074f006da080220808f650007a4804e080c757008700804e0807105018f0c802a08000d308001f7065e51001e080187f00cc24805a0813df9000960800c080045d0121f8800808a7d1d00002880640800cb523b770806e01bd3c01ae0800347064488811008019db001aa8828870ea1800a00835b25000168800c4bc2d0003e080ec210001b4804c0800eb7007a948030080210d071004809c045f6c005491104c002418caec005609896800640830a2b0009608054087a98001454de7000460b7d5c000e080280307f078805e080427d007df4803c094f8ab00000c80420254700174080028d5b17d8804a47d6d4005e1070880014080022d00cbf0801809eba00048080092343a45081de0800515012564808a0800949ada0c0847408007db0092b8800e0809f7d00022c8018081e7ed00038c802a0807e550003e88018080075700221880640c2dc00038,
  0x8016d904b5c4805408014bd1265648012123f90000e084cb7f000074801008043af01ed5c8036032868000e19c07c0016080961f007f8081260800a3100768c83203a64740024080c69700062c8016081b27d000a80801a42367c006a020ec803ec0805d190012a080fa080899b00024c80b60b0a40002808033d30046508002cfe90c003a0801543029dd8808c0bf360003a0803599006c3c8092579508000408022f700a2c0808408019b10160f8803c0c60c000140595d800280800c890016f8804808019a9016638806cd46160000208000f1017f248012080020b052648802a035abc0282c00ca001e40ad118005a20d0e40018080035b05cb2c8024080031d0064d480140c532c000608022e50447f8801897be48000c08025f70005f080e408051f50275f880520994bc003e080aa590016d8804c235bf001dc205928023408015971e2db08028,
  0xaf294000a08071150039308026080281b008e3c805208000c108001c11712410066080024b006b64800608001a32b381880029f0f74000402241c002671f3b0008a08f5ac00b80800d0f0144cc80140802665002b4c804002c76c0092087979900004080c44d6d1800680455c800ea08002c506062c83c0158da40252819130003c08018df0e04c88064080080f051990803008017630249f0808a0809535002b14802449317c000608011830146b8801e3b1474004e58797000022ac84400580a122c001e08012d100fa20806603ee2c006803eb1c004008024a1042bdc800e049468008807d26800e05a45f800120222f4000408002c53ce4e4814608000b3ca03a080a008003ad0050a08134080bb4b000548811a6289640138080038b008f3c80a80804ccd00042480b4031a9c0090321dac000a0869c610000a8801e0820440018,
  0x90d6ad00001080585765400038094870001008262390006f080062ff5bc000eb067c8001e0808995003244803001dc0c0012080035539938880040802029004140801808003fd034dd080f0080033b00699080feb41d2c00ba50bb4005dc0804c0f0009f8808247f514000202af8000c06b06000034188c28007e0808e910005648008022f84000a0803f3700145880380800c0708741880040800a992e3800806e0c6aad30000048010080d7fb0012e48018080077903e33480680800b23315ee4807008001bb0800359039b7d00243b8134000c2d6bac003c0800c6d068ea4810a1d2468004011194800080821fb300048880d008011d1005478802a060edc0002ca4cf000100bb830002008012c103c7d0800a08008cb06956480180800223034c8c80ba080095f023898804430d790019c0c89880320037c5801740235d001a20800c9507335c8014,
  0x3deb8003c0a0d0000b2080137b38016c803c93795c0044081824700046c803c08002572dc854807e0ac6d80352080155f00618c802c037b5c01f60807057000b40805c08309c50003288084080064700308080180808ab5003e50801605b2fc005c080914f003bd48012201a48007669315c00325e677801e6967bbc0198bc2ffc003408011ef00adf48030080013300ee44801e080037716dce880300804903005b68800c0800af304c9808024080041900517880aa02cd340006034718009c0803b2100046082160801b2305e744830a21b5e0003c080080500d008800c080006b08001330ae69100320800bfb08fadc800a136c980038081933f0020f8804e26f684000472546c0030080039754f20480986a463c01f00a3a52700000c8078080df73001d7c80480804193003264804a080406d0040408018080c7070040d0809608079d900059c802e9211f8000608000a70244148086,
  0x8017770188588080080038f1062f8808460973000c008011a100f670813e0800cb500ccc4800408892c00120800c41005658803c04f9b0001e08008ef00555c800c08004cf0079d4806c20568c000c0e843400240800d87015414845e0849f090001488004c502200038080003b080004f180431002e06707400d808003a9080046300623500180801e010074648032080015d6b5610801205e6f4000a080014b12e53880620800f0d03eecc8052088d5cf00009080600cd170018803a160013e0805cd10005fc80341f476c000e141460008208000e9080023301722d01f20800829009648802a080d0cd002afc8026080243d008698804e20d8fc00840418f401d2099a50005a080041b0f8d9c82ca471f48001408017e9000d60806608013bb0324a4802e080006d023b68806808000e508000e90a9869007208001cd1d0354803428bfcc003e28d3200016080815f00bf64803c3db39c001a0801273007be88048,
  0x8d5a9400a6080605f0005a0800c74ddc807ce080335b000744802c3d8f1c001e0803b5f000428803c9dd2a0000a0805eaf00044480180d6b54002010375400842ffc540016080109d0a7a18804209c504001208000472634c0802c08012b5007f28800c100c90006c0fe698001072dcf80020cf2c68003a11b86c001a01d63000540801529006de880160a4754004e064080005c653128000c0802cdb008710802a6e87cc00180218e400d2115a7800fc0827e510009b0817a08064db004bec814e080042d02790080080239b00046080108723e434800e082888b0007b8847a235dd40156c2ca28000a080044900e304800208011d10132b0808221bba4001e080281b000b7080180800377080051b005221006e0800bcf2cb1d4808e4ad288002a9ba57c007e0804bdd00ae78806090d038004408002930e3d70801c,
  0x803e09002cc4808608015c50d6d00805e080b28b00018c81fe08047510020b880960800bfb0aa61c801401b1f400340802d9d00083480440801e4d000ea4808e0cb3b801d026d1b8028608000d303da7c806205f918000608091f10020248024026e94002218bd60001442ee580018d3f9a8002208215050002ac817a073230004e0422f400980872fa300017c82e80830af30004cc801208006412dd6f0800a70e08400560802c93008810801e08007f700289c802e594eb8006c082d485000060800c8e525800800800e2f2a2fc8800c087e09d00007084ba1664c40032080029300fae88006080156b137504800409310c900000c80120800bb7173ee08044080fff1001bf88028080215f080b388050a8dce80078080079d050de8813625d85c0012080028186a01880060867e4d0002348036080a351000b1080d8082094b000300800e080c487003bbc800a02ea100068680200002a,
  0x80016101901080b808003ad17c880801476efc8008e08000ef01fee48060080026900d1c48438086a2b30001a481380801741143e8c800808d9ef70000648022080619300df08801a080051b0684ac816614adc802ea04468400181f3f54002e0801c731a79188012623a3c00088186d400042ba2ec000856adf4005a068ed8001602514c002c01ad04001e0803a1301a588800608000b3b2ca5c802e080011b0b1e408168080011508002dd00fa5100860803437041c14806407f85402ac0803f8b001e8480d408029d500a474804808007ed001f1c8088080011b03fa2c83563bcc90012c04bf680006086dd810000748022080ff6500013880981122e80058046548000c08009ef038bb0801e01c5e4002608041650026d880580802ccb00ddb8804408002832c4e9080100809e87000ab080620800b2900209c80764f6320002c0801afb00096880ee0803637004734801a2699d80016,
  0x8001b70d1520808a08001c100912c801e3d2d5000320800cf7084004808a0571e8001c0800de5014220802408149990022f8802c023a800052034bfc0138428ebc01b00800623003abc800e77db30000408f372b0000188050084152500003880824390ec01fa08389c50001f080a008003f5005a30802a0800df310ba44802c765f1c00300858a6f0003048046045258003e2f779400060803e650432b0807802030000b8080008308003e501d9d1019808000e9341d60813e080c10300012c80020813a0000629fdd4006008014451ed3fc800605c968001202291c000c0800fa11ffacc8070b3307c001a1aa4480160670cc800b608150df0008ec814219ad78001a34b19c003c0306ec000a08005bf01d17880687900d80028080060d02d28880420800035080048111844d000e08008051c1b1880180801a2f024418800a05c5a4001a08000d331f5708090,
  0x80003d0f1a7c837401b2e4006408001af7dca84808006f7b40052299a48010a0b26240250080023900717c82d80458bc00347fd43c00422eea38000e0ca054002a2e27d800120218b4000c08011c302b8c480220801bef002748809608105e30006e4800627db0000440800745aee85880065bdb2400405f1ec400500801f7b001714800c07fb8c0030088899700002c80169602b80006061e540098055f4c002808067cd01655480480800259031ee4808c084618300007c8064081a8cf001b84815808019450008e4817e080002908000f11eff0103920800af1001f348022080337f021dc8800e0812db5002fd481326be778000608020ab00184480420def580022080008308004490a137d00322802a000580801ba7000b70801239303c00620666c802e0046818005404ba20000c08001c9199998802c08327eb0004d080120801433033bcc8016,
  0xa9b8c001c021654002c13d3e4002a1a54c000d008047bf00c96080060802e9d000b4c805c104c6c0012398a680028cd88580054162540001e08000130c58d482581d316c008a45a74000b606556c006a080036d3d7400801a079c7c001219d468001c08000431d5dd0808c087208b0000c8803c080097700ffa0807008000e549fb008020070c400042081ee53001144800408002f9010ac4837422a804001008001cf01a40c80080801039004094804e08002b321778080ee08006f701a37c8032080079f01ef4080fc7a62780300ac22c80046019fec00de080227f003c00802a0812d910030cc801208000e50509888012080566b0163a480f672d4e80014769cd0007c81b0e8002c08000e3b5f000805a083e6ab000224800608001a52354c0802e0804e9b00e5a48008082b5c00461f67b800c008001f70c1338801809de39d0000188066,
  0x8f70e40050072e4400d20800d8b467b60803a54438c003801b14c0088b3373c001a0e8738001e08000d313c57c80d20800115058c28805a01d81c015608028070027e8809c0695c001f8082847b000bf080105f26b00090080518f00033080060e439c00c00339b4002a17a870001209c0cc00ae08017e9037e9080720cdd4c04b208003cb005a28801609821400742ed134000a16aac0003202b61c0042080e92d001ca8800a4b903c00182e5f9c004286cdf000620856bbd00004480600801613001bac8034076d04000e0850f59000058800a0800a3d003504802401b60c003c080089f5701d4801816c134006c180f6c00020746d800060802b5507420c800a080001f0a516882485ff7e8025e0802777003a8482980800eed02058c803c744d8c000e086432d000088801e09254c000c,
  0x8004554ae95c814a366df800920e8bdc00607b730c00ae0254c8003608b890900001c804c0801279001a34803c2e85340014082a67700005c801e02c6a800cc4dfb10001e0800b232ac994828e0806a87001268823a0800d8d0129c4804c0e52b40072080001308001af570c49001a08137c5000f44802470fb2c00be08004930042f080360e9f04001a01da70004008038c50006308072080446500807c8092080296900e618808e1510bc009608525c50001e08126041934013a02c4a000b408802790000388060080017b044618803a0800cb904e12c801a2e097000720926ec01de5804d000c024a4d0013208298cd000264804aab0f5800700801645000c78808c0800593b4f980803008004d5069da080600801eef01aba080360804c1b00030480100413dc0006873cd80090d198f80084027f6000c24e8924019801ca740124,
  0x804d59003918800c235410001408004ff003a4880460805aef00722485ac03aac4016808007ed0272ac800609a72800980818011000578805e020fac00ae08004c1986dc0800e085fd79000034800c9249ac005a05b6d8002208395d10002dc800e08016d9002f68805a03b92c000a08016db0016508044d4a7d800280d67b8005c080366d04a02080100802239001c80801a080e35f001a74803a4002d800140803551001f7080840801ff3002768800a0803d6f027c3c836608060f5009618803608214c001e9aef60000e0800a9fabc6a480123afde00018080042704a1b0801808ee800036042b3c00125940700004aafe9800fe080103f000e84805a09dd680078451748000c080fd55002e90803008236c30001f08016086e62300012c808c51d2a4004608001c9032a0080500804b25000460807608b6a97000024803c100006130bd2480140802e0d001a4480dc,
  0x30b2c000c0324c4003608021130265a88012065564002802406c003e0f839800240801d351040f0802a083592900004480640800133080050300ba6d006e0800fb3015c58800a0802da1072fcc803801f62400661bf5a800280800abd008e088036080012508003b9011695006008056390004748156080004f25f68080b698e7a400d08393c4005c080013908002ef010a9d001e080007fae9c8080b8080079d005a9086ea07cc4400d8080146b3a982480122a58f8003271fd74003a0805c4b006450803c080052f20f5f88044080035b1f115080660803c4f0247ac80222fcb8000320919040006aed85000300811183004fd0800a080914500dd64803e083d085000320801e0842aab0000dc803c08002d705b1bc804608101bf001fe0805a08000bf035fac805408017bf0821c480860804a810028a8801e01b914001608aed0006e34ee8c001e12c5c8000c0801c4f0035e081f20800347080037300616d003a,
  0x1345d00016b503ec000208036e3004ea0803c3a5328000c08001b100aa30807e08001cdab16ac802208022a3014df08114080002b08001bb6060a90048d4fa480026080004792e3ac801e652250003616379c0004086bab300018c801807f5fc001a0800a9f003fb8800c0465a00046080704f003b4c802c442cb4007e080065302fa80804e0e686c03e208128050008a08042080022d1c3b2480e008003e504565c816e08383f900010081a4087a10b00017881800800bb7001e88802a22ac44000a42a11000060800ed101dfc480b408086c50024cc803e04b3e000a61579140054080023b0800257043bcd0002020cf8004208001f303131c8012083e321000040808e080e7530003fc802a48a290017428d7d8007e53c424010208000970588a880d4025940007cc1a8980030284d78018c034bf0026c08021f500119880240802329005b30804608014e30176f482fc,
  0x470d8800120801b2f000cec802e7d7c4800f80aa67803ae44698c00041ad74400060216180012cef13c0020094316d00001c800618e3680094080015d0a83f0802a0806341000834804a0801f1b00186880101ffe780030dbbaa80002081003300060480181dbd9c00240800de504b9c480780476e4002a0f66c800c6c01e1c00340802a1d015b4c8024080e84f00015c80600377c4000e08323990003d080882142c0001205286c000808008bf260ffc805e08002b300a29081020802d1d00ea8480a208366470004f882e2b9ef5c004e080021d00ab188104080179f000aa08190080001d08000c12b200100b40802fb30033188138080133702f0b8801a05e724001e042f3800660a17d4000c033b3c001299d270002a0802719000c7c8118022d4c000c080040f4c319480680c4eec001808246bf0000f48024499394001e,
  0xa05cc004a081bfef0003b88054b236f0004801bfe000960802eb106cdb480360803f7d0143a880040802fed00054080420801f850919a481d0031e7400100802ccb047ebc800601a850000801d260001208160570009ec807c0800685104db4804e08742730000d880e4080015105cb208030131880005c081675d000c08803c01e9b00438066ee0030008008db040160803644d3dc000a0800b890019e0800c032dd800420800f4f2dcd14803202c920003023bf0000780800be900f8f081eab384dc001e0804429000600807e0800e75077b5c806c30b9f4000c43a73c00260800829066178803c227a50001209298c000a084fb8b00016880128f919c00061e58380062830e4c00840807759001c7c8022080f4850046988024663930003c080bb3d002388800e080fc970034cc80a626433004283a672001ea0d407c0002,
  0x376e2c0024082c5fd0000ac8046047fa000721c24d4002a3e2e7800900801e4d01abc8805602494c001844325400720802e3f03c1488016027bf40062a23bc8014808001fd011148844c08000590b6d5081e01eb81000120800d3d02daac804208006470071f8800a26c73c000608002bd513c18803c08018130586b08030080585b000330800eb95c64001e080fa0d001d1880101ca748016a05c51c00283c69b40002080280302cc3080483b5ee0007c2f8e1800181267980012340ecc00200e9734001e0800e7502a2c881f60800fa1078c9c806c080071f00381c800608000c508001f30ed619406e121f6c00f428aff401e608013eb012f78836008006a3007ae8801a08051e300067480041138a40062080554f007af8803008062dd008f688046080410900312c802003f32c0034080800b0003b48012080955f00d2008098080006b08002f91246110052,
  0x80a20700037c80043101c4000209aee80028080ca9f000d98800e76270c001c67119c009c03bc94008439231c0002177920009c09cd4800040802fe70015608042080014b08006a3012ce5003c080babf00516c807808082cf004dac802031c93c014403b824016808010f300605c802839519c00360813649000660800e080aef500031480300f8da400b208015170e9940802a088a1a300003c801e080006715eaf0802a2b635c005a0800e5d00e68880780373f8007e08001a30308ac808c08005110a9e4c80880894c7b00008480c827f584000608013af02550880dc0806c1900654080200812a2d000680802e0800b9b086004801891f2b40060080055d10fd6482845542340016383700002408005d103b26880660806b2d000c0c80f8081d27b00085c800c6cc544001e08011ef000cc880a01b7f0800b0d4f938007808001cd00be8880700a65180002,
  0x800101015364804c01ae1400680dc2d400b40824839000094803a08088a500db008006080fa6d00014480c20800af357563080520cefc4005a08020ef11350880300800241007ed8827c31b54000020800679002f44801c0812701003aa480140803b5303aa3c80ae0959000244053dd8020a2f7e0402a2980ba0000a0824dcf000a44802c08052270022ac8046080467b00a8a8802608067450003ac802a080028308003e50267b9001e58103c00060801b55001fc080600844fbf000080809008004450b45608004080baa30071b8803806b6f8006a080c2d50022448014080c97900014c8010080340f003ad480360b0ca000d808039ef004fb0809e2e69dc02c8080059f2abfac808a080150b001e90804a080aec5003284806a0506e8009008014e3009d98801a03e6a4001601fba8004808021fb01432880480724f80050093728002408005e74502e0803401b85801b8169d1802fa,
  0x10000611a0cb8807e0812a010007bc80b6157220004e08013190551548016cfa9c8005c056060004c0838779000438803208020fb02db2c80340809ef50089c4803c0805a1f0002f4800c9c09e4002c080059f002ac480ae0801615002018800a0800ec3001f4481b00807703001ddc80ea080004308000a721d47103843e5f38020c39f8b00006082e87300023c8082080004703a800800208002a552fc9c80ccc8159c001202104000420c7dbad000004802a7c1b18003c021f70009a147e1c00260246100052080a6df000b648042245fb800de069954006c0801445005d8480480800463008454810e080e131004578802004cf780010130128001408005ad00cf80801e08003e5020b3482a601aa980250080029500f07880de3dbd74007401c024009c468ff4002e0bee600026085a00b00019c80cc090725100001c804cc0921c005c08008830180748054,
  0x8006830646ec801e080035501c578800e080ad3f0039a48088080de4f001a4c801e0dcdd0004e1680240008083e61d00008c803c080da0f00097480547b8ca40028099ef4000808049ab002b248024b29354004208ed55100003882f40800061080015d375cd1001c081f9f90000a8828a080686300d504810008255190002c4809e080006737edd8803008001eb013da880220802e3f0310d48036080257303d788803808763690000b880d202999c00c401c23c00860800859004870800a0801a2d003384804a0bab68002a08079f30128a4801650fad8009c0ad01000720800d6901f1dc804408002dd00ae74808201b4e002f608603c0474169c6c002808040f7000dec801e24f60000020800295725bdc80221aa3a80092baea8c000408007eb002b748060080580300506480482ed4e4002408031990023ac800e45d688001e08194a7000ac48012206d680012080e9a1006c9480a6,
  0x802849001694801c2b2e9400780ac3d400780800cf108d38480980288ac001618d57800da08013d93b7d4c8030cb512c04b477175c010a08244450001a88022104bd4001e89c3b8007e08002b308008830078fd001a08038b7000418801008059210056b88032044d2c000c06bbf40024020cd4001e08b890100003880280800d0f001128802c080061f00bde080d008044590016808008084e30005408007f7006868802e067ddc00243229ec00180800455008acc8090080118d01068c806c047acc003650c61000780ef3a000bc19436801aa02488c02acaa4c64041808001e70284c480266c3800002a082253b000334801c08023510a81bc80022f19d0007257e59c000a089ca910000488006c031a4001209f4ed9000018803c0918f000960fe5d4003608151550000d8806c08017ff0076208014080058106da388022,
  0x821ab70005d480120800029089be88004272820006008001cf02166080a280fc4c009c07b984003608003cb22b828801e08104ed001e6c805a432798000c1e0d50001e0800923069bc4802c0519bc010e0803fd30010c0806608000b5016bac80900b50340094982c1400020862a0b0001888028081eba70003788006180b64002a0803a15000ee880bc08000df08000fb032781000a0fa9ec001206ec28003c0812d25000150800c2023f800c60800b3f003a14808406f1bc00de6d85e8030c12ef10003e0806d730036dc800408023090efa0c801e088c99f000030800eb1f2fc002e26aaf8000e080052900799c842a08fbcf3000018802c0511100030093ad00046080326f001d4c801e07726800120802519016e3c80180d5f5400380820651000d04803608000fb011668808a0800199a05eec80460800c0b001c9880840800cb30012f080b6b1f1640024,
  0x4f52300514108be800081b7e080012080008b06002c8072080baa10009d0809008005d100787080ca0803dab0161ac8002308078002a080137b04da2c81c6474e280176080649f002234802808ee745000054801205da9800360800cf77db2248074750a940036081695b002c488024195af0003c1777a8007801c1d8004e0801ca5038924804003fb1c0008177c4400160800acf07cef08026080a943000dfc804601d088005020fc3800160801d3f0e1cfc802672d120003a20a63c00204d5d3c029e08000e5038310806e08226810001f48076024fa80024080022365d8a0801e0801a7b015984801208000c7094c80801e212b74002008086e901283c801e080017508002ef00e829009408007513a88a08014316a68051c080187d0010408210081cb070000e08010080064d4ef000803c67d71800060801f4b001a04800e080050b002f20801c08084610001c8806e,
  0x23988004e09753c0006038160000608026ef0007bc801e08004eba15518800e080366d01c594804c08187370017ac803c0800ae704e2dc80140800c11005a648046ddc68800620a3ff40010039f0c004e080098f7336c8802a08230f900006c801a084798f000050801e080047f053aac812a7f3f2003e0639520003c612bc8006c02393000880b82c0001201c47c002a82a328003006e1a8000c06b910000602de4c00860801aa7003998816601f08c02be607bf0001a080096b00a1a480040cca44001a077380002208001af024a44803208008c3cb4c58801e0800223054274801e04b5e0006008027b9032e60804808000bf08002bd013a510006080411504ad2c8018080005308000b50a4cbd002e08003370f00488066034314004a022ce8002440033000760802db5017a24800c73dafc0026101c800016084389d0000b480c2,
  0x207330004e080006d04035c8074aa2e8c00ee6946b0001a45500c0054085cc9b00002c802e081cc8b000a6880380808d802d60c3f1403722d2ac8008e08024cd0040bc80240c7d94004808054e90004bc809808014bd00a4d480a00800c89004b6c80e6a36eb800460801ebb00dac480124929a800320801567099f7c806a045ae000d40801613001c488040080142100d3f8800e0800bcb0b07bc805e02e620001e0804be300cc54803c16a0dc001e0800b2d1068308002080102b0071bc802e080015d0253508020080031d01267081140214b8002208475df0002dc802a080006b08000b525e8d100360800043035574801a08000df07b31080040804d9b0003d880202306680022080011916ded483502010f405a68931e8003412efd0001405a488005805a588001a1eb94400220807577011dc080360fbf9400020864bc10000b080240804a5700f3e880a0,
  0x8016eb1a16c480ba5c6f000024080061725afc8801c050880009c080002fc757f880480800067080010f4f0d5900481ec2280060080032b052c08808c03e110020e54ee5c008c19f2ec002e08001f702904084b208339470001b4801208035e700a5c8801e058bec004608013f3002490802a0fcc54005a080013313e0d880140806f65000f40801e0305b4000a08059750173708002033314000a0804d950006a88024,
]

theorem S0 : RSFrame.seg 52999767000000 52999767997502 0x410400000110500114000114100000414410014410104114410000114414015545514504545414554404550514505555454155545510414555510555155550414555551455155550415455555455555555555415555455555555450555554451555554451455555455415555545555555511555555551455555551554555441551555555555555515555555555451555555555555455555445455515455545515544555555455554515554551555555555515555551551555555555545555555555555555554451555455555555555555555555455555555454555555555555551554451555555551555555455554551555555555555555555554555555555555551555555555555555555555555555555451555555555555555555555555555555555555555555555555455555455555555515555555554555451555555555555555555515555555555555555555555515555551555555555515555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999766991808 0x0 D0 7619 = true := by decide +kernel

theorem F : RSFrame.finOK 52999767000000 52999768000000 52999767997502 0x410400000110500114000114100000414410014410104114410000114414015545514504545414554404550514505555454155545510414555510555155550414555551455155550415455555455555555555415555455555555450555554451555554451455555455415555545555555511555555551455555551554555441551555555555555515555555555451555555555555455555445455515455545515544555555455554515554551555555555515555551551555555555545555555555555555554451555455555555555555555555455555555454555555555555551554451555555551555555455554551555555555555555555554555555555555551555555555555555555555555555555451555555555555555555555555555555555555555555555555455555455555555515555555554555451555555555555555555515555555555555555555555515555551555555555515555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999767 * 1000000 ≤ n → n < 52999768 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999767000000 52999766991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999767 <= b) (hhi : b < 52999768) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999767 52999768 RSData.cov b hb hlo hhi
