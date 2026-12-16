-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065103
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:27:54.698325+00:00
-- url     : https://prove2.me/submissions/2bd6182e-886e-4b6d-aff8-4268dd0b03ea

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065103. Every even n in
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
  0x8009a397271c801c0ad4e40018080028d0117b480320800b3f0034d880120758e4001e1d74e8007889aa88001c5ef65000080533c0003c0b92e8004608008833bc13c8006133e300026081999100010c80120803209002440801c0804a6b000be8800602dfcc002c0801ab90aab9c80164a19d8005a0800bb9001d4c814025984c00cc0812a99002edc87f20802f4500f458800a5f82540006080b8b70004688024080025f358fe0802008000a7059da08030080e0e30001408028080018d121dd0802a0e73cc00020802acd06405880400800683012948800ec140d40010080018508005ad0137ad000c121e0c00020800d3d01574080482f2df00006080031d01a23480fc020764006441bbfc001e100000d99e0b88026080ce51002d14800a094bd8008a0806d73000c548014080285d009674801608006f70b4d20801e08018b300477c8018080d4ab000204808c04781c1632,
  0x805c4700681c818c0861e4003e081027d0006b88048d89638001c08001a3028e6080140800edb009718801601ec54000810000836992cc8048080041b12f07c804c08024cd004f8c816a080010d01edc0815c0806b950007b8838e08c5e5700009c80180800a9f002784801e0810a6f000a808012034e54003201b14800406acc98004a01c8d400220be9e0001a0804b0d001244800c0800a310084bc8030080ee8100019481c601bf7801f2080137b09cb1c80320800107080016f0f0fa100160a665c000c0800dff02e01480145daa8c00180800a99010804802871cc4c002c63dcdc000a0800b9b003fd88024080be25006780802c080d9a5003698802a08000bf0210dc80720f9d700072081d61d00052c803a28de08003201c624002a080263f001ee08046080047f003a74854804886c00222b7e8000ba0d63740044050234008a0abef000303baaf00036,
  0xbb17b4003608016c301bd2080daaf1df401e6080110b0534a0807ebe976c0010080060d7f47fc80200801ad50092b480160809f05000888801a083932900010480460800c77010428802c0b4e80000608006cd0022c4803c082f7af000ab480a0027dbc0036080136900b910805008045bb00265080420800527065054831608003ad0b400080480800025291cf080b408aa1e900004881dc0812815001a3080280800139033600839c03ddb800382853b8001808014e700f188804c23be900036086deb30001ec809201d000000c024298000c080085f95c15080482dc7c00036085e7a100005c8028081bfd90004bc80240808c17001c7480063c6db000140de008000c080e5a30011f0804c080538f027af8803c080002f06d0e080424cd58c00080800d85002bdc8042080223114897880960800a7f00c794802a1d1028002a07d1d40076532848001e29511c00f20238d80136,
  0x54e64000c08000e50800191024c550012080cde70004e0802a01d3f4008c089801b000034803a080526d00060080240ae70800d264d1fc024e080609d0008d8803c08000ef062900800408008bf002478804808000a707fb18803603f7a4008c094fc4002201f9e001ce08a86d100006c812208014d50455c0834c2dc6d80020080d655000208800a085ae4b00012c8032080005302c0b080121bee9c003608006fb0027a080460b658c00209b989c000a08077f300ae00802cbcec180096080026b5fd70c802ab30c1800a86d6e6800420397e401863cf14800465f4e0400328614e800040800a67005850800c021048000c0803e63000de08006080a247000204806805e25c000a080534700453080d2080d9eb00023480a8618ce40168099264038c0b36fc004c08001f70c650480600d82ac00140807fc90001f4805e080bd1d0057188006,
  0x434e0000c08010211487f880a0a28bf8000603039c001a080035b01d5a880c43b2a4000a408014990020d880060802cdb02d94c804023f994013a05abc800baabafe40150080001708000b337346d00960801fe1110b4881ec10000674a40e080283f765000780800cb50136e08066a72dac001263183000060800287154c8c807a45d7b0005e080146f01c11c81e6056298002c023930001808001bb389ea0800404a86800c01595b8000608020ef001d4c802c02c6cc005e0804adb002178811408007510263d0818c09c1080002080605f0051148042020b1000d236dbec0142080018d21d0688098080052905e89882280ef0f800120b6e9c006a77793000025c18cc00ac0a3efc00f808003fb00e9d480d20d4da00072080062f28acb4801818dc34003c08058ab002504804c05b10400240800161093c9c800c,
  0x8000613d5f8481220800da318e2d8853e04e3cc004a08001c90135b8809c03cdc0001c0805b2b006c188020071ea800048c8a40021208633290000f480240800935059c2c80340291b4006e0c7090002808a6c0002a0806c8f009a1480368ce98000ba0809ba70008dc801803333c004a080615700d3888006984c1c0034087b17500003c802c081181b00259c804c0881cf500003c80120800175599940800e080152501e3c4803008006b90039bc802a080f74f0015b0805a0803ae1003b6c8132bf8928004608002417ce1448042081689d00010880e0d849a802200800a633c1c3882c4080024ba20e4080cc21ab78004e06bafc006c0800755004c2c804a08001f301b2e0802e200f94002605cca80054190810005a207e54000c0d8a84003a6652500012080020b0c4af48210080276b00c03c803e0f90b00016adbe9c004418df94001e,
  0x89615d00003c8026136f10001001aeb000260802ea500b92c80820801c33002dc0801413b2c800060943a4100002c80420d4d8800460800b7b02a69c8006080059f01b990803e21fe8400760800cf1018858806e070f6c011808001b14cc1c4815c080271900350480f208016690e8c608040080013d0a03e085d608000ef080016f0347f5000608024b501d1a8800e03a424000c6d40fc004008010a5098a24806c08661e100024c80b408007c301a034802401a6ac001a9e256800300817c57000218800a08003d16d63ec80740803517000824800a0809d55008d78805c0808843008e3080a80801297000c4081143735f80010073578005a080004f0779ac8014080c54100067c80660495d00066019a9c000a0911d000560802ba50035fc8028080014b03ea6c8036080045d007248800608188cf0000b4802a080101f00ae7880b408009430183c0800811cdd0002203a9a4003c080a12f00498c8054,
  0x802011001a64803808282430006f48016caf668009208000fb080011b0319e5003c1207c4002e0ceee0001a13c84c02ac2836ac01b6080038b012b6881aacd0484002a080001d08000df10810100124021cc002e2c0e800074080b0e90060b881b608006f1bf57ec803c055d3c004608010a30087a8801e08cc50f0000248018438b4c005001f364001c08054eb00030c801208011270015c0800e0be5775000004801601fc0800183db1c8000c080019101fef0800c19a268000c08021f1016500804208435fb00003c8012080011b014628801a335444007c080207d0a2d2c8074080159b020bcc80100812c6b00297c802a0801999070290806c65d49800360812cd900054c81dc36469c003a01c9e002b4080024b099868821a80f6dc00387d13140030cfdb7400d2080189b173650801c0805a17000bb8803c04d3a0001408051f50292e8806408006857df190805a,
  0x80035900a638820011ca6800063f3acc00220425880008bfaae8000a08005e70054fc801408030d1000a7c8066083c3d3000200803c080782b000ff8801e2922d4000a1735f8009031c4e8001a085c79b0000c48088129a4400180225540024118a64003e081618f000e20830a0802f0505b5cc85ee08000c108008a50126f100665b3d1c0050080393d00503c80520800061080008b0a01a100082c033000480a96c0001e21c0ac001608015d71fb4f880140800071043ff0806c3b4b08003a1fce6c001408083d5006f7c801611cbb00038080002f0632608004080402100298880143986f0002408008c30986a880220d1b5c0002ad5820010008002838c9e20800c08048cd01b9a8802a080908b005ae481140849de70000b482ca080079d030f78800e0800be90d99ac80240802c41000fec80540332cc00e835721c0030093355500000c800208062ad000b688022,
  0x80024109e934801a0cf9380070080003b0defa8806c08000ef01e84080ce080094d0bfe6c800a080017b0c85b081b608003df015d1480da01da10001e213c5c00300801319000dc4807c080027700dcbc8032217648017208076db01032c801208001f3b27eb0804403d9d800720800a63001c1c842c5faadc00fa0601f8000c080012508001370407a100420800b9303e2d4803208109750007e880b457e3f00042021d9c0010080019100e7548012d1f2080032080026b1a43ec80700800727011cc4800808000651b42c4c024080032946e94c80060804bf7000fa08040080178d10aee0802c09d628002a13d1d4000a080abbb00bd60800808232250000b0800a08004eb0db24c800e3e336000e40b6eb803a608016070ab5c480a408074b10030f480240a069c0040080144d017f94801431288c00280ef3ac001e084ab07000108802a080008302d0b481da08000950a98008248392ad00004,
  0x39c4e800166c8dcc000682b6000024477c18004478c610004e06683c00641c5714000e045d7000222fbcd401a6100001d7199e080540810675003e38801810d5a800d654fd2c00da7587f802b20815b0b002c248468080ecad00014c80100199d40026080286704d4f8800a3c4ddc005008024190833bc804608038ff02e548800c193ad0002c62e1080004080019108002e70108f100060df6a4000cd4e554004a08006494ffac8803a07d274006e080079d278db880120802a6d02c16480640215ac00842bc2fc010a08011a7006e8080ac0af0c800200800b93009ba880e808001af04d8f880f0081480100013880600800065080013903a72902b4080151108d7d0835e0d263c001e05bcf8002c0473c0001006bd6000140801093006a58808a1764bc00480c5ba67000004803c38026c002e08002dd016800802a,
  0x1c6b4000a08007090060d8801a6d2974000608000ad20cf988010080017b0a87c8803e0800b470019e48024080156518a214804c0ede64001a7a2f880040099f2a1000018824e2275640082080905300faf8831408004c70175f08046080575f0247a480260800c07683af88052080bee500342c80ec0803bd100391481aa08020c5001498808a08abad900004c807808334bd000394801c085430b00012c805a08016550f09d88054410d9000240824e65000078801e322224002c08002650142548010b9b8240008080051b003b148018687c74001208001d30b8ab0802208002d70178bc801802a3e4001e0da8800048698bb0014018ce50005808378830000c0817c1eaaa800ac08066b5000a5082ca0dedd4034e0807c370021c08008080389900269080169df8b40002106000000c0800b6f002a888022080038f784284800e08097cd000278802a08002ef0054648054084a52d000274802a,
  0x37a52c00320801871117440802e080055d4b5634805408000b31ffd04800208023c507b8f880c4080746b00573080182dd68000142fec58005e390fcc030c03f45c02d0080170900f1bc8024080183b044634801e01e7e00102080015b080016f011a3d007a0b603800b20806fe3001b5481d6055a38002408026ad000bb080540804243016d388012080017b0187cc801e3fdb08003013040800062ceae40040234e4c0014a87f0c002a07b160001601c794003c080e525000a2c800ca1e02c001a080006b0800083307691004e080079f00444480100800239080024b01314d001a0802c2f005140804008020ef0fc2408006080262702fea48078b4ea240098080166f00217c803a080001f08000e934eae1041c0806db1001ca881d20802cdb000a4483f61bdea80026451ce4001c08001611bd8b4802a08014bd000f00800e021d1c003c8457f4006a113208000c10001392a58808032,
  0x4914b4001219c248001e08079a3000894802a0803139008028815808009d906ff588304080010f08004a902742100fe7d471c02f4080df330029a480300fe47401ce784240000a08000fb0fefc48026087363f0000208016080059f1769ac800210b83000280848515000360801208003734df634803614ba100038036a60001c7fee8800560363040028080152900c0b480540800be10054b4809208000e9080031305a8e1001008000a708000d3317f4100120802fb300aca48032491138004c084960001207d484006608006d301263083f21c7ddc009a088d7bd0001088360614688000818c1a800121c56f4004802e8ec00a80803b45023194808eacb9a8000e080c81d0045dc80880407f4005008021c70012d480160802e6f010890800c1b3e280038080730d0002a8803c01cf70006c08004817e8e188034080010700dc508032658574001608091670002a0801e,
  0x9d7b14006201e41800de080c1190090748576080baa1006730807808023bf0006a08240080041b33d52080240849b6d000118804608017230ff03c800c3cac8c001410718c001608015c500bbe08024082601700043880147735300016030774000c082cc050001448072080017b039f18806808006bb45f3988010080052702da68806008002411ead2880385c2f8800a208003e50b2e2c8034778fa4007e080307d00780080c80a95b000120d6a5c00220800a7b0089b8808c080e22d0030b087ec019e88000a09efac0012167760003e097870b000014809a04719000308fcf10001a08280fd0001c4806408640f1000144805421f324004408004c1005b04802a14bcf0006a085bff300009c802c056f1400a009146400620802b8d02c560801208463c90001e4801898d1dc00160800647049c208042080b5bb00b16c809e0ce960000a08463b70004148060,
  0x3f808400100816d7b0005f4803208007db0037188006106e94000a08006ad007a8880241d1960000e0802eb1001d5c8076080568f001a88801a080134900464c801608004cd0061f8802a023cf4002a61671000180807a7d0002a08060175620001408021dd002e5880100eadf8006808010f10016e8806a100be40008080041b02642c81b00817995000e24829e080109122e31882dc080631d0028b080061cf8b40038b41844001c0ff894002649cff002080808bf700078081260b136c00800de194004208004c12499d08004080035f0ebb488020087a58000a080edf500015c80440807489008b0c8030082139d000244800a0859acd000078800e2a719c000408bc7400560808bff003c38802227e9f4002a080326307611080a208004a3092cc480f608003a100a440802008035c3066f80800ab33f1c001208013f9002d18801449f7200018080266904c910803a,
  0x80143b003c9c808404a3ac00724436a002c60802ba300809c802e07b828002608378a90000948034080306700465c801e100a28001a412364008408099310004f4801c08005fb03447c803009bbec005008003470eec0c802e0587e8001842fe88003806ce68009a08191e10007d48084080019100c60c810e0804937011d0080e40701b8012e0802fe702b3cc800a716628005c1000047765c7082c21f11e4000693a980000e96e08c00b80814d85000bdc8050080fccd000e54806038014c01f80cb80c001002928c00420810d890027008026194a14000c08404470000bc80d049bda4003803eca4022256e5f80010080dd89000258812c08003df7f0e90802c190b980058080275501a8c88024b99580000e097e2c008e91bc18005a0af3ec004230e2b000ae0800869001bcc80e00859cd700023c8414,
  0x8039eb00291c80180800685628a948006080623b006eb88036080244d000b4c8026080246b01bc10804601c32c004a12d1f000060805fa10006f4801838c08c001c055b0c0024148ecc000688e378004402612000160a5ffc00240801ee3033324804a08026d50434f8801e0c284c005a0800d1300411881302e77d8024e0782fc018c081001500073c81a20800565015510803e055c4c001cba64d4006c08006ad016ecc8098080233303c56c805a598f600006842a8c002e053058003808000590c40b88082080293f00099c808050be2c00700d16dc013a52385001d4040fa8002a082483b00028c8004080121f00101480b60800c9500a640802201e8040024080249b0008348018080010713578c807e081d159000708801e75fc9c00660800101368a0080661921bc006ea61b5800ea080035900a00480463980580036,
  0x8000b508000fb3e1ee5000a0802c81000960804a2c372c03f01b3f44004c0801a0304ab2c800ea9e578002802f1780026080015d01895c80120800cb500405880400800f17015cd88030d363c8005a08ce6ff00003c80540806ac00360801de100c0f080061bf66c0012322ce0003e04ad04001809f53c03e208004071be5b0828a24c404001085ee64006e080260f001ba0804602078400860800493396a1880c621b1dc01b6aeb4d00010178d700024080319900e268802a037644001e08001c90e1a68807e08006d310418480500804903044f2c802e083471b00012080080835b6d000110801602e1ac0006080015d00c378800e08d05c0004066504006804060400167049b8002c8a8e6000d6025dc400f80808131008d7c81f27f046000c4415e4802c009ff280366080037108003f10041750046118440001e,
  0x80077907b0a880020b560c004602ecc8002603c724001e16bec0001c0ab2e8004808009052f7e58803805e91800100812c47000648803c8b5a50006c08032e9000558807a1309e4012c0807e7d00357480881f47e4003e0804fa5001e4081006ea6c0014a080605f0251dc8032082237f000638861801d788000601b16c000408005f3b5a8d4809808000a7129ae4801607201800200800c6d03809880180800b5d01c79880063a1b9c003a08013d500202880120801e07000dd4803e08024d9000c3880640802e79014bb0800202b58c00100801aad2044148066080026908002c5036c61000c0cc318000608004a92b00d4805401b8f400300b013c00020801bf703c310805e08037750334a4803c96a7ac002c01f894002a080065b0c5b10804e080d16b0020b480a811ebbc05a4a067f40008080a4570087ac801002d26400543fb4540008,
  0x610e70002a08003a9003ebc8072024e98004001be2800ae01a54402b408039fb004064801e035d8800420d0b74001808002410088348004080206900f2f4801e085258300006080500800337045ac0801001e660008a0e406c006c08002391953fc8054082bf2100033c801208011390ce598801a31e6bc002a0c9d60003008000df0f4a0081f82f86f000d80805a29015fa080e8080a2a9001b3081a608036e3004f1c815001bd9c000a11efb000600800b7b487ad0815e0800cc71637d4804c080bae3000d5c803e05c000000608207a90001ac8022d0fb90010e08019db09618c805a1721a000060b372400680eca5c00241a50640054083b8970002d4806602d5d8001026c3e8018803ad780204489c50006a08007db331a6481c2096097900001882ccbc12e0009003080000180801fe100bad08028080119b0475808054,
  0x80013901ccb084100697900006080d867005ec483788d10cc005414de540042080ca55002cf88004a79ca0001a0800557008f2c801008005cf1fca04804a080340f002fd880221d736c0078081270100033c80140886a9100002c801e0353600076080f6cb001d4c812e080ff070003b880521876d4005a080025708003f100f8410018080036d016e308090099990003803fc80000a08d3181000054805a4c9f68032a84db0c02ca0800949c53d90807e08f814001a0c9fa0009608d13b300002c81d20748b001bc080013d10fae880380934ca1000028802a09aa0c0016080118d018ac880323e374c0006080dac3001018800c1971e0004c2aabd8000608007730020ac801a081aadf00011880120c1062f0000048016080010f7a5ff880020800acf207944804c0809a25001a348068080009708001850681d5001c01f28405848adf0c00660800923016dc080100800f2909a5608008,
  0x1dc1c001a08004490b7980801e08020890529cc801e099ae8000c08015f7001ab0800a086f3310000e48024022a94003808083b100412c80420f17200066087adc100002c806a675f00000c08002a117d79880180800335064a8880081f1d5800d20e044400de0800c07013a78818602d4b401120e0fb8028a0822d77000b6c836ac7e3f000020802b69017aa480060800305113d2080c0080021d189820803408c5519000018806c08031a90541e08014246038000a080006599e304800203ae20001e08002d700877c805e0800599002fe880841c92600008100002508000c5072d11001058c1100078329a00001808000475044b080360801c9900bae48062080141b0281e08034080003b09f6d8807e08001070800871012b95005a0801a2d001cc8803c0802a97074b508138080017b1cc3208014080036d006ec88028080c27d002148807a0799e400600d9c3c001e614648000404857000c0,
  0x800d0f00316c8172083b46d00009081b86e5660001008023dd005b8080480801b250aa370801e08013d500173480260800a49001ef8805208002bd08003970078b5003c0800089080008b0249b5000e0bdd900054080016f080017b049059000a08688c004820a60c003e084358000c082358b00107080b421cc380018082c4950000588084054dd000ea080497300ecfc8094080db3b0009fc82d20806485000cb0809c092b2670000288168100001f080002908d47900ca723bf4001a2a0340000a08001192ed9c4800c1e95c4005a0b14e0001808009250a0a10809218e5ac001e08070a5006c708004b674080024080000d2b8180800808022bd0146b0809c08079a30006c88028080020908003d1010cf9005a0807939005ff4803808000d3082eec800a0861f0008a4266b4000c0801529000c6c805c039124006097830401a404f3b4013c0800ce3016734834208002c500dc388324080365301db80803c284e38002a,
  0x8129d3000bd882be283184011808005fb0a13dc8008089a1d100001c80ba13bb38001006bd1800140c1c60004c08003f50048a8806c343a700092d22dec007e0801c270554b0801c08095050003d8801a081361300083c80420800a810015e0805eab083400f60800065080007f06970900080801d23000dd88082a3269c00c2081b14f0009a0800a08033350046ec801e080020b011310816e08003730073d4800602d88802ee08009eb003f54804a08044fb0008d8805e08000e5080017b03fa2d01b80c151a5000004821009959a300001481b60c37000028957a5000560800f5b04f8a4806c6ce2840028080010f032634804408008cb003d5480460800e7503cac8802c394c10002e5f61e4002a08003050dbcc0805a08b8b71000024807806825c001a6c32380004464d600074255668002208008dd176f64801208001cf1097d0817002c4b0015408007550021788042023c4c03c8,
  0x8152bf000670801e08032c90028ac802404b6d400220801e07080f88810a0801ab90b62cc80c616df4803cc35a290021a080016f25980c800803c94c000c0bb0c400d259e550012c08ae18003003b308000ac60d2c0032080a76f000c80800a080006d080013951d95d00321c2fc8009408022250c98a0800c7bd068003206809c003c08012790055dc801c0da97c002a9ca0e0004872d230003c0800fb30041b8806002b398005408056230068d081820834fab00007c83760857f7d000300801208001e701a94c804e080015b025bc0800c11437800448ca820012a4ced14005029ef6c009a45bda801fe08000ad08000c15486650012114c48000e33017c00303d22e4006a021dc80038029c180030209fd8001c08000970cf30080020801c13014c2c80b4080004905240c803c080485900068c801605679001ac,
  0x8313bd0000f0849e0800c5f00a0bc801a62c4e0003408010c103b3588008b4047801680ec828002808148fd0002888014080036d015a608048024e50000c0801c8b000bf8809408009eb00b6d080cc08ae81500001881be0800f172b109c801e0800209c8ff00800402bff800080e3998004e08b546b000014800c93356c00129643300052080019194548c808c99a3c4000c0819eeb0002cc804c179d3c004808000fb01440c804e362b0800120802f4b000f0c80384ac0bc009408024670011ac83fe0800463007ac08040082d3ef0000c082be080042703f00c804a02dc70001052ebd0004a0800b890988ac802822b5f4018e0388f0000602c6740052ba7b60003209516c9000014808e0800a756544e0804407f7380052487a3400748c2a24008808003f1007764800e0660200010086172f00018080424a6fdc001e0adac00008,
  0x503a300092570a04043281ad4801840c60c001c4d26548000cd07de000cc0804f7b002ed88028159eb8001e08026c90d059c8042096336900001880420804bbf000bf480863b59780030d6d36800120816a230015a48012044a40002808c430007e59bd94000608024cd0889c8800ec75c94002e0800829565d10803608008c30994a4816e347628023a07793400cc0809f8f0018cc819810ae5c038a2ee28800240f2190000e0205340066080380b002878801822d66800240fcfd0004829b6a0001608007e10b9d248014790f3c004e0885d0008a034c4c002a0806a07000f58807808006a10e3018802e08278b100006c802a120c78003e0ccdef9000004802e08087c700039083180d7be000486a5b10002a09537c0026db4e1000480816853001960806008b40e30000a08028,
  0xefc00000608029e901a9bc80242b9a440018140584005a08073f3000bd880a60800493006dec81f408018a7000ab481f80820171000764811885632c0008083348500090480ca8932b0006205a584013e083988d000190801c08000e3010ae8805008009590025b8802e080aa590002ac802408010210afa64805a2c5ce0018808000b3080012559e5b100520800329005544801e0803a5b06fd508018080b5690009c0800297ee74005ec89b80002c09d82d900000880702a8d48000e52891c001c28c85401160800061a0926885ee08707400465674e0005c080094f59e5988004080a427000ba0800626990400140809bc500058c803c080e3c900170c800a08064c90005a0802008251290003a0800c05b86800400265f800720827a730004448020080679100165480060911c97000028803408447a700021080ce08008592d85c4811208010c9049b9080a2080024b0800427011f4d0014080a7290002b4803a,
  0xc861c000e080002f0800641092319404808106450005388040138ac800240800241006a8080180802665009ed08042081cf69000084816e0801aab000c3080bc05fdb801ea08007d302eac48180cf33240006ad2308000e499f3c006c5a5ec400ae0802f4d00185880788ac72800c61aeb64010e0a6951300001081b4604278005ca55a50001208018d9003484804c08006411297d48078022584000e0a4e88005a0653d4002e2120b801f808001670198d880023ef77400162a499800123cd9bc001402597c005a080067f00b428808a080a98700325c8004082a7fd0006e480bc11b64c004608000b30405d8818006a75802a6080e63f00552c809606510000b60800565070214812a3ce7c000380807ea700923080101585500008085d77f0000e0801e08007577cb3ec801c0d7e74008008b46670000bc804608000430800067333ea10050,
  0xd3a6bc000a06d740002c08037f30003f8809008008ef0d71f8801829dc28002808116fb001a88803e08001b704562c8040042da4000211e1a8008e1f97f401860e7ba0005c0806f170104d881e49e59e00014816158003408005cb021b10800208002cf080035b010bd50060c6b7dc00540804b1f00106c808e06c0a80024080027700b040807819e51000200800e7d01cfd080340800119088728806008013870036d8801808003f101cc088038080010154440880820697bc003e0588f8000608b77400241aa0340120393254056213fbf000aa67c67c001e03e1200022080017506539480320800557164858800421e370007a208ba4005808079f3007b3c808608030a3017f00809470069800440800665065510803408002b30258788066081753d00068480081ce6d4000c0800455039d7c800a080d945003ae08026080006b0517ac80d0,
  0x802e03005a8480180e411400025a570800460805579000384804ada20e8000408c16c7000060803e0808f23000a3c803c080095f03ac3c80280bb4f4001808008bd00708c8042081649b001158803e0800a21030004801008008c300a32c803e547090013607245c0396075d980066080246b0a574480480f9cfc001e5503e00020a2f0a0006a0800065048abc808a080004f03b1d881c808005db0398e882760eb74c00440800623002854801c080018d0c27cc80623dd378000c080010d08001b7039261001c0800269008e68800e0800f5b00349c8006080221b005a80800618b29c010c08023510cdb6c80388e0504001848da9c009c0820207000d2480a002c99404920802795009720800c080263b057648802a1de74c00140800293080067f009e8d003a0805d4f0063d8806e08000ad02402c801e2b8400000c08009a9ac1d088024508720001808062e900509080421e29b4000c,
  0xd81c84004e08130eb000c80810c1e74e8034408000f102e96080060823c5700026c80400829f93000c9c802608068e10010288034080021d0443a08056019f3c00400801e010028ec80142928ac00be0801e4d0a88708006080002508f91c802c08223f900070c800410f83c003e5cb2c80034080091d04e7808092155b8403e8080024b042f0c802a08000df011aa8802c080629500bba0801c08015b500bd48803826291800045fab700042080095900d11c8024022e6c001a080655701d8d0807c0816949000588809ec6d6ac0012080052f1b5cd8801e0800265015194800c047804005810ae8c000c08001f70079ec803e640e40004211db5400720802ecd010d68812608042c500313c821609692001fe01998403660880a6d0000f880a8081152d000d4880160ce51400ba0887cef000048801e08098e300b67c802407d1fc004208008f9d8c6608044233288002e,
  0x5c1b00004082c023000588801e04d25c0008080135706953c8066080402500f2f0810c08003d1055a28800c0827109000120806e0ac50402080c04bc037a08001cf026f808096080a5290048ec815a08bfe000360801b550265448026149d080004080014b08001a50310e101080802ba30049b0802ad41ffc00c8163e4c001e08025430b4eb0800a0800b2900954c805008018df22270c809608032d1013790800a080006506e58c801e0800373535980800804f6d000660949fc500001480960a3b380016a421f40024081623700024c81100800bcf00b0cc80162330580060023a18000e0805e3100ce0c806a42b86801d60800edb002eb481ec722d74015c061dec000608809ab000040805e08207d1000144806608a6c6f00007880c804f3580070493f38003019fde8000c66a83000c60676ec004a169d50001208018670010e4802e08001372305b0804a,
  0x800c83011e088008080023bccf44880700eeff800029df5ac0042107930002208086d10002c480320804d1b0014f8801e086333b0000c48018080025101574c845a080013701fc38803e02593400400849ae100006c80380dfeec00180473cc0054081131d0004b4806c080033d05d0ac8022081d02300067880420801091007fbc806208001b700d28080d608004cd8cf09480020738b0006c080410b01ee98800a080a577000dbc801e0800c6d8d6168809808024af0086a880780a7a87f00000882b603ff9c006008003cb02cb2c802408011450017ac801ea829880050081088007c5c04c004be01d3b4004805d854001c080057700c99c803208959c9000098806a17b6a400c2080021d8f62c0803c0801b6b006b4880de27a114002a0d082800342f76300092080b34500024480ac02946c000c08032c9020c6480441fb37c001c0aa0dc0020021dc40006,
  0x499a8013608014bd002c4c813a46dc08013008002c50e76d8805c080194901fcc080040804193001ed8807e0802b690a6374802c048c8c001c08004452fc544800c080602300078c800e2590e8002ea42104002642fcb000460bf904002a080001f0c0b1081dc083b5d9000118843c0800e9b061140803c11554800080800f4d18db6880640801ec7008550805adc24bc001a376648005a02807c0016bc8c9800020800cb3002bc48070090215d000024808c0c6cc9f0000048046030f60007206fe940362d406c8003008000e508002090261c9007e27c32c000608de929000010804c094ea8007a02855c000c375db4001208357ad000268801c0801d7b0020d080021c61fc008a3fa138007c080015d0109808012031944001e08026cb0a4160801e080204700117c80300738840258080047f04b99c82e8027f0c00380807faf001ff48016,
  0x80084101b1f881b61532f4014408019cf003f3c80066c61c8011c08000a301b6d080180800469079580800447c268001445e0300024080107b0103a880060ea1ac003c54c884021a10aa3002820dddfc00260811225000100802a3fb4040004080664700d1ac800609c3180024080e2cd000690802608473cf00019480960864da5000128819c8cda20018808006d904873082a6055c6c0048020c5c004c06f384002c080047f0069c4802a0a7dd00054080020b020638800409b1c0000c4ffff80116066ff4001203437800724e1e4c000a08005a71b6d208012683cdc002a01d7480030a8e83800e608149a700074c80ee0800059080006b12b2e10050080066516bac08046080015101c674804477c314002e0805f99000b10844c22e7e800220857961000084803c22a904008c08092470001fc814e081516d0002288008,
  0x8028ed00807080120a142eb00000c800c08002a1027114806ecacee80048bb9f2800ac08529750003308042a732440096080010d0230a0800208098b9008224811e0800a3904f3208032267b5c00b80800283220764802a0818e830001f880cebc5994003c45f7cc007c02d0540054080188f15612c80600800dcd0045fc801459b03400101ea5b4001408004492e7f0c80ae08045d90061888004080247f001e90800e0893da900004480fa080a6510082e0806e080454103478482685fd324016a332f20007c076d5800b00895d010000c880cc410750003011e0f0000a080177700600c80124d4e2800a208032d103ae0c8030080009501a16c804e08000df024ca8809808044d704ecc88166081690f00042c8086080017f0fff70802808015430072c080083f92b000b207e954006e080042d009d10803c08000a3162fc8809a08068390008c48084080650b0006b48170080b23f00075480fa,
  0x80024100d8cc803c08024d90265d48032084a3000180a9340007c4666c80024b010000074080134329b9188226080009d080078b01f11d04c215ab48013a02900c000a0809a6100d44080ce358b7c0016895c380014832250001608002690af85480ba2a993000200800d3f02c2908004138618005605a4c4006c05c674003408115ff000294802a0800e57052488808c05dad00012081900900049c80a208006237d283880940800649537f00803602dfe4004e02f77801880800059643198807e3553f402da0800c0b02dac8800203ea34007e347318002a0800fd1003ee4808a0801f0f013db083e8080016f0de00080e60802fdb04da7480040800161018234803008183430000b4806c081dabb0002ac8048080645d003bc4802a080337307aaf0801a080064900af948028080043f01eb348002104578002832d2280036235bb40044080064d173a8c803a,
  0x8684e90000fc801a08019c7102b608016057504003e0800f4f000f5880f4080e2f300021080182e2c60000219de4c00040802a2500c0fc8036486708001e0801e4d000c3c81384616f4006853126c00ea6145880010143fb80482080021d08002ab00d7e5001c7c6d3400ae0800a930028e0809e080694900ff74809c0e2f4c00100815f23001884804a80def80156080005906901480fc080ca9f0002a480a808df939000014805808054a900096c80060802bf3037e4880320800c0b25d7a48054382ed4001608002690a13108030080393d0116d0800608838cd000024805a0803c9701b750802420000059f84a8800c1946d0001208170e900120c8002063de8002e080635f0007ec800c3dc05c00180804643001404807208000e343356080a26b51ac002008028db0bba7480420800bcb0336c8800a178164003c0dd7e4005a3b6a48001e793f44003e8377a0000a,
  0x80155f001e0080800801c2d002f00802e08038c5003474800e06851800340800d0151fea08062019c84002e080015b080025900d501000e043b7400540803b4502a494801208007c92c5178800a081f13b000744804e17b2d8001a08001cd08004fd009d25001208002bd2a7610802e080d1ff00158480e00847ae300039480ba0800bfb05278080ca08003d74a01b480260801307006a60803430c348000e1d63b4003010648c001608f41fb00003081be0518240210080be750086b4843e044978001065ecf800183b2188000e08006b901b6bc80040802ba9001f44804208ce800090040e6000080814a1300037080042a4788003005b8480066569b5c002408012790840e480c06f4a1c001e058848004408001c908003df00811100120800301018cac802201c248003c054bd0003c08005b3087c48806208bf843000014803a064e00005a08054110006848066028c800036,
  0x8004fd066190802a019e1c000608004cd03ba108052178e2400f008065fb000324806c0803aa900468c800e03dac8003c08000f105a94081780800b6500f690866206b944002e07e270002002c090000c26ce4800300813fb7001258800a526c440038080b4f7003dac80420800757002ff0800a05b0d400129cbf880060023508000e08003a920f744800a570b5800380802f830032a8804008c80800e60805abb00769c802a2e3058002208001511fd70c806008003a1014a6c808a0801f010029a0802a0ea5ac000e3d61f0005a09b73401080801bbf00304c801e1000053cc4a30804808a23650000208006080b9ef00259480a008029d5028014802a08000ef8b410080023220c40006230ff000ee0800fa7098cf481ee30a2b801cc03c36004b20800b650ff5cc8010a9428c002c0e2f3400548173ac002e08006530089408060,
  0x3c6c40004dc24d40026080485500fed8802a8769a4004c08002830800481018565003c9d7e8c001808007c31b56648012080033700d3e0804805f310003c082d78d0003a8808a0800dfd0056f4801210001070404a080060800295005dcc808c080341900523c805e080a1b70002408096080060d33e9dc80f019473c000c091cf7100003c8044080111500ab648048075d3c00b4082e34500071c813e0804c1b0301a080ac08070ab0086888188080003b080003d0db1e9005208016e5002e1480060a5528000ebbdeac00181c9514007003e3dc0050080634f01ef64802208003fd012a08801e1619ac002608019b10034108052080106900b3dc804ac8af38016208002774ae9dc80460800abd005e6883ae0801ad700138c830c26ae4c004e0801583000b2880027fad4400600229fc003a3410a0005008000bf01970080a008000c70ebbc080fe52d3a40012080050b002da08046080a4b900b9dc8002,
  0x80131901bf90802c01b908000a08000350a3b84800c080011b0800407016135003e08e8081000010800a159534006e036fa0002e080842300266480140800d8d00cc2c800a8f49d8000c080094d013470802c969ea800241229b001540814e490016f880502b4fa800ac10935001a0063e9002b8d2dc4002ce08000a308002650390250134082616b0000dc801e08000e536bc8080a008001c1080026b0092410002080148d0012dc804605727000060854bfb00009c800c0800463095a24806807c82c0028462204001208001910143288032058e8c003c0816843000fec803c0805671002a7c8096030ed80012080afb7000e74808208002ab00a32080ae0a5c2400800887e1d000044834802467401980809b95001c0c800a08003d1131cd0802601b40c002eb5c7b80090080063d1852f880921ea18400600810a3300024480fc0272fc02a0080157d00d43c806a2a47e80026,
  0x81cedd000548807016ba08015208043eb00038c85ca438b00005e080049d00afbc800205c6c0005806e310003e111c8c00040800ceb0c5f64800e1ea3f000d6080a9d9003984802a0c0810002412310800847f362000060293f400020f5e100078096e60000ab2c80c00440813ad70005cc80700800aa90714e4801e0e4c78003208007cf20132c801e048788004808021f1091358806408236a7000090809e0a756c01ea080551b00e6a08012049224001e040c80002c147208001e0816165002564803a080164f02dca8805c0f224001421e9474005614f5f0005201d7b4000802abfc00761c3ad00158083f5db00004085104eb1200006080c07f000164800ab10000004e08015d7000c0c802a084810000e2cb9640082860370005a08003d1004aac80cc62ec5c002a,
  0x869e6002ce0800095478d948012085610b0000608036156d2c007a080137b1b7f40801202b5a4000a09bf88005c080274d0b7ad08030105d9000c45184d8007808010af001728802a0801549180f9c806e08012c10131c88036559db400965bccd0003a43ff5c002004340c00f608001a50bc390802802f1c0001808c0ffb00003080d20849f0900006c80b4031bcc0062083767f0005c080480803497000b50804e0801d9900c764804808002cf046d6c80a60800233c3d6388648b50fc8002c096f700010162ff0001e080550d0100bc803e0806a3700c238806c19dba0003c141ea8000402a2a0006e08ce5a300007c80700a4d38b00000c801a059fb0001604b18c001a24a370002a02013400360803d430010308012be10fc00e8db08ac01ac097de4000608245d5000638800c040f60003a0807a570021e4804a,
  0x8000bf08001072eb8c50020042a64000a0828ba700006080500802197113740803a0801915043e6c8056648ce0016808009c7007a9080040800407080044f0050e900600806b11001ae8803609e8ec000c0809b77000e64800608123df000258803c2e0e00019a049d2c021c080a83b0013c48016080004f081be88048021198007e080017f7f86cc80200816e170019c48006312f7000180902469000020804603c7d400660800d5502fa78802c3ddcb0049801f880002e10a25c003c08002b312294c80180807d3b00960c8074a7ad3c000a65b08000180a9cb0000e081635b0004f48016080092b06f798809002530800267d002400ca0806ff10009a8808a09debbb00000c8032080de41001750816020907000260cf64c001c080016121b39480723bfdd800f608004eb005c94802c14167c0012bca800007e080206900214481da34b8b00052081972f000d748026,
  0x80030122819080d805ce40000c01fd180034080008b08001f301e84100120800655013194806c080028d11bee4809808004ff0106cc801608022b7022de880ba084f83b0000b4826408008cb002bbc8026080ac8b009e2081ba082171f00042c811a16d47801020800dff0ff24c80602dedcc0056121748001e1ef1dc0004080017b09e5bc802c0804ac502873c806007984400baa7d9b8006c08002cf032060804809703b7000010803009eb7000b2080022d034cec807a61373800be7db25400603f114c003606b8b00044080041b0d130880a0080ac9d0008e8800c01c9b0011408003f5003d388392363a0402922068e00008317c900040082a5e7000090806214459c006c0c1b5c001e3542f8007ed49d64001e03f9400094080253d05f268801a0803067000f44808e165be80014028d2000c00e0b60007008032750063c080c6,
  0x8009c700260c809008005f301a44c810e0ecdb80076080079d002fdc800c0800e570a1214801e60d9f8018608011394ea22482e2080020b021528801e219b4c00b62ab990014e036a1401fe33f408002001b4b800129e66440090080013d0230fc803a080050900ae6080aa0800e870d4134800a08005f3605298800e4e8b9c009c094e4fb000014803c0801c8d00355c814208034570009a8802a081c703000144800e0384e8004c083674b00012080140736a800180800b5700ba28800c0800c73482e70835e0803c65002a0c801a0814ffb0006808024080049301a9f8804c4084e00002081c7b100007c80700800a7f07aeec806e08dc6d900002080b2080050300771c825a1d64c802520c06ec00062d3f68001281ccbc00100801fe70017048068080664d002ec4802e080003b04fdb880181db638002a080102504a16c8072080001319404080064ed0440096082c395000888808c,
  0x800abd010824805ad11ac80026020a74005e03dbc000d4080011900f3088072b8b304008e080065328cf088002080180706328c8030356e0c011808007e1001eb4811a5c4cf001b80800f5b00da6081c008000c51c07a081b8080107300109082c8080011b0184e080200d04e0003a296d0c002608002e700d52080400801b25001e6080081401d0003a08019cf0fbf7c801e080007f08000a33f11a1001e080184d002db48030080127d00ae6c80141ca53c003408013571f30ec802c01ff4c0060080001317221c80b80945b4004a3cba88006a08008dd13fa7c801e0809275000a988012080bef90010d48038080062b00a454800c190ab400162fe2f0002a1b0f3c00fe08054370010a0801e03a864007055f6a40018138bdc005603ab8800a808a63e10000388066080340100085c8022083d2af000108800608009ad02798480080801d7d00fd3c8022080683b0020888062,
  0x80069d5a51d88008a1a9c8001208006bb002194804628ea68002c0651b00016080007f080016f092a9d00080800c0b04aaac801c080166f27c1bc810809c5f9700000c80c801b434041a2efef801d2080004906426c80a208037d503ac8080560520ac004608018a70b32f880600823c800680800aab46dfa8800408039bb042b10802a02dabc003c1d637c00140cd0cc001c080094d02b314801408397190002a4801e0801a17037ca080163fa134001e08004e14277e880540800ce300ed908036407db4000853708c000c0807e6b000f4c8034083048d000054804424c7f4006448b58c001a081005d000170817208006110042848122080191b0008f881300801a5101ae08830c08001d304827080c00808ddf00099083960806a3d000264800808007c90b246c800c08014cb0017b4803a582d98002692e64c002e080973700240080080803fad000dd0800c03804800100808a5b000ca8801e,
  0x80038b01924880d4080305504af80802e08072ef000ce4827e08021fb116ac8800a01e75c000e2af838004608034d3030b64802005faec00e248c5880264080352d001da080b608001df04456481e408000c101ef0c81e2d30ce800fa6b10fc002608000e534e218800c080b7130052d0800c0801fb502e58880100801039000f48802c08023ad0142c080160800bcb00ec94800607bc7800980c4a0800700800fe94f1ce8806e080050900de7c802808089d10027b4802c0800a99cb6cec8036038dc8012c17f81002f896324001f4543da8008a0809a6100a58c81ce79ff880016ae6084009e6754c0001c462af8006c08069010092708006082ed5900014480d80804c0f013e848030c9917400240821ee1000234801808000e301cb6c8036080704f00fb7080060801e950030b480140875a090000d4800a080155f076ab88002080045d080052f00b84d005a18047000040800dff17a8e88030,
  0x968fbc00a002963400241282140014080a46300191c809a0659700006080363500261c802408047fb00315c80367dd810000208003d7068bb4804821852400300c8fb400280806b75002814807808636b300003c801433007c0076499098003808014d505b02880280f2ef800a80801a3510c9c880a80800935204978801e029b44000208002f50267b8804e04d65c003a9b9ef800500817a8b000148800a5009f4006e145958001008013f9002ec8806807bd58000c0801d99008d4080840802831001498808a08000e3361dfc81360802467001f6882420800167011c6c807c044394019215dbd80380080016f068858814208000970690fc80023f63700018119120004c752e68003625ba44002a0802b3f0029b8800c080013d07a4f080260808b090017fc8084d19704001603a350003808003e52c3f8080720864ae300007c803a,
  0x73300c005204ee2800124243d400020800313005a408046080146b03eed4801e02ae2800fc08002230800815008d010024023e380044080139304c850801e083210d00055c80280803c6b062f94800e084b1af000178801e0801f3900553481a2080296f0ba7988012080c1db000c54806604c6f8004a81fb9c000a08001af52cef0800808003d700452083409eb26001d6096b88f00001c804c08613850000b48012080004308003370c02e90086081d15900010c80a00802921020e8c819212ae48004e080300d09d704803e09e2700018080143b039c40801804fc70001c08008f9026a488086081430b0000bc80120aec580046500ed400080804d1b000c1c801c08001a301473c8084153e340086080041b061cc0816e08050030101e4800a1b1110002a02031c00125ce7e80054ad187000260800b1b13183c800a08004a957a0b0801401c5f8004217f374018c0818e6f00019c860c,
  0x8001fd4c821c8030084efb300012c801208014e701d0b8805c0800e090027b080ae0800e7d001654801e085ee59000068804e080031d0058c480340820b4b00009c8008336f04006c1bb05c003407d46c001a021d3000880814a6d0000c0800607506c00de0800a9300b8688042080004f08001331ea82500660c4ab8018803a798029e0801c4b02a624817c21c89c0028abd74c002408045490163a4801408029d5084c3480fc0800049080030513a63d00ac0800cb900d92c80c60fbbf8006c7ec630000c08010a3220c6880089902d80082080065306b694802c0500fc0006045aa000840800eed002dc88012562aa400a6046c38004a31d77c002a03160000783e3f500058080025f011e20848e08021af094f3c800a064d10005a027f540030080003b043254803804607c001004b684000e100002b157310804c0800fb558c728813a6e18d401ec,
  0x8000e90800a6100f571000e0800de74e79ac80640802c0f0140c4804e0dd31000f8080035f00c340801817f6f0001608012d10017dc80543fb364007208000e3036408800606b49c00240807b55001d64805a080b4f700a2908050111a100082082204b00032480ce080004f02e9f080046a4fe800300232c800320967f400be01bf1800aa1455ec00ca71d4e00006080241900099c82300800de500925483dc17f9ac002a08000c112bda88008080585b00cba8802e19bce400aacafa78009a080059907a664801a3aae40006a08bca40048c4c17c01560d9290005009973000100800ad91a8470805408055e7000678802c080017b1b0eb0800c08e809700002880480801cc90020d8802e08249d1000aa480f0080020b01a13c801a08023c90163d8807e0625340022080953500cf1882cc080c50900988081d4087a491000058806a080244303b70c805032dc1c001c,
  0xc5f4e4000e086c181000040803408006f1cd9938800e080010f080025100dbbd001808002bd00bd6480a8070724019014346c00fe2f342001141c374801ec080431f019760801008003f5b5e60082f4080020b08003c7013b4900bc037ea000584a0b50001e1bfc24000e080bf390001488022085ce930002c48086080594b002ba880de1012340012084c02d000158800622c54c006a08008e13978d8800808351d9000188804c0a66200038080540d0092b0800a080d8a1000c3c802cb6737c0040080021d01899c8032080011b080040f010ee100348171e8004e03777c003028959c00482bfb5400260801c45087e60804612942c00c6080067f10324880de081903300227480360822913000120808c0d1ae8006a0800bb936027c8026080201b013e58801608012cd001b6c8686630b50005251522c003e0801cb7003470809c080bc830079b88052080003d080016706b065000801d2cc003a,
  0x906f1f000024803208026ef0008d880220800bb76315e4803808065fb004a6c801008000f108001c102ec5d00a208005a70076e0801208010690241bc802065d5cc000c01acbc005e0804a8702851880149c22c000220200f4000208000ef0c9a58807616cdc403360e6a600342026424011c0800ce3064274811404b2d40298085b5bb00018c801a080eb9d0005088004080099b0025508002080260b00639480060292c0008a08007270ca90c800448921c001413e78400164aa75000143b6b480004af0da0003e0805b250037dc8018080422f00082c806a0800cc70018608026080cff700103c807803c55c001008016d30e30c4808a0800119293cd0806c03b9e8008408000e503b2b0842e0809a57007bdc8084080253100329c8136423c000062083aa9b000164809420e7ac004e0800053080055d0773b90048680628002a080050901116c8012434130003008010e700ba30805a,
  0x80e07b00081080b0097a37f000010801008000ad03441080440800977021e188006319eac001666585000a80d3c80004a11ccb4008e080a79300051080f808011e7007d20801001aac0003c055e78003808005a7009008813e2f5d0c037c8da65c00c6144648007e080843b000a2c800208027d1027538801c08004cd00c0608032080077301f084802a0837de90003e88030080391d000f38802a081fd270002448154d88f4c00da08011391d71e880227bf2c4001a05dbe0007c22861800f00800133027618807e08abac00560378a000060808db5000d84802a11308000a60d253400240805ea5027abc80cec48f10005a0804d29013664804e10000296ce200818058d300032a2fe30c007048488400561b2f60002208001750277ec809201ba5800640800241080033703fcf1001808002ef008f40806e08023f901257480220800aeda25a608042,
  0x84feb30000f080fe23950401f208003371ae2b0810c08a04803320805ddd00cd34826808000e30f6624804416462c001608006a108008dd0025b1001a08024a1001e6480a816fce4001002a3cc00060809feb005fa08014085de4100020880160800647358ee4805a0801e49007518802603dacc00160800d1f092820807a08006f101117480043fb964000c0c3ec40086c62a800006080018d0b0aa480047d1ad4000e08002957fe8908064080018508001d304bc4900a424394002a00800025082d008172080028300743480240800269011f1c80620800241173e70800a0800869056b5c803810465c00940800e7d38e6148060080289f00f114811c095a7c0006081023d0002e0800c09044e9000028805402f5a0005e28fc2c00de04fa8801b2344a8c00cc0802e370092ec80b8080095903c5ac80300802ac50385a480c01341fc0008080064d3cb0a480a20800a7f005638806c0800397004c908250,
  0x80c0d90041cc801015195c00ba080033b14b4b8801808078770003d880a203c5dc0296081b133000098806c738a7001c6602784019408997ab00004480ae258e00010c080016101768881ca0800281d03fac802a023000005e3329dc000608001150a912880321ff874000a080004708003591890c1005408045550017b88032080d02100040c8018579844001e03575800240805c0b02b900809408012cd04006880840d93b0001808008e10d94a0824008166bd000ba0800e0801ce1006014802427371c003c1eab1c001e080890b0013a8807c080298f004d10818222b8140222090bd07000028801ed801e400a8080af2700073480d6083d90012e8d60740018080063d03c9bc800a08000df055950805008050450003b08040091110000c0800ed100a8788006b43534002c0b86213000004814e26f028001808001c9009528800802f3c800180800815067e98804c,
  0x801a050a964c80661c5ff800b8080016f1a8cf882b4080164f161c5081b6081caa50017bc834e080c9890006e8805a25c30c01800800503056224801008051e3000b1c80900791ac0006b59218000858b608000a08012bf09a9ec806208039fb00a0a08016039a5c003cd8e34c002a024be8001e08032d101beac803026360400784296840012031c680002025874001c0823ab3000ce48078358a04004ed38b10023604546401480800aab00c8ac801e0813621000738812268146c000a080024b00c7e08050c93d4000340c59e8000808031a9000aa8800a65991c003203b390000a200d54001208001d30352c88020080069d0113d8803c48ed20007807cc1000de1c553c000a1630e00036bae3f4000608003fd016d5880c80805615002db8809c1455a0001c080119b001788807e0801fa5070df48008,
  0x4a8ec012008004190192e48116083823300009881a8080075100445880500840c210003c88454080aa4d0010e0800c02b518007446d960003c158cc80048080cb87000f28810c0800d7902028080c8019b5000160863f0500003c801209de60001a085b44000608002f90fb860802a06d384000a080416b022968802a081245b00183c80427ab3e00030191c400104080156b000aa880d813d138022e080121f20524480122aa738001c0801d87023790800e96c304002808af78300002481c8080b3450063e4800e08277cf0004a88082cea06c02786c731c001c082b0db0004a4801abec1d800280a7628001e1c21ec00487ccc5c0048095964008ca09b040024080239500820c805207bb8800087184f8004c045a800024b4ab1800e4080644900a290803808030a9005800803a0803e6504f11c8024080138b0011ac8068,
  0x2e0344000203efa8001208013c30bc33c801e087a18002405e8200054302af8000408009550157b08008b0ca20001c080990d004c388014544b8000223cb76c00aa0801d7102a538810c08978710000f083180bb320013e1e873c004a080221b00bad084008f2890007253ea340038082448100052c8010080c3d300123c807408028210010cc8004178b54001220aca800080800f43009038802a1b4da400160800dbd0138788014197cf000f4080175d0017b8802a08009351908fc8030a23ad4000e08001fd008a58802a08004cd00bbc48006081741d00066881ae080079d1fabbc80e608028750163f08372080d397001684803008028d90066bc80160801d7b0fa9e080380804adb0159b080460800af11549bc804822cfa4003208035a1001c70801c0a63c8000608001e700b91c80320800fa11b5368801e080aabf00be0480280801fe7097c74804a08038470157b88022,
  0x80514700036080420c4d1c00260801ff3017330804caff788005408001cf7dcaf08042080063d00453c8056034460001c08ad8d9000018831808002dd01afe880fe400ad40304398e74005a08034ff017ac080a20864d3b000054819a08036ad000db8808e4af1fc0006080003d0800139449b21002a20d11400080803f3d01205c80a808017c90026548006a72d60002401e898005875c9a800321775ec0042080025f02c68080105cdd20004430d94800c41ce69000740800e27001c4880b40800b5703bb0080187d06b0001e080543b00801480365383b800248f5060002834e150001e4b266400b40823ced00009c804e0800cb50104d08576080008301cb9c80b6080b6b10001d8803407005000180800dc700d62080c8375770002808029e300948082640800067080008b071d1900e0080ab730062a8805e7123a4000208f7007000028803c0512c0003a,
  0x8043cf00e63480381398f4038e0249f000180800425439e60804206219c001427c25c002a128f20003a0ae09c0138080fb2d0003b4811a0800d1f02dc4880ae32fea400360801b470b10c080029d9d0c001852bde40096c1a6200004080004708001254a14f9002a4bf1140050053d3400969317a8006c080036d03e320806c08020ab01605880161fad3c001208003470062e880080815af30014a8827c7c6570019e092c55700003484bc0c7dbc00540c201db00000480040800b1b0071f4802a058f9800e40800d4f00c2d080200dd9500048080006708003770736a1006603d0b4001e487ca8001008000e508001b707ee2900180622f80018080038f8d4e18805408002810687f0802a08064f700138c803c0800acf00216c8060080078d26091c8020080496d000374800a1ca790000608021fb001674801405dddc000c09070d1000014807808002a57abe44803a,
  0xa99680030080044f0149e8803c082642f0004e0804e08005950046148062081524700040081ba080102110c6ec82241618ac00fa023e500006285f0c003208031670035e0804208004458fc654803c023f8c002a043ab0006c080010708002391266c9002a0ab0ac00641df94c00aa0801b4100456882da26964c00264fcf180064052f80006e08d0a2900001480180fa274003cab5ffc000a080dfa3001a88803c01c530001a08005b3012a0c805e07bd8000085358b0002a08012b300c68c85800800cc752ef8480240533640014096b2400240800935003cbc80220801bd1061e6080140b43e8500000880880800ce515535880260803071004f34803a4cabf8003e08003f50a2d848028d2f96c000808000c1080041902452d001c08006d3842334805c080eee1000334803a910a8802fc154f300010509df0002a080217302943c8044081ae310015c4804c,
  0x80273506089c800a0832abb00016880020800607169d8c8066061d1801780800683010d88800e1c72c400fa08006d9004a28801e08585af00006c808c3f01940018af00e40004080007f06177c800208687d700006880720582a40034cfde24024c082cc1700009c801a080040f0060b0803009d4f73000010807608003d70068c4818e0801e2b0015988222080723b0013048108a8c3940016080458f000d98804e5edf4c000e0800c5b0013d080160758f400781dc9c4001a08001334a92a08264041108005a0800727019cb48088087b5e9000084802008046d30088f48078935d140004028cec00240804159000bf48066080006b0598c88026083eb400280805db9000d5c80020800f6714a9f8806a18be2c000e6afd680028565de80096080026900c48c80140800c4101af3c801c0809c970079a480501dae0c00b2080134f0184c883bc01d720009413d77800c0,
  0x2108401080800b6f00b81481160863a910000b88268091b78000c084c2590000f08026080da230001fc805a339bb0002a080159700b5cc80d608007c9046e30804e1ccc8c007a0800b9b148100801c0800ae752600881320801f9d004bfc8216085ab0f0000d8803e01c6f4002808079b7000dbc800e1351d0001697764c008a0800623002a90801a08ab7ab00001c810e8527400022080358d00066c804809b7e4009808009f5265a3c801c08007cd03e10c802a0b127000260a43e4004608002b30106f8808a0943b8700000c801a4e643000ea10abc401b002911c002a0802185000f98808e09c5e0f00000c800670aee000ae080b58d0007ec801e0803c11064b488090080229d0027a8845608210b9000114800c041a3c00b6420668003a0820759000744808a159030007e02ff4c006e04c2b8002808000ef0800335066e89001a08064c9009344801c0800a7f002d548020,
  0x801a930030d08042036214001c08006230610d4801a06578000482f5fd000be035124010e9f3738009608010f1007ddc80bc0803cc7009df4801e0803f79003608800c0800b6f002120801e85b5740106080fc65000558827c08002b30064e08098100000b08000299dd9b1001c0800761032688802c02462000fa0800b9b0017f480262318600112080fa7b00327c8072080469d0123d8803e08d0ea9000064801c08005e70674f4800eb52b08007803b4280118080013300b7d880b00800b2d00806881c208010f3001814802e080144525fed8802408000e3080012501cb61004a078ed4006c19e94400c00c0dfc5000004817a135ac0030a08026d506eeec8084080042d02f394801e0807c370011888048080adff000498802605fe54004c0800be10069e4803808017d50010ac804208001070113008040025380005a080003508000ef07ff8d000e08040bd001210802407a438004e12c98c00660800af102000080a6,
  0x80055d062ae0833c39ac48027c08002f9080062b00973100061073bc003a5fc130000c08097d9000408801a0be12c004608020b1006c48805a02e02c006608152330006a8802408002e3008010804208001a30d5384803608001a50e90a0801408009f5080b4880460846a750000cc805a080025f025f6880a40801a5101543080a81d0420019e052cdc0300080855d00bbb480a8b20cdc001c01b54c000c08168cb000654800e0802af1001648805a172cf4006a0803bf500096080480801fe7001470801229facc006208005b33f8c78807c08000c10d5db0803c161478004e08001510eccac803c482d6c002a0820761000c90801a16a4c401d2080c5510002e880f01bf6a8005408000b50209d080fc0b182801f4025d500054080181309e678802e0800acf1ab83c8032100018009a08003fb00b22c80bc444eec011e6f9c00003c08007e1004db88066080fdc90007448026,
  0x834921000070804602f1b4007408231c0010083cf400180a3ffc900000c806608027b90005a0842e0800265040e34807c0804f0901bbdc802484cc5400860411c80024080073700b1d080160815e45000ccc80201512ac007608013f3002b388020081ccb10002d880b40827b110008308240080023b00fb90811a075fdc002e083a2010004208024811ff80006080134f002cc48030d62f2400320828b0b0006f8804c62199000560800ffd0038548052080112d18a26080140800fd3002c08803408002ef00c390805022829000960f4cc4023808016690341c483de176898006c0801079005a0080204606c0005808017a500a410802a82dd3c0042165ac800a40a2099100001080169a59cc001a02765000040802ec3000648802c080183b0120b08052080031d00558c8008080009d080015127abbd40240807aa10007f4806c08018370045048084022714004610738801f4,
  0x802d89001f9c80060e1ec8000a134274002c08007d302b4cc80100800883001efc8032081b70d000188807c2f54d00014082d0010000988018081a957002108800a0801843000a44803020cf4c00080805ea50044b480100802bf9014f1c80081c072c006606daf800540822c430010f08234080074f653b188132202dec00240343e401260803df300943084c006dcb0002c7b85780034080069d0d4a30803657fec40018080198108fa2480020381d000160803079000894808c08019b10014548016b5ecc0009e01f20400460d2a68009c08140090000c0801808007bb0060f08002082ed2700074c8010222c84003208015c50128688058084ae2700019880f0080288103b7d88066081863d00099c805003b7a4006c11b414000c530f0c001e0802063020da0804e080124701729480ac08006fd3f1e848260080048b07be848190081be150008dc80020808551004a38800c,
  0x8024d701f8e0800a08017330020f4800808010875659b4805a0800955018088800408000c707c0808050080a1c30094a0807e07b19c0046080b7d3001e78804a094af0d00001c80101b63cc008c8823a400520800ed10290e8805608034af032584803619a9f000d0080078d57a8f0851e5a143c00cc080959b000d04800403f6fc008c0625e4001808005770039dc8012106af8002a2abf7400c411f5ec008408002cf01523480020e0200002e3598bc00240816d530000e4804a066f68008208005cf0db8f4800e2944e80010080b6d7002b3880320808609010dd4804c0800bdd96d0ec80ce08044650004108072084b1c30000a4800a08000f101d2988044082e93f0006b0801c0fc648000c08001cf084420802008008dd002ae0801c08510430000a8805a080119b000eac8140056b24030a080010f0d926085340ee038009c0800047080004f0a2fc1000e085765900002c805826046c0008,
  0x4d0f08000c0800e354a96f080280849b49000060805c08002cf04fdd8801e01e3a4007802a4fc00242484d4000408008a50116f480060802911011b20805c6c2eb8003a0800b9b0273e480540572f40008081ab4f000e5481a2085aafd000078802008051890015888544080028d770970806614a6fc00300802cef007fbc8122080120d00e9c080be1f154400f808a95df0000d48048081b3e90006a4802208000ad08000b30547810032080b01b00055480604f6d840040256be400180b7b1c00320803a80004080756b0144c08056080501b005c2c802213cf50004e208a64007a9357400060080003d0e2a00807e080440b00514480220803f65000840803c0801025006cd880061a874c001a0453f8002210e0cc01b8080103d03fc0484e608016a900672880c4080068500ed00826008006a1009dc0803a5eca7c00120396780036077c340042238608002c,
  0x8dc480002032444002e3fcb88006e08012b90128bc802a080025705354880dc08112910001e080080800eb121ee30805a421c64000404281c001a01a420000408640b1000138801a08005ad058f4c809a08001cd0608d08012ac6584006e0800713218630800c082a7e100018886dc07bae000f23d642c001208000df096d7880480809185006f68803c080121d00f4108046031c2c0054080e0b90005ac8008076024000610d200007008025cd0ee3e08008052d30001e0800ef900394c80880a83fc001208839d1000120802ad8546c0042080030101eac8806e0802e3f002314801e2ebe90001c01996800140801f390168d08028080236304b9008036060d1400c0043d9408460800c2f00742881325fa6e400060800cc70050e8805015df580018080b449003c58802e084de9700024c800eab9c7000640abc18001e0800fad001d7c8002,
  0x805c050073088012085293d00006c80140814ef7001d14802e091fb0001a0b06ec002208005cb04bb5880e062caf8012a0800de501c9bc80a808034ff0064bc843a08278b1000140801e0c754c005e0801f9902e6688072343d1c000e081624f000b4880640805a29010980808a41e59c01022ec5a8025a325dfc001e080199704d0f8800c10db60003c11e4680010b1b35800180802a2f000fa8801408009f70069d0801c08000fb1132f8804e0aef54000e080062b013580801e01e9ac002a7e27d0003cb505e800101a3088004e08eb1e3000054808c02241400542ddc6c00520815115001d58801e0800e2700efdc801a08009230552088064080040f567de080ae08000a701736483020469c003a208021c7001b3480c44c6d64005a0800cb5006cc080140800c0b001658804623f85c00325c2b28001c086e029000030805c085e7690000288028,
  0x800a7b5e3230807408010c9015bf8800a0804357000564808415a62c005a043ba80006085e1ef0000cc80725844d800d80baf4805d60805d7900027c82642fab7c01a48db0f400180ba4ec002404c68c000e05a8f8006608008a599f994802a1751c8001c16c8300032083c259000244802a086468000c226e200018080047f00ad30801e3ce404000c08049e101859c803ac52638001e080030106c8dc803c08033d3018c3c80b401dafc001a0a659800180800be9003fc8802a02eb1c002a0806d3900040080ac5b00f800e408005cf19f7a085760544d400260801d63000a48805208014e302277c804a512cb00036d2595c0018026e640024c2267c01f00a67b3f00000c80681fd794000a054fa8001e02b164000e0b02d00088729360000e0800ce504c9e4806c080673f004024809a,
  0x4d92cc0006080405d040150866ac11f3400240832a7700005480922015900046075aa401866e93b80056cd1edc001608020e70b7ea0803e084fe8b00038c80060803b1103671880040801d7d0128d0806c08c7180056d87d84007e67e7900012080305b000c4c802808004fd4b1a94800c08002ab04feb481220223400054104fd8000608050450028f4809409541f500000c80d806135c004208093c70119d0808a080032b13d7fc82d8144ca4005eb3aed0057e3b4bec0022562bf000181b75c00014080d67b0002388024080229f02cc308096080bde300019c800401ab8c004a02f7e8001c08002bdd73bb080440803e4101e818801e9f0244004205b348007c08003b3003e7080720801ba7006c9c801e166a1000020808ebd0021bc801ca907c4005a08000f108002ab0373810006080076103fd5c802408006fb50ed4c800e0802197000ef08010,
  0x8000354c1a6c80120896aab000018803e0801feb01a5f48004080043f1dcbec801a08024c5028460801e08001cf03a354801e22be38006c0800463008770801608002770074048134080006b02d1b4803c24e63c006608000c7080059301d309002a0800b230459c4800a0800049080006b0355510014089708000a0ab5e7d00000c8006080094300e6e880380801ff300b8588018080f95f000268801e14a91400400800e090016748704129af400ac2800003ce0054c08c0802485026174800c6674cc000a080127d0424988006394e9c001895745c00660801e17001980804e0baffc008a6760b0007a0800eb11e8b84804e8b7cc0006608016a9002014801e0801a2d009d18800a5b482c0008145ab400ae0804d050277e880186d08e80066080599f002f6c801202c428002e0800a994894ec803c0482040014082b34001210265800a808efb33000028805808000710bafd88006094c5c00c8,
  0x87b67300017080dc1c62d801520809e4028e08015410012f8802e080015b0f0dd4802c080259700373480780bd2077000004800a8a5be000080800773002fb0801006f6900018080024129a30080326c2f0c0094080079d0aed4480268e00d8003c08012cd00ef50800a08009a3013c5c80321a75d800169481bc01b63022e0002a08021fb001734801808727990001bc818c0800c910024cc825a0f8ad0002405d06800e2173b14000e17673800be0801f91004d4c80ce0802b7b07f5108154062bc80126094fe6d00000c800e0f2e00003c02df5800240520c000640800ce301be58802a1474a400089db11c00040203f4007a080071f0241b8802e0805c87001a7c80e0108bec00b22737f80062042004000a3b0c4000681695d000be080cd930004a48708c3168c007251eb8000920808c3b009bcc8010,
  0x2f7480098080f8ef0000e882ec08001df058650801e077424001a080002f052000800a0800c9d0247bc800c3a956c004e0805e390008b88050080276b003418800a29b4640038083dce50000a480a8936b6c00107a9f64001a9760f00010170bb0000e04ac3c006c0456f40142080025708005170158e900380813c79003098803011ff4800ba0800acf00bccc814e080062f02713880020808ba900053c808222d2b00018065c40009e145b4c029208005770032a08176081e71500019480b408016bd00367c8028080030514004c801a0801a03003c28804608215210001a48048080213503489c802a080007f08000c521cc790194080175d016ff08066020684000a080006b080018543cdd1000e0921b4700001c801005940c000c26216400020d4318008210a31c005a0800281048000804a024c1400ac06a82400de0b230800440800e6b0039d081900801aff0046508110,
  0x812761000170803c080120d2455e880220806c9700c054808407d01c005608005579bff0080280800683005190801408000ef0756e880520679a400126d59c000300803139090d20807891b1b0000c08020c501222880a408001cf01d57080040c37c80014080017508001b701672100046bd918011a0801d9503b87484ca0289100034080a295003498803c4f827000301e6630000202b0b4003408019ab0082ec8054088b91f0000548054080d51300039c8242c980b000543728a800100844bcf00043880080d1008002a47d394007208015c501aa80804e08469bd00007c801c08000c11923b480120803b9f001998800c01d3d000902fdd5000da080a6bb00088c80100800e6b001a34807411f96c000a13f080000ea7d6dc007008085a90003fc800e7569880064080fd6d0007e0800e13ef8c009c08000df05cee483460969c0018e020fe40016,
  0xefadc0016977298008003b788001c080020b38d6008104080427d000b1880fc41720003960ee53401a208001190800595017eb1001808000e902352080a8082709b000870802c08046d3025f7881ae080972500032480a40805e130002d480041bd7ac00064e5d00000c0ca008001e08003a9004ac4802c08055f30002ec80960800f53017108804c565ef000ae0800a9700474c80060a2fa80078080904f000708802a080017f023904805c1643e400121e0628001cb20e300002080100f01cc9c802e059250004a1ad454004e0800139017840801899a130007201d10400280803b1100b66480923bb8c801e608005cf209b1c80480800a9302af34867e22fae0001208129c700182c804c0819237000c9c800c08001cd08002f500d14d000c0802c77000fe4806eb26eb8004c0803ebd00270080060800db70257dc804e08169d3000d388012081c1d100021c8008704294005a,
  0x54658c007c080017508001df01e9b5010208002d726ae8883863b4f04006c08107a50003ec801e0803eff0124788034081b30d000210800e04073c010056af6c0026100010701c988802410e0e00018080118300103080460800133802644800c1eba9c003808009fd06a9dc807208001bb01041880061ae51400c006178400d0080001d255e7c800e3f9a7000220754d40060840edc0056080006b4022c080b21d1d2c021e08083dd002da0809008023450c3380804e08276f7000584800a080364d004ef082000d5bf0024c0801529068548838e0800623002664801a364898000c08000670262f080224836b4003c6fdaf400322469d0000602c36c002868f5740008029344004c0802acd00e6f4806c0802359000d748006247248002a0801f9900648c803c0806bbd01719c802c2af9dc00b8080001f257ab480568e9a98001008001018983988002,
  0x9a5ab0020c64a6080198080052f530a6880642c3a0000428a69cc001e0813e650009c08014319ca800640800a39160b90803690b274000812cf14006c08041b7048cbc80100800f43003a74806008006a10bc5d4801408008f50d6cf480040803167018fcc800807723c00c602d19000227ed884000e042a700046100ee4006e0802443009dd8805e02901c018e383150068a0835b4b00020c802e08000c503354080140aad98006601abac001607a8e0008a0cc414004e0801675006db0803601bec4003608039eb001a28801808007eb001f988020082537b000278803c08001a301ba9080040804be9000408802a080085f469b3c80620231d0002a0800d3f00620c80be08082b100294080327948ac0046081e3d70002d0808408067790002e88038080013708002ab019499014e080723b009774801a0254f801361c4c7c01c2080c7310051a88002,
  0x853d890000b88006020dd400f40801cb500b5bc805487471c000808009f552448c801608002a500add0806208046d500d64c8012081de13000308802408003b9004540801e0369bc009c091a3c001e0804133002f3081600800aa900b5b084ca08001af00c73c82227b3bd8001c03f6c0006608020e7036174801e1357080014080123101add0802e8d0fcc000e09fb38001e08814d300002c80461c7d3000a808002f982080080240801c4f01eb28800601effc00240677dc0008100002f476f84804004d244007e080067f003eb8801408007cf0053b080540824cb3000098806c081bded001810801c0de04800140a1f3a7000010802478c7a800544937600100080c905000720801e1de02c0090080052f03939c803c5d4f2c00180800e3b001f74801e08070570055e0807808003a10059708132078f6c02ccc456d400c401b42c00bc284cd40052,
  0x8082850009388076080341305f3dc80380800e8f008dec8040080657d00069c80201bcd94012c1f66ac01620802813025240836a080297500d26c8002081a0cf000488810c080058101b39080ba1e28bc00180805e5702247c80e007854400460839d750004e080a2068334012c9f5904011466d26c000c0855df50000548002080416502c00080121d8ec4003008554db0000dc805a0800dc70205a8801e0803cf10011bc80460805189001e00800c0800e212d0f488002051d3c007e0800eb9002af88030023fa8027a0800301525c6c8246080064700523883c00850f1d0000488032080afab001a44801c8b0494000208000890b6b28804c0800c730a8b108032080016f0bf4dc8048083ec890003ec80a80878fc0018d3c92400060a13b000640801b05094f98802608ba95900002c80360804f250015708012080444b0003ac80360801e070007c0807c01ab3800680816889000178805287f3cc0086,
  0x25c84003408278a50003b480300800049d9d34c800208e6da9000040805e080033d062a9c807a0800ad9031970805e115e9c00ec05367400520800fa729a5e880020bbde53000004806c5baffc00de4c0840000629a11c003a08095bd000240802013498000340808a5f0002288062085e46f000064807008000bf016764801a0802a9707ff4082e001b780023008000b508c360806a0847ca50003fc804e08005d500f810803e080018d08001cf01f48d009012d76c0012080244d00f8f08012080082917a41c801e08075a100ce9080ae16d81c001008005ad004344801e8093280338b80168000408010a50447608048080103d004a108030082a079000090803c0637c8001aa2d82c0058c6eacc000c8532b40038081515100364c8040ccf2c4000608000710744008032080178d00afb4801e1a9960002a07009c0024080972b000644803402d924000c0843cfd0000548026,
  0x80184305d8d0803607c374006e0812fe50019a8801601d5ec010ea4682000ae0279cc04160800a7b61d66880041a52f003d20800d3f001164802a1be4a80036970d7c001e08001a30353d0806008466cd000090804e083440f000114805c0803acd0048f48012080038f005038801e08028d50543748012046f78005405a250004e083e4f1000094801e066ba800120824d310001cc8012091010000c12338800360800be1024d9480cc08035b7000c04804c11838c004e31fc800002080a63d000304801c060564001208000290b94608048080028700aa7080f008015370139b080140c1148001c791490003c0800e8f45fdf8800e7b5dbc002e08077ad000d20805a080056500cabc804a08001a301fc7880060801c450056a4803608009a31c7b60806c08004a34bcd4881c004a9e8049a02c1a4000616b1b80094080015d1217a0802a025dc40080,
  0x8001910ae5a080b61d011c05ce080013308002a50344b900021c542400480807d630001e48010d87e6c000c0a6cbc009c225c9c010a0811645000340800a512844004a276aa80042022c9400d608000df08000ef0564d9001408e2ceb000040809a0a848c000608005ab00588080de50b37400180800821871d1c800608019b500ca08800c08529eb000090803207cef400060802af1009d0080400828387000180805c25c0b800e208010f300a1f483a208020ed0038408020040e80022e04b3ac0216080ef950005a8807c0261000014317138002e08007570033e4804a019be8001009979800ec0801b37009290811a036e3c00102c1bdc004208a82dd0000a8800edb9c2c0004080183700a6bc80c6a31178006207b784000608b98190000588006080195100139c8028031074006c0800cb91e234c802c080fdeb00013480762891a00018,
  0x800359c25ce0803e08000f10800823010c65007008002510800599007a35003c0805c0900522c80060800059040740801208018f500eae4805c032014000a0802eeb03b1f0804a08010732bf8c48090081f9bd00050c8022080052717b9c8814611160400ae31cb5000521f176c0014179efc00460a2bb800060e67e4000e08071ad01b250800a2985e4004e0860b3b0000c08024035b0800f005ae5801385bff68001408002b3006e00801208021f5001ea480a625083002220800f4f0e040c8456080006b023be0806e440f5c0004080025f00bfac803208626db00003880b20801ea10980dc800601b0d800742dbc00000a0803d7b02b0a48074064b2c0016272598001a329e7c001e080013d014e78805a08014bd022a3c80221861b0001a04734400d808496b1000124808a04c9a8000c01f52000280801bbf0152d0815808013eb0d6d2080186648d00028,
  0x802c0903087481fc01ce6c0248021ed400580330240024080bb1f0023ac803c08006110800665002785004a0806265005800803001a72000d006a200008607e7f400760805b25001f68803263568c002a0805471001ed080280579000002a4051c004206dfd800c601d00c03c608041ab00a120801011cc4000ea6c1dac0030080abdd000c54808416880400e61965880222069d3400480800133054d9c8030080b66f001b94808e080217d000c78809c0963999000030801e042b7c002a0800fef0023a080321a674c000c080082900b134806a0801ab101ce9080180807195003720802a080154315434480600805fa10003fc800e0811069004e10807c516f480096038244000c080215f000b04800c07059c0012085843300016880180803f0d008cb880560800c311cd02c80ca08109750002e8801e0c1e54001414536c04f8183b8c024a,
  0x858819000240837e6aaebc009608003b30fedd8803e080059507028c801008033070077c480c818527c001c23a6b40014053ccc004220f1380040080007108000c504a9b900143702e0000c080b76d009628800c080090700349080780896955000040816001e60000ec060e78023e0806b0f001584809608045f702628080f601faf4001405c9a4012a0b2338029408046e5002a90801a319b14005e08017a5197400800e08013870050fc803061d17c001e080052713b578803a6ee32c0002080470f00037080340801bf701423880ce84dfac0006080032b01684080100a91a0002c08021af000a58803c049c90001e08002ef05381c801c156ad400d2c897d803ea4593e400140d1dac0010082dc4d0001a480140801a3f001f7c80405677a40026080352d000748804208325df00022c801805e324007e08005d5002608800c3570a0002a,
  0x70ad94001c0d63440002091f0a5000010803c03b8b8004c08014d50022e08006020fdc001e08797290000d8800ec05a14003c0802ba900429480246464cc00884ac1e40020080a6c100950c800a08015cd0025688020186838006008173f3000668800412d5f000381f7a20002a08146a5000e2c8636726e20026408079250011388090b45068001e080e1f7000a6c800a101958004a0801bd1006ac480280f054c00060801541065328801a0803e0900140c80100800641056acc80320800283140780804608003050b043c802c084cb01000034805e0803145008e2080744fca98005ecadd9c000c3f447c0008085e92b0000f480280803d6f000b94800c1cf5fc002a08002a17a9688803c0800f31001560800c7c2b8800185fe728000c49278000660a9944007a080501d001b408154080016703b6e8805a7b534c011c1e40540136,
  0x219b0008eb35fec006e020be806fc0802b8d00560080840800da30206488004080e7cd000b708024955c680012080921500360c80b444513400725cc56800260817c57000a64801c0de144002a08000ef443d608048038430003c08003f503d4b880068a0c2400240802a5f0027548018029cc4001a08268d30000e08012722ef400244bd4ec002ec0b9e800184ccba8002c4c5e90000c08016a9000d888060377788005e08057b5000ffc8006080015b01383080360805c1d005c64803004f47c0012792fc0001407163800460892ec0008022d240070578f640162080003b35a8888312b65fbc05521b6ab00008612880003a08004e1075a8c80c206a6480042080afd500025c80043b4c840026a910f00018298b8000240e50d8001e18e494003601fc900012,
  0xa877c002a08acff1000028802a896adc001c0803b9f0322bc80020330e800100800e7d0a8dc88090497688004e08010af0133bc806808004930a0544806015f02c0004044b44000808014d5005bc480060434a8002408237370000e0801cba799800ce6e6074007008000671bb5d4803208033cb015338801c038970007816272000660ea63c010408023d5002a94800a080003d0800283137299004e080025908002dd00732d006e08c106d00008084421d73b401568537700008021bc000161454c4005408016e501bc848032080060d03e04880780204380004080010f080013d0140d1001808384970001208032089655100001c8052031a28004e08004450f8394801407c60c000651c44800ae052cac001e08006ad0096708024081dc5100015881327f71f4000a0809c2b000bd08026213b5c005808018d90d8414804808355f3000774801208006cd3a02008008,
  0x12747800ae19de3402dc0801b2f00095c8018093a040022a34a900008c61420000408000956f53588056083f3b90001548064080158300495c800e080269f00c478801ca8a1d0004e080024101f11c805008003fb0800529005a65001c77b1c4002008009e3322d8c80300810d1b000e1483e213dad80030086bfab000078810e080026b0f864c803608006c5003870801202d00c00420f286800ae05d18c006008008cbd91f4c8014639c2c00220800dd33a2de0823008dcc1b0000408028082d15d000150802008002237d59d0804208134510027ec80040800cb54dd084801477b4bc003c0802e190400f480420800d2b1880808004080071302cd4880600ec388003e08013490fa6b480b216f4b80314080023900e0508022024f8400260809e950006e080340800f590021a884ca081acc0024cebe440024097feed00001480760805bfd0050588002033914009a08010fd002010804a,
  0x810ab7001fd48044081444f002ffc801608e6491000030813e02d0fc01a4169d3400380800a210159a480fc04219400480eb0c4003408004c72eb7d48072055788004a75ea74002e4263d80006082695f000084802608068d70005608048389a70004c081836d000168803c0800061029b80806608066e30006e480c8080025f009bcc802a12c1d00030082874d0000b080b2080064d00d674809608026f509b460824c080d211000288841c4044d0004813d9800024044588004c08002a103b7608032080460101ffc4805e080024117a18080242c1d3800060801c3d01aacc801294f4b8004a08254d700043c802807a6040078088136b00006c805008a1a0500007c806008092c3000fbc801e077eb8007e046aec00241808e4003403102c00202aed04002e1300b00026037d44007098367c028402386c01ea08009a92f98988068,
  0x800a6f02455080240b89180022ce2d1c0006076b7801940800c95046150804808021fb000a4080109a7220004408013930224a88024080ba7d00035080244dca88000a0800469156954810e080060700a848801408d950001e08026d5000ba4807c080095f0306fc8032080014b0850588094045ff0006e107374003c35ca34004c080b9ef00048c805c081456f00094c801e0815b89002710804eb1017c01ba08016cf18fd8084c4080490d0069c8803403e790007a080819d005e1c804e08000952bdb00804c0800f29001698800216984c001808252df000a84804e0801e0b000e088034083401b0003f0801208005d1005c64808029889400843316c4004c03917400960801af3008dc0802010006a10a6900806c2b4708002a08013670e1f64802a0a3d8000340802417025cc88024080035b025e90802608008e92072ec805a026d1000fc111728045608c65350000148004,
  0x5f238015603096c002a043db8007e0869fbf00008481aa0247c80276be6584000608004b103b8808096080078d0079a4801409bb5400720800683013d68803c0987b43000010801e081cfdf0003bc804e08007c3002b88801c080429d001a40800202764c002a08531910000988040080033d036d98831208012fd2620a48044024e2400d801b1f4001e07b310007e08003b90265e48006080e7f10001b8806c5ff1d0006a24074400183c46ec00380bdb833000004805404ccb400880800493042ccc801872c2dc004a082af5b00068080120824ab500058c803c709c84001819a02c018c8dcf34000c08029e300178c80a20800d3d32e9408100080002908001b108dcc1000808004d5010190800a2f892c004212cc78003808014a100449880580807d1b0148c8801e08051e3004e24807e08026530054c080f6401f64012625ffc8040e20f19c006e,
  0x9dc46c01cc24c33c008c080079f08008bf001e35029a0ad9c8026ac2401400600804b1f002e9c804c084cd570000e48024045f24001e08024f5032028800c080074f0159c0807e0822fe5000abc80540801a170017dc801e654120003c43d328002608073c1018ca4801c080167503aaf4801e01c578007a03f3a400dc0801223194e5c808602801000180802c41002540802a0800277173a048004019e6c008a078f300020080af27005cf085b009e250000e08705c00041fc5240018080161313bb94810a08045bb000f6880a208022750e0ca481261a8748000609439ff000014800408420ad0000e4801a0801b4f0019f08078080017b022880805210f0740078080cc5900054c803808103db000d24803632e7b000162da92c005490c294003e0ae4c0004008000ef04224080080838baf0000b08016080387d0025a480d839cb64006208020ed0044308064,
  0x8049e70017a8800c0800b932f75b080a209cf74005812aa34003c1895ac0020a7eafc00243fbcec000a048e28001a08041330083bc801008041ef030174800e0a0628001264e97c001008002a10d824c8042080021d006930800e92e61c004208145c7001150817a081a5a500220c804e081413700014084aa080623b0116bc83125d45080022080a351000d8c802c08003b90a31d4800608086ef00c220803a0804f6d000e1c800608042830125a08018080177b01d19080243bf5f8002411f2200102035a6c002008000e316658c80280a4778100000c800663024000446cd948000a0a7ed4000c024f54001877a144003011dd8c005a02fb080014095fe000ac080038f003fa8800608000e5080010f011b5d0014081bb400280801f4902db7c803e0803e29007868801c080001708005930e8ad10066025bb400120800641037320808c022a38004e,
  0x876a35000064801e0c0418009a0bbfd40032080013d02098080220811d4d000114800e080049d0108e080120802b27041294807008189f50006b4806c0800bfb5a3534802a0265b0032c2d7df8002e86b88400840571740494080173300266c80a01c1e2c004e08003770083d08084080263b000a988014080012526e40080880eb4100032019ce40004856374002c0463b4004c08005b3011c3480084b8a64004e08096a7002f08800c024430001202a544005ed14d5000125a603c00120879ec500007880320713cc0054954c1c00420801b9d00228880ca0d119c00121a6ee0000c0801b6b1f78988048055c9800620800be9002ec480d8080016f01121c801e93638807e4080d7fb000240800c61627800720981a5900002480381b3ba400163d4ad8003002749800180802d070127f8801286d3e40056,
  0x86a9c004a252db801f83498f803348111d0003c16a0b800140cc6b00066beb34c003a160890001e08000ad04c59c803608078fb0005588006080064d24c12c803e0d9300000a4d8e9c004a0800e270339e882a606595c004e080089f00343080780805f770002808028da34f00072081059d000b34801e0802af102e0b0804a01c57c00780803925029fd48016080121d016620802a0d698c0006080002b9900008072080def500581480ce0801da704028080bac79c84000a080025700a548827e0daa1c001001a6dc001eafa3a0001e080cf6d00810c8002038ea0006429998800360815127002c04804209db48001e080139f005fdc81ac022274006608003df015658810e82eac4023e08118b5003c9080da18425c0052097b175000018800e751dbc00667c2a900052080094f03a1348024080147503cfe48098,
  0xc44f900006041f8c000a080109d0b22f080080800a3d162d00802e0801af300a29c8018080b1d30036cc802a080040725aee080020ec9d4000a0803feb04bdf880481f459800440800709001fd08006088450f00004c80244d89ac00100bd984005a08139f1000258811633d48c0112ba043802366b940400060800061040300801208010870039a4801e080c8030003a0800c0fa9e80004080026913428080180818b1d0003f0803e080189b00169c80241d18fc00d60800b9b3ee920845c080074f298a8881b008dd1d3000018803006c5e8001e584544003001ec3c00ba9bf388009e770eb4005ac94cb80010082788003c08001bb1f58d080d2080546b01344c803e080060d012250801c0800d0f45f7c8800e08427e100052c800a08044a5023298803e0802d4900088c8036080095f17c7e0801e0c9e0e3000004801e0a20680060237248003002ba180166,
  0x8000e5061c10800a0800eb7007b84803008088930027fc806e084319500038080ba0769f40022145ba80024053280009608002e700eb44802c19bafc009a0fdc68012ebf266c00120857bd10002d8801024bc58004820389800b408006fb0339f0802c08027730006e8801c0800a3101a520803008000d308000e902ea41000e08038d50165a4809c081ce0500044c8046d837e004bc08051a7000b888264080079f09ac20801a0e572c000c08003e501daa4800c1aad84007808151db00019c8024080061f58fffc80040807735000cb48026080024118323080245db758001608000e305498480201d9c44009408024d7000924806e7fd3980058080f21b0001f8801408115570004a08016507c9c00120578d0000c08004cd1ad588803272b53c02dcb2c81401d8386fc4049859af24003208033470006b8800a0800bf58b932c800e60b9d8000a080ba250003248032,
  0x239e40024088648b00004c80c6090020100001080a60800089040df481dc0989140274080033d0083dc8080080288100105482da577bf000de15f99c002a08052130011a0801a080e90f0007e480cc2c11fc000407350c000e0dd750003a7fad3c006c08016f90015248024162a2c00780800ab5cae5dc801a08034f10004d880220848ce50002c480320adab000100800125080016f02e59100620803d2102cb34800c8d223c00d0aeef040038080063d00a87c801c08034c9021f9c8006080015b0222c080206356000036ce2f1c00640801df50011f4801a080002f080005932ecb9009a08d2f4021008b2fc00fc0803857073704813a02b01805aa080074b1b37148020080062300583480280472d4001e0f18d800360dece400260857437000200802a424d3c001e820490000a0800443010f44800601e8700020080018d0487f080160800089999b7c810a,
  0x80004308003d113f1f5001e0800233007e60803808005950a00f080d00e3f70016a08255f10001cc8322080463d03eb388222080510702b1ac802c4b286c001c08fafc00722a7f80000e08016c3103864802a080438b00055080840535a8001213838c0036080007f105f088006080d37500049c802a16e57800460a29f7900000c800c522c240006080007105c238800808b9779000058801608008ad0ce16c800212c2380118080025900a36880480800185086508802cba1150011e082fba50000cc819a9c4420010808007db249e3085e00472b000060af8e4003c089034000208017f500b338807808012cd0b28688004080006720e650802c0800e17002f48800a08001b10089f480020824ec5000460800c74ef18001008053b9002e98802c078670003408001257d86c88006080089f1165d48002080fd97000568800c1072c000102800003cfb3e0805005f000001e08002b35c90cc8030,
  0x800287049b808012082c3c9000c44801604a0d0009808003df5ec10080d8080263f0058708034080061f006ca88030140c58003e1a213c002e237150001e08005d5093a5c802a08000830d7fa080500800b5103bd80805201fadc002401f2b4001a080a9c10002e080280546900012a1c90400d20802be70581b880b60801445077b5480c4080010109539480020800cb9164e308060080038b190ed0800a0806c550017f4805402cafc007e0802753051be8807a08000830b8b1482ca05f8f002b87e6b2001f8026d500030025f90004c0800b03002358807208000b50800371034f2d001208004250301b0807a39e06c000a080215b0d7e98800c08009050074d0802608a84e70000bc804e31a4e800481edbc800760802b330470048002aab7d8000a1daf6c00060800b8914cd18803c08b298b000090805408209801d60813dc9000134804c0800d2b0027848006adda98001e,
  0x2da14001838f5d400780800e2f676cec80f8082f5150007fc803408012710673bc800608004090048a880480800bcf02d888800c080022d4c65c080960800049080030103f8ad000e0801b2300baf8807c080001f08000ad17b8010008080143b0016d0803a084720300018c801832186400020800c0b11b97880060800a61002a4480d2080285b0020a8804008000358b42f8801a0ef77c026208006171b8fa083725a2b14024e080065500782080d00803085037500800e252404001e0800175045bf8809a10067790003e4802c06f91c007008012b503407480600818ad90010a4800c6d4244002a0ca230002c4e15f8005a88ac3c00062a4b980012a5d2f40060037894002e08006ad003ca8804e72374400120800e09004b7880480808c390015788012080335b03d98c8014092bbf90000148016080001f14d2d08030154410008605c41c001808319850005bc82040804531008ef4827a08b09803ec,
  0x804c07000944800a0800c891c97b8800e02b57c0024080021d00e4ec801e0ea4d8000c028be000360802149020a74802493f88c00c00ccd0c002e0800a970176d0838a08011a71414d48018080727700363c8014c81c7c001e0a68f800160800083c9a644815e0800047914380c01e08004bd014924803a0debd000600bd1b00008a9bd00001208001f3110c9c803c0800f5b2980c4808e1582c80146031f94027a08053ff034c98800201e4b400240802875002abc80485830fc00300800a7f001694807008b8fc00bc0602fc00783170a4003a0800089080039709e1f1003c074cb800aa90bd1c00240801fa5000d948018036154006a080585b00058880181bc46800424692fc00424e4f8000322106ec00a80454e4036a08001b1617b6880080800cbb0201e880041b0ae0000e0e24cc006608042e303a9588046,
  0x1610d0001e13fee40008b6ec3400760878be700004880600800f250040988018168d68000c58f110000e1e2504003a04842000ec08017a520f6f8801852c3e8004201b1c400be08008f50195d880840800e71001590800808008bf015980802211604c00d8080062b00635480c80802ce300a3b480600805b1900176c836a27a488001808001a51438f880a808017f307ae68801402b0c0002207b4ec0072080082104df2880b608002dd08006f1005975001608000c50a950080200fa7c00030154ae00358087ea6f00009080d20cb34c0002080e81b0007a8802210000c771a984804401d0fc000a0807db700d698801408001c1080024b07a901006c0813d5100048880d60825ebf000d14806c43749c00200198a4004209c5e000360394e401480801c3d00e9c4834e0810d2d0035888024081385f000300800e08024a1003fdc80221d90a0000808007bb024d108012,
  0x21928013ec6b8e401c208003a10077d880340800b470f3240800c06fb28001a04ef340054080c9190038e4803a0801e8f01f4588048080109d00ea48815008000e308005cf0251e900aa080d8730001f480340654fc02fa0805f3502680880148fe87000780ffda000182b23d00034271668002a080011b01223480242cb9140092026708002e080ab89005a3c81160a82800480080072791c5808028080011b0e12d0804404b8a8003c6002b000720f72a400160803acd0037e0806208018b3006a84804681825000485612400042209cac0048045d5c0008af9f9c00ea020608002e080dcd500012c801804b93c009c08008151db62c800c0bb8fc012237635800460801cf9010bb4800c0825d8900084c806806ec5c018a080483d000f6081b81aa5b003c00800c611bebf080480be7200040080008b022f208018,
  0x80091d632628800209931e30000148004409b0c0012080122b01af288012112f7400800590a4005208007092807d0800e080266901063c804e0802b69007f28806a04a82c009804a81c004e0803b0304d0c880ae80bc9401f20c0008000c08031390005808046080222500a8b48006d0fab8000c080004708bdd0803c080799100133880aa2586a40090080183501b82c80a0045c6c004e0800959083c2880d2080d03300896480c0080269b00ab84806c4119840002080564d0002c8811e080028d333c54800e60ed1000be0582e400380804f2d0047cc80760c1008002008039bb031b288034093764b000030804e06ac5c0378080055d02031c80c808055ed00036480226b5b3000060800329244d94800208023f301e1408036080538f01f2ec801c080048b42f96c80aa08194e9002258801c08005bf0089d080aa04cedc007c025c1400740ba914002a08148990000e880f0,
  0x81152700022480160802e190015d8801e053ae400442467340046080100f057d9880140805f9500368080ba316ad4000c0945d400c60800bc3066bc88028080074baeb778807808095170001c880660884bad00003c803208801800580800be9007818802ac8d78c001825526400084ae9340010080011b14ff1c801814d63c01460801efd0254d88016080230313455c802a080968f0015a8814c01ab4003945b0338006c02b440004a08000b50c5dc4802a08011052876188040080005312cb28805a0800fa7021e4c800c08000fb01ac3480140809efb00a6f4805204b9c000ce11661401060800b6f0235c8803e085ac5500005c80644f60d4027208010a503de1080280a5420003e6b3744005e08015411ef6d88006080030101ed5c8032080292100e03880225adeb4004e080002b067a58804808153a7001188856c4cf15000343403f80038080164f0597b88058,
  0x80013911d2d080729a9d94000e0805f5d003a9080c4083bc2d00046881a001e028022e080a5a700a43c8004080043f296e5c800c08027a701dc1c801803174c00386f014c00309efb640028080005308002a106cf55001e020f40004e08006a301e5dc80864e227800100803c530008e8803008019cf0075488002080010f03805480b808075a7000a748062577a20014a08bef2b00005c833a2102b8008c08400030005c080cc080145909a058800a55a79c00b40540e4001e0800851011250803008013191cb510805a03ef94001e076f20004a5d49dc00402415fc010a1612e8007603105c012008182210022ec800808008f5a90cc48036027df0005a080fd9f00040480120806d7b004da8807c080007f1bf78080300800a1f00462080840cb9b8012025c7580008080181300af28803608008e104c49c82e8080124706b144820a081e87d0016a880280509880002,
  0x8001d308002c5007bb5006e174ba8005408038c900cac080640801fbb0050b8804409a330031827d840001c0800f4d310e48803e0e7e6c0052080008306403880320803afd032d7481a2080191b012e40800c02644800f05b39c80018080052f0030d8803619e2dc00ce01a05000ac0804bbf00e62881f20832f770001ec813209279000262427ec001e0801d69043fd8800608002e70060148024a7eed400a6078168006e030afc0048074e9c00822dc4980012084e55d000384800c0802beb003d14808c080680300022c804268bd80001808002097173d08136493f44008c0802db500128c809403fbc4004e08001a39e8db8803e18fa4c0118ae29dc01b8cfbc1400720be2280018028f5802401613c80136080862100039c809208020ed045da88084034b40001608000e90268ec80120822b970001b0802a0806e030002c48006,
  0x8074b7001734800e1e0e68004208014cb0014b480520dcbf000124056b400800dbe7400420800b6f033ed8801e0c4dcc00283113f4007808023bf0015e4801e0806e330037b0806e47b6240072080a1c50018d084300801d89004bf0803c69e358001860e65800500817e37001d48800a03c1d4001a08003fd0cdd20805a16c22c0040101b7400620c4be8011809460c9000018806c080061f66de6083eca861b8003a09920400384b2d94000a0806791008490805632f4a400600800e7100dfac801e3b76f800b86ace78003608036d1000f24807ab59078003c0803fe900136080041796880054059370000c328ae8001808000c108001cd0159d9001a080b449007d8c807208007c917b2d082b815a5e000220a53c8700000c80c6052bf00042c6ac5c00020928ba5000028810e080009508001250274fd004e080017508a9b08046,
  0x80050b1d9550801403797800240801003012260803008000470800133199181003c063938002a03a594008841058c00080bc7379000004804208008f900ee10802e03a1c4005a0800281077100800e8112dc012611efa8007c0812dcd0002a0859408003a18a07c8817608005f34ffcac8040057b4c000205f488001c06edf0000e08583f7000074800a080cb99000120802a08001f3008154801e075cf0001a08d199f0000148078b1eeb4003a08004eb0522a880c2024aac003a01e780015205e49c0034080035b0109148026080658d0024e8800631b7540006080033500e0b080160800d85007fd4808c289c940066102b0000d208003ad003c4c827408008e901b804816e0800a850022f880ce080896300a6fc8148152ea40038b126e400220813753001cf8809e0803fcd04a7a4809a1ecb88009207c9ac000c3c4fcc00c40801f6701a2a48048,
  0x80bc6f00033480460801ec50008708054082434f0002b880140800e95049a80803a0800eb704b1ec8050118bdc008e01ec90003808010850042e0803a08001e711a69c80360800b991a46008020080246b037cc080100802db50018608032515464003a08000a303715881e605a2dc00860809a7f0008f08144025658008a080083f0c0c4c800a080064707134080980208d0021a08001514f9df4802c0804f810017248244080dd1500612c8012080025f01324880604e29b800141cf2b0000a0287dc0090080ae13000804803e0922e8700004080040611b8003849c74801080800137080043f017c69002a08079d9006bbc8052080101f0276c080561056d400104a32a4004208002e31d2d1083cc497448015e05e034002804c9a4004881ffcc002c0403ac0018080c691000dc4801c080454903c924801208000df08adf8816852dc88010e08007c39eb11c8098097bbc0076,
  0x801127002e94801e08003e5005c50803c41d8d8000603d13c001087989400080805b3d00059c80420804289000458810008021c102686881382e70580096080042528ee6480f808003f115a1bc828c080062f050ebc81ec0d0f8c00ba2affa80032080b23f00710c802a188590002a0807a7d001384808202b99800ba089f73900003c802c0b358400180806c5b00082480100800529160944800e3f1fa000a2081c3cf00125c8066081bb2d000a9081380805ed9002f2081200526a0004c0800955024a38803c0803a03063f9080680803c01001840829e082d58900005481881fe83c002e0800067080046303289900080828f1f00041881369a197c000e08055d900620080a608005ad0b6a248048080013900e0c480260824709000158802a08007c301b5e4812009ed4c001608020ef00a398800c080334103d500803025f620003c0800125018df8810208004cd021ccc821c0800f4f09a3a48140080653f0189ec8048,
  0xb12c1c01327bb1c000f00801ec7000c60814408005032cd7c8803606bbec00d4053b840006579ab8001808128d500074880240319c000180803edb002c508036080263500145c8136066c78023607f75c00400810ed90016148014080387100115c801e29f078000601a7ec009408099af0038c48026082243300048880a8ba698800f07e22880022272cf4003208011d1001eb0801c0800b650026e881d633efb4008408023f30221bc801208036e90659008016080035f966e94802a08058b500588080120b2c44003008000f11c508483de0a6a40008c08ea7f100002882923ef31c00500226540036081591100141880160805747000a44803201ba48002208000590677ac80a420170c000a080134f3c1de88080080059500318880223c2e1400a805ebfc01ec0753cc001436878c0036070fe80018080139d0a49688006,
  0x80028d0ed6b4803c08007270506c4806e080069d00b8588024249b50001805b4c0002408004cf04745880061d06540018243d0c0042025c7800760b6ab4016802d81c00963b1510005a35b3ec006206ba08002a169204001e0819c8001c06ab30000208005ab004bc48070080628d000504800808227a50009148030084dd4900026c8030080009d032af4801e08003d1176c60809c08009e3001828803c0800f0d0068f080d20330bc059e08019b1003150800208132a100014c802406ea140012084173b000520800c0810cff00057880042b6080001ecb4084001208017e10029a08006172eb4000c0800029bc6f4c804a1a8ca801f20e3144022601db6800620b2994000a08023f9018060803c04d5f8003c279570004e082c0a700024c80203a9274002a0808b5d001ac0804c08ef380032031cfc0190,
  0x110b2402fa0800a63001820804221cc9400460805f330068108008081e80005208062a50026ac800e080154907c64080109a2720001208624a10001ec800601bab0008a16dd6c000608005f3023f708024080416b000dc8800608007cf009aec8096900150003c08000e50800175022b79001208001f70163a4800e08003cb21788880c0044d88005412bc3000164ff95c0072373fe0001a0e293c0004080093502b47c80a80800bb711999480084980040040084e3400120827767000060802a1483ec0080020294001008171df0000fc801402b30c005e01bd08002a06957c004a045b6000ca0685ec003038fea4001e0bc3d0006608001c108005d1012da500660ca54800d80801b9101b3d8867e02b05c0044080032908007eb00465500040610ec00a80813d2d00012c8018080499700039c802c084143500023c80660417580016,
  0x848c1d00038880780ac07800ea069c3400d601a4d800f608003770127a4802008008bd98c81c808a065d5800280800bf5007c088020080014b02f468805e080e61b002e44801a087215d000028800408117f700021080087730e0003c01a3c8001e080065b063bbc802428185400a008095ad001dac8024080102b000dec8074467e5400e43a8b7400ea080123700c1288196080067f071d6c80060812a000123f23dc00381cc594006a080197902818882222b9ddc00680c03ac011e080051510c278817c03f61000f04c0f900004080146f0088388086080321500046c8040081bfa700150c8080080748900cbfc805e085980f000240801409ba6190000088028053a18005601fe1400a2026198012c0801b6b001100802405a1780064419af0001408016cf005138802206669c004e080061709b028803e24716c006a0766c80482,
  0x80314301dde4800e081d7bf001b40803c217cd8006a080097100ea9c815ea4c8d802aa080161501d61c803c21cef40060080dc3f00249c802c08004d50087f480b2080032934f170805a0827b3300021c8078053ebc004e08004cd1f42b08068093a6a10000208058080003b08000e507b7510072411f8400560803eb90006e080300805585007cc080780801bbf006530801e0800b9b038d64803c25eb74000a080037300e5988254080051706b3e081fe082db2d00013c804c08004630ddf0480aa3092d80192080026900edf4815a019da0000c02203800509704c8001c08003c70d55d080f208003fb07619c80284c647c00360801e250721b0806e01b944001008009c70bd63c806e08007ed00fc08804e22e01400540e1afc000c08008dd8fc314805e08086750080a08168357ed00018048ea00564080280304b828800c080005334f2c08006080ad3f000dd4803608024df058968802c161e100024,
  0x1d599800322aad8c00220812ec5003bd0838001bcb0004808f6e0003c06a2c8000c15e4d00060d1e43000fc080364d000dd8801001c03802340809efb00b490808c08045c70331b88132228c5c01189e5d64002a088b3000800806bdb01c370802413afa8001c0801613030030800c08002770186a88018020a7800422b6ecc000e0282380034080010d02d780808a8b1ebc003c081638100078c800c08008f900a9ec812e933080001c7a0e68006223ca6400780802195005dbc81ea080003d1d58c0811c08000c5080025703c5490304072a8000320805abb001ef4803c08003cb259e44801c064b9c0026080015108005990159a100ca080085d6b7234800608023bf004c808036082b05d0002ac8008080429d019eec804e5b4e580028ae68b8012e0800b65131a8c822e0884745000020804608039dd003e7c8036034f38006e0801b3103661c8058,
  0x7e5650001c08002ef0fca9880121d09ac00a8080006702d234802a1f4cd000360801f9d00c624803018ff3c0002030860009a08394e10000e480360801df50225c0800608000830800371035bd5003c08163070000fc802c0496ac002a2285b0001008005ab006bd0805a2ad35c00120859cad0000a880b608028d500422c8076035c40005423473800447094f0001e0801fe7001d2480361a3e2800100801fa5040b788044080001dc23fc0805e2f5014003e6d4348000408000f1076b0080d20800fa100105c80062beab0008008001f301661080e209cccd300000c82a0355764003c0802a9d00099c83680801a89006d7c801c4b2e2c0020085ace500004c803408006fb0ae0cc805625abe80016ab80f400140546f400480821d9700037480180d61bc00460c496800140834bad000710800c0809e27002198800aa4d6840090082a83f0000e48006,
  0x7449c00020527d801fe0800a8502849c80401616f4011408031db0014dc8366083256f000258801408001cf01bd00803a080601100f5f4801e0800509057b10802c0a28a8001c19adc0005008019a300136080d04609800032020584017808028c1000684801837f734005c52538c001602da68005008033b903c6f880065efce400be0800dc7056670803252906c00360851d43000220801c03aea800fc0800c5f0046b0802607e11c01a408037f700170c808a1978580040bdd4280024080061101de80802a0800925008a0c8002080157d09bf488150080079f21bf1885fa052174004c0819ab100036c8050a85dac00285d76bc003008008dd36b6648042080e5a5001b18802a08001cfaba5cc805c19285400340962feb000024809c08087a9007d64804875a05c008c0fcefc0012083f9c7000050804608003d17ea644801408011d701f8748126,
  0x8011c30048a88036080089b00aee4806873b44c019e08047290025a080ee0f31ec00020301c0002e0802e39030474801470683400460808dd9000630802408006a30179b8803608003730a4ae4800e0801f0d16da20804808839e30000b08028d9ef00008001f60003520800af115a61480600806a87000444804a01fdc8009608001df007b44801208002931ca098800c6afba0000a0800427053694801208000e3048a0880e00585b8013608063e9007644823058ffdc007c325314006608000c108001370156a9002637ceec0004080177b011f4c802008010c91561f4804608066c5000b5880ae0807ef10087cc81220d8c28000607c1cc009a08007cf025ba880142ce5b0003432caa8006e0ae04c008e0800209058b9082ae0edcbc000c0812ac1000334803a082265d000a08801a0802fa50006c480240b791c00160802ac5001b00803c081a0c500010880d40953ef50000208022,
  0x8954e900006080740a176800e8080004f0543a88384080b0410041a080844e3f7803ae28584c001e09480000080800b470053508006080018d00bb6480360801d4b0028888064138510000204b41c00065f94200004080509302386880c608001cf70b47480629481580028080033b00b0b8804a14a82c00dc080195b03f92480380801c13004484800a0826491000e88804a1169a4004c08000353d935c800e2acfa000a80804e67007cf0803408018b902467880443468200066d7f73400d808023c900885480a8408764003c08001eb0a9d14802405f5940024080087101912c802a080080f086bb880525dcabc0056c73f58014a15a0f4022e2f88280354192710009a08000df6b36c4804208001af121218801e24e1cc0012080100f00166880b4080021d08002a1007d1100500801eef005830801008002e70360f0805a080013d0355448006080371b000870803c,
  0x8002770137f08010053c70006e15907c009c08065ff00f01c80040801da51b3c9c8036080058101810880d2043cbc00260801a4d02a2d880040a5f90001808000e5348540803c01a0e8009603df440006083829f000210806c0800137012978802635f41c0048c7a00c000a022db8001208001df01a25c803c79f734001408007db2ebe54802aa088f000240806ae101f868801608003fb7212e480b609bd78900001080fc02cac808b00800dfd00193880061540ec00120802443061038803070b7c800080805f11012008802e080030101806c800608000b50348f080441a1638000a0800d85006354802010d704002a08000ad1873c0806c0800425017bd8800a1bf3b4005c08000b507cb1c80a60466500024080091d002388800614b554001e01be40003e080a1b70032ec803002812c002a5410900066087dd9500002c801e081458b000bc88094,
  0x678f7400be2b3ad00014c86a9800b83df6c80020080cf7d001a68800408002830d6d708054080040900cc18801a082913700079c806a08018f5021c008110287b6000828692ec00f803bf74005408075f5005aec8234848d140360081981f0010fc80de0917e0007e08113ab000104803a080605f008df0802011acb00046249b7c00480a181400a80801a350266c48014054f7400308fdd34000a0802ba5000678803608180730021e480140ffa9c00120830b63000730801204d70400820800a7b094d88802a080041b0bf3c4801e08071f5004038800c035a60002a080011508002b302582500304a53d4018eb48a7000a0080e1ad0073508276b17e0c00020252a003de080065501f68481140b9d04005a08001b1015088805e08000e908005db023e8d007e0800329223b90801a0801ca500586c801008036e3000ec48018081bee70000848014080017502dd7c808a,
  0xcc2d40009c073418019c08000f1028b90811a0809cc10028d4803e083cd630004a080648b1808003608058df00678c802a0802a130c5f5880080800d03702838802aa865ec006404985400202585e401f6080133706774080f631ee9401a406afa4015e08830ad000050802208412c00420805abb000ac8800e0814f5d000c14801e0803d97026170806c08393e9000068804808007db04322880fa0800683133c8c800e021a180042080078d082e2c804c4b434400a8026d6c00201a52d400b4518204001c08010f12e55648050c2bacc0106080004717ebc080360802a650009e481ac60aef4048a063c48004a03c724005e0859bb50000488030081dcc3000078806e080855d002bac800c0800c730022e4802808011c50118ec800608001bb075e5880720800bb9186264804208001df00cf0080f067182000ae080098f00644480380248fc0006d36168001e,
  0x5775a4001c080166f001b9c80560801a690148d080360800125041a74801208030fb0008c0803092d9a0005e18e0f40078080625100158483120ae750002a0974dc0002080373f0008188058080184d0047b880ea0b23bc013e23ac1802dc0800a13018f0082220800a63c3fbf4800209d432f000008806608047c301670c801c080969d000b1c802008026830812b4800408041e703c5ac8014336574000c6c1e34001808017b300f4e480600802c0900ac6c800c18f23c00120802ce1008c008058081721b0015f08014188ae8031808001a5021778801c15a740004212bd84003615c450001e08002bd01eb34804808015c104115480aa0800ddb02f53080280800dbd0943e0801e0801a3f05f6048044080088300727c808208df39700001880503eabd8004228007c009453f0640066027480001415659800d20806475000fc480fa043ec0002c036a780054,
  0x772f400096080ec0b000244818a0803daf006d808212082684002e4aa600001808002e3006d508024080469d0154c88032080051b00f974852236b8a00018078a1000e8108f60002c15def8004214ce540004080b3c50022bc801a08003d1004718800408002b30150c080500801a2f1fa9208012084fe5f0000a48028080156500546c804808097b70021b480240d8b94001408025010130c480643d7e440030081dc6b00051c807208000431fa76080304194c00032080de290003d480b208a4485000018804208059db0166748024080003bbdb42480c808a37c002a0801f67006f0880ee08005570833c485a21785580084080582b00152080240800455005e8880160802719014454803005f514002a0800c5b784368803e151514004c08035410588cc80120820c9500024080063db024006018a2cc001e080018502e6f880540374d000240800419003c788032c64cc40018,
  0x800b47001bfc8024080010703e724804a402ea8011e080068508006d90023dd0014080599900e4ac803a2bb00000a4056f0801de08000890800455089f1d0224b17234003601fa98000a0806179000e7c809c08032f900063c802c08000bf36468480280835b69000054802683f798001e070e7c00941d751c00ba080357104ef30813404ba4800b208000a703fa5c8036bd5598000e04bdb400160812e05000ff0800e09025c014aa79600009001fca0065e0800985002064801e031698000e020ee4005a1dfea8006408003d104f050802a08000b35df7ec807208064f70050b8809206959c00040801ecb0210cc802008007cf109f3c807c0800047080015d9909b500540c977400a2080326f0027d8800e023f2c00120800d8d0222088006081f33f00011c8010109f440006080032b07adf080180821b5f000420800e08007612287dc800455b12c00740800779003e3c802a,
  0x802ce9008298800e1431640022080061f165e8881d6080240b0215a481ea04f87800300822b2b000168804a0800f5314b04c80640801e49003cfc800608000430bf6d0806208006f100fb8c8064063dec003206f740049c08000d308001df0266b9013a08011ab002aec800a0800b51156f00801a080079f0095a480844e5c3c000408151b500039c801a14700800780800e75338b7880160859acb00005480380f288400480800b99086ccc80721c0648004c080097104f0b08030104f7000980837add000460801c08001b11c3368821e061c4c003c039ddc004608000292876e88002080326301f74480be0284e800080805a5b000fc880400800cf776e13880240800bcb002fd080f20529c4004e08093e50070d0814217e5840044081181b00409c80120215e0002a08068b1000eec80360267e0006c0827ad5000268803a080026b095a24800204cff000640f001800245348400006,
  0x141e1400a25f9dc80064080dfc3003c30803e3abb0c00b40808b070069748054080213511248c8022080003d080022d1472a10078082146f000330802408033c10006a8800c02c3d00090458e500042aa67fc0078080137b001284804a08000e540fa6880f4681600014601aaec022c0482c403140eb1d4014208001df065c70805092c110000cb8a5b800280e6e68003c08001b7046ad080140800c5f001258803a380000393b26480b40800b8900adac80e4080001f2a2b44801e0805413017748800602facc000640da30000811e0c000181f59b000d2080107300149c800c675d9c001e080bb270002c88040080206305eb488128080119b001778801001d8f8008c0225b0003008007f700c3d082c24c6c5c009e0a08b001b6328c6400301df3240034080125f1091f4801e08001c982d70080120805dc10032f480066484b0003c,
  0x28fc0800b4080055d4e1fb0803008012cd011bb080180801b2303c660800208324e30006ac804204080800dc0805bfd0010e080080815a6900317080467062fc00420f48c00074080018500a2f8861c01b1e0003808005d1007b70803408012c10d2df881380916d2b00001880a41c11b0000c040a3800160803aa500e97c801e0801db70131d080200827900010379fb00044020f48007e08070ab0017a481b408002597d4a7480200803533015ca4801608013df006198806803f3580018103918006c08012af004880800408560cb0001c880183e40a80096080018d673d348038d5ba94004c08c9fd300003c801ec0e47800c002fb68015e16722406100495b400120931015000018801a0800335013bac800c08001bb22fb14800c081fc970000a4802e08007614c0f0880187ae96800b4080020977be00801208019a320ef2c8002080078b1fe4488042049ff4000c,
  0x81e03b000c7c800c08548ed000064803a08227650001088006b27a240012080205115ceb880440800049303e008078080664701a9f08076080580f0091ec804808008ef00819c801e0c154800081c5fc8003c1e323000060802777000c3480121ed6a000580800f5b00555080620802c93000bb4817208001150b7cd8820a0800779024b94826c0809d9f00060481a8d6439401580803419054274818a0803d21000498800c08001bb0212708032088f8f300003480180804e19005ddc804004395c0002081d12b0000f88004084bb5f0001b0804808012fd090d80802c08003470271888006081fddb00079480120806e29000548803608031190085c4800608016bd006880803408000a703d158801e16a904012208007450f5348803008556eb00017881260870b7d00005c8394080046308f16c825a4d4b30003008000fb0278f0813008044bf00ae90801e080f1a5004e3c8020087932b00005c80960814e87001288804e34325c00340802b8d0009cc8006,
  0x3568400580800599004d1c8026023180002e080315d0505ec801e0800cb5002f88801a0800cb903319480048ad2cc003822e8a400340c018c00480de6e40008080230b010f64803008b18c001801ab34001e0803b210060e8800a5178b4000e33bd6800c008010030036888036080259d008a8c805e0805761000bd080fc0800059427bd88072080034700867c804a2fe76000060802429001c648030051314010c023dfc01fe08001610c2a6080de08019db225654808c32bbdc007e0871bed0000d0802e080035900584480560837e8006c0821b57000130816c08bca0b000018803e132fdc006408008bf007b3c8062023390002403abf80064067500004241fa0c016e7f67a0006e418e94003c08007c94529b4803c5e98f4009a0238e0004a0a95ac048c080336702ee94802e0802da9000e5880902ae328001a,
  0x8000670539c882ca08b132900007c81c60816147000108808c08005c900bc5080160807e2f00299480140807c07000544801e0800b1500b1e0800a08003f501a8d4801208a2223000048803208002090265b480de1fc79800280801bd707ef48802608004450111a4821026320c0016080644f000a2080060801a9300363c804869e84403cea67df8043e080002f3f0f5c80160800013103e00802a21a8e400065df2a00020080b569000220801c01ed98001e0803bd100e2a4800e08001f33ed710801c08036af0043c88012080230900b1e48012771ed0007a080006d1a19f4800a02389800904a1828004408120e90000e080340800c253b1a6880141e5e70002e0800de501737c806e051e780076099ce8500000c803208035dd000998802a08191e100015480c0020f14001c08124cf0001a481d42d76bc06f60800125080045503c5290026263c240024c5d7f400280801ec50b5d6480240800e95001b6c8020,
  0x80017f015904802e08006b90f768080383eea90001e1144b4000408047830053c480787ea854007208005c9c92c5880181320780032a27a0c00d008000b5014f6480020800a3d1526c0800a080346900ee2c800c0fce1c0036079cf800607b7368011c0846a3f0003108100036930004202a8dc000e08003a903b41080040808a4f0089b8802408168890000c0800e1c7d4c0052056b8000682c70d0010c021ca8002aa4eefc00060a98a8001408d6d001a2080015b4601dc81400803a0302080c80161903200030129b40002c5c83d800a6080751f00257480980801afb002bac832808001b100a41c801a08000fb01fe88803a0801ba7000c5480ba0800133a62a80802c0829c53000a88803a08052c300120c80ae08120d70002288006080260500549c800e2debd00036080fb1b0020fc806a5d213000382cdf80003408015f70032888098,
  0x40e29400263d1f8000960802f45000e24800414f9340006080013908004a9012841004a367dfc001808019b11169fc800c0faf3c00120801a510a81c0802e0801b2500084c800e08028db0044c8800a151e840098080040f07a1d48012117e60002e0813ea10000e4806807483400f60432e800280800fef0b5e1881827c0f9c02caaaeb20021cd1b9b801080a5620d00000880106806e800187f7ec800c01bbd18014008059f301812880940802e3f003ea08032c2a5fc0016080011508001331010d10030080154105e5908084080109d2ff6e8800c02bef0007e095b10100000c800208243d7000370809609f4fc006c024dcc002a0a3d6800160807d330005048008080047f16aecc80040804dcf029904801208001510fe1308012032ab40072080025f0eb72880620d50c40094083fa3f00021c80c002006403f202214801ce0a6e4c0180,
  0x80bd6100019880c0080039714917880a8080028302fce8805a084ecf700027c80020f523000ee0804c8d00303c804208038210008d0805008001bb0164b0800a08411b900048c8072910f68029aa266cc0092080001d08000b51174c101246c2778033608b2ea100006c8008bd850c004208766f9000058800408086c300081080140a8158005a080743900a894803020af94007608007c90099788056451234000605203000940800049080007f097ed9000c29b35000620849ec001e1d1a70000605d2cc007e4ec2a800460800dd51a84ac80680803bcb00271c80040813d2f0001d480960812c1d000198819206b094020a0e2380001a16a87c011a08cd913000028803c08ec60003c102458001c080c775000ab080243edfa8005008175eb0003b8802e5729ac008009cc6400f40a6a9403a408000b308001910154fd0036080263b085ab0800a080010d07b7a48018,
  0x708118000a080251305319c800ec06aa800280429180012063a44004e0edfa80152080097100f6dc802e0b79d8006c0800a21005fd0810e080b28b000e64816415fe240022653b08045e01ad4c002808046c700279c803c0803d370026ac800264030000100800a99473d6080200bc7a00018080193107b5b0806a080792b0004ec81020a65d801b8080f91d0016d88016080098f2f1714800c2fadbc0008b3d4f4005a88a7200040024f60006e080591b014234802e0800c8900ade880440800359022fa0801608021d7002bd481b802501c04182262b4004ad99d80003408013f90012d8802608002f5007edc8012080824f000f28804003fd9801280806d3f00296881380807703004e588048080009703fb788090080138b07ee988034d748d000c20cb527f000004803c08003f5254a94801208004c72944d0800a02ed1c001208001af0436988030,
  0xa646b0001008004fd0362d08026080ea7d00032c80b2080375d003de0808c08004eb009038801c111c90005c26c7580016080059f00b06480560223c000700947a0001e0800d7900300c802c08001070174d480c4080003b0b9a3c80aa080029352a170823e3d8d74018e080062f004ca8815401b630026c05f3180094080033d9c4b90801408069e3000c5880520227340042030ba000720802285000714800c08030b9007524804414273c01200800e2739691c803407002c00020e6110000608009ad0201ac80463133c800fe045e6c001c080094303f2348002080538102d020800a080428903737480d208002ef46e8b8800811f5d8004e01f48c018036373c002808030ef0007ec80a436efbc02c808006fbdb7cd4802c080bd190019fc8198d84204002801d994001e79a1c000420803ea100090c803e0804fb7001540801e0c1ffc001e,
  0x8039ef000400803c0b05a8002208009fd0f5f4c806005160c0014051074002e080030519c200800e08042f100190c8048080066502667484260812b8100018881020875d670000dc8082080004308001cd1a5e0100320838e1b00006483d6a928700024080038f5c7b88801a04acbc00580d30ec000208c5e33000040800a0805f99000594800608012790122a08036080a699009c9c80ae97c068001ec3e9c4002a2493480008020588003c7640c0000a0b4abc00060802659003060801e93d3a40050080ed8b006ab4802e0b23680002080017b0a105c80240801f1b0f351480460801edd039270809608044c9001ecc803808002a1011fcc81841d65ec000c86976c006e08031450178d880300804a5701f078864c0800abd0057008006080025f006054800e0800481004648802203ac740018080298f018abc80800443a400b81ab95c000e0802e3901d73880a606d32c000e,
  0x77f8bc00800937a9b00001c800c08045bb013f24821a080089f3c83a080180800bc30418b0801a08020c30c211c80a60811e9100021080680bbfa0002a080bfe10001f480ee08000f11a1db080ea08001f303bcdc803c080614b00e09480020e44a0006c0217b8029408020c503286082c80257d00030080337900075080080803599001ea08030993200003608004a900e6a480160808bdb0014e88006080028d5d28d4800c08003d1105864807498c47c006001e0ac004001f80c006e3fb5c000c0080047f39314080220800af3ab19d480b40808c0b00195c80120cea300314114bf800f4080076103f4e082e20287c4001204c6f800200929a800522d2a0c0014080032b042fdc8076081d7fd000300801403d258007e798944009a0805aa10002b880a808002bd056b08805c16c660010c080164f025788800e1523d4000608011d71343e0800a4387440026,
  0x10af6c0004b8ee7c00140210c400b2082c897000078812008001510290e88002a2d384002a08002831e560080121482dc00223800003c3e168c02c08001cd1508c0802e08b8531000024800e080028d037b3881060a80fc017c01f52c033cd17d6c005e08013430893d080385100a0000a8123dc002a080006508000c110bbe900321740440016080048b006d08817401d7c0003c4faf28004a08067ab00cdf480ae081a85d000f988204acc7500042c61d14001c70698c00480253ec00360abbb8000c0800a8b016800808c02145800480800b65002108803466831001200803e2903dad0805a08003b3063dd4803c0803bff04146c8012080002b8624a08102807cfc00b00a80ec001e06fdc000580895e4f00003081f4080675b00ec4882e0263d480038348ea800120801b731b049c8046047cb80024080d783000300802a,
  0x4d19c00540800853011de480aa082434d000368809c08001af543640802e08465d1000084801a081af65000190800a30f5ac003008013910029dc801e080ac4f000480800e022ad4003008001f31a9a8c80120800107020ba0801609a0ec00da11860000360800d8d02ea5c8288080dfb50004c4811801980c01945c30cc007c08002a103ad94811a0803109012c00801808002a5187350802667dffc001e026248004c080129700a0b0802a08023bf00297c80620820761001408800c7f9b8000400d8300008c09a108000a0e12f4003003c78c009e1ac4f8005408003fd01f6f0816e08000b508000e5020045000a03d860001e85c08c0008700534008205d99001a406e4a801b8022408007e08d904029a08000c502fa5881da080179500296c8046077a180054292f800054080384b007518803008014b700f258801808355b50000a8800e,
  0xa25c4100001080420800d210791a480340823cab0000b48032093580000c2b26c8004808065f30009c8802234679400360804d59032328800208022730024ac800403639c0042080064d17f05880301249f800060801fb512282c80320803367002e78808e0cbdcc005a0804aef00070882421d611401d80805b4b019dac81b80800773116da482be080d6bd000c988100080174100727880240a7070002c08001910686a880280801b231fbc48802c080f5db0020b0801c08033a1070878800c0800f4f34c8c0801e080a8fd00080480329e9020000c0800fa70013a880ae0ce9bc0040066bf40008105acc0054027e3c002408001192913dc8096d9058001260da30c01b6b3b97800580800fad0026e8805a0448a4001803eba4003c2b260c0162681af8042e0c29095000004802208001c9cb0c88805a099924700000c803208012b50a0240803c08026b3001268806a,
  0x800fe9000e0083580800e570056d0801a08006851d746c8004080188f006834804808005f313052480cc080277f006e94818e,
]

theorem S0 : RSFrame.seg 52065103000000 52065103998212 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414041140111555050415555415551055555541451551550551554514515055445555550450554515455550555451555454411451510455551555555055455455545511450455455451555555451451515555454555445451555555554411510541555555515515455455555555555555554515555551555555555555555555555554555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065102991808 0x0 D0 7553 = true := by decide +kernel

theorem F : RSFrame.finOK 52065103000000 52065104000000 52065103998212 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414041140111555050415555415551055555541451551550551554514515055445555550450554515455550555451555454411451510455551555555055455455545511450455455451555555451451515555454555445451555555554411510541555555515515455455555555555555554515555551555555555555555555555554555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065103 * 1000000 ≤ n → n < 52065104 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065103000000 52065102991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065103 <= b) (hhi : b < 52065104) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065103 52065104 RSData.cov b hb hlo hhi
