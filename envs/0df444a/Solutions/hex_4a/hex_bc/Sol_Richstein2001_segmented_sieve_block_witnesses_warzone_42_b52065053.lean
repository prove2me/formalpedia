-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065053
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:07.737632+00:00
-- url     : https://prove2.me/submissions/9af1a390-c6e2-4925-9316-37f2625eb280

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065053. Every even n in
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
  0x7db2c00627382f80004080017b084060800869ec9000a808011e7002cc0800a0800869003e3480180f5db4002008016d3004e7c80460800b6501929080cc08000bf1cc518804a08138c7001aec80840296fc00c68d0c50001620c43c006e0fc7b8001ea2478c00040807c0700e61c802a08022630392108608080032b027440813001dfa0004a168d94001c080a5fb006aa48020126d54004e04d698001c08002e328b6008036080ffd900423c8096142c6800620559c4001c4831bc00963a2540004a0825bdd00050c802a2a3128002e63b3ac0050080228707d08c802808007cd0024548026080e79100134080ca0bee9c0020080095f86a50c801e0803277000bb0808408001eb007538801066e568000c08039290599d0800c26368800080803dbb001a488006080a079000db48016080057700da7080480800af316c68080560804ce7012c74962e,
  0x8003e50a1f88808c096a3000100801ec1001830802a08003d162f73c802c175b040036081056700051882320818c650026ac80c00b6604002604cfb8001c3e745000205e05100004025218004208134bf002274821e078088013608006a300405c81ec0593ac01e807a93c006008029a7000d94802a08000830f0aa080300801e4d05df808042080f077002a2c8022d954c800fe084df400c00bb66c000a08009a30027a880360fcc8400ae080aa8d003ea080247296780038082022b0016d880ae080022d080037700a4e5000408003ad00afd4803c07f26c000608002870183c0805c16d3980262080004308001cd0a6eb50026156e08055e06c56c003c032e7c00160802b3d000c788074080187f019550805a083bb9d0001f4805808b67eb00005480149a10440022080bfd5000660803c086d0b700004880620d3d74000408004cf08005fb0072fd0024080050922239c80b4,
  0x81548b0000e480800a760c001808000b5080015102851d005e0800943618810803218d064002236dba80206080a0df00530c82fa0a658d300000883120913e3700001c806609e548007c08005111d55c080ba01bb34000c08038b7000aec802605147800120842aab0001e48016080169f1b69a8802a08001013417e4800203af40000a0857b830001148042035a48000c08000c13d38f080066e33ac01043c1864002a080035b043238802a1bd81c00300800eb10ad9e48012080422905699080ba0800dd50030f4806a26e1e8003c080acf70022b080180800bf56703208012082975f0001d4804877ec44000666ed600008090d94b00001080786581e00082081846f0010d48002075f0805b27375ac00e80800aed00ea9c80140804b590192bc800a080036d00d908800e6b7154005403c83c0046081ee4d00010880360803cd10681e4805053bc9c00460ddc40003c,
  0x19980000294633c000a0800133d21fc880380420b8005a165ecc003a068cd0003c5ef878017c08006b9014060807221df940214080033d006bf48128080071f09487c823208034c90640e080560805c290009448028080877701044c800e08001a501b488800a1ecc84001a080040903cf4080660810fa30000dc81ba08002ab09b400810a08005bf00b35c80e80800c2502178c805a08008c3007f08801802d948003c08001c10144c08008088efb50000b0802407cf48004c08286b10000908026080701900cfec80a808048130033f4801e08036cd001798800c673ba0003c05d0f800ee07650c030008029d500c5048356056f2000240801f910354b8800408002e3020e508006ac539c004a083a11b0003d080dc080085d008ec880b005b9d80004019ef0003e08000e50722b480823b62b0001e0220d4001208007130045f08030080b50f001b308008080fe1d0006808022,
  0x20b58001e08003f50feee4802e07b12000a42178f80414081317b0007108016080c61300024c802605ba08000a0809c6500150c8084080a3970013a4806e080003d08000a30e14010022080624b000f24800e7c306000341bb118008a080091d044e148014081c6d500023c80be30f180008c080102500c448802e08000e50441b4803c035094001e09120730000488014065ad0002a080012501122480120801ee3078128802a08016bd000a3c806c54d09c02f2080031308b0988032080134f0492bc803a0249f0005008007092f567080580244800024080031d007428807e0800e21316e24802a080658d0046388152084bcef000244800c189c1c0028426e3400aa70256800100c7698002007f6e8004021cdf800540800647040500807e3aa754014003f7e400f4381ffc00d40692e4008a2cf9e0001e0802c230008ec804c08d912300006c80c6,
  0x803085040ce082f002bf4002f808002a508003ad018871005a072084005a080021d08004550206b9005a02e9a4000208010212656f0804621212400189126b400245a3a8c002ccd2a7c000c0801c3d0041b48034080658f024204800608000f102f68880020840b3d00008c805a0dd1d00078080108502e360800a0829611000474806801b6c4003c5c212400760950b800b6080c8110001fc84a40831859000094800608083d50020c8801009214bd00001880060800e871a25fc8030080014b4a550c802008000c10e79dc811808010fd13761c800808006550b0bac803c782824000a16068000aa087d9710000ac802408009a300202480ea04d7d000460713c4016a3740b0000a27027c00186a1a54001808039b300bc64804a0847e4300027880160e1a4400780951e401dc08008db0136b4803a042c6000180488d000b0080cfc500757080dc0800151040ae88050,
  0x3bfd6c00329c9b68003a0802795000624800c080006d030174802c080d48d000484800a080091d154380801e37efb4003c20186400b05a69dc00b44d371c0012ac336000880800d87756f908056da1394003a0cd530004201ab2c000608001b1080021d011b2100801d162000fc0804c610004d880640d8ae002de4fc9c40376080155f2b1bc8804e08000890377dc801e08000a70685e0809c33bbc8000e382cf4004c0802a9d02a1bc8026171ef800280c61080060098e5c3000018809008b908f00001880b008005770095488072080019103d2dc80243a6654000a04e4980042080f341004d7c803c0807eeb0094448038055f3c001607f2c0002008004fd00310080360832a890002b48054080625100052c8048080303700277c8022080122901b438804a080de19000b6c80d206e2a0025e080017f080045d0123ed00220800419a98f6080c07546e00060,
  0x8000b3080010f1062b50014080299b07627c834208001330171d0802414579800169b6b44002a0264d800069633b4000e0805cbd00124080ca0800e5d00321c802c0808d85001034801608000618277d880180aef18001404d0f000401b05100078080195100486080de0c501c000e0800cf70984e8800a0a5782500000c80387217e400ae14b4680046082f4fd00018c80240800043227bbc804803c7a4015eb77aa80006080015d00d40c80400d856400600800c5f0026c4809010efcc004e0805bfd019500804e03114c002403e2bc00808a55c401565e78300292084371b00006c8308081a4970000f4806a08046f902fc28809205783c003a08006071f7970803e0807d3300076c8028080061f0977ac8044080258100ea44801608002c50cee508084a05f18005c0828b2f000110806c0807027006d488030048d2800720808fb3001c54803a08000c573a7008012,
  0x4e08c002e0ab528000c0aaaf0005a08000fb08001b119565500080804739001cdc800602b580005a08045a30029bc81480801c8100080481fa08107fb003b0882221c2f4c00880ca1ac000c08003df051a748006080025908003b301deb1005a0800335037fa4802c0d1ce4002a0469d00118080098f07074080ba0fee5c000208059ff01ccb882da080032b0cea24800c271164001a080034702159880c00357e80060080033d4384b880244b23c00018022a50000a11f5a40014020f2c007e08018eb02c5288058c36af804b204b824002208005cb005580800e0dc214001208202810008c08028080003d106cb080120800b037afc1c814ac1f608002002fa58000a081ec7f00030c80188c40cc00308a9b94001a080011b032fe080782aa1f0007e08004070d351480720800359004af08034080079f044fe8801208001390411e4801401a8fc00a0,
  0x366028001e08009a305251c800c0ba4cc0058080018d964efc800208005990048e080d80800101b43b5080460833ceb0000848086080102b064b08833a08002770087e48282080060d002ee0803e01aa8c00460e4a68006cc105c0004a0600ac005a06e8780024080125f0fb630805a08ef9f5000014803c0805df100c27480301a91ac00280806f0d00980480f60aa3b801141800007080014b298741013a0cc0b6b0000048130713c6400360801d9500150080141635080012080e311000154808e080033540ab08812c080026507eb408002b3a28c009008026dd0b0df4803c08007bb259c64802a08001f70078508046080012557f8dc808017b1a4002a08001cd7fffd0808a080052f0b4f7c8028038c0401e208005fb0a8b3880cc0801ec701f93080540fe18800100802b27026ec880ae0800107ace9fc8060389db4006e0800f07001c3080f608000c70169f48234080565d006794804631cc500026,
  0x805e0700ce4080300807f310033608006082ab0b00023480366ec928001e08069290007a4801e0475500054080180700c3d880300800bc3008ef88144271c2002fc10ba4802d008017f5031318800401d640002408011050049688002080007f08001990276dd00480813f61000134806608073850091d8804e020bdc01ce08648ad000220802808004a90dd97080300809e87005e50800285c6240010080562f00029480180800e2700699c804434450c002e0800abd001788810ac870a4031608334bd0005588078368b6800080800c918f33f88046028284005a07ef78000c08005511b2fa083920803a1500a504800c0822c430000dc803a08014cb00891080600811f3300021080141181a800d6080089f005e2c806602b89000084a7740004c080002b06dea88018d915380002080080502132c802a092c60002808000494f5990802697edac001c16454400680565ac008a,
  0x8022f70006e4808a08000f10bf388804e08006f1d3eef485ba080b2c7002de88118080058f02fd48801e0802f050004bc802c080470f0013ac811808018b30e1624802a751d40000c3075d800322b066c0150bb22fc00100802b8d00381c80500802ee7007394801e02f6180004080364f00072080ea08ad7670000cc801425964c003a0800ef918b19080260801b4101c15480360810e490003b8803a0805fe7004b3c809608006b9732918804e0802da9004a94809208003470086c8802204f5cc003626224800b00af058002a01be5400c008073df001e7483fc0a0cac02d6049310009c120f280006080221b00440c808408001f308002a50219c5000a06de30000c034e48006c081542b001440809e08b7893000014803c08004c14da9a4804608002cf013b00800c01999800c804ee1800122f452c00340800119080024100cfcd007806c054001208000490b8c68802a084281b0000548012,
  0x800d8501225880f08ae4a8015005026800a4083c151000100801607ddfc00321517b000cc066e08018c03df40039004d36000b20800683ad145c803008c40ed000024803c3b4a4400140811de50001e480102b7b5c000e080044f01ee00800c080198102e1a8807224dea40022080c34f000240804808020ab0b5950803c080113900142880860801bf702fb7c80760345c000da0800097080077301c4e50352080014b0542b880840802b33018660818808006850440308022080026b3c660c80060291000008bb6130001e081480f001ec4802acebba0018c080071f003ae883ae0803f65001e4c800c0820cbd00010c802292ed10000c08014b700d728803c080325d05af0080260835adf000734800408004273c9264802408043eb040ddc800e1cb398002e08000ad01716c80cc0800b3f2931fc80f20804bd900a0d080a638000036598d4802608015cd0ac4d8807201c864006027976c0004,
  0x80564b003ee88026041dec003035599400040ac677900000c801e08059e902f778803210dfe400722fcff0008e0800dff00111c806c3f5b2c0072080c9df000c78801a02b1e40022080033d2daf8080064730f4000e3957c80034080083f03891081040d5f38014e08000953f43a480fe0800859006eb0800613bcd40004720e0400a8080835301485c803003f3fc02be0800c7303fb1082001df630002808023f300edc0803c3abca800aa0ac5a400240853d5300004481a8a1b14c0026080127900a550801c0801e2b001668800607106400560806713000820804001b7e0003008068c5000e40805603977c002e0806fd7000288807e0800bcbaa60f4800e097207b000020801817a05000be09b6dc00d803b8ec0024c13734006224b5480004080238300207080d40802f0b000d7880220916a47000024800e080155f08efd881f0,
  0x8123730047d88016080055702430c807401e1cc00c6081021300173881da3a6b2c00340808acd000204805a08f9b8001e1989840018080075500900c806007e30c0044081bb09000db480163e0e38004208001a37e34d4800201aa80000a08024af10452c8048080cb09000ad48044036f340094080071305e59c803e1177f0007e0803c0d004724824a0800829260b20804a9dec2c000a0801de10968888020080025f9e0f488084af855002620800209052ca4806003fbf4008408993fd00003c80bc9046cc02a00718f4003a082ad33000858801a78545c00040868b9d0000fc80203b94bc0016141b70001aa468dc00220949f770000188042080f1c00cc0800095045144812e080184d02dfe081ea01a4fc001208459970002e8801a3b32940028080038b1fb81c8002080e46d0033e080640821067000ac8802c2890400042bc19d4045a,
  0x80450500cee880300bd1c8008410000bfa1e950802405512800660803ffd00f924800e08001610a282084680802239005d5080e4081f38000a08002bd063894800e08024f5004af8804682b4ec0012509fb800265fb32400be080028d04bd20800c080618b018a9880c6080480100f6cc805008074ab003a84801808008ad0021ec800a0805b790006d880422066c40002081762f0000d0800a080554f00063c805a1d1378007e02a264001403e5c40046567dc8001e430fd400481722e40266080159b32c3808226083096d00026481be0803fbf03d92880b208051d301143c803615f4980024080153d01f7a081ce9a5f9c015c01ff1400323855e8000608020ab00181480120804d27012f58803c080061f005a40805a206a1c001208006bb00fb1880120f5584001e0803437003bc880c4085f80004e165564013e080c77f000e88815e08009f71c1204802a,
  0x40fc800920e383c00d60800971020388801a0610e40084087a5ed00002c8094082dbc90000b480e66de5980238080143b01d11880ea080009708000bf03ebbd0026250148000a08019a310e7bc801803cffc001e01dc280050028978006008009a92c9d6880a208956750000448042081b9790002e080fc0ae8a800ac0807c730030f080f80b16200054023788008808003011f72c8820608003711720fc8010137c7c000608002ef02b6b080a808025130290a0802008ba2a10000a080a00801feb001c2080f2081a6ab00014c81c8080036d080058f00572d01a8080014b0719c48026080049309943080f002adf000467fdab4002a4f52d00002084e2ed0000ec801008004b10800593009f9d00a808021950013bc800c080771b00021c8008081742f0001ac81da080577d000bc0804881a25000040723d8001803cb58002008136bd00090880c4042f9001a61ae964009c0800dff006fec809a,
  0x630cc00ec08097b100314c80a80802d8902746482aa04245001d0080004308000670e39510162024f5c019c20268c00c80800be106a3248036080077304bb98806407bc900036080a76b0001d480060a3a58002608033f1055d6c802e0834ac9000090801a167e54000a080560b003a38803016b28800240811200038080afd500175080300803b9b04d63080240526b800be08001bb2af81c805404e6b400140d5a6c00240853ddd00019c802e05ce98002602906c003042412c00b8080050900449480180800aed00ce3481a637e4c00064360d0800de0800bdd41fff4821215ac780240080b2d30001d881800c8c18016008001910db3d8800808009d951fdb8803a0823cfb0000b4803237a5f0001602b88400140b7224000a08019990ec1488026080085f1281bc80462d9c90008a4440540014080035508005bf0074bd002a08008bf3e0c608004,
  0xe78680066080063d0070e480c6025970002e0800191395d5480240800c5f025ecc80260800b29618d4080040801511009fa8818e23ec040004080025904d15480860815ddf00209881aa0800e5d02b064810208031db001510801c5918e8005a088724d00003c800c0804549003b948062b58f880004081c843000360807e080489700038480da08004630034f0801801ba000030030160003a08153550011c4818608000a73eece0805408003f100d128865a080574700234c8006303288000608006f101980c801e08001c100a9b08044330aa8002a08016a900fa64803c020d1400540801f4b00117480dc8d234c005608029ab080390801e080083f09c7ac8030280e5c00520801591000a5080140802bcd000848801808026dd000cb88030080cc41000908802a311f24001008005e7006c0c804a083e9000820800859001c8c803c08003d10554f4806c0804de100decc80f00a4bec00440802c93065f548004,
  0x801ea100112480062bb52000760db12c000624c648002c0b84b000102672700018080dc93000c008080046f0000fc3041a803b81e2f88005607f51c00dc498504020a93a5600042622a04001e08029e9039ba0800e581bac005a02063000607a0ef0000a0800355006534801a0aaf1800185cc79800d807efe80004080064900a6208072162ffc00141df84c00c605291800d608002bd62b74c802c01999401364d1eb801b0080ebfd00025881c2890f1c006e0289d8000c08000fb09c8c0808a080067907970c802a09055f3000038801c08000590389a080440522f8000402b5900008080428501bf808160080637100024080089ac9f0000c51aaf800240808dc5009eb08330085766d0000d080dc2f12e8007408006230070d080460822ab70000b4805c0c4ab930000048042,
  0x2304c0056080f42b0018b0801208362110002548028788fc40084400a4c028201ffb000de07bb64004208210490004b08030080fd0007a0828ced000604802808002d7abce948072074da800680dd308005a07cab40066047e78007809c8d800e808015d7015d68807806db48006e22ce1c002a08019c716a1b88012080164f00151c801224be9000220800e6b001524807808003fd0217ec823a080009d0ab9188014080c1010003e0804e7e1cfc00420844959000440808405d8180012081289b000274804208050e3002930801208073c901ab84800c0800d85016bdc8042080017500a870805a0d870c0034986e74003208002b305c450805808006bb00f960810e0849cc034a3a52b0000c5147c8001c0800617003120801e080955f000abc8032354b00008808000bf0cd8308074083655d000188803c0802e1f0007f0805416f2c8001e,
  0x55f548003208011470098848034080055d01601480422052d80018081e29f000228813208016ed2afabc8002086706300004080160801a21010cbc806e667168001c08001990336008012080217d00218484620267a80372081693f0001448024084b9430000b4800e0803be300319080360800d3f18fdcc805408197c9000254801208020fb0263688054080031d03ef90805a080011907e92c804e08059db002e6080120656e400220803c89014bc880180c9a980036080ba7d000c5481740802267000e04800808004b1390d54802408b437300001c800a0801ac90049088018080033d08003b901d2c90020058208002408023ad00ae108078170a2000120802f7500169c816e1fffa0009408002c536cc18801475d070008808389c5000540802a080d513007e548036040c8000e6080201100083c814a044d2000f60802ab90058ac8022046a70000e01c6b4004c021f6c023008068110007cc80361c4890006a,
  0x800ce300c804837e08019a3030a6881a4113fd000081c19c00040cbe2c0008c080b1a9002498803608225fd000824803c1e6a4c00540802cdb05137c803408000e5080031d042ef500140800fa70027bc80640800aed24960c8032024ee0009403ebc8020a08028ed00906c80da08023590017f08016081c2e50000cc800e0235d800ba53ea5c002408013af0015f480480c00a4001c08000e3016cec800e08005112abb28801e0807f5b0005cc804c236784004e08177890001f8802c08037a3000440803a37286400180800641050a84803cc2a0840056d58c98010e0801d4b000974824c03518c045c055f0c00301326d4001c0808ab5000bf4804808005b310236c80b403b55c001e02514000661d150400563155380066201d84001208015c10e6fc8801e080041b0646f480640800335004e0c805a080004705d2a080bc7574a8000a0805917026db48036,
  0x8079b7003a9880d20462e4004402b7ec003608135c5001490801c08004c103b448844a0811999001b9c80fc0802dd30008ac801816ad540024080085f28cecc80120fc690001828c140001e59f1fc0056d168d80048080b7550032c8800c02c990000c085dee1000178804e11a334000c0d8d3400060bc72801201756e800400463c800f60845d5b000114812e080100f02d41085e80805ebb000380800c097c880004080005908001f70706e1001a0816a2d001b04802e080031300573080184c86600026076c34008e2c04a80078084f9e1000048809e082093f0000ec813c080433300081c8006080689f0002b8803c080005308000e30765f1001a0802225112a9c8070080c31300195c805c0804f2d00089c8022080009d080036d018901000608047bf03b3ac800801d0b4003c081ca7d00023c8012023d98001c08080e10003308006101f4c010208000b508003ad0156010096080048b4e1e3c8060,
  0x292ec003836a754000c080185505b1b48052a0c110004a0262c40124080010702fcc480020803637002950803406c2e8001e29a33c00cea7bed0003405ed28006c18c45000120800925a519a4805aa1ab280066080ec5d003084809e08122c900067080700801bc501ae5081760451cc02d03ba184036a06e85000980800d8b006860800a0803ed7016bfc80140805e3100602c8094c42ce400140d8f8c0034068b14004a20c488006a080a3a5004bb4806208007092c404080a21080ec0004080541900426c801e08001cf11bd5880a80bc808000c080016f0189308006082b3d90006cc802c08009e30019cc803a0879b250000d8801208007c339842480aa080020908007b5009101004e0a0d2c0028192fcc000c0800773005dfc803208020510020a8801222795c0042080142f038170805a0e35dc00420800b6500426880a207c4740346,
  0x12dc3800da1e89d40120356d44026208002390575d0806208d662100001c800a0800c91007668808c02b7e00046663a5c001403790c003608007e100b44080060800265031c4c80461caf28021eb5d72c0214205d94017c08012710b5b8c8016050ee0001e06756c001208010c9018cc0801a0801fe7013da480369974e00010080006508000f1076f81004808000950a2990805a080118100b78480c08c8ca40378bab88c005a03d9c800080831fcf000068806008c678006a080ca3700047480260bff7800180c8a880006426b14000a2bf8780006080d01500168c8086085642500004080e28a504c02de0818e870004c0821cac81e8005208018ad07d7e4804a864790003c080efc5002f688006a9112c001c080a86d00840c805406579c00021186580186c7c4e4012608033350038308052086758300003c8018,
  0x8005ab01265483ba02a4b0001a080095f00b06c80180800e3b01fad480100793d400063d5900000e080b1dd001484805a080549d000bf0802eb4380400680850e6900002c8004080245f06ed9c801408061f100e12c80160800db7044ef880080800b11001a98800c080062b382e808036080085163051480760da748001402ef00000c5029780120042238005a418d440006085cc9b00017880646b9e2000ce080881f000674803a046710001208001fd01e6cc803208010bb000e38800a2321ac005003ba7401860805d5b014a2881ce089089b00007c80523734e801400f366802560803be300b514810a0a70431000008804653249400201d8f1c000a08202c1000258804e2bb6fc0060081087d0002648036080035f08006a100666100660805261001a7c80020812479000a908052080aa17002214803008006532a1524805a08013870137e88008043738000a1745940036,
  0x12f894003c0842b2300011480060808df7005da88002080502902d94c801202d340002408007b5068168801008324fd00016880f008012790016f88020084ae850001488016076a1c001e080259d072ed0809e0806f790016248046080047f055f68803808002a5080040700c449004c080009d87af80800e0807a230026e480040816a510000fc803831ea9c00641a004c012e08005cf06db2883840801e49006040835a080531d0030a4800a0809743003a6880680802a1d00f4a880300802d61011d288054029e600022475a4c002a068538000801b6f80024521cb0000408084950002e880d20801bbf003b1c8018080e7c5006a448014080e4b500019c803a802938000202515400940820b91000dd48062019fb8000a0a4898700000c800c08001af080030101d665001e0807e430085208096d2a4c400200806db7000ea4802a0800449005ce0809a0864a5d00009c8108080061f3a851c80f6080d3eb0037b0818c04a0e8032a,
  0x6f9f80006082e56700050c802222ab98000e9bca7400580801ff3089b5c802a08283d50000a8800208006f703a6f4800408003f10055ec8006080008b050610801e03e334001212c9f000140809c2f001c78806c0803c0d03b290809a08094c30011f480ba0819e89001518864a080b91d003bec802202f790009c080004f0c6318802c499840019e06ae4c00f408842a5000024801ab60638000c2927500034080048b0e2cf880021c27b400040814cfb0007ec809808e21e700006480181bd88c00040803413008f1c801e0815db700028880183ec058001408003770546e080d208023bf00da8c80c40879c4f000024802a6a2a20003201ad4c003a080050908005ab0061390048080042d0092b881b806006805d00800f6b0062a8801e0807a57003484802e0c93f0001a01da4c00fa044a48002c084fc750000b0804006f8d0000c0802f0b017598804e08012af001a4c8018,
  0x8212ac011802b5fc00f808035bd01fdfc86365384c001da1f7a7c0052080072702ea288018156888003c08000a30d1040802a08046e503710480140394cc0022081f5c1000480802c08099e5000658802a08000e35f2bd4802a611c8000340811183000948804208003a13945cc802004438400160800773009138802608030df0087bc800a08018d10115388030080d5310025f8801e0800dc90f2db4801804595400260d9e500012278b340064080783500030c800c0860d5d000054800608006f726b3208006080064710e1d4802c5ab23c01061f365000483706200024080079f006cd8801808050470006d88290080006108000d3145139066a100008b6c1074805a622c800012080a76f0008dc800c088954500003c80080813c910000ec805e2df2e8004494caf0000408009a932fce880060800959025b84800808003a9026404801e087f63f00011080e8080137b0d6ec0800e08063eb0002848036,
  0x35be8400500800445015f2c801c08004cd005bec80543343ec002a080280d05bdb880ae8fad140006028e900056046e74004890eef4000a08044a100ff60800608022e505271c80f00cac4400020802af1004330800a79babc00020803cf7004a188184080006b19c35080364436f400540343a40020080d2170001cc806c0800935509b7c80100ebc74004274f04004d00f66a001980802e37001450803a060bc4020408a3f1f00006c802c08048970046c480280d1acc0036748b6000800b4fa000282b40d000080801f7b0030808010c34da0000e08019db04454c803c0e578c0004089887b000054807e04ac58005a0808923003ccc8024080010d080030109a32d00a80300cc001e0800097080009d019d4100389825d0000c08005ab00a988800a1d05ec006803c3bc0120bf2b640084080083f14416c805e080003d0afb308002,
  0x1e41dc00aa081e7430001188012354e6c00c00810bb30002bc80dc080071f20547c800e6e0060001008000351f0e00801e02d03c004408017b300624480d803164c001c90b004000c08022a30026c4800806bec400d8088b3010000ec809605723000ca0800c2f107afc81fed93140014a037f1404dc08000f101661c8012043250003c07fb08000a0802011014f1c8042080046901764080180800b0309b5b0800208566d100013480040802be700b454800602f8f800f8029528005a24c9ec00121998d0001e0251d40052080040f00621080c80800115023240802437eba800280800287005a488020080091d2d2f0881cc03d1d000267feab4007e0811b210000f882b840dbe801205791480046679614002a0806887019a28826c068560004e0f9a64001e082dddf000268802e083680f000684800e08d0d00052,
  0x1da9f0004e05391c008a3f8fa0004808019811db5f080300818d45000750802408005650340c88042089771700003c801808016a909adf4800e0804dfb00f9e8802e7beafc006c08000df0c3534802a080068300c75080120800fa7511b54800608012371e04e080200800a571214208016081fd870002f4800608281b70006d881dc080055d03f55080600874dd700019080f0091c300102080c02f006a24805298ce98003c080018505b770802007e170016e74c97400fa080031d10f6e080b00800a817928808022081381f0000cc800606021000080860e0001e18d504005a081f589000350807008000ef0525f0809c08001eb08e878806c080051b9b0ac080fc01a56800ea08003c789657482d022512c00bc055ae4000a01eb8800500800cf700140880760ad7b4002001a8dc00841eacfc00046621240020080069d00292c8028053b74004808000c108003fd01ce850030,
  0xa0700001c08137b9001518803e08009f7001ba4802a080026b00e01880220a653c00720812f5b00171080de088c99f000084800e3607e8001e0eb5f4000a0800e27002778802c0804d9b014db0806a067404002a080007f06d12880900800059080030103d39900c80a2281b00000880d008d332d00001883c00803d7500b17882c4080648d000c3080b40805d17000e8880087cdd680028045a0800a208000c7080033b021b4d002a08057130075f080061c05e400aa08000c5080015b014ad1002274f64c00081dc84c001e114b8000480b6290004e08008535104b48018080074f071954804e080650b024a78803c080103928705080420800ce300679480280802f5104659c8024080059f601704801a08002811c714082ca0800c9d0f85f481980865d9100009480285bef5400080854c5b0000dc80520803d210119e881520801867006a0480ae0380d80094080009708004fd05349100bc4c637801da085cef100007480f60802a6d007a088034,
  0x84805f0000f4802823ea04004a1a97a0002e080edd7000174801e3a2fd8001a080963500472c806655fa6800300802195007be8801208005a700757c80400801633004f44802a0974d00018a434c000920c71e2d0000048036086632900013080fa080044f00474c8032080158305d058822668ce7400180973d401ca056978000c080b8930002b0802a2f38c4004608439ab0000908158029f60019028110000660800133bd531c800208000d3080018503ce31013c08087710003d88092080fa990001e4802408080a5002b848016aac220000c085008001408012411ae5e0801009a74000442365d8009c080b6e300b00080b208162070003cc85960d57100060080229100e5f0804008094970003908024341d4800064ae17c002c080543b00310481aa01dd10013e048824000c4bc824002420a74c0004094376b00000c8006148d400020,
  0x3cc10c001608000430be7a0801e02d66c005c0801669081bbc801203150800a03640080050080ae8b00134880340800a930bf88080da0801f8500deec802a08002a1080033d025139000608009eb01183c804e08006b9c04d50806604e494008208000e523af0080f24184b4004601f830006208001010800239113835004012372c0044250d5c01e01de274017a08058bd005e1082aa0800329076c5c801e1b88800030110760000e0801f1b0027a4805a0a723000060800a3100418c80ac08025d90007ec806008007c300699c80ce08008c3014270813e977efc01840802cb7002ea4800c08000ef00ecdc800c04aa54004e08451ed0000c08002b7098c005417a0dc004c0cf444003008077710090fc805008074b10002fc81b6080756b000550800a32ff64001808001cf0277ec809602dea0000e0811fdd000274802403547c00761b68d0033010000533f08d08056,
  0x80316d07e36c80860801b2f0613a8800a1239fc001232550000f203dea4004ccbfeec000cbfcafc003008354890003b4800c080028d00f99c801855ae2c001e0800fad0035b8801808000f103ea78800c080002b08001eb0551410030034b60009c23f05800e00813e37000f388144080141b00f9e08238080004f08000890a6ef100a4300f3800821cd91c00360800301d5133880c233cd84012c0e132c0154209bec000c098f92b00000c80381bff4400340800ae502841c80060d426800420a70c40038080055d08007ed003d05008e0801949156618801ab83f64004608377e7000048807807dd1800ce22afe4006a0800199066be8802001d018003008a081f000028803cb1dcd0006c870ce8008210c6d40162081c7d10005d08636081e79300141c80201ae7fc004e428878004cbf2f500090022ad000123413040050,
  0x8006df5bcecc804e019b900086080cf3700050c824a0802ddf06ba3081867fd9c40302525940001e08234610001cc80520800e710020a0804e8a37d400180800b9301220480080ce074000c08018eb0033ec807608000290b0d0080148eb3f8002e08013f902f3048122083228007809fa921000008801008013df0281e880740376400016082291300015c8048417bf400ea080032b7b65d081ee03860c00f608008694de7a883300b640801d408002951ed0a0800a08032b70005f48008080157d00dc64801c025e0c0048d26504010e2e8498001408013c300aeb0807c8161c8002408169e70000f080080805bf10003e080160807c8100021c80680806e77001ed4804c9cd95c006e08003733e431080cc0800191014558806c17a8800006080013d02bdec801095673c000e08000c703fb98800a0800e1700423c807e09233f70000488042085bb9700012c80080812bd100086c8028,
  0xb8b4c001208004bd097b8080280800119018e70800809c020002a0803865005b04805a08c1b8005a080081500b0cc806c080142f0279ec8028ae6e64000208019930aff78801208008db01579480be08389d5000048816e1b78fc00d8081be8f000564801208036530004f8801a082c671000914806c0801e1700695c80341fbb04000e1eb5e800360801acf00557c80300a155400584ae6a400e60800469024830806008025d903bb30801c4f5be800080942939000028802208ea1ed000024801a08000ad14e79080b4080008b0800239020559001e080245f006e3c8096084b8e900014080122a0e6c000a069198004a0800f1700226480e408005519caf04801c4c734c00ce08595cf00008880b8080bde30095e8801808049690189188002092a4c00ba49e940001265fbf40016080158302355080080805f9500e860806608c0b400961f20e8006603176c0124185d5400e4,
  0x8000c1080010f022f7500aa0828097000938801e08003351a9bcc806c0801d3f075d4c801024ef1c007408011ab001fcc806c0802beb00054480820f0150001a08b976500002c801c1c80e401f40809a250046fc824c04d8dc0304083ce2100009c801a0800d8100daf88004080e789000120800c0800d8b00be0880600344b8002c080c0b500179080103c0e1000ae04c9440014080070901810481660800061036fc0800205a1840046080022d02499080aa080062f005e648022080b3a5009918803e053c3c007c08231710001ec8026688888013e716114006c086010100002c80fc0fa564019e01cf90000a0735fc00600fc24c002a31432802640800f252504a0806c093ee8011006b9f80040080024b85fe78800605816400140bdf040018080066506a12c80340c9234003e2114e0001c0800463006978855e2cc4e40038080e1d100224c800c,
  0x80346301a30c8006080009708b3408004378a38006001b438000e080fb470001b4802808000c102d534806006939c005408043f901df6480360801a2114afa8801e04a96400121696f8007208000e904f83c80120800e2700f270804e084db2700003c800263e7700082080ed59000204809c07914c005608007cf046dc880a604ec3c000c6c3bc4003024da4c007a0ecc90003a0801391000b7c8030a037c40038144304002408001910373348076080268100283880ea0800af1002a0c800c080413303446480062f4360003e0805e1301184c804e080010f08003970121890016080003d9fc7bc812c080016701a97c80306be464020614558801cc01ec00003c08000b34e6f48800c13d670004808022a3049aa083123dd78400660804553020df0802603fb8c0010080130d082b8480aa0803437000710800675d99c002818ac2c00020874131000110803a,
  0x23fdc001408045a3008764812c6aedac001621d05000960802f5700066c8002080a1ab004c608054371d5800e2080010108001b1030e3500121105500024d6ccc800500804fb7013c888052019e9c00300890bd1000084802a6092d0002a0803a4b0361d4800c0233dc002608009250af35881de080032900d05c809e01aba00118576f3001da0f84cc01dc08056390003dc805208018f50027608012554994001a08311a100015880fa0836d3300039c81080800b290c9c54802a08003350098d0803e0800d4f5b5184800607c1d8000623624c006c0801f9703fd0c800608007090def38801008001f71bd098803c08003cb00c960804a081715f0000c4808e08008ad045c9080c008db1000983b6f8001980800d877b5f5080c62359240030080017502f11c80520801db30e31c0800e0808a1900041c8022654de0005408087c50002288182080f79d000db482ca080277f01492081aa,
  0x803c350020f8802808025f9000ac8803c08006cd5442f08002734134003a08002577c7568800e047dac001013afc40026081ad0000c0809557000c0880963c977c01420a6c080332b0e334027401b41401220fb128006a0afee400140802291001d8c802e08031d5000d20806c35deb80050093cf8003608020890013b48006080ce99000ad08048080008b080009d01efa1001c2b02a8000e08225c00160803e090284a0801a080076d31a8e48034526ac4000c18cd5c008a0392b800300811aaf000bb88018c5ba58003016612800780465d8001a07f3e40034080006b080026b024a2d000e086440000649555c0064067aac00e0080747b015c94861208311470003b8807c921ab0002a08099e500153c80080800dd5001d84808a0800d2b39af588052080340f001a648074080094f02927c802e280470001808000a309048080a2,
  0x8dd710003c080055d00f798800e08013bb01591c803a080010f08001510bbb49003610176c0030020c6400a2251d7800780809221001728801a019d5c00b47658540306632e4002e00a4880000c03d5a8000602dc3c000e0800259009340813e85294c000c01f24c00420db7e800340800a3d00a140819e08003ad022f2c80240805c2f00056480260805c050212b080b4bb9bb80048156d2800360801df90216d480240800a7b05b5a480820800eb11b1d40802a0dbdec023a0c6708027e06df4c001e082ae470006408004080029308006fb00586900260803c5b00b944803a08033d30019c8805c347840004e080150b2d2cec80580878040020080010105a44c800a5812e000680808893000f70806a0d10c400ea034ae8000e039824017209464f700001880142d1480000a0804b1f000ccc804a0e56e8010c47d9c00014,
  0x8004fd00328880200800b57052538801e0801877000a94800a0800df30025c8805408b04e900009080380806b890013c080b4080010daf61c881ae080094f014d6c806c0800119080048b01ebc50060080c03100150c81b008075a100639c84ce08008e11322e880ea079e8400123e6910001e081378d0009cc80320807b550054d0801208000fb0364fc80b8080bf87000234800e439f60003c0800071080013723135900ea080023b00d09c800a0800cc77dbec080200802b6d03ba80801c080ab190001988066080065301260c804a0804b77000d288042080042700655c800a6fdb9000a808a900001e2ae454000228574000ae03628c00240808ab50006d4802208507d70000d8802c025d80006408001fd0095e8862c390e6001ec082629300102881e40800edb00dec0802c0800293042c088012080005302d244800a08001c9044bb0800e08010690053a480060805d55000b6880180800397048fe88046080127d049f8c80260b9200004e962fbc003a,
  0xc8dffd000004808a01f4f0014202799c02b402342c009a080e705001470801407179800100802a97002bf88068023a38002e080017b0181bc803008004c130531c8020080532300e89c8028c79d640026080183b03d4e080100802e3300060080ec04d3480004a1e8600006178fbc005608199370017988004080d0c1002820800e0802a73000f1c802806c42c00140805a01000304802e08021c10063908068081bee7000e20801610c5fc017a0803199000480801409132800e808003131a380882a8092615100002880b40800595083db08300080175d001030800471e248007a108c34001e294298003a08125090008c4802a0201f000380c76a0010802e2d0006a128d24002a08019811bd2788038080025110c2988018a5ea580076080a7e30016bc80120802da103634880320800089080019106f6d5001008006b9228a748078080033701044c801a0802e190009b08034,
  0x5ddfd4000c564654000234f688001008016c3000f188020651878000a080183707a1fc8030bf699400380800d5572fa34803c080085103b3b48004085462b0000548038088bcd900001c8012080035f009730804c166ba80056707edc00069d166000ee08023dd060d44800c3f63e400080800c5f017314805418011c00120800c77002530808a081e151000ea4807008000a7120e948012080dbeb0002e880741124b0005a03460400c4081f277000384820c100001383335482d608004190104f082dc08043a502b6588016341e8c0012080254f0ed61880420806d9300207c801ec818b8004272d59c000e3f6788005402dbc00024033d2800d203463c00282cc19c002408032c900537c80120450a800263c42a400703cd26c001a04b56800ba0801a51001f648072082f2070001a08130080513500048082f60803c710003d48048,
  0xb1e3400062af990000207c054002a5b0e98000407a1f0004237eaa400240800fe911f9f480ae08005e700361880d80803c5b00304880326555f400460275880102080022301b7a480380af81400585e19ac002a03ced0004205ce2c00366a560000a402f848007e0209fc020e08030e507896080800804c930030a0834c0818235001cf882b208035810074c480080803b71000d84804e080011b070318800c080044340e160800a0809ba7002e2c8032080144538e7a88012d0a1bc003409abb40012085b5df0000d8800e0811fcf001ce480847297e4006a08003377830c08048105750001203375c00120800b03098f2880560805a4d0003c480540a073c001e08001b100c1788016080489b000dd4801208002e7046c6880f03f154800e60af78401b4698ed40258037b6c05ba6dbeb0005a081c05500152c801c,
  0x800f6b004164801408000ad193da480463f64200030049ec0009c0944b800122b66d400028cd0a0004c080033501876880143016a000ae1a68f400b2080023b13f7a08128080035b315fd0808e0972fc002c080683b00090481082a9c74009c080082108079481c068b55400d8148614010a0e2670003c08000430da1b880c4080267b002df080e4100000b85fb48800208406db000334809008215c000408bdb33000054800c08022a30034bc802c127cfc0006080062300a5a08052080017b4bc4bc800c080017506c45c808689012800482580c80012081b6710000d4806a06183000140676b800360800905005a74837257627803b4087f6fd0001708222627ca4006c0801319026684802e080210d00bc28808611174c000a0800dd30511688006080eb9d000edc801408005db24463c802808cacc00060806b11002b08804e08001010190bc8048,
  0x42d4c00483b32dc002808023c50009e4800c14ab1c0072080f8d700010880360481a4004e08000c1089490810e08004b13d0af4803602eea8066ca4c2b00014080004703c9988010083089b0007688056080016f39a45480728e1d080096080060700367c8006080d957000280801880de900036098444002a0845bc9000050802a080392301d48c802808006550259d480240802c69002bec800e09c48bb0000088030081eab10002088016727c14001e080074b10df4080080801d751551d0801e3cc544001805653c014e08014bd0168a880240800239d715a0804e083b89f00006c808c08d5c8f000034802e0801229000d5082fc0800509c961d8806417d030000608026f500159c801a4ba810006079e910001816cbe00040801de0037e082595d00006c81be04d81800540820c0001c38416800186da56800083335180034055ce00006,
  0x81e4b70000d8805455491000380b23c0000a080089f05fe8c800e58169001fe0445b4002808084404520802063019ee0800c085d229000118802227438c00260294880100da63b800200966b80004785310001208001c101b57c806c0800ae7002c4c802603f128001e087efa700007480100b02ec005608011fb008b6080120826aeb00010c8078080033d01d7148066080006105d70080a05148c00224080103f00380880fc08001991e8980801c109ea8071c083b6ed0000d08048088b80003a08035dd00057c800c080001f17a44480180d215c003004748400322c9300001608b39a100009c801401bc04003c080046908165c8012080205f002810801c080015101ba08803004d74800547781d00032080035901ede4800a0800c912a37c8800208005bf00464c8024083d1570001cc804e01d6b001360813b890019748078cbbdc40020,
  0x800c910174a0830618c8e400d61291c80014a151000058025e9000121ddb4c000608032990026a08044080363b03e488805808003974974d88018080187d02a8b880240cb9d000321772bc00f4080beb70022bc8008080bce100041c808a270b00004808002f5005e3082b00800e6b0020d0806213f84c013808060e900f154801c0800829048b9480181d268c00209054ec00a00801d69005724803229e0d0009a0803e33001b24802408000d312afa4805a08bfe001320800607004704817607edd000b4080033d032bd880a802ae480114046970002e080010162f25c804e08004c1015f78800c06a62000380800a630025d08094023f58002008001df080020b008ae90022027b3400ce07bae800dc0810f510000f080de08011631faa9c8288058494000236b860001c0a0cf800200bcf08000c0800b2900247080104717b0006c,
  0xedc90002008107510001908034652128000c08000bf08006b90203d10030134df0001408141370000f88094131820009e0855bcb00013c8064061dac00665e67d0000c2f7a6800126f97bc0048080107900adc480504ca204004605f658022408212ab000eb0804634605c00180b43e400180800d6901a6dc8024278a0c0008080023900fc148030080051701c64c814e0c7b30017008008511484b081d804d6400114369c78001408000c5080016726efd100480800a810031a0801247b10c000a08038ff0008e880e4080009d0bf0a08018080b885000330801408009eb01f16881a40aa5c000a2081e93b000734807e0806179001900813e4f636c004609c318001a611c2c005802073c005a11e32000240803acd00f6d8801e025d9400900800fb50012548032073cd80148080048101132881380801a4d12cee882180a964410000088024,
  0x800d13034990801812a600003c03ad08005a081e14300014c801c0801a7b02610c801206a6f80012124c14003608004a32227c880d4080016f00c7c08088280000756f8b0c03615ddf4001425417c00c608000bf32fab080ba2cf62401aac101f8024a080139f00ac44805405718c0176503f6001fe0ca61f700000480480800133daff5c805e08008ad04beb880380800191012ef88022081bb69001854801208013370024008030080013d08002a50139210054090ac8006e0800745009ba480220df848002a07308c003c13932c0020050e3c0006079640007008005b3b92da08018080033500891082128b4204033c0825d39000a1c80281588d400440803761072754803a20e308005a89bcd4005a08064f10024608054080006708004b105d499001208001393f2f64805c1d318c0336080011563eff080b40801b370012f88010039828000c08006fb0115b08060,
  0x80015b080041900e32d00060803071006d10803c4424d8004608034d300281481e2b77f18003a3bc34c00140808641000514854628000054ed12080580c3030005a0a068c0006080020908003a102c0710096bc18040018022c74004808004450800463007ddd001e1278480002818704003c060b9c001608001fd02736080361845e400561d1598000408142270001808024193ab800b411acf000320b356c00d8080067f0058fc8040084c94f00035480060a8ed00026080013700ce5c8054085cc8f00002c802808024a105219480320848c6d0000b882080847ae30000a88002a5005c070e080c937000c58800a0800265013c2c801e0835e75000348805a029ff40018080d9d300042c803201e5c00018081a9f90003b0801608000a3080010110179d003c0828d8d000294800208112ed0000f88082cd04f4000804aca40022080503f018810801e09d494001401982c007e,
  0x80002b4e7140800208eaf8900002c8082c460c800140801d950024b080480807cdb000700827408029e300085881dc0800b031a72208052080006708002950bf965000e080669b0016a080720e354c004013407c009e08014d5009b008094080955f0014888416089bcc002e2607f00072099b640014080016f1a2d0c801e06d868001c040110001e08020fb0085748008080b03f00b5f480dc080150503bb1481160800359051160808e080002b28a6f4800e08036cd00f38880300806fa3012de880b42d72a0000a080202700084c80b0059bc40010498d1400260800bf50160c085cea9b02400140800a7f001a84800a02b4280050038a98002208012c1000d2c801e8f4108004e080f9710001a4801ea12e3000b63f41a4008a1b55d0007273cb04006c08231a300034c802a021fa00004210d98001a08016d3003af4809c08077cf0079048012080205108f03880f6,
  0x801d7103a8488042051f6c004a120a300064080002b0800509061c69001a080c0b30013f48078080085300a3e48096061a18007c0800b8d0016e0825427d1d8039a23ed94015836cd7c002483b2c4002a1b0308000a0800cf1040f5c800204f96000400801f670013e080020800eb700b84c800c8cde8c002a0801aad0d99d0804c17c4d801b0090f7cb0000488008080009704b3e880040800b11005160803608273ef00009c80140802fe702aa3c80225d154800080958bab000028801808044ad000ab8806008011c5012ea881d40db4600178080101f15d77082ea0803ec900367481241a342401d408000bf080011b1da985002a08024050056888026654fdc000c08001f70126a480240809e8100025c80169a68c0000e08ba90b0000ac803c08061c7022dfc804e05c930006c221d9800ee08000a326679c80aa37f138002e02601c0024081a45300155480b6080018d08005d10102c9001c,
  0x28fd800060802d3b0005e48016d0bba00026080335f00518c80360824b69000818800c08079250004f0803c0853051000158809c84c6a0006408002d72f03288348d82e08008a9e59d4002a0b7a20002618cab400523df95000080219a00016080019100ea9c80261a00d8002e08001af0885b4801a06a748004808001071c83e880b408025730051a08084080259d024bd8804e080017b68e27c802a51783800283ac9f8002c6d3fc000060bb70c00180c421400060800eef0906888018c10028005e37809c0098081862900019c81720800c6d00d968818c0800e2f012a2081b608002e7012dbc82fa080001f9ee08081e00816a1b0003c08020082a0410000808030080055147efa0808e0808a41000354807808005bf002b8c801e104bc80002080fb930019948012898010004205ad64007e2cd6d0002808003df03e8208014100009509cb688058,
  0x692b4003a01c0680044080016712700080c60800ec305d1048204080de29001d54800a08041bd000c48809c6b9d60012208131e3001e8c82ce087840010e0dc344003e1178f80030082fe690009f8801808000250e3bd880280800d8d07e3a88030074ec8002c0803191001b70805e127f2c003e0800065900c68804e08018c1002b6c80460a797000061bfe4c00140b300c0006086baf7000190801c130b180036098b0e900000c806c08001c900981c808005f264007c0a64ac02be1bc48000060802f4d019dac802617c908003c7ce2b0004208455d5000314804e6ccd300042708b140090081916b00191c8082622728013809ff78021c0802851080940816208004070089f480f6232dd00018080013d1256a0806829f47000100820063000150800e0846e170000c480660802e85000928801808002950158188126367cb4005a,
  0x3eabc001602c7f000b0080351d0065f081aea6f32c000608001b708001bb077d1900240beaa0002008232c70000e08222b03fb4010e08008e100c640815608004c704d56c820202d75001761a0fd400280800565011c7c8048080003d093c9c8020086f9350000d4803408083ff014b8c80545e221c00560829c230003588030157058001c08004450177f0800203dd5c004c080753b001494800215f9500016080007f08001bb11af25001208000a7015cc08026c2dd9c0070080067f017e4481521160300004080e3c9000108835c08fceb700001080f05157b00028080033708007c30060010020089cae1000040803a17b29c036608001b700d380811008040b70004a080041dad3800022936b4001808283a30002148004084337b0001448054569b440084087560500006c80320812cdf0000e880240800dab001040801c02c83800200800c8901c22880fa0800a9f00227480120800089019e90801a,
  0x17724401c008363b900006c80721014c0000808019b1006130800c0a4788f000008806a1dcab4011003037c011808003c70068c4802c354d04004e02b000006c0800b9942c0e88004080526d00036080620229cc00fc080a22900398c80b20800bcb5d0900830008000252ffd00802a0800fa3002cf4803e0810ca9002b10801cd14e88002a081d79100036c80424f236000260801d3902722480400e0d0c007482f2dc02a40815bef0002f4802c032ecc00721f8ae80244081406f000ea0800608011fb002064806e080aa39000ab880180802e0d00300880300800b7b036088808e131e8c00420801bbf0940688014081d51b0001a080060a7674003a0819dd70002a080bc0c230800220802987002a0c82908ef4a400fc080023b08002a1029525002e0307b0001a0c9e8950000048040080049382dbd4800ca6898400145959ac009408046010011048014080166f0014548048,
  0x800ac14d65b8800402127000240b509800c25bc4b40172080008308000a702820102be070404003208135530012208004080268f007098804a08001397b3ed480040ab12c300000c81140eb7c400060801d351c567880320821c01000454803c080034701a474817a0800cf101ceb8837c01c680001208273e300057c8014080081504eb8480100802e9700bfac8014335cec009a04b468000208944570000448006080037308004c1003fe900180a3178001c08002418513408050090b383000020801e08002695af7b480120801b25002e408012080144500f52c80160801855011a3080300807895005970801a214fb4033a080014b0227b880d4084a3ff000040811e080c7750059dc80240800d0f14e6ec804408061ff021a54800a03dda001a06097a000a0083c43100042080500cd600001e0800ed5001bac8042080033b0199c0804c08fa48009605b6bc000c0808281001494814a01cfb0008c03ba58008a,
  0x801bd90415708034080b0e90006a88086080017b06d814800409c8d6d00000c800808049550008d480a00801aa71eaf8c803e0823bc10000988030019ac801180802d1f0092b881222797dc021602f978009a0803b8100101481440801237007c14801e080289f00057080081140e0001c081afe7001218802a086461f00003c8062080118d000f10800c080e58b0067488058258c18000e412f3c0048087bb400400952357000024803c2e035c0020146374053402a0040070080154900cf9c8042082e877000168804e08000fb010fbc802c1d8c6400a004aa8401980ec52c00da080028d04034080c4301938010a042d24000cc2ef4c0010080032900f1d4801e1d631000329729ec004808097cd002f6c80460808d37000e10800c08015c5149dd884580812dcd000c9880180e0f98013c089c40004a099004007002a42c00320801159047d388018,
  0x800b9b0dc6b0801208002b3005d54803e081ee93000110806a04df94000808003353ca7b4801e08000710359f0803430568800080800de70018f880540569b000160811c5d000b64805408231af000e04800cd884fc00120800e3505f520801a08050770086e480600800683215494806408003ad9c9ec4804408007bb0a75c480906e467402d608028df00f5b0819e95cec401020803a03013f10801c0800cb5005958800643752c0060081755d0006cc802c24ce24000a08006850031e08072080032b4c5c54802a0801d890117d880122eb804004214c7c0002445607800e00801b311072d8816e08001752ab32c8366080032b06739080ca080016700d314801208f868000e08003ad080043f01621d00762e17f0009c0801d53012828801e054e7c00c20a5d31d00000880480be3a80028aa29080060c740e8007a0811ed900014c805808070c7005c94825a2ed720002402f9980054,
  0x2c4c000360c9e4c00c201d410000603f97c006a080147101ca70806c083058f000828800e5dcea4005208025b1008838807e13b12c002608062530222708048080025f9a8d0080043e7138003c080266505a48080cc0800d8b0058f8805a080091d00a83c804a08007374a7ce0851608000e33c2b9c837e081ccc70000888024080ca01008990802e08657400120800ec30f1e90800e10eff4003408092ad00944480120800bf51b6fd8802a13b2f4002608032d1009f98802e12d134006e12deb00004058158001208005d12c7f54800c0937a4100000c80c019a574007403fb7400165afa0800300800e9500700880545fae70001e0800e212bc20c807436f0ec005402ec4c005e04e708000e08099950002a487120800d8500334881a00817aef0002488016080002508001cf082bcd000c0800aed01d64c802408002e70beaf4805057f8ec00880979d0100000c801e,
  0x80366d000a5080028650e4002a080337900eac880ee080e0d70024e481b608188830000f083ba0822aa700009c8420080011912fc3c800208758630000f8804e081b6550002bc80180a69e4000a6d5978001483ba5000060804b31029f54802a0803235003c70807008000c5080025f016c5100563bccfc001c06fe04000c0801aab01163480264dcd6800dc08001990196b080680801279000ca080285cbb3000200ddbf0000a0803fd30019ec8006319c500008348620004608052b10008dc80140295c4010e080103d15caf080ae08045bb000aac80240f55c4049208075bb000da8821c08086b70011b0824057d01000045fb998001a024dfc0010080ad53004c2c804e0bbea8000c0800a5700a500801208002e32de9c4801808009f70339fc80300843e0d00003c801808005090031bc80320806065003e48807808067bd0020988010080266f0436988020081849f002218802808030fd000e58806c,
  0x8001e7188d00808c08004d504008880166115bc000601d85000024b161c003c080017508001b700c09500640801af302fd3c805008002c5018de480ac063564006e0d5b68000c086c0fb00008083dc051fa800d89d3ae8000e02f654001ed59740003aa12d7c00c00800581094c44800801fd74002a0800fa302928880100795a8001a081b38300018480041a7d5c000c08006cd01dfc48078080030505beb4804e02a88801680812f01001968827873d63800360c9604001e3df100004c075918007a081876f000284801ed90318003a080010d021264803e080d06f004c88801e054cc4001008014e7046bb4808401b15c00201d915c012a0b4e1000200800b2d015a70800a369294002ad68108004a0429d400160800757026958801e0803e2f001be48002512cd800c61681f4000a0800aa90e2338803c,
  0x8006230d242c802a08016c30061f8803c02e2c00018080de3b004d1080080808ef7000e8080240324c8004602f994002a080002f08ef08c0480387d8004e0800a8110ebf4810e080a79500d89080446ce7c802a008046b1000fc88126080a9930019f481320801e0b0501b88030029d68001630c744006601e8400002080586f00ab9480040aa61c0006afa778003c080007102ecb080e4080c07d000a0880140813a6b0005c083be08008dd074f0480180800d5501785c801e0803dc90149e8801a15962c001c0ab18c000608000b30800503023d610030080017f057c008080080015101810080ee0800d0f00429c807218e940006208073e70021d48004080028126a81c808c08005ad004c24801c08253630001bc818c0a97de700000c80500800a7558bbbc803408320470000b480d408000ad08002a503b95500480818a7b000274804c08006df38cebc803e0806803011638806008010e7003c0880ac3755a0025a08049690004fc8076,
  0x1aec800083e13c800ca08042430035ac8080080079f1801e48084080399b00427c828e080018d8bd630805409f573f0000088004080276b0009008114080052f8ca6a88086b46ee4000606ca4000280b43900048932e20000e2792d4000a080e0b9003c9080080ce12000a008000e9385e60801e08a1ff3000054802a205890002c08005d5002d38802e081b9650014f480060801e2501a4f0801e0802dc505535c805a03c1e000300814b7b0000c08024082f0e1000108800675f0e40036109800004e82b2040024350b8c00140801f5114d0f48018097c47700001c800a11c370002a0a3c74001e0737a00012080357b02af248060b1084c006024f12c0024080023b08003f100b4b5005a425b800002080002f08000658c75cd0058080006102727c802a868b18006014b2a8000c080139d1f6da080480891f0900003080085d4d000004080019908001bb00d2a90036,
  0x800dfd001920804a1c00cc00420800c5b0200c880220800e5700540c802c0800fb303e2fc83ee08d7ed900003080380800067344d20803a1ae9a4000251f57800241a8ba000b20800aed07bbdc807e02b2c00050079120030a260a3c0050d98a7c003005821400460800949133800804a04efbc00600808ce300238c800cd72354001608020b10070c880240800035080016f124da100545a9738004207eaa400861b2fa800f608001510f724c8004096782700000c801208d05e500003080e6023a4c019c09e83fb00000c80860802209009dc08036106e640010080295d00075c801a080c4bb001d00831208017d50135748234068c3c001c080aa4d00a56c802a081d1cb0002888024080035b008ca0805a08002ef0187a4801862d8dc003008002650664bc801e080066500f36080664af52c000897bf5c0076bdb2f8004828405800240880800084,
  0x81574900026080280851cad0001b0803c168738002a06b2bc0122352ac0009c088e2800e80930f1300001884ee0d5a4c005a080e197000338804c080cc4d003ed080320800fd909559c80160801505000a80800629088c001408443b70000a480160b36a0003c6739c800720800277034374805acfd890009269466400a008000bf08000e90cdb5500660802b2700072080b0024880001808114c1000970802e2db1fc003c0800e1d001e5480ec05573c006408022b7000ffc80f60e01f0001408017e1007e68805e08017bf0158dc80565e1aa0007807c33000f4cce358039e080615b00026c800a08003dfb31f78801e08020ef000bf48008cf07cc005e0800c830135308024080063d017e98800e0853dc100016c807e08079a3001570801e08207590016248072069d10027c0800f0d00234880dc080009d080028305100140ae080013337a7cc80484904f400564818b80004,
  0x8007db251fac8030088b71500002480480803b11000654807a205a18004c08001c100a29082d2026ffc005a1f4b18006c08013ed003ec0804808de500028100006706afe080621cdef402687962e4000e9df130002408001cd01b2f8804e08000ef0616e4804208051a10008188066080c03b0009c4801e08009fd00ab40803c08003c7005b1880045be54000d808000ef0690f080085000002d50d60c028019710007e08363d10003e4801e8f10a8002c05972000424c5514001008000710a5ce4804808001b148e79c807a0800b7b591bf8809a08007b50dd46c801a296470021a08004277b8574805c0804729009f04803031b00403761d58d8002a0388ec008608051df02bdf88114080063d0034308076088fa6d0000848048208794001808000d37fa6f480c6033528003c080021d012ea0803e08171950011a48040080582b00921c805c64209400129161c80054,
  0xee868019008029c300070880a28962bc0102137f4000da06e1ec0010028e840044693d24003a08029d5016e90810e0eb2e40108c00f24022e080279500661881320802cdb07eec480147d50cc0006068e900028080595d000600801e38dcfc006e08200c3001348803c080120d30d210807208003290059fc801637f320000205b9fc00a697a790003e080059f7894fc8018080119b3decdc81f210a48004a20c792c001a1be6d8001208487cf0001fc801008026d5000ffc80066dd898000e0801459001984803c6dcf34006a08003d70233d080a40803b4500a64881920f094c00160803dc10007c880b0cb349800101538e8003804f58800460939cc009e01be00004016ea8000b472a758000c080001d323400810e08005fb014e8c802626c6a800a8080002b08000bf439ec9005267b4bc015c,
  0x343308003c0800727018450800c08b7b8000293e2e4023a054160022e030c640192116e60003c2fb34800280251880008a8f4a8001248c464002e1e45a800260bed089000004800a2755c8003c0801bbf0d9890800205e294002435b5c4001c0d3d64001839a88400960800e59275f7080120802b8d0050dc8090080787900e28c8042056a1800360a47e40018082a6d300069c8054227b1403de01b9780156080844100c84c833e0804465000f20801c09563d1000018801a15763c003402f2ec00321fc688001808002a50224688006314c14006609484ff000020806604624c00420b7bb0006408037f3005a78800e0800125080052f01caa50012080050902efa880340800191080031300fa21003808033250054b08046080042d0358a4803008016eb002cdc80541b4dac0044080108701e33480465b06080050,
  0x808fab00023c80102fd81c00680ac38400fa08055b701d04080780df470006606b124023a080152500f3308038025ee0003a2b39d4001402a37c0040080039703675c8008080232f00a30c80048c0d9c0054ac91dc007a137770003427004800ce1f04ec000c08000fb00fd848004080280300897c804408012cd02659480c408050930003e4816e20d540022ecd10ac019838af5400300ac02c004a450ac0001e102e74004c080024b013464809208001f332d568814408044a10097c0825017f8e000c203ecd40012446d28000a544fbc008c3c07f4001e08002871c07b08016ac8444002c02791c000c08028bd009e8480b201d7f0000c0800dd3015d38802608004c102603c802a080001d0d950880c03f120804680800b51002af88046bd1f8c0036028cb0000e0800d691699ac8046,
  0x80062f00b71083a6080364f006c9c80420808f1d0086a0805606924400120822f910003b0801876db60001e08010b102569c800a08042190032708020080230b0e2c3080040812bbd0004f8805405466003620801af3001ae4809a1e3df80096325194001a58f38800043a530000200802d71000ec08018080033504b71080480b18000028080062b3493b08050048490003a01c6a400060c6e7000500506b000643816d8026c51f190015a080008908001010f099d022408000d30800377021d95001e084ef8004208d4940036175798002208001b100d464802a22ef30032418bf5800860f587c0028081742f00036c80a80812c77000fb4802a220de8000808070bb003ae8803cd90e40003608091450013cc805403c7dc00420801d870040b88042376f0403f08a9b9c0016080015108001b107a6e9002637114c00221c69f80032,
  0x13e82c0018081317b0003f4807c080013d091254816e08003d100786081da0804fa5001a1c800e081e595001a30811e080417b04073480380800047080031d05aa1d0088024504003e080017b00963880fc0801b5501186080fa080395b001fec80b008000c1b0c4bc80ca591a38006cdc032002420802b130009d4802aabbeb800520801147003a14801208001c1008700801807c9b0006808056ad018200800610228400be08018a700754882d008003010457c881d40e19900038080b5bb0025c080600833c47000200803c0233680040080007107d7788048049db8003208002bd020f6c800a258000005a01fbe40014a99cdc001808020fb01b254800a0988e000aa0b927470000048166080f8470057c081f208013c3002f9480ae01de80004a01f9c40018a5f32c004e3291a0004808002e310d7b0802e0ccfb400de080002531639880d4080039709a27080a03d98300110,
  0x811507001a4c801e08018ad0583208014100006d14cee880a2219eec003a2b3980000c08012b307fe78802c0852399000290801808042970044e0802e080166f10da3c803c4b9264003c08010fd0167f4804a15ad00002a04465c001c080025f04659c8050beb67c00460800f070054a880060800685002574801a08212cf0002c88030081c45f000748806608023b102ec3c8004081b1630000e4800e0d2c68000a0801f010d932c8080080020b40e3a4801c049f44000e080018527bf9080485b454000540802d07003cf8812c0800bb70106c080240809805000b78821c080148d001e40801c101808003e4e8b0400b80d709403c24b615802100a1be800160801763023244801211e1b8000e0241cc001608012bf015120805a0817c95000aec800602a8a0000ea04cd40042085025b00028080280c1a70001e0a0bcc00300805123025fec807e02bc98001a,
  0x8151bd000ad880220800c952d6d5c803843ba4c007605299800320b2cfc000c0803cd10031dc800602b52000363b3a8c001c26664c0092072658002248c1bc013410534c007208006550d433880761cca1c00de06b2e00062080037309f54480fa0800a7b0375a881a62eae940036080a17d006a10805e05d954000644dac802fc9e9e3001de544494001208019ab0ed570802a0d3cd4001e080011b08002a501ef010032080035901b3dc803c26a5fc013e458d98001008004bd0382f8808601bd9c001e08002cfb08cc080106122a0008c08000e519c318803608051070016c48066081610b0005f080120801e89001f2480b4080836900153480de359468000a66bf3400360802027005808800608680e300003c80129ad3580036080bcb700a86c800c16d124019459440c00ca0801499004f388336080055d2399948348,
  0xcb23b0000c085d3f70000a8803c0812d5100024080cc080036d0366a880481fd35800960800eef04194c800e083af510004308004080018d3cb4a8800608dc24002401b60c00e00807d63001714832a0803ff1000c20850a5f560c000a08001af023da880180806ae100244880360804919017ea4801e080085909ebe0803c08001370b0ad881502d0588004808004094d3e38800208047e1000c5c801202b39000640801f0d000d98806213bca4001608000950209b88018080046902a798805608039a100b414802a0ad91800240a1f20004c08ed580030080b9390029288026080c8db00204480280803d3f002ea48084112e9c00800bdd6c00841823bc008e0214e000f008000a701ca4081ca1046bc03b21ab6680180020ec800668425140042086e6ad00007880660ca3ec0032aeddf80078db7258000c08000d3080050b013641002e0800a97078dd4800e,
  0x80518f000b8c806a253b18001208016d903522c807a06ad6000040800295063378800608001f303915c804494d4d4000a0806971001e30810813d520001a08093110087ac80b8081d55d000fcc8012080ccd1000528800e12784c00e408043af017ec4818c080b9dd0012648016080037301bb70805a0806109000564801e0806997004380804a0803b5f009944800a0805c8900cf1880d808001df03c5288644564ee0000423dbb8005408059890126f0805008010930033d0801008007b500a170803e06296c0016080628301cd5880061357d400685ba95c003057180400360828f430003e08028080010f08001b703b2510006653574005a5154f0001e3d21ec002608012c1002888812c353290002a084635b000154801c2d6bf4000c080004f080015d09dced008a080bee5001278811c65d500003c51ef08004208010c90086e48036143a08001c3f85e000140382e80034,
  0x805d1900aae480ba57a25800e232d00c001e0800b5d0422e880080801bd7000f38802810117800500805f77005818800408a973f0000c080080802f510007d0800c549c5800f60806fa300045480ea39572800b2080050b020904807a10b380012c0a0be801ec049210018c081a43d001c48800a4e7884006e0801d6902e56880b203b88c000208018fd010ea080040800e090353888030045528004e080006d024b94805a0800a6103cca8800835d17801d809cc480008104788002a080594d00062c80400800eb10027fc8026522dd8010e062e8400c628ba90000424a2d800300800a49005868801e08004a309b0ac813e88815000f80800287008d808156082e3ed000884810608030c70006a8817005d0e800780800e7100c8788034080059300dfb0806008009d918dd1080481d75400012034cd4003e0800db70be5a080fc080120d2669f881ce,
  0x809a130005e4865808047170208a48074032f2c01b611ff68001c080080505ea10800e01b7e4002208057a1003030805c05b838001e081a55100015480400800a6700a3bc8030c8d48c003cb0b3bc0008081890d00157c802808000bf0205bc801e08000ad01a478802606ab7400180484e400e441864c002a0b0d50000aaf247400e4080059505b28480d208045e301aa90805008013ff004b50802208003050800347007af5001221253800ceae7fdc03880992d2700000c8200081a21900014c8018098dedf00001c801042939c003606ace0003c0db168000c2735d000320930253000014805a08038c5003818809608008231cecec8016080928d0028e0806608000e5080013301ce3d0072212970002c246308002811f748002a01e6e4003814b6e400902eaee4001008002e700549c800c01f08c03840801139007d9480421feea00032,
  0x82bcd300007081bc08008050029088504878030012c081f9f9000418801c0b6d00000c080103d0686b88006089252d00006c801e50bce0000c08030a30261d8800c080253d00c8d08006076ca4003c02d204005a18c61800320852740034080035901dc7c800e052f10001c18ae780024080017b3a839080920c2bd2900000480be0a3fb0010e0800065034d3480e60803ec3000b38801e0809b2700023c800408004d50a3bfc802c04565c007e0808cf30003d0826294851c02ca112b18021c0c9060006008e0e0002a08001fd09dd6480080869fc1000034800c023d5c00a20802543000ce08024080a543000d288072080247d01ec14801256e55000640800ad9626da8804e0803be300f324800c027894001e0c02880062b662c4002e081ab6f000c48802cacb560000c08011f50ff2a88018839eb80012096674003a080891b00d5c0804a,
  0x80180706e43c801456c8e4003a1073d0002a08100c30000fc802c03acfc0036085537300003880282ee1f80002a82d2c000a02e6b00006040ac4003c08001b7011184801208007db001fc8803c02db1000144c1338000c1cd77000340d9ea803b60dcc2404a80b862c000e08089230021b0803c081fd21000128802a081157f00049c800c080259d003b5c800a1eebf8007808008ef009d98802605f924001c19d76c0048080021d0800409007ddd001408004d50033a480760800ffb5301c0811a01a07c000e080357100e81080100800cf116f35080440885f800166652ec003026ba1c00ce01fc6000a00298e0006e08d3e7700003480f61706d800640804a5d00069080120800c25008dfc80140806b870003c480180804df9002dc4802a08005990368008022084ad610003cc800e080260f062c60801008008db004980800e080954b003704802a,
  0x80048b021c8880b408735ef000080800c080170901d9f880404810c800547e8f40002408019c7019458802c1a7560002a257f84002e0577b0007a0805f33002434802e1d0fa004160550f4001c08057d1002124809268466801e40800827005fd081be148fc400720804e1d0027d0805a07955c001603ad10001404dcc8013008eda93000048800c0d5b100048471660004e08f64c001208001bb02ad20800c1191a8004410f8800070072ba0008c1842c8001e9b84e4000403f5dc001a0806aa30029908082b8dea400e0080765500353c80220800c5b0244688074080562f0009a080280808fb7002c70839e08027ef00c2248648080532300034480160803f3700c918802006b938001e56d7c4002e0801e2b064b00800c0810f19001068800c0b415000060808bd9000aa4802a0cf3f0006e1725140004,
  0xce4c8000b408217c1000118800c080003b126800808e08000c50eb7348072080015b235200800e701644007808008cb025534804608012b9000eb8833c05bd100098080574d019fc080ee10f28401c2080a4570023a083025ac634002203616800420611ac000206ed50000c080046908004ff006cb900587371a80056914e940022080079d002ef8802a191de4000807a26400523b9b5000080800293005bc0800c0800fad1537a880044225e0000e080006d08002f902c9e5000608033c103218880240818b59000a1080760802615000624806e14b718043e16cd14007e01b6100072088726f0001348036080044f057ca080640804e53000738802a0814d730008dc810a01991000ae3ce5f400cc4ecb4400461ad9900018469a4000d229b71c002a0803aa5063af88080080dc2700776880520802719002d54801e1bff780036092b7d900000c804a,
  0x80005902f25c810e0800b110346508612080dac900180c806c0800bb7120da4802055aa5c004e08667130000c8803a07baec003803791c004c8a53f4003c0800355283944805c0800089025ff4809c0800dd500286c8052080008b0228308002083c2c500005c80421883f8002408008ad16b400804c0800acf0026e8808c14d4d00072083ea3700007c8010080d15d004254804408012bf003c34803602bdc8000c9c6640003008030670a2aa0807608006a109ad1c8012051870002a0655a4005027a394005801eef40024080127d0012548120083ae1f000174804208000bf08001610e38e1011c0b2576f00000884980802a2f0078e882be07b19c00280801105003e1c80a8ce691c003208001a300d8988078082a7a90001588024023e00006408053830003188060080031d9197b88084080078d0e9fd0803c08004d508341880260801871253244800a12a548000c0d7e8000200805400060,
  0x80110b006d08807405ea60003c08003ad00aca8809608009ef01895c80160802a5f00855080020d5a3c002e08001cd050370802a0800b29008f94805c03bc8c00120800f4303fe0080300800097080009d03fca1005a29b774008e6680d00014080565f015d1880588e780802a208099cd003db4801e080f080042627bcc001e0800fa1001a68801c08018f5001080809803f25000960399a400367437c80028080003d080006d045ac9001208004bd003d8c80a2080003508001d32ba401011c08059ed009ba881681379180268087b5c30000a8802c0928f000401c119000800800be1113d708030080095500a0d0802a0800653101d64800a2ff9b800500fefd8001209bab4f00001c8028048ccc0068019f34000a81c7500030080361100087080a208007c904c3a4800602c9a0005a0800e750020ac801e080546d0003f0800e01da9400120800061080019904abf1002804db20008a,
  0x8000a308001af14ce810042068cac00ec08011e70088f4801e9ea728003a085a7090000fc8092c11110010808222d30002c081120806155000b1c81dc88762c0072682a8001842ea388002c0800bdd017c60802238583c002a08007ed002b98801408268330000a08034116e98003208057a101261c802e6149b800140800d69052910804808007cd009880805429355802a4c7a970017a0d5dec018c1965b4010a0800ffb0320f0808407bfc8004c256d10006e159b3c009a08047c3024840819808008533f0b108014080303b01ea28804609144c000e501140000679da74001e080365900ad4880c008011c3007658800c08af8d1000020807c05d1f800147f6b40002e08083b900107481860800397080045d009379015008005654145888008084ecc5000088809c0803229033a7080b80800f6b003300814c080013308003a9013fd90028035d1802a608ba5570000248042,
  0x80826f003a8c804e4a5380015e0801633001a5483a202288001da0805ebb0097fc80100800233031434813a137768001c115e0000380429d000840808e790002a8800430798000240806fa30137b8803e0800137592ebc8060080b54b000af4802a08000c55374d8803a1d43840014080565d00ce848016080277f009f608008080061f5cb190802a0801241259bbc80a808009f75ff4dc805e080059f009b70801e08060530002dc801208027770015908012c754140032080007f08002a501dd8901261538540006080016f151010800a08000fb08001990182ad002c2f13ac003a0be5f00168080181300708080783549900032081aac5000104823221f70801ac080017b080023b06a811001c0800c7300c6d8803608021971358ac83cc097232b000024800e08008f9089b888034080065b002df0803c080004f03e7d8805a0800d3d036024802062028400420a394000102ce0e000120800e57004fd48002080069d0dae78807c,
  0x807771000edc80f208001335cbd90804602045400088db5cc006401e84c000608002f50101a0804409d7413000008801e0801d090c3cf4804208018c705cf48804c08000bf01f5008170862c6002223af96400ae0800a57562880803a147594003008012d1147414800e08028130014308058080015d0800241036f6100121862f40006036ed000321c2554001008002ab14bfa4821ec3d5d0037002e2f0006227257c003c08000e5043bac8016020ce800080c7538003c0802fcf0254e0803408032b308bf08800c08005c902a060805a080ca0700924c803c08008530102e48036af5c480024080ae4900c3c08018080006505e3b080200877f09000050805e37fa7c004e0800b6f420c1880b00800f95001948801e05633c00040801d9901cfbc804808046f90270b4802c08042f102156c8070082155d0004ec810e12e8500008080cb650013a0800401e198001a0fca9c0004,
  0x5b23ac002e824310006801a620004808203630005b0803a080daf5000b4c801a08000e3080017f0393090084080157f094520801605cc1c00e408071830006cc808c0f8e94044e082248003c0803b59001380801a080055708005cb00308d00340802a650bacfc8020d4f56400600800a3d0296ec80182fc96c0042019f9000a2080560b0002bc80720800bc303f3f8829a096974001c08b3ec005614a07000540800a7f07be38801008256ff0000a880060809c1100765c803095b0d40054080090500609c803c02705400ba178e1800a2081ffa50001a4804a1cc7b0004008060ad004ef080e606bb1c00ea08027d1006c1081c006b0d0024e0873ebb0000dc80120838f7100059080046340f8003008008f50035e880720800bb90017c4808a03c63000620898915000064801608cd583000060806c5e4868016a0805dfd002d4c80a208002a1005830805a0800a496a12fc81e4,
  0x40ddc003606efb8001a080c7c1000e6c802257beb000482b3c20002a044a6c003823db2c016c0800047062784811a080107b00ba3080bc0844d43000088805808004250054d8800e05363c00180806a3d01f6ac8064080005908001753f3a150126080089b00e11881980803d9700043880a437501000ee08018c7131e1481f2080067900fa5081380800251024060804202c64c004a0897d450000b8803002b77800664bb924004e080006108008c3033681004612870c004a16d1a00150080123104eac0804e0878b2100002c806a06ff3000b0082d3d3000af08090091a3170000108096390c14002208085b700486080cc0800b110274088012349c5c000214c0e000dc0819067000228808cafb47000dc02e968001208000a302097c80022c647001a2080015d1a7714837ebaf1b000060800a8108ff3480ea0800599608250802645c2bc001608010b12226188026,
  0x76c940082082dfe500058880060800511002cc4801e08002091c872080081f50700036031e1400120373c000040ac7580008088a98001008072770033d8802c0866d2700013080c60e0e0c003a0a8b70019e080028d00d59c819a08004c70286c081980804243000cd08364cc7d28003695970c001a08038a7002ac8801e08015410089a4805e0801e490bb470806c0469380008081727500017880c0065c980082a3661400a208008690f630080080800f290027b08018082646d0004c08018080063d00f7908054788068001c0546f001260d38b40006082c4fb0006188050080038b1552e8806603be24004c2147040024789b1c0060225024011a273048001a048f6400d2080044f00a6c080040801471034938837203e7fc02600ac04c005a24c560001e0987bc004e080006708000a7026369006c01cf90002e,
  0x80150b094adc800c081652900207c8030080016f080044900c9b50006429de000240800577051708804e080075701b0cc801208646d3000258802608030590004b480700806403015054803008001cd080024b03b58d00422606e8007e41391c00620800f4300107880ba080025102971c8582097b0cd00001080cc2678380010093a081000018805a01bce40008a9a474002408017f5001114804c01bc3c001a0801acf0440c080ac08003df25bca8800608533ad00008480500cecbc00520800101179f58800e0812479002c8480424c7368003a08038cf00069c800c9d515c0096577ec0002a0800f070315fc80780802ff50306b4803c3b558400840a342fb00000c800e71a9a000043385f800120dc9ec0008dac1ac006a080052f227a3080a40808785004c488144080074b79fa80826808044290029d08408080006d08000e5c04fe1005a08016c3000dd4800808080ff0006ac800608e149d0000108094117c48003e,
  0x8001d302667081320801537004d1c80d408012b30b62ac815a0834c7300039080e0451d50004e01a2ac023a080170904484080dc13ae98004a217bc4000a080642b026460800808071db01be30808208004c722c614802a080151f0173e88014080137b060890803a6e5ecc003209b3f8013c08007730d47008066080014b00e8bc809e1270d802da03e9dc0020253dd40052080063d4240e0800208570d10000748004080028306101480782ce044005608061f101a03882b8033e78014a0ccefc00820800c0702a3f080264d0a34003c08002f95e5a0c80ca08073610038b8805a19439400303322ec00386716a401323228500016080dbc70032948006087f8e5000108806e98440c00042d222c003e0cc2a8002e3c3264008c080070902d49c8082080006b29f220803608048f700069c801831320c0048040b3c0018080d17d000c548030,
  0x11568c001444ad94004e08005f30c35f08022279924005008008bf006a3c807e08000e90a5230800c0899b090000388030081c6800a008001d3010f688102080e363000174802a08078d30003c080f82ab5900070682770003c0800f31001248819e93c3240062082cd2300014880120801b7f0264bc80120803a5100977080ae01d33c00060807e3500047884b408017f50803a080f80805107001810802a08002a1056c1480122f1188002229336400085190f400462f0f8800302f1c78002c0801b65029560800604dfe400540c81c40094033c6c014008135d700236c817e3864d8003605a1d400920730480018dba0a8003410e1e0001e0a071c000e0800137382928806408001cf08002ef0357c100500826a23000220804c08002a5006978807a08e8d1500003480645cdef401a008004ff00da9c802e08112a5002b5080d808000ad01c2008018,
  0x8000e5399d0081060804a890168e4853c080d84d0008148004080943f001d1c80060800655003a0880081efe78000615baf400421367680040080026500640880240800eb105fd00800e0805d790004b480220803cb50022e08078080035900ae9080388317c000540806f4d0031a8800c080049300da80805808002cf47f9d0812296d8c401ec08009c700430c807e0841f81000118803001f07800220803d790297e4803c0802fd1019584800ccf09b400540840f3f0000548072080013d16786880784404d800b68f500401f80802e9700469482b6034ec00032080022d0083e480100825e4000208046270003e8803c3706400094081a7710000a8802a08000e301712480140802113004754802808005a701cc14805a4892e801ceadb014004e1f40a0001408001252455188054081dff500025080040811ddd00049881921c8f5400480802ba90033b48078122454003e1e5248003a,
  0x1b519800300800269029f38800a6680340006080017b08001cd020e9900561b60ac00460801ddb01167080542075b800f8472a7800f001d698006c080a91b001180801e080c7a5007db4808eae451800300833880012080033705868c8002087ffbb0000a0802a0a39c400100801fd3003c2480545feaac00600a41cc0032080229d008fe08018080778100e390801c086d20700016880187a94a80114080a0390094208246080170f0037d480ec0216ac005465f92c001608000a70287288074080728f000280803c543008002208038d50015b4804e5bdb980032080f2a70020b4811a08000b50800241051fd1001c07ad18006c08000053b5380821cb1b2c800301afa4800d40800a49002bc0808a10bc5c002e08012310016b0801a0cafe40054080028143ecc4803a080020b7e9480800208022db006b54803a0801e2b0929b8802a08045e300f11480c80295fc0012,
  0x801a87002a0080f80805e2d002e1080464318d4004208000831b63008068080366d0142f0820e54279c00180849f3d0002dc804e3efe680008064558000cb37fe00048956ab0000602527c009c08ba5d500002c8112b8f9c805e808011c3069bb88044080430f0009508054080678500051880520802e0d004944806e08001a5373fb8800408000d3020be0804208075a1008cc4804408161030000ec800c05533c0012699bf8000608e6345000034803c01f09c0024083e9b90004548046acd4000044080c313001178802408065c5002050801801a30000300814e49000aa0803c059b28002a080396b002794802a0800f31003680801c08095210002e8802a08114f50028bc801a080518f0008c08030153820001813459000645442a8004408004a96da060806419bf1800aa0b2f0c0016590ec8001e8110ec004808d2fa900008480f8448aec062a,
  0x8119ad0001f88014061ab000282451600006080127306d44c800602d9d800360800b03020ab480148802ec005e080062b3eab28805c080006d06964086a8084d90011408aea8002808001cd0416b88014c6949000d203e5e400040cbbbc000608029110039a8800c080004710f080c03803bdb00018082d9950005e0802a487e8c00762669a0007e0e3f64005c08001a301a3ec80dc080007f08000b504697500261e329800100802db5001d58803003b65800140801b2f000f40803408020650f85c880368ba34c00242642640018080015b08003a90126fd008413ac04003c080217d040614802c080528100179c807e1c17e0015c080176300207884a808000710800511051799000c0801e0b05c70080080804f0900ded080a0080015bb5653080323e060c0022080a331005fb8816e02079c009e03d150002808000ad13596080a403b5b800300884bd70000c8807c,
  0x25c80800305981380016314d54000c080103d00162c801a059f000016b2131c00788b0efc00620803263000d6080fa080296900122487ca21ef1800100806c35012cd880380802ec300e618803a078c0c00920806869000ef08004077e08001215b01c002608007731f7758802a04b58c00160804115005808805c05d4400006241fe40064080958900021c80620803b9b0081c880100695e80038080005312f098808a17263c000c0800c9105d9bc80160a1dc00008080037302035080820818d3d000744806c080100310e17482520811939000210838c08007ed00665880ac087d02f0000c082280800b1500cbd08054080013d08002e7041ef9000208069c0022080013708003130132010008080007f06c950801e0440b4003c10f2c4004e028be000ac08d0c93000018804808f57ef00001880620801acf00133c803006facc004808040df002f5c80e408003a900611c80b2,
  0xccfbd0005a0cbd2400260805b2500221080520b2b6c002a09348f70000188024069c30004a053c0c010001e47400bc342e7400d2081b15b000580809a7d7cfc00c8081a681001c9c803a080486d01c638804e049e24000c0803059002ae4804a080080f489200809047cc60000a04b48c007a080099b0c01e8802a1b4e94004e080012500c418c02209c30c003c1625ac00a808004696888e4807a22db280180130b58066426c5200026054124003009786bb000014808e080044f238ff8808a0807beb001e3c801e08000971e0078801408039010019a080765f61840074d89764008a2635a8001608003a9080056500b9ad0024c1c6a4000808016e500127c803408002690676748032080363b0004d88016081f8a9000e7c80740800a316e58ec800a0801541000d80804808001b7048990801827dd40004208001f7517b9c801808001bb023fc4801a,
  0x8033ad00093080540801d1b002568800608034d300081c804204e19800320806d3900095c804208064a30052308102087867100005c81a4dba9e400de0ec24800845f1260001609069e10000248018080157f00b82c805081ea74003444622c00140801fbb00934480342f459400bc0863c710000dc800a6f37e000a80954f0009025275000780c3900007e05b13403ba0800f4f004230801a080008976d06c8010055af4002408001d301296c804ac5f1e00088080b39300177080020801d7d00b1748012100838001608003fb067434807a080020908ae18808a6d198400be01d5f800c87c868801b00801a7d004d3880220801db316278c801a6a4650001008000830b301080ae03a1f4018c0800e9b01e03c83725c8ba8009e08010730086ec80541af5dc0012080d96f0001708006080af2b00014c803405ace4012e3689c00028,
  0x808bd500067c8052029898001a080106900119c800c8050fc001c0803d03048c54800221b380001808021dd009d908046052f140008061a2400e804f4c40008080207703881c8006ab4c8800c40800257559d40809c0811db50024188030080476f013398800c08001cd14dcf0800e17ed5c0028d8459c00381bb5ac0082087414d0000f08086080010d040a5c80d006096c036c0801ef7000dec81580800fef5e1ccc8012130588001e0800449068a4c80340803d2100d9a48012080007f08001150aacd1002008000a708005b3020091014808000610a71c082a0080139d00828080da10a48c000408013910027b4802c9db38c005e08010c90653708030080ecf30000f0802c092ae8005408003f100a430802a46eac4004e08002510b13e0803450e6c80014080855d000370801c0410e8003c067e60030208040b7018d34805208000c108001012798b902b40800425023d10804e0800e9500303480b2,
  0x8006070248b88006080009508001752b61f5006e02c260004003c6600020088d7ff0000a080120d2cec005216fe180014086e3fb000050803408007e10034c8801a533354000c080091d001c8480401dad8c0054080aa1700023481b20bbcd0048008067030034f081020800ce3002dec80160800a970024c0803c08031ff001578804e080955d002cdc809c1d7dd401be09c5f8b000008802e2355b40048080158f013f5c8030080094f00de6c8020080115f005e648010065c1c000c08024a104ac0480360237d8000e822d7c0016080c719001680800e03879400120806ae7013b408030029fe0000c08006ad0023a880120863d5b000104804603df68002a0803d750084cc8044080276d0cc664801c0804c15003024801a08000253fd430801c0813f19001ae8806e081a69b00124c804c08173c9000144818608e2a801bc0837ca500042081340800fd3017f488228084255700032880c0268f88025e,
  0xe8f98002a0a9dd7500000c813208026350b8fb080e407a118000c08009e3228d50801e080254f000b048036082d0e900076885d031a028022e255fe40026031a80002238736c0020037c4c001054789c000e051740001e0802f41001c548006080de970003e880300805eaf01dff8800c08005510ba400801820e6f0004208006410046b4801808017b9008dbc804c08000b3050eec805a08008e10098d080300800107022f5080500485f0002a2d1cac00d008076c00027195a800120a00c4001e083765b0000988018080018d01f28880dc08004c101d6d0815e08001df0084f48382040470010401e2f800120800b9300e41c80065fd41800120b5abc002e6f9cd800020c614c020a080b1a9000400800a08018ad0008f4802a08024cb02188880300805dd3000e2880148685b000300801ee301e5f08052086360700005481e00802dc7000bdc8042,
  0x8018ad06d660852c08016e10305b8816ec7ab2c00860576e00012080023b022b1480b27059480006080211302de7c801a0800d6903d0b88054081d5db00031080189a2dc000240fab9800460815dff0005ac80721bca0800060954bd90000248038080658d00b02c805a0809ba7000cf8803a08146a100011480060814503001de880f604db5c00142b5afc007c080058119c1dc80a8048c0c009c88463403563f6ab804f20958b4002a4704a0003404f338002a08005cb5983ec80063336780050085e58004014a8580074100003b080006507b2f1001e08005c90035fc80b40e68ac00340801a110048b4801e0800f470da358801e080154100d1048006b73d80002088a540001209c383700001c8010070e3c00500c5a8d3000004802808031c3078bc4800608003370da700802008001e7035bc0801608002590073d480140309a4000415c50400ae,
  0x30f920006a0a257c00320800c730163a8814e01e684000c080b5a30010bc803c0820bcd000864825408016d9000adc80fa238b60000e08006a3002b54801208003e50045208160021360009660d854004e08afd410000188008599f9800460802eb103af5c8066080c011009810801a029a5c0072081270d000ef88042060cdc00420237b002ec0802b4b051b88800208006d901335480b210000590d6d70801e08008c300a3ec803208083690067d08024a33fa80142027d4401da01a9100018080002f0fb280802051a040002a08004630d5a1c8024080c7400460803a1f0012d8807a7ee104003415b7fc00b06ab0d40042080c72d0014f8814e04641c002408049450044dc808608939eb0000e8802808023c5004c98800e080399100172c806a32cef800020801fb5000dac801810cef40082618cf000146a8ae800280a4ef8002c,
  0x8001cf0672c0807a080112d0027ec80a016991400f231be0800f63a98ec0286081c17500141081b20802f4d00124c825e080032900ca7080c60802135031ab4804c4b4554001a10f3b80054023390002a1edbec00040801b91014d6c8060251dcc003e0808329003ce8801010fc0800660286a4000c12567c002a08003fd02e1a080600800e8f0169e0803c01d178000e03a574015c253754000c04a9cc001c0803c11000cfc80f2085120001c0801591011d488032395f1400120800565165ee0803a15e7cc021618e40004e8543cd0002a84f83c001c08016251c38fc802c01cae4002a953d080010128dd8000e0801843002714800604e070000a080100301f824805a08001f70800709008599001e080022d5a828c808c0804739000604804631e5e8000ea2149c00880800757023eec800eb641400030,
  0x80059f0d527080060807f13000abc81042ea4d400ee8c70c001f4089488900003880b402f9f0001e08001af080044f00c41d002a0286a000c4108c18006e2486b4002a08028d500d538816e0857fc0042179c08000a4991dc0030a006ec00129077700078581c40005a0d1c04003608000e304b4e0803808001cd08c23080584c53000002c8c0e4000a0801afb0048a880cc08004270173d0805a0995c40042161b38004408000ef080016104fbd10040bf67f000501001549004bb0811802e44002cc08002e7006668811a081080500490c823e0802737011a488014080860f00adf080103b4930008a08000d302c604803c0809aff00024c8018080289f001cec800608000e9080023304e8e900501059b80024262900003c195ec800cc0f2db0004203b46400109dc4ac000206aa48003a9c5f04005402013c0036,
  0x802821001b348070216ccc00a208012df0026b880260242d4002a08062650009f8808e2b0554001e0837f000064baa64009608005fb29a6a88098087322900003880340812497000180800607cc2c00cc080050b00ee4480241246d403ce2a3548008a03e39c01ec03debc00c408013371dae3482a607f0980032080faed000e0c801034c5e4002ca9735c00040461640066080096b0886c880120800223080027700bdfd0042089b0ef0000608066149de4006808e38c700002c80426e974000660a24c400ba08acc5d00008080a20800049039314830c33593c002208004450499e080260dc9540016023bf80038aed148001c08010a30bb2c0819a27e9ec011e4f11f0026c080083300950880400801945000a98802c1d71a000060ae19400040801b050011ac80b420e404000c4c245c009007c89c001e,
  0x8056ff00e8d8804e0bd2259000004803c040ec4017a087b70d00005081420806db7003dbc80c60c21000002124c0c006a080f0f10011b880500800ed5116f6880341b80a00032039404005e080008b080041b01f2010288127e3003840800083080017f032ce90024127c200092080044958da8c804002c76c000c0802051156d8c8032080035f01ce80806cb24758001008016db0d0d288050af9e58000653df2c00840a8e2c001c04c6bc004a080d2110008188088080006108001cf082759002611ec3c007e0803925047e708018089d80005e08004550065c4806202a80000be08014cb04b834804e083a0d50000a880ce08057d100a114801808011270a15dc8318ba3f4c04aa081c2a3001958801c1f76a00048313830003801d1a00016618dec001e08b28530000188098085986f00026880100807673006888800c0800fb30ef9d08012080ce470013ec80140d3c84006c,
  0x197b14001a0f4340000a019b84000802c93c000cd0ed3400909c815c003608939f50000388034081b2db00045080720802d71087ffc81560801273029b808050080004708002dd2183610504075e9801d4080074f00b0f0801008713f5000030805a5a8004005a02df48001e09047dd000024800603c720001e1760dc001e08000bf1b058880060b0cac00445b783c004c1f4c640102080a41d0006d8806c1df6a0001e080005908000d3577f750002080032b1941e0803c080b1e50026d88030515ba8001c3d08f0009801fd6001de11354400de17ec38001429fa40002a5ea50c002814c9dc001a023ba8002e0800aa9006d2c84f40806f2f0006ec805a080021d856b70801c080037105737880e00800cbb012518802e025314000850fe54004608000a30800151085e010014080017f038eb8800cb2ebc0001c08016bd00ad288038,
  0x81bee70017e88026627a840010123ffc00783766a4008c0843b0d00005c80366e9db8003c0800355025d80801e0199cc00b4041f5c0022b86f9800120800f31001824800e04c5c8001874dc880034080754d0003c0804404e7d8015a13a46c0042080061f002d00822a080016101bf04833a0801951248ad8812c080d0e70014a0805001a2c0001e0800175040664801608011ef06c588807440c8d00024080d0330001d8801001afb8000c83fc10006602a0fc006008004bd0041dc82767d2a58003e08969c000686a490000608005e700edf4800a127bf0002c0d1e780060371f480036080015b093a3c8010080ab9d0011dc803c1ba95c001a08009d9852a00805208032cf069ffc808a073c0800cc2150d000a88099a000240800757114be88074080cc410002908042080491f007e2c800c085d85d00005c8010,
  0x230fd000860802eb1000f1c800608002ab01bad8806a0801cf3096a8c80300800b65798ef480243aacc4002c080c9eb001a24802e2db358003201f7540006147aa8000a08001b10084e480180800fa1001314817c08078e5003f74872008002bd00cfd4807808210290000f4805e0802113000c90807a03158c0004d75dc40018080188f0cf7bc804208001f700ae00800c6eaf7800540825c000300f6c60006608042e3014004803201d810004c1953480020627a5800120800a8b00e984802291a0d000061816a4000c0800089080042501e3e5005c08006410b7ac48118080b17f000174806c080448f007284801a080eadf000178804c080028703f9c080aa080c1bd000494801283f4f8015a0801933032f34861a0a56e0001e062f5c001604c3080066080c70d0068ac807e1aa270000208280c700009480660818e630008608004080279b018648802049428800a0,
  0x82a8390000d8800c0801549000f00806c055d8800140800119017e008112026544004209e58eb00001880020801e1300959c801c08041b7001a3480385829ac00b859670c011086e1ec000a237eb8009e09175c005a0801273001b68825809f6e53000008814408007094797a082b03b4480008c0800bf5004718803c08351d9000050804008005e70051f0807e086b25d00012c80300821da500096c802a08000c101374081a45badd800260318dc001893d934002e080afbb006ba0801a0eef940022080546b0035b8805c08545ed00005080a0080094f245a9080020802acd0015ec800a4da8e800440803cf7001810803008f895f000010800a1eb64c00b435ae3401a615993801e0128248050e1ba8fc001208026c3012768808c08001e7113830801e203f6c00780232ac0028026ff400141fdb340028080393d0454bc8038080080f010744802e,
  0x24d7c000a0809931009348805608450ad0001dc8028caa3ac003808188090001f4802208001c9017238810a0800419006464803a0800e870042c0808c1129a8003408001b1013ec0806e26da040012033940007203a45c0024080e9a100032c8010080026b02787c805053992402a60800089080012504fac90094060ae001583d3c7001000800907a9b87080261eed14003402d8ac004408013370d994c802a08000610717a081f808015bb028fd08010080008b059970802c2124c8000a8c5fec0030081282d003b7c804473265c00a009b7e40012679f98007201e11403480666e4033e033868000a0800e210010ec801201a4f0005a08030d1003444800208033830017d8807e80a3d4001e0800ac1458fc0800c081d4ef000c08801c8eec9000ba39e36400144a7b9c00240800737004b148016080016f2c80e0801a081813d000bfc800a,
  0x8001c927110880a8083c851000118806c0800035080009d2350c101fe0c005c01c8bf8bbc00420800dcd00aeb080a008174a90002d0800e0a069c014a080096b003440803608016d303916c8024024ecc003a089cfeb0000a8801e08043e7010efc80963b9370016a1a46dc01c808011c5015acc80ae0c4ed000180800e8f02dac0c004080a43b00a998808408022f70140d0803608005957bf894801806a26c0012080007f1853d080127f0ee4000611ebc0000608002bd40293c80960802beb01d8f881c4cb560000a67d030400180800823005d5480b0080064dd52b8480ca061cb000180804d6501ea20803c080095f05b128800e0800c5b7f456c80060865c000120803cf10079fc80061088f0009a08004c70155dc81040a72f401ba0800043bb8de0847a08349d3000294800237b1e8002a098924007e143228000c4a8880003a18efac001e08628c10000f08062,
  0x3cb04001e0800737c145f8803c08012af180f60800808184f3000110801608001eb0247d4803e7c1ee8003a080058f080094d002905001e0803085001248803c7a7d800044081231f0019d8804008003f502485880fc080011900eb80801e1d21f40006024888006c100ce0000208004fd00418c800a080013d015f18809e080648d0002748016019e60004a080050b02d2cc8184973b9c007e3b572801263829d405c424f72c000ccc92dc0008080a18d0037548006080014b013dc08012081d02f001984803c0800035080025708f7bd000605f188000c049480003401a8f8005c0249e000546ea9680054080016f326e908006a54f0400220324c0000c0803d0300b5c880540801609052b00803e452b6c002a0800f2509b0b08058080011b04f38080140801af300219880701a422800a2080114506546c83840800eed0069548030089d9970000e4800c0818ded00075c8026,
  0x8016c30d12e08014080b8930002f8803c080165502ad00800408233ab000738807e05f76c000e09e6e00012bc17e40088080033d04cb84805a1c9548000c180000b1fb8a080080800469080050b00775100a604aa6c001e08009e301111881dc16fc1005340815d310024f8812a08027c5088cd4801e080008909c1f8806208097330013dc80fc0802be7001dec803408013bb27a74c809c142d34003808037f3009f1c804c08003b32093c4805c04f4b400460280b0001408005ab00bf78804c080e80f0017d0814006bfb00048039ee0006408061e1008c28804e0800a7f0693b480140800d21040b2c80105c909400420a1c700050080025f56da10801209bcd400880f512401400800e3b0060448460080724301b32482360802273001bd08082088cf5300003c800e08034a50076308006090924f000014802808051490010a4802a080083303072080484165b0001208fb797000024803838b1a40034,
  0x80076d0031f4806acc83a000de0806965000e7c80200b416c006408064f700f4bc806008002b301a78480540802f0500cec480800808ad1000fc4800608004e15421688022080082101cbcc814ab47c5000f26118e402021396f8034e0801835026bbc80080565e4006c08014e7003cdc805a080b663008ed080120804e0b009224802e088cb000364afc94003e081c6db000898801608008050298a4801e08085cd00e5e0803c0802a83009be8806c080024b065310800827bcc001080803541033e90801c081bc71001c98803c0802dc5003c0080c62339640002080048b01abd0803c0645280090611a88007608038cf00a0ec807408017a5003b3c8018081557d000b748118080eab30031a483fe08008bd017df882a408134d70001e0802006032000b40b517800160800b111ebae4803231ade8006408006f100f12080120809ba1000bc4800608007bb002c70803215c254000408002811b20348012,
  0x5bbb4001417c05c000a0805419000b7080b045be10001c487158009650d60c006e0816da1001010809a86997c0030048d8c001405300c028008b260d00003c80360801cf30059588158080157d001aa88006b262dc002e08046b10096f08050d5359000160800d81257634801a142e100052080018d29825481862790c000486be830003808001bbc248c080600809397001d8080048772a8001a08009f70042d48054049d5c004cb09484014a0252900018028bc0001e99114c0074080178d00424c8060080210d0c6e44801e08036f7002620800c0803841017b18805a08026ef0310f482bc0800761004c14836e080370300190080720809ded003ae4801e0a952001266542d400180846633000094802e1ec6a80078080015d083b38801e4dde1c000c0800fef008ebc803001e36c00140810e530002548016526e30000e,
  0x16e8e8006c08bbf000141a6738007c08002a103dc5081fe080386f003c6c8032082426f00031081140800a9702f4b88004085b10b0002a08164080079d057148802a0802ccf015fd48082080279d002880800602744400e0183e24001e080747b0008c8c0340800d010028b0804a0800827011bb4811a08058c1000b688028494aa8002608395390003648070080e37d000b7c8278080051b0031e480a60800be90a22d080c80829633000400800c3f1448003404c080002a081e77f00041480ae61e57000e61910e40040082a80b000144806e08006fb01c55882aa0803a4b01fe548054080af330001bc80560700000018768d300022b38fd401c414cf74007679be8800b603d96c00283d5f6c003c081f7410000fc808c249494001c0254340038828ba400340800fb3095b14800e2012e0027a2c04cc00e61754600036083ae4d0001ac8034,
  0x76bf5c00100845ead00012c803c0800241032dfc805c080ba7900028480304cc64c001221d0f0002e04b3e4017a0ce3a000480801c1305c0108288078cc0022e080025108f91c81bc08000b501f26c807210af58000208016a902d6a4801e08002f5011a588034091f2000386a7e100018080080506974080660839055000374803a0800e7523a1808092080a759000fac805a2dd7a8000c08000172396f08036146b4c001c081251d002e14805c082c7f50008748094080006b273ce4804201cf08013802c178007a081a1d300019c800624a8b80004679290004408001b100908880340800cb9002ca080c8d6e6d000d26c465400fc05fc8400f4111a14008c080d48100038c813009a23c00920801069010010809008f470001606ee8c00720800a810027c082341e0c18011618cdc4008a05234800161418c400a2,
  0x8006a316ae90800a082e729000a8c806206f9b8000608001850800265016ab500a0080047f948c2480860801a51018d6080100804955001200801ab4878c00ca08002570b140880020800bcb0495a48010080008b144204800c1d81dc003c5c5b54000c08018370354cc803c0800761002064801e0588780104080813b00031081d408003cb0616d8849e06bcb4000426093402e408027350011d48006080763d0006d0803c0630c80004410130000608000590527348008185a4400a67aa2b80032080147501fc6c8004080013d080071f0134950012028cf800440891b000040808aa3012f18802a0356dc0018082224000608348790003d8801a08044c9006f7c800a0805d6701b210800c53dd68017a02b5840012087060000c0802ee70017e88002080ab0b004b5c808a0800053cb6650800c08304390000b8803a08001f70146048102087b80b00012080962ebbc4002c0810499000eb4800c,
  0x80a3e700ab7c80160a86c00170049de0002208004e108006ad00561d002608001b10e0a70801c97a56800140803c17000b90801e080020902770480400802605014b14801a05b900000c0800d03004798803c0803a13026410802808003fb0b6220803e080055d5364a480b208075b50078c08098191ab0023e0965f401f80801709088e8480a208016070d36e0800675acec000808010030f4124804c1a7024004e0c1e9003f07db3b000860800a2118fe5480120499000060020840001e03ac0c000a27a050001a0800a970885dc80062aa6700096080daf5006874801208b44a5000020801808001190b5190801c02fc8800480807d750053b880b40803761002a0080bc02631802ce082a983000a74806805ea0c001c08023270d9a94808c0d5c140066080bf71001000800a086bdef000024819208000c701d11880c608003c704d6048020080549d00308c813e0800397247d808198,
  0x8002930b83e883c026d788008a1e94340028c99b040032862090006408006fb018a388008853408006a8bbf240012080413b00510080060803df3000ffc8024080005308001f3060c5500241967ac006602f3b800800804f3f011d28801ea7851400220807f790097f8800e9e7f4400360805a950047b081840800269009678815c39f810003e08a61110000dc8040099546700000c807e085d72b000078815c080fda9000660802a08003d1080052f0060550002023e2801aa083728b000074811e080018d014e9880780b7af800140800209080038f01a6610024072e4800341569f000e6255d4c00060800233013fa8800616b4cc006a0afa2801680800d4f033798800e0800d3f08d244800608003372b5ac0800c025898004e08012af0f3f5c80ae08002d7026450801e08d172f00004480b2080477d01bab0806201d6b40142150f780314080283100a960801205851c0048,
  0x81005d00372c801408005c90cda24805a01b3e0005845477000440804e7900b97880400803577003cd880540800ce301548080241f4fb8006c08005f332c8e0801e08034d3000bac806208027d100d2a080b208000c1080091d012505000208013ff0dc02880185070b8001c082d3d7000270800c0801583000e5880ae095c7c900000c8114081cbfd00153c80f60e2068005c0839c73000070801008f97000020669a4044e080002f0d071080de080022d029814815208004812636f0800608123df00016480060800269da1ba8802e0800737003ad4802c02e3f40060080056504af74803aa7e5f0001421eac800dc0808333007dd080de08000590dd16c802608001cd0220e8800a0800ae5aa6a9c8038088ca59000034801c08085f900f8f4803c019b240060080fe050013448002b7b0b00136080123101b6fc8012081643f00174083f8080166f0012d0802e0800fa7027b6480080904eeb00004c800c080027709c5548090080772d00040c808a,
  0xf60bc00304c7c8c0016080042502f7f0807a0c07ecf000004813e0802abb028d6081d40fc698005408076b5000250802208052c301eaec8042300c18005408006c5010e60801857add001d6084340500010c8006080060d0033e8803408018c111b8908014080577700ab6880701882c800144c672001fe49e49c03a208019c701246080101d94c0004284eae400060801cb7009c9080863cd24c00280800199031c148024080022d080085100972d006c0ae8f4007a0801343015f4081f203f04c003c052b640046519a38002419f1d00072a8828c001a05e6b8003a080041b00999c800861ef7c0012080b4650002b0807c37cea8002a279954001e08000d308000e303844900427517dc0014080143b1743dc81482144ac005c08058a300777480cc79aad4042c08e59f1000044817a0800137330310803a08029bf01dd248050081348100113c8010,
  0x8003591587d88006080298300141c80240f2b5c009e08000f1080019103e619000a04314c001408003fb080056500697500280801c2d000ffc806002ff64029a0802597002328804a1541bc002e08005150045d8800817679800220cefdc00420804d9b000e70816a0928c400460812f17000ff080024cc1fc00060800115010ee0802e080587302b7c480080f68a4005208060790010b0800e06797c01428dd470001e080017b076c8c83b6d32188001c073830006608001df02ad8c8054080035b08ea6480260824877000250808a10f7d40064047c34011c028b3400be28764000ba08fac5b00003c81b008313c3000174801e08002b3007290803e30e41400308e05640012324f10001c1f6f68006e122c8400e20802329006438800804cd98005a0ab22c008a08000ad689c00802a5b441c00463f306000780849f000aa,
  0x725544001808001a513ff5c802479380c015004007400e01d4d6400880b47bc0086080a18700434881180860143000048818c264c6000140efee80012081ac690005bc80727aa4d000060800aa9038c5480460825e8500091880026997cc0036080307901ad98807208ae84031608000970195d880ae0d28c4001e0918000074080122300320880785c07c801f60800c950054248048ca1004005635db000046c7f554005a05ea40005609b935300001c803c080041908004c100a7150028080062b2f4b3480080802ba9001cb48288080035514963c803c55a104005a08001f30fc800801208012fd001a2480102a9d8c008c08001c902d9ac804602cb680018baae4800ba080215b008db480180806b230006b4800608017270035b8806c08021a1003720800c08005c9002a18807229c544000c08be31f00003c8036080019105c4608272131dac030a,
  0x5acc4007e0856d800220942985000024801e08010c1009a9880080809fc7000ab8803c08007cd0041e080d2080134907f0dc80ca02df180306082b2400148ecd0c002e0804cf1015f48804e0823f1d0001148044080058101087480160804d8d019458806234bc8c000401aa3c002c3014e4000c7405540018081c96d0000ac801e03256000a80818bf300013080240735080024080015d0e9680800608025b1061d8c80fa01f68001b21ae63400ea0840571000268812c1c577000600804021005330800a080031d37a3948014080357d00e554804c082077d0013ec80360803c5b019bf0802614a1e40096080653f0009c8800c080267b003560802e23975400b459d594000c0802755016944801401f8040028080021d0800283015d5d02c602b180008e0edb0400260829497000238802a237b24004c1446b4001808000fb1161b48062369208008e,
  0x8000e3080023302d1e100842b3008019a3986fc05ee1ae7a80028080006b02e2488012b1b4540018080099bcdfaac80020800f25002fe0800a08009f546aa6c801e0803b7b000930808008013913840b080100587700048080004f08000a31d42a1002a0805f770011048066583800002402569800680400b8001e325cc4003a08003734a6a488020031d38000a2629440036080020900e2c8803608087f70063e480088168fc001c0a68eef00000c800c0800ae5004fec80260800d0f009c20809a0801b5900857480bc0800287007724800c5c3e3c00587004f400320800599004718800408004bd15fd80806208004c700911c811e153a8000740801ad701aeb88076311f0402fa08019fd005bc88024080189d03fb10804a08016ed0a360c815a080b105000438831808035d5003d088038050b48004c0801bf70019b0801a080101f00c634805e080438d007e00803608006b906fa1480200935e40018,
  0x8001a308002ab016a5101b608009770160cc801008002f500ab6c809c6b83ec00ba080281300070880140800829004510800408001f320b968804a08106c7001eac80040fabfc001e021090004408016930207888018cbcfa8003a080027705b1ac80060800257007db8801a13365400b40222c4005408039bf03e6b480dc08055b7001f8c803c08009711d123480e0022e94003a4137f000fc2b12c800a80803bd7000e8880de1181dc015e08aefa300007083ae0807c670002d48256044898002a01ca64003c1c52040014056a4c0006080021da0962880121c015400222042a00008106d50007608011e7002ff480060800557004d88803819e718008a09c57400820801ad5162e10803202a86c012c1356f400180800cb500d65480462eb798002a097f740044038dac0088449394001808077b3002b2c804208003fd028f38800c,
  0x8005ab0043748404089c52f00006482100f93d4013c080582d0059f480eacd6278003c080637f00f72080240803bb7000b28800e0800a1f010bdc80b80807dd50011348024098fa6100000c803e0806c3500048880180800ef9256708801c25842000c611b50c003c08148af0022ec800e0802f7d011840807ea9c5a40018aaf3740004080ace10001bc8068142d84021008003a90b56e481bc44620c02b0080be15007c1480387f56dc007e0ac178002204f89c01100805453002134802808046d50004ec8020932a440042080f93b000b6080640803c890004c8801a26e75c002e55075800d204ade4000c0800c61001f748012b45988004a9c586c00104cb33c00aa060860003c094e7ab000028801608002c5019194801403d1fc00160810f0d0018a8801208009f7013c5c80500811b550002b480700801997001cec827685a478015808038c5060628827c,
  0x684b8002a080122b00134c805e072048013408356630002c0802826619000080801df5000e60804e0800bcb001834836a082df83000090810e0848be10002ac801a080009708001c901bf21001e046d24000a08271cf0004508048080044f3bc7c08014081a19b000398801c3466e000920bc9419000004804c080d2f100030c8050c8ed6c00125fb3a000187e27d000a8080011b012520801e0804bbb04388c801c1c97640002080100f004c18803a0826cdd000504801a22afc00006080128f01659480b280757000ec081874900108880c408000a38e3d7080a808034a502712084200218a0033e080078b0577ac80063a34c8000c080006d03c740804c0802c770247c8810a77c6a400061e34a80028080040719d3b8800c0955200044b116880022080010d0800167039b7d001a025760002801e4b0003e084475b00005c8060080ded700419c80100801357020c3480fe08002ab0189b880d6,
  0xd44f0004808006a11cf80084d408000a3039558807a477d6c005225a0400050080044501c9a0809c080a98b000d48801e0720c4001c1609ec00140cd2a40034080ba0700047480ae080016100ed1883560803c650022948046080efb30008108014082a21d000998800c080052908aa70803c02bc78001282fd3c000408030c70079bc802a080006d0d96c880180804031000768803818caa80004c6c1b0019a08a6d3b00004c8028098846100000c81ee01b25001fc080011b130128800e08021c10090d48058610aac0074036284007c16d5d400202b967c00a05541fc001a08009d9001a68804844d7a801fc0804ded000a50817c04d46800221cf0a4000608006650063d8806608001071c19c4806e310640001cbf86c8000e0800167011f5c804208001eb0600b8803607bd84006a0831ffd00007881ee041f44001c08013670106a482ae,
  0x781c0800080801ec7003608801e45063400480806593003ff4806403c66c0038263144004e08000ef080069d0130b9003c0803455000880806a2b5d1402cc08000e9048044801c8afedc00f02714ac0060d1a51c004422e61c0006041588002a08007db150d9c800c0800871118c9c800c0802d1d0342dc800608003a106e1b88016556d3400022609c8001c080568f019fb08020033970000408003b31e5868802a0800b3f00936c805a08000a719b3608464146d5802b60818ceb00024c8020080017508001b100ee85008a17f5780078074d28005a0b25f400de06b8780048080b477000418800a0b736c003c0805a85022044802475ad04010a8d790000120809aeb0033bc801e0998ae1000020800c0d4258000a222fe4001e08079b7001e18805a0802ba901a13c8042080138b006900800cd27ae8000c081fe1d000ab080720843c4b0000e480ae,
  0x6fd86800f408008e1004d10808c2ddfd8000a08024a102624480f008005cb00294c80240800ffb00b82c805a04f608001a5e6b4c000a081f8b9000cc080240801ae3009b28801208016bd01a97c80180801115001d64801208001af115080802c0b7a8800c6302444000608001850d963080c008004a341dd90805829a4e00126080c0d3000d8c809208024d7048770817405e8f80168bb992800160800a7b063e64803008075eb004e84803c03c1a40026080146b063728805203816c00362dc6780006bec6d4008a7a308800240522f001520811659004b2c803a08004a9022a88808008005cb00ba5880160344f40026313960012408006df01fba8821008158ed001458803801e728001c08001eb01665080383045a0002a080015d08000c801808d47c001008022850137f480cc30df8c003c08026530028bc803c08026ad000984806c0527dc04da,
  0x82487b0007f480960869bbf00004081180800ce300f450800c080158f0069d880300800119011628800809dcd8005e14bc140012130968008a08018ad000a148048ae3f0c0026080004305fe8880284620a8003c6b3730007208022870046ec813a080f8350017c8804208089950002d483fa16e66000080b4af00004080c047008298802c0801a7d027f70805208101270001a48224092984004008013f9042684800208002d7211fc08022cd782c000e080b5fd005c20803a082548d000a1480e40802a130072fc808681f9c800fa0807c9300483c80500801b470016ac802e0800e21001668800c3f165000a4080bb61005c3880240aaf000046140d0c008c08012b900436c805426566c001c2831dc001e4f71c0008a08005bf6beaf480143bbe4c001c1a418c005609ab1b70000208010080000d189c0080b65af05c01b6030cc8050e080160f008e5c804a,
  0x363a9800308c78e80066080804100188480a89d896c00ce080ad5f002c808004028158000c3949e000e04767a0003408010a500430880f2080005908008a502f4c505be080051b059518800c280fc0001c0810dc50000d8808a080027700dfd480480811be700170481560820c950006d88006397e84001408000b5052364800a0800a2142e370801e1d379c005027cf7c0084063a3c003c0764fc00700801ec700b09480060800abd07af58801e081bbb700083480c2049358003c08001990e13d08010147f30004808000437181408008030890001c08019db13efa8803e03a3cc00047034f4005a0804969002c4080240801ff307942880722f0d0c00060802e9d056388804477a28000280800139129870813808011c30030c08036a54a940024b44a4c00140800a7b0124e480de3a9a1801aa080ba5500014c81680448ac002a7c3f3000a2,
  0xc1d1f80054c98d7000101729b000c6080244d0009cc817c0800c6120d99480220801837001818853a0800ab5004e8480180805a0d004f2c803c08538af00009c804e08028d500bbb080667f7814001a080025f6f67108012ab2d4400900800371005fe480420936680006080b213000634809408005a7010c74801a0801d3f069ec0800608008530021f4801c01c35c0014080065b5ba33c804e20b138001c08004490af2008038bb7c300006178e8c009619ade8003608003f556069c8004100003532e19480020806d990006e080a251c04400480f54640030555d4c033c073dd403de3e0648022e053104000a01c788000e080d44b0018f480460829ce1000060802a081545d001314802402bee400680dbdcc003c080006b08000c103d3e50010083269300030c801e3aa8e000b4080b5730002588050080009708000a30c70d900300639b8000a76779c0006,
  0x80d40f00012080620811a3b00049c8004460a4c0006031a88000c08002f5093a5080320ae6bc002a8a9448002808042dd001ea8803c0801f5100189080127e1d0400620801d21010838801c080075104ec308024cd3a2800246a8d8000780800241201cf0808c08009f7820f28803c8fa20000a00802c0900384080ea08028bd020484808c831fdc0006080063d3933e8801c0ac1d00002080103905e63c806c0bd53c011a0800b5d67778080340b3b0800b40805b4b005490801403534800a608005d103d7dc81a6080471700203082ca0615a401c808001610295cc80169293a0000608040a90003e480920800985002ff0809a13fd4c0068080a321001aec801604a3400008081a083001d3080e4446948002808000ef11e7e8804847d7f8006e0801343002a8c8046046b6000ba1020e400060802e3f010560804278dd04003001df7c0002,
  0x29db0000c0803f0b001918803409d3b00038bf7340001e0800c5f50010482140804177018abc8156080059924c3308204080038f0048a88032080774b015cd4801e080049d0039f88022080096b0138548038531574004e68727800480804a39007328803a36d68c003202ecf0005ab93f3c00cc08004c70069bc80d8247fc401300800107080067f01689d00300bbfbc000c09021c008c08fff7f00002c81ec08192d300019481c84fd42c0012057fb80034069690000e07e75400b2068070001e080009708005fb0292bd006002e614002a08001071564e0803c6b7fd8003c08006fb128e50800208004a9023a9480300238fc00760800a610037e0812e08008c373bacc808a0802395001f30811408242e70005f882981cdf880048c611280048080201d1494a8801208032f9006cfc80140e9df4007c4cc59c00aa0ddba0033c0800da30e56d88064,
  0x80052f0206e8800c01b0c0000208019cf004444803c08105050046f480e20b388000e4080026b05bdb881da08000ad12981c803852d1940006088e9801203131a80058080037177620880aa02cd1c003008056b10010b480220802a6d007aa0864210001cf0234e48006080011b0103b08002080e92d00041c802808105670000e48002a2c5180018081140b00018880420801a03002414802e514cf8002ca85290005408001cd022fe88024c448600042080060701fedc804e0800c250182c080062fcf84004e0800095040148803008376030003e8801c3dcb00005408000e503dae8803008013c31e08e880bc0801b6b118880804c08047990042d88030085f74d000048803208021e902779480060d39d800de0800b2311095481d80800f0b006dbc80fc0825b770000e4801e08045a3006498802408010fd001d108008080017500c320801e020eac000c06fcd400c6080010f08003a90435410018090fe670000108030,
  0x9e1bc0052080048102b2008030080b46b00036080180815d007a4669eb8002a08000171620248048026b8c00560610780028080092b15526880480803419023e38800e0827ef50001dc80181799ec000608006fb202de08010080260b00294080360611f400720800653006ed08114d0af58001a36554c0016083e39f00004880084ea4a8000c1c10c00024426ab800060803571001c3c804e0801835012a30807ed0b0dc01560803a7900165882dc081f183000170805208001f3036d1483a22080f800a4080ba5f00a040800caac8780082c3102c003001f71c001408004070227b4801e0f43a0000a08000350800503074815001e0ca950001a0800dd32f746480880210fc002a080032b009ac8801e029034000c084cfc0062038660001003294000cc04852800380800fef0080c8800c0800e2f0051e0804e08c7640016,
  0x8017ff02e9ac82522e82f80034080064d722820801a0800b3f044494800c5dc1c4004202e010011e5f232c005420bf8c002009a2a29000014801238b8980040080269f000b28806c026430005a10ac3400540299ac0018080095905c16c802a0667b000c60800f4d43203c803c0336fc001e077a30000c0804ac502e428807809f948001202322c00600334a4000e0801b3b067208800a06099c002a0800977005820806208227050000a481c6080a79300987080c6080ac09005c1c808c08b0623000064814a09a1780426080b23f007da4803a080036d033b58800cce1cc0001441de18003c01e1a000346efe98003c241a400078029430006877e1800132032b6c001063f63c003266b048003c08003fb008a20804e0800283034d9c80161ef25800200a757f7000008807603159c0044,
  0x8374b300016480060801639002da0803408ace0d00001880b40800bf5079710802402e27800380d698800060800ddb0cbc8c8028085196100003c806e080121d0015e0818a08001e706c20481a409b9e8f00000c801e03ba180068294d280066029dec000c08000a766350cc00601b7b8000c02495000d20800f670015a4801808002690509bc80b82d0aa4048e0e6e300040081a7af000090800604449c0014021eb400066c6f10003a081eafd00033c80b6080006505dd90801c0806b1100f9a880185a727800300833f85000258803e08154f1000f2c803a904908005a528fb4012e02499802a6080026b036b14808414a7dc001632b3980006080016f00a794805a140d480044201e20002808052ab011250801a424c0400a80801cf3000844809c15d804001008454d500006c801e387d38001e08272a700009c800608027730026708062,
  0x805189008a90801e08025430071f48032961a5001e60800335080037700d51d000a0a1f1000081cb3e0006c03626801ec032630016e080195b06cd848022057cf000b408192bb000198800251bcbc000403a86c003c08006cd4c3cbc80188c8c4400b00657140040bbdb1401c2026010006c281568003c080100f1ef3c08102081513300048c802c080da1d000524801e08011a10118d881ccc6e130003008001070110d080de07863c003808001bb4dbf1c806008008e10667ac8028084ca8d0002f4807e08002930da688800e45e224009c026584002a0801849000c10800a0a2e9403000e121c00a470fb14002246f4d000c23e531c0006625ba0001e0800d0f07de0c809cac2d540024bc389c0168081ccd9000104814acc9700009a08009a3024dbc81bc9a0914002008004810795a4800a08007f7034800804a,
  0x8007db11e78880300811a25001e78801e08027b30a29cc80300802b3f00683482120800bf52642a8806a01ac94000637da48008409b130002072bcb0001c320d1800321b6ea400128e9810001c7259b80054080016702f610800c080219501d0e880087fa3a8002408010fd0335008028c5f6d0001a3cda2c0046ae3810009c072948002c0801de10ac0a0837001c680026a08032b30026c480840806241000864800e08005d51c98688066051ff4005e08008db09f00080e4080139f00742880ded18c440008080829300046c8012080052908d42880120801241010a8c801808006f109c32c806c080024106d98480a208040b7006b68815a043c44002a06f0900030024390000205cfe400540acd5c007e088083300002880166c8cdc004e657c0000502a4ea0001e17a94400ea91183000ea1a609c0046,
  0x3734580206081b4fd0000c4803408044510061bc803208153e300091080401a8110000e86e1a4002eb954b800120f67740062080cf0000a080648d0016bc8032025eb8005808003a1061e78802c0803191000bb0802408037d500653880960809ca30008bc80d61586d0009e0831c5d0002bc810e095b7cb00002881d8080496d009b88806e0803bcb05dff480ee11cb5000140800503007be8803a07e954000608001a5277c68806802b1080054297590004e6dc8ec0028080356f0713f4802c0804409004d24826a0800859002c68801c36b46000181f2e10001e08099bf001d94806808009490c3f34802409106c0072080006d078c3880040801cc90044d0802a0804855002c04807e080009719d1608002080110b433a74803436d164003c080275500879c81340801583000b84831e0802e390010b882a008001a59cb668801c0212a0004a02828c00222624e80018,
  0x8039290007e880340804627017f70803c080007f1740a8803c08010f3176e20802c08009a30035c8804e0801ab902fda4804c080050957873c800e0892b97000088801c080198101d1008008080063d326f5080640801c4f01bfd880540800653045480800601a04c0024098009d00000c802c80213c002e082d20500022880c226bcfc0040a51674034a09dae0006a20f97c002a08000b3080067f0332b9053c112cc000664e482c000602c9480028080049d004f3880324b47cc001e080006703f728c0160800c2552ecb4800608005a70309c08018052a70001a11f52400100800dff00437480f8080549102533480462a8c4000020ae44c00120849781000458809c08011d70744208040045120002a582234005408139bd000444803867042c005a08090fd003c40816c0d189801760800611061e4c802410055c007e080127300182881120802a8300eae4800e0800b1503ddf88328,
  0x1eca0017808b0e2700009080b001dbf000340801df9013398800c2a3330025e0881f6b0000b480260808c0b000ea880640800d2d001c8080540800fd9007a28802011652800183c2d880070080179b14395880020809f8f00023c807808009c70031e48012038950006408001251ae93880bc08044ad00061081c6081c50b000084837a0815265000b30801c034e180002083210700011c800c0712c4004002352c00140a38ec00641d58b400aa081daa30006c8813831701801c21615ac010895e064003a0800a7f00d1a0801a9ed3bc005a,
]

theorem S0 : RSFrame.seg 52065053000000 52065053997716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400445050110015150011410411510104441451101541014414510410115541555144515551451415415515451145555445441555514410414115055555415550515554450415515451551054550541411451510555515451555154454555111450055555415555555550455455454550451445551515554554515155551551455455455511555555451454555555451555555515555555555155555451554454555555555555555515555555555415555555555555555555555555555555555555555555555555555555555555555555555554455555555555555555555555555555555555555555555555555515555555555555555555555545555555555555555555555555551455555555555555555555555555555515555555555555555555555555555555555550555555555555554555555555555555555554555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065052991808 0x0 D0 7578 = true := by decide +kernel

theorem F : RSFrame.finOK 52065053000000 52065054000000 52065053997716 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400445050110015150011410411510104441451101541014414510410115541555144515551451415415515451145555445441555514410414115055555415550515554450415515451551054550541411451510555515451555154454555111450055555415555555550455455454550451445551515554554515155551551455455455511555555451454555555451555555515555555555155555451554454555555555555555515555555555415555555555555555555555555555555555555555555555555555555555555555555555554455555555555555555555555555555555555555555555555555515555555555555555555555545555555555555555555555555551455555555555555555555555555555515555555555555555555555555555555555550555555555555554555555555555555555554555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065053 * 1000000 ≤ n → n < 52065054 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065053000000 52065052991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065053 <= b) (hhi : b < 52065054) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065053 52065054 RSData.cov b hb hlo hhi
