-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065119
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:09.810875+00:00
-- url     : https://prove2.me/submissions/997a899b-e1d2-49ec-ad24-080bdf8ed13e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065119. Every even n in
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
  0x3e276400241ec864002a088cbd5000138802408017cb0c3d50803608042070088bc801e155418006007cbd800320819b9d000a94800a0d2e70006e0843aef00046480d2080115900f670863cb017a8009c08007db0173e0801e1e8444005847fb8c000e080587b019828801c251ca0009008007c3cbd60080060805bf10006cc802608018d7021e988048080080f031268806603f95c00480c647c007608009c70032d080780820e0d000ae080120800011080062b105d75001808009eb00591c80120805c750003d880420810399000c54803c01f01400183472bc00301a6094004808001e70104348006080038f08008f5005341005450d648002a0801c27002a9c80180800503003b1c807808001010391a480680d7a1c00121b7b50005294abd4007e0800083294cf0800c02f328000801cb580004081396f0002a0801e0814b390025ec8078080008b026bbc80a208000470800371031e31163c,
  0x80a649000a4880280800355030678801e0244740018080049301eb4c8066092d6000121134540060092bf1700000c801a0800623022cb88022080011b16286480242e6e540054123654007e0801dd7028cf8804873d328002a08009ef001c44822208bfb00138081e527000180849e08043eb022a0480540545dc0060080aa830003b4803008001b703b82c808a08001bb01ef7880183267780012a829ac00262b2578004e7d74940006430d60001208189bf0022e480122ade88002a080d4e10012a4806014a034000c0279d4007c080071301b4ec802402484c00c82dad84001237f5b8002a0800175aac7ec822e080159b00c2f880280804a6b000a08802a08002efbf589c836e18420800a6080294707e89480f008032990014348026033410007e080c22100050c81da171da0005a0802b9706dbec805a536c7800280808cad009288802a,
  0x3cc3403b2080005308000670ef1a9002a0455c4004e08001b10091f8800e08681e500002c801608000e3055770803601ec0c001e080009502c5c88014128de0000602257c010086c7fc000e0801369028dd8802208014cb012ec48042080d28900219080240800a5700c5588014058480003656130400720801fb516499080727b2c2c007e080492b0008b0800a0ad6f4003810b82c0058080142f0b489480384b5d4401320812bed0000e8868408013eb06f4c0806408004a303f6488042082649700084c80664d3b680050088888014a080018d010b448066034598000a2e7424001208034130020d0800c7583b8004e0800a7b005f64803c0f963c00189419940032080644901d81080121c78c4000601e70000a05519400032081ac35001eac80220808fad005778802a0a1d6c0018d061c4001e080a349000888801e080009506948c801a,
  0x83ea4100058880480266e80012082a49700011480380d601c001e08018b30988b8807c08023590024f08092b7466c00be0800067050d30801808000a3a8e70080d40802c41001088804e1f4bb400e408001f3058c3c801c91a7cc00380804d29033ac4801c08017e100231c802a080299b0078c0801271c04c005008294770001dc801c0800e4b00fe4c806c0226a4006608003714f50608596180394010802cf5c006408004cd004e9c800804a6cc0046180000b675d80802608011272756148040080010121948c801a030e8000160805435015b4c80302938440002080083f018250808408002cf08c318804608026f500711c806208380e10001a880460f3bf4006e08099d70002f08034080105102d288806e02b81400100800013080008318be75005a0800a1f0028c880121310ac005a048b400054558df8001a02995400d6080013901cb4880141ba250002e08d6a3f0000548374,
  0x8003e500a398800c080008b035c40801224930c001208010b14019b880600800cf70019f88042a9158c000805fddc0042080066500c8e080820a38fc00f6373e3000020956ec00940bd7a400685a83e4027a08029c30032408084b1e8380008080006508000950531f905ac73c990003608024d90cc9ec80040800d0f00b13c803e080ea43000320800a0468fc00301112c4006e080771b00e350801808032cb014ae0801c08000df3a46e8800e0802051008fb4800407f1dc00420801231095280803002c460001e0801163012e3480380804d51002ac480100801ea1009774801a08005a7016b208004080b37d00022880320801273006eec800608000ad1052488118024888005c247040007608037f7037dac849a0800f430bb36081080800b7b06b510800a6a75bc008c74dbec0010080166925958480c098f01c019a3b2450001661ba7400080801d3f03c7e48016,
  0x72aac4007212bc580042200000367f5fc805c08051a101ba8480ac080048143c64480e60802c8701ae888036260aec00f484f3e4013e069258042608f58c00b408545ff0002dc80aa08008234872708052080ff5b000174818c080174128ee34803e080167502bc888030080bb5b00a708801c177480001a081141f00149c802407b41c004608099290084a8807a457d6c00060a64613000008803c082477b000800800a0801583269694800284eba800720800509080086900307d003c08012af0b100480040382ec00420c660000960800f0708de948026081700b0003f8800c05453000ae05728c000a080013d025500807e080f02b0028bc817c086a3f30000c480a613074000f21d0edc004e080be270017c0812c0b3498003408381cd00018080380caa9000de08178d50000dc803c3502b402d00801db306f194800c0805aa300065c80a03eadd4009e0805ea50005788028,
  0x8002dd019d8c801217776001480a4d3000e608004cf7d4d6c804001a66400ea03c570001a080f0d90001c48024080067902c68c801c1c28f4004a0d9e9800940d6740003015ed6000380800c41002090800a08007510e8ee480920802ac5032f788076081a26f000414805c08087cb00a294812c08000e908002570b6b350294020abc00580f2e5c004a0de790003c0ec8a8003c08001b108005c900b1a1007606165c012618b358002408005cb0027608090080010d0800185044c410072085a00d000084805a15e0e8002a448824000e08008c301436880067b2294001608002410800281032101001e04f974005a1185900060080458f01cdd0800e1e257c00241bf50c004c19b00c000608001510f61f8809e01b59c0004b0517c001402abe4006a0805e8b0185e88054080015b07386080320821563000d6480060dfc9001300f65700012,
  0x81153900014c810008077f3004ac482643a5aec002404c9bc002c7aa1e4005208046c90006f0803c08001390741d8829402433000740ab92801da0810dcb00019c816608069b501ebe88002080486d00055c801807c5f40040080485b017d84801408a014005a08009ef1b9958800c0804a0f005cc080882e185000200800fa72a04d080a80800e871316e08004080052900fd38804e0802287008a3c80380820aa90008b481b4080380507587c8018080348b001efc807a575800005214f4fc021c08000e307d2a4800c486aa400f803cfc4000a0c17b8035a0801de1084e04803208026ef092b30803008012fd002c5080660802b3d03172c8040021774003208000c5080018d32a9e101ea0ad3c40006100000b08001b71d4c010008080006108001af0b73710006085d47900003480ea02e910007e08000a708000e90e10f500d80824425000794801623f53800620800a5703549480fc08004ff56221c80641f2b1c0098,
  0xb9bd400300b2df4001221c660002c09489803a00800ac10192a8823c0800b031b69108208bdb580006c0246a80008205ef8002408001fd459cb0803608043b5000be48036080539f008e1880e2080157f00789c805c080065587c7c48022080148d02371880560865c4002a057f38000a0807d53001d1c8048747bf400d81a007c004e06a3f8006008352df000468801258b9cc004805e44c01220803923032530804e08001b70aa3b48384080047f00ae2c801c0ae90c045801eaac000a080007f080014b01e7b1000603dbb400381cf3c4000a2ed9a0003603738c002a0212a000720805b4900bf4c800605bef0001409864800b40800779d15f608012081727500262c802e085055d0000608024163488002c08000611dd880801e0800ce300de6480dc088396b00002480440806ebf01234c801202daa0001c3840180056,
  0x80116f0033dc81c607006800480802e2d001d88803e08012370662cc805a08ac86d000058806a2cbe6c0032080021d47b900804601f8fc002a8053e0002a080045d2ae55c80aa03f9c8001282af3c003c081df810003ac80d20816183000b68800408005bf004590801a080064d0b3f24804e210760002e0842737000114801208001a5020a6080d4044258019613868402dc03756c001208008e900d4d0802c0801aa70276f8804e87c37400be080001f080009d1635c1017c080191b00c81883280801f8504d9b8802a2eafac001e17adc800560826aa3000b3c800c08276f7000dac804816201c001015d2b400020d83b000120198dc001e080061100419082ee080a5e9000cdc802ed59a6801440d0f50003213dd74004208007450082b880120806dcd01bee480240804c1b015de4808409aed400340addb40048080290507746c80180400140054,
  0x826e3700039880480822855000ea881240809a910092108012020de400a80800b5d022bb4802c07faa402fe0800dfd001068817a0800f4f09420c830e0800ec300a9d8807899bdf8008401e160002802f07000ba88641c0050d164d4003c0639ec000a0845bbd0000908042bdd32c00324ec268000408007e1046b0080141b20f800540dd41000060814db500061480346a791c0066080010f0260d0800815f860010e0800071063a2480ee0801e95024ca8801408004b173d1408034080010708001a500ead900ea0804e6700984c80b420e4c4010a212578016001c2a8006e85880c00ba080f38b0008f88052080006d08002810e26bd0002080c437000850801e040804002440d09c0034080ac1b00021c80120803f650153c0805010a8a0007c08006cd00487880a801c72801b00cbdd800740801f9904cd90802a27ade400280800257124c748374,
  0x801843003944812a046470060e080ae59000374803c08767f3000094802403ab940042082a9830005f0800442f1c80012157c5c001a034c90002a07538c00d26366680136080024b010eb4802a08018ad19a328803c8dd6e000aa1e8504002a08016bd00fb0880280ed108001a6621dc004011f8bc0018080358d002fac80188dcb34001e13a59800269420dc000a0801c8b00d908803c0ec400004a0a11f4006029b42c000c346e64005a0830a9100016081cc0801343001b7881e807c448015c0802b9709a1c082d60800355ac7d7c8006cdf6b8000a082c0930001a48018080eb3f00081c809008000ef0226ec803832e5bc002202271000eab3ad5c00b4086577900024c802a036a20000e0e0e540006080067910e148801805b8280034080015b1d42a0804e08077e100228c800eb9cee80030,
  0x262308009e0810e4900544c80700826ca100006c821e28319000900f2dd000a0081b9d7000990811a08009554360d4847608019db003f50800607c004000c0909699000014804e0b7130001608dcaa100003c802c13042c005802739c0006042a50001408005d10026c8802e08b824003c080006d0300b4c05a256bc000ba08000d308000e311295d00bc057fec01cc5143440018132bf4003e63f3b0000608088a500b89c805a0807d3f0041508070085f5130000908048124fe0001e080011b08002d70a488d001a01da1000b4080006d1d003880ae080562f00e414828e044db0001608003551c677c8026051f580046080097707419c803c080214100ad7c802a96b04001ca0803f8b01162c805e0843c8b0002708012081c975000dd48032022768002a0868fed00013c804829b2d4004c080006b113ab4801808004a309527480260800b5100a150806a0800c730f606c805c,
  0x5e7f4004e08cef800320808587013a5c80160816bb90005288036080035506afbc800608006fd12edf080500800c250023f08058080844100060080020aa80c001e080004f0411408018080c55f0006d0804e08000490e17fc807e080ae49004f5880f4020310004e031ac4000e50b508000a0c726c001a4448f000fa583b6c00960f3b10021c2b9788000e035e34010e1fac80038a218734005a080b6330001b8807c4986c0002c6b7bf800de08021f1001b9480700a8ac1d00000c802a080254f0c40c88044d27bb000280807bd30007e080b657b6cc00100801723001cd4800e229fa8007c080006708000c50b28010036080004711b83c80bc06b2c4002a080317f0005688016100015102732480360b3a30002c1d0908004638d3cc000c080047f00a37480140800f47008974807e08003fd012f7080340800043079e1880081ffbf800e8,
  0x80008908001b72816d100c005bd70002a4166ac001a080063d07c588803008006bb045878804c0800c0701245080060806c7d0004748080081a8850003f480242bc9f40076292530007808096d30046e0806c320c58000807142800060817bd900275c806c6f86e40120082411b000604828e080cd57000518851c08000651376008028100021d01dc708042081d43d001b5480420800f4f002a488008133b68001208003b31b11ec800a08004c101cb60801819ac100038080008b08001991fb941003a087946b0000248032083ad8d0005a8802e09a93d500000c80fe08025bd003530802e0801edd00ab6c80120803dcf000f30800804600000580808a19000570802408fe98d000018800608012c1135894803e047780006a080083f1800e480020802197029ab880c00d2e48006a7f0a6400781758840344080c31100075481c0080187f02b6a482fa6b5c08008c9566f000180801aad0068e0800cb3d968000a,
  0x8068d7000c208004080003b0a6f9880920f976400044780d40002081e58d000cb880be080e6e90005c48030097013500000c801e09783000060800ae50538d48090080349707b86480120800029080002b76f201000e02fdf4003a0bdff0002a0800aed09246c802407209c00081101c4001e01cf78002412dfc00010d3c020003c03be9800b649270c00f62bd650031269a0c4001c204ec4006015eb44001a7b1900004613d4fc0080080fa7b001244801c08011c5072f24801801a40c001835f79c002a080141b0162d88044021a0000221a3d5400148d44cc015a5351a00002080023300652c82bc080006703e0948188080326f00067481f6b84d48003808001372dab6880160dd334002a08001af01ce188024080010dc0a5308098080f2ef000400800c08020ef080438805a0cba4401b4360984001e,
  0x9f4200005c041e280010080011b080026501b0d900a208000f125407c801808024b5026cf4809e0d1dc8002ac623cc00460800a8b01342880c6082c68100009c801e080058f53df3080022b2f5c004008003c724e88c8018080307900ff848020a0501c00a80a68f400700c3e7c000668af6000da0801d7100138480ae0803db50015b0801e7c46fc007e78e06800c41d5710008a0bfcc400a2383d1803d408001af00b0f080403478b001da1951d400021be3480030081188d0003c8801c080002f080004708ac0100123d46ac001acacb5800300800923d67ee8801c19d9d00002080cdbb001fac804e302f5000541c742800e245b58c0140080467f0102ac8066080ba17000248829e4b0e340032483908000a089844000c1173fc00240800ce3002bd4804a123f1001000801337003390815e0cc9d4035a,
  0x80059500ba44801c0800bf5059b8c802c080019918bc8c801e08036370488308030606230001232ef24000c6de6d4001608023c900efe8830c03873003d2083e2a300059480027b97e80024080062b0049c0805408011fb081ae8802e83fcac004ab47048001008000e9049908802a080085d010ecc80301445c4003c080017f43407c808a0800cc703f9d8800e78c604003a818e680062acbdc4003472978c003c0805383000b04805c08003f50562f480120813bdf000118800c08016e5013ee0801e1c30e400580bbddc002a081d8b50011a080501b13c0003a1b35dc00320831c1f0007588136100006d6d598480020802987007c78801c0800cb501f2c08020082ad5d000080803a08407c900003c805a0809bdd003a98800803e60800900801525080b28806c0800d01009010841a15e0b402e20a28380010081905100037880620801cb70032ec80285fb65c0012,
  0x804135001ef081200479d000380683c0003008007f700322081cc555378015219362400040800191080049d0166ed003c37653c0012081719500138080020d59d40004080c623000f0c8002085765f000190809a08005d11ad144805a080074b034188802cda3f5000e8080006708000c1264c610012080025101106480381381cc0088080006506e06480ea0800fef089598830202f0fc006a08069f70022b080bcb41588004cc41a00006c296928001a210d3400727b037000280203400042080cb350033fc8086080028d30a1f080ac4b073801040800a31195fd08012081428b000aac804e08007eb07bf70800a08009f700254480c234d4b8007e0800b9b136b7c80a81928cc0442279dc8005c03d6d000640efcb800541d0580007201f3bc007a0828529000b18801e06638c00160800d8b0180c0801208007b500210c801208004d5003d08800e,
  0x804ce1001674800c08042cb0019d48062019aa8001c080009708000ad34c0b1002a080ba250028bc808c080a7b9007dcc800a07aa90005608001a510649c80040808d37000c8481528443d8000a1b56ac001e080b1050063d880260d7a04000a0a585800500860911000088838407426000c48d7c3800c87c5fb800e408008db3c00808046255714003e0a193d900000880040d9a100006030a8c0042080fa6d0001e08008080074506e0b0805408008e90d30888294d61e0000580801cb70b487080360800c91420e94801408292550003ec805e08003d7015c00800c0df548000e08d3f9900001c80905c905c005e0809f370003f0801e3f9f3c0002080582d000290801c0f9048000c08005ab004020808c5e7dc8002808018df2233088026085927b0002fc80461f2ba000486686d000bc0af92803d20802b6d000f14805408087b3013c4c801e080083f02f3308010,
  0x8002f500c73480347e203400980803d2d013e74801203e00800220807c1b003684801a2d1d60004025b7200024388c68000c080017b010980801e0813e0d002604801242d56000264df09c002a08173ed002080804e04bcdc003408024af07f044803c05814c00aa08000e30109f080287d8f20000c066a3801020800f5b045f2484fa0802be70031d080a608020e700111c80de08012b901e4f8800208006d9002dc480dc0803a790033e480124cbc780002033814004612f5880026080337906b3fc8070080d62d00024c812208092ad00071880065f9614003c0f94fc00160800199013ba880620800f0d017c1480b81c87a40042080099b004b00800804ecd00046080018504be048158080174100628c80960801fa500a95882080804f09018ca880560800709063ebc81d20276d803d41f3780001e01d3a40028080503502a02480140800e951d186c8094,
  0x49ee400020800a4904f1f8801655cac400326b3138002402e180003a0bf7b4003c08085a9005b448002087a3e9000050809a08130c100054c8060169b6c0048608afc015e0800ae5022c70811e01bffc01860800e1700148880d408002d70fc3a080780803c97001db0800a9ff54c0122030958002202d2ac00ec0809b4500017c8028080a2d70001a4807209a2cf900001880540801d0913e120802008003550044208228080524b0002b0810c0800f9513b3488026726a7c00043273fc004808b30950000248032080033d7b70908054099c68002a0813e31000b54804e109738001608007eb1ec8dc800853197c005e2123a0009604596c00020819a4d0003108030080052728a830809405d4f800304643e8003c08007c901d430800e080006702fbdc800602585800d620a2dc00bc64553c04002e4844046a68df1000ae,
  0x800d85012cc880044b9ae0004e03072c0002c7abc000644132080008080153d041288801c154f50003c08004279ecb6883b408001b108001eb0bd811034413e9e8011e16bf0c01740801e250017dc80320a004000340811e570000d880180801349001e48800e080d44b001f3c801608001e703ae608012080259f003bdc803238255800a80c60e8005413ce20002e080059fa3fe6c802a080085302fd90800808011c50988a0801610001bb3b18f4801a6266c0004008027af003240803c0806d2b0005e88002226984001e04b1480036081e6a10001c4802418877c003c8c804c00b80802d3b089ebc81ee4b2b9003ca08012d10025a480d40800d3f01ff9c803608007b5036c08803c080062f004e508258080d343000a40800c080044900435880786315c8003a0800be10099cc804202fdc0001ebfe194008a080285d012a5080080808b91000e6080760a8024000c,
  0x20c28000e0802717000854800c080296f02975c80760801a7d0cb7488020975518000a080051b1357a4802a0807baf0071108024049f3800020801b9d00107c8066080276d013508802a0359540060089224006c080017f6c7f04806408af5a100006c800e080035b8624d8804809633800f408011a72c38b0802006509000280800a491e88e08014080065b04b7a8801e080013d2f7f74800c461d0400c605a98800540801de1008510806a45cc0c007ac588b800580800c2598b188806c08339e9000120802008000c702c92080ae0c34cc003c0b212c00b8294d740446021d3000760800925222c848014080073700760c80220c5d48009c080008309ab008020080416b05a340821ad0adcc0080022d5c00407fbeac000608000a308001fd0b0d0100068d3414002634d31800420801cb5067654802a036290005e080002f0736ec800e082464d0002188048,
  0x800e4b7346a8828e08ca1ff00002c838e06ae90000808004e10bc840801c01ccf8002c080043f005e3080be0b49fc0066288588001e0a8bac00680800b2d001ce480e20808495000228806008001af080035b04882900480801e2f00406881c401a0c00058080a0df0003f0813808000d30287a0801e0db6fc000671b8a8001eb16ffc00260afa300010201e10000e0dadd400060885465000088801e117374009008000e908001cd09094d0040d8e3dc004208141d90001f88098019a78001e08098fb0002bc82c802af0c02fa080550701c51880080800071ce9098800c1cbe3000e4080877f0002d880347ff32000327c4974003a15eb0800200800c6d0926c8803023c30800640590a003d29b0c1c0008080586d0040cc803404b384000808015c5023d74802a1497e000760800fa303edfc8014080040701621481960800ad9016e608384,
  0x80010f0130388116034afc035e080002508000430794a100ea599a5400260800d2b00dd8080281cd190001a825b8c009c0832f3b0001dc835a0803d85010d908024080076d0476c88004177cc00060b44e00003c0d048800b40c61200020080377f008f2080040755e8000e08013271f75b480880aa0de700000c80623b4ab8004e0a5bcc003a0d3758000c0800313ac92c0802a081da8f001b3c803e082ccd50001308262082e17700059480963800003080003d73a201004a35dfdc00549a55a4001206ad60002a084d79500022480c6269bc000820805cc300198c803c65fb44028208005810d9140809e0800f2900134c81de08065ff00103880483fe2380020be02e8000a080432702433c8044045934005e0800277013320804a2df964001e77671000183cd5a0000a07f59c001a0e57f80004037350006e08d0c400f6,
  0xa5b484001e0a85a0005c080161b011918805e0201b400f6080625f0003c0827699384c00081fcfe4003c71c02c00360800d81004de0807008015291e1b0084200800035080025f0fd5c1006c343bd8001a0800fad17a01c803c080dbb900284c805a48c6f800180821c0700134880040800095030e10803e2ee094008a08013430016c0803a629db400120802c35001ea8807a08003710343648028118dac002602aed800a008010a5003498800e2bc4cc00248d739c01d80800cc727978c819a150e500070080091d036cf085dc08006c54bc438800224b98c002e0801b2307d988800e07598c001c2c92d400080809cbf000ba480b408000c702ee64800408046790006e4801408012c10088dc804e08004090b6380804201fcc4003c0807835000a9c803609f10330000088010058248000608003ad10e5f48018480144005095bd240066080279b00d9d08064,
  0x6009000020800025bd5bc480300800e27026a348052438d080008080206900101880580803ba50653b8802002b9a8000ab0be54000801a68c002e0809ce3000498806e08038cf0160cc803a080012508001cd07b94900561a492c000a01ad780032085f65700002c801801c33c001e084503b0001a880340800fd100a02080060d965c004e171ac8004802bea800c001e0a8000c0800c5b016c50800e08005cb0036bc8006ad1818003c02f4b000120215bc001212b588005450000027f9280c0461fa31c001a0841c0009a081b3fb00009c82ae08013f30514f083cc080a1c5005a6880fc0e9ea00042080271902ce0c8030659f6c009a080bc7700097880501f17c80064080070901d160801a08000970466fc80102e43dc001e0c49b0008a1d880c0032099f280028082b7cf0001c88030080015b08001b7087ca9009008000a70213d88036,
  0x3f2e5002dc080001d0b1cd8c0f8081d933000788802408b5e00036080b50d00ae2c807c08007eb176d2480c608079730004b080181461c00008b96c30004c0800ddb1a8608801409506b900001080060822d6b00031c803c96d1b400060800067882b60801211642c0010108ad4008c01a05c00a6080010101e1688048175938023c080013307649085ce08004070038f48020bf795c00280800337004bcc800265ee800010083669d0005a08018127e30009e2adc040016444228004401fb4000b208005ad350e448104080186704441c801e08016e500c418800c080004708004b1037581000a080094902864480080c559400180803b5f002dd4801208066e3000f388034080010103a92080d20dc464001208020e700e298801a092444000a265f500038033da0003608083410003748006082883b000e7880240810c8d0006e081c00825a6500012086cc16e258000c,
  0x801951067404801408017f506a01c80120617b00048063680004e080e8ed00321480e80801a7d001584849208039af0184b0807806990000380e3570005405978800420b5f84000a08004cf00d95080200800305080036d005b91001877d220001e080008902f7648028080141b0046ec801a4a146000120809809000674801e0820c930002c0802801ad30001a02e54c01362f88300018080016f08001f309d92100aa0608e4004c21f36c0006080178d0b470880200800581080074f0030c902c20a446c00140800287a24d6c81566a4230026a0c4db401f00868e4b0001d4801a71586800d2080e159005884806c67e1dc0028080be8b00087c8006076fb00008041cc000160804bbb0003248038080025108006f100bb1d0028080060d0075e48068080035b0f95b4816601bd0800023a004c00220800493d82a9080480a7ee0003c080132d048738804e058eb401fe,
  0x5559a4008e08018b3000b7088643dad18001a080232f00164c800a080074f0022e0803201ec4c00060800377094150804e0803023004964802a28b380002207386c005c0a3d2c000458248c00600a797c000c08001c90110ac806206da60002808024dd000a50800e088ac470000348004080dbcb002e7480b408013af00bf4c80140801ba71181b4803c050d44002e08b90a70000a880680b60d800400800067050d7880743a0c30000a08000d308004cd029095000e08000bf079ca08030080020b4ac2c080d20801cb7027f7480fa0800f43072b2883a4080da230051a0810c080363b0072d881701bf1280040021b580066404964004a080026b08002b300b1b90034080183b1c2d20815c63c34800500803707002ea8804001b498005ac2d75c002a08045a30072c0806c0805a770062b880bc080366d0005f0804e05e58c000cb78cd4001ebdbf000036083dac30000ec801c,
  0x81a0c50016f881d008000599efa8880b80801003090d68822a0807489000a0c82be0800b89002798801c01d730001e0d72d400564dca980052059e5c0018080035f01d5d480740849cb50000dc80040c6a2c0024080002f08000470994bd000208057b50015e8813e022394001e9dd3200030080112711770080040797b800380800a99002a8880220800e1702ab4c804801bad4001e080025708003b300c6790014083d0190004f0801c7ba84801e207237c014808006650076bc82426485c00130216ea0011403eb98017408000e3080015d2b515100d2726e04003e080009708000a310819100300827abd000a90802e13b87c006e080004f40653880660b1e2c002808254b100012c800801d3140022080009d068028801208005ab0099fc8020080f7e7000e6c80129d4720002a0802467007ad4803c037234005208141070039f0804408003b9169da8802a42e3a4001c223d3400c8,
  0x59c2f001ba0800527010eb481080804c1b010fbc822208009c7026688801e080b213003cb480022bf4680042900134003c080a4cb002f9c802e08039a700a530809008035170221d0803c08016390082988006080219702229c801a08046d300aca8801e1e26fc00b407d4c4006c026f54004c05a1bc004a081b9910000d0800602a25c00d23669e000b4019fd8003a08616c00442e51e400360d1f30001008000e508bdd0809e0665d4015a05ed4001fe08003a1186eac85f6095128001206e1d4009c080157f00815c801c08a5f4005a60de90001a0801525000a9480040800d1f00117c800863e354003008007db13fa14802422a01400880800115080025701cc8d002c081a4790000ec802208000ef011a90805a083bb010000cc803e08013af002440800a080632f020ae48008080059903b12c801801c76c001e01c9100028333120015c,
  0xc14200010944b80006808001990a95d08030041e1000289df80000c209c9f2700001c8018080082900308c8004100000b080014b6c1915004208026dd07c440802c0814f81001028802e0800b6f00f81c81e602f7c001587003d0002408044c9000508800a08a486300006c817009202400702ea4cc0072031410028e4a853c00d20800d7900201080060800745216ef4801405d26c00420807dbd006f2880240802c3507fd50805a08251e900049c80300800fb50278a4801608000a70791d08020080067f38c4508094080181d168168805c082ede90001d082bc0800841082c388128084070f0003b880420804d1b000454808208008050dea208050080051101d680801008025e100186080680fec50004e08004a3008644803a08012af29388080120800c610018e48048134b74003627c1e0000e37c6b4000c08007090037b480360818af30001c080ba081bf23000d3480fa91cf0801a408014b11a93708170,
  0x7fab78001c080091d05a1e08048080020b28ed5080200c63b0001805ca200018146e70002408016cf00294880340804f67006cc0803008004070067e0801e3471e4000c083e3dd00003c807809153fd00003c804e0800fb300c78080500806dcd0040a080702dff0000c808016b515bf3083fa0801d5d0c05dc82721c7d68003c08021dd00166080420800827344cd480040800d0157c924809e080022d010fe8801202e43c003402a78c000c07cecc0006080063d822cd8801e54d65c00200803ea10012a4801c08001390221dc801e0884a09000078801405b6d0004801d20001ea2980bc017a046758009e42f04c012c074dac005208008f530cf0080264fbe3c009c0802333038e2480300e7aac00640801f01003bdc81341c870c01ba08006a3002bf881a08e2cc80016659dfc00620226a8000c0801c8b001e50801c0804cfd0021d8802c,
  0x5c0f7800420801ae30029cc80220800377026760804408000e301dd88800ad29174002a08005f30034b0810a080a56100033480ae08a1d3b0000408010080024b0ea7e0805a18000059bea0480180805a170005f480240ca4f4004408015971f7f6c80160ae9c00360080101f00228081e024804001620803a5b0299ac81ec121074004408043270003dc802a08079c90040d88048080055d026558804e0890e41000064800a02dca800862284e4000608000a7792f7080040800463157c68803202c38c00360800101080023302ba19004c080a0c9000480803601d46c000c08001510691a480660e02b00050080063d00c7f0805aa75a9c007e0803eff0004a08024080065b036cf880a87eabb80402080128f0012dc80be0800d1f00c7088066087ae7f00003c8012080650b010f98805016386800180814b79000158804608453370001d480483f4bcc002608d52001ec078dd802269c23640152,
  0x246fc02780800b290bad948058082b3030001bc803e080160700cc40802e13b12c008ca8212c002202a7c8001e3c5874000e08071c30005b08046080a2230071dc80180804dcf001b54800608006070136388098080026b128e28801808000e508003f50117f90010080018534f3c880b4080144d001e0082be587afc009208006830de460801e080a11b00018480041d86a4003806a4bc0096080003d0645808180080009512f280810221684402bc0801b7f056acc800caf1fc4001a15f148000a6c73440020504074001808044f901006c805a08002a50d73808046100002908000432c80ed003202eb1000220800359057a2c800c08002950f281480ae10f0380038056c98000408005d5007e60807408010790067e883460804e95015d148302080035b08c3a88066080069d5d7c94803c0826fdb000104805402398c00240800a930b7fd4807c080062f63b46c80365a2370004a0b8f94002a,
  0x803a870008148058080089faaa444800678e118004a2064f400343d9d7c010201cde800480829a53000738804477f89004900800b29018c9081160800e2f14564c8226081490f0004c880ba0800529002cac805608002a50e8eb8800c0832a0001c080082703b9e88014083226d0002808036103c2400541d19a4000c557ecc001c080d96f00606c805a4026d8002a080120d02010c80020802ba901e31080287c44c000060f0624007a05d5c00022a79c7c00bc0de82402040d88cc01b00801ca316e4dc84a4080017b063b44802212fc90000c1095a8006e08070a50016dc80583ff6b4004208000d304c3f880360807991001e9c801e0802c39000fc0800608001e700c00c805c0801e2b00238c805208003c73494e880a808018eb06a7e8800e080af5d00040480120864e4f000088800c0801cb718743080180801675133c0080163172d400aa0801915058e808052,
  0x112d2c00601e71d4004670e10800d42e07f000ca0801ac90e00f4833208539ff000098813e080006b08000c507450503b40b4ecc000483d744003c080118100410480300800c1100b34c801e081dc6b0018d8800c05ff4000085d60b00036056b4c007c2e758c00185837f40066155fd0000e094b9db00001c805408e26a500001c808808338f300086480fc0801af301d5748002074780000c08039af009388802408018b3004f608018080059f0057108036085ea400040808dc500fcb480da56db7800d60cb36402b208024cb00652885b2062b2c00420826f510001b08020080003d05a550800c03add8001008f822500001880b00848911000038801817ea7800423fcd04001c93038400264ccac00046056694000e080083f00f1a8807e0c0404000c159b6c000c260b54005a01f538004eab8cb4000c,
  0x161480001e61835c0064ca739400620800b1b037418801e08005b3005e848066026570002208728e3000024800e08012df1041d08042045a7c00e4080047f0056b480601bc54400280c0534000c1219d4003e080011b00d36080a859e9d0004808044a100358080300c54e00046080003d080009d51d95d00081e3d64000a0de8d00014083944b000308800c0801db30072b081bcb4cfb806340ac23000e4369b88004e0d6044002a383cb800260801a21001714802e6eb71000380f7a800070082bb55000720802608005150bf93c80300800ceb0ada94802e083d6d90000488050067bf8000a2e18d400385d69d400667bd9a8001608cf340042080006508fef880200800757004e88800608021fb000f9480840454fc003c080064d04971480ac0815db70009fc80200d26ec0064080abf1000aa4801e080386f03957080e6,
  0x32172c00060927e77000018805a86e92c0104080531500d63c807e031d60000aa967f4002608066b5005d8080168300c401089929ac014607b48800241f6fd0000426b0f8003608001cf49a42480604b042c0038080013d059dbc80340b0afc00243f045c0024162354007e081279f000168806244649400649bb44c039208041cb00038880ca0815ee9002dfc801424c0f400ba0e9c7800ac080008b08001a5056b210030080219700dd408050428060006608028d5000614801c08008a503555c802a08091270004f8804e0840e5500021c809e61d590000c0804b0d001568804e04f2ec00240a7d44001008005d5004254800e0e997800cc4c17a00072080356f000a04824a0800359054438818004678801e009680e3000018827c0800119080025902583101f84f6f80000c036a080054019a4000147f6168000c,
  0x80df090013a8801008024190c98e8804808008bd125e088084080554f00051080060983ff700000c8078080018d04b234803608af1e900004880269559ac005e077160010a0800f4f003f5c81b6080079d173d20814208000a70800517040165028206ad28005c08026270027a08058080004f21819080020800bdd00478c808a0801475004ca880b208681f700003c8090080519700d34480ba08019ab08c46081020806e4500f39c801458ea7c00060801999002998804c08159b30002d0802a0800a7b002d5480746dce94001008001cd019ee4802c0807187000bd48042080010f08001a303e85900c6cde224006603cac000960800eb1002254803608c18800280800b0300f3d8803801ef9800ba080521f0066bc80dc131154000210d7c8000608045f50058e481bc1061b4024608025cf0257c880e208088f3000744800e12c128005a2d47d401c60800fe906e418804208001070432fc80080803217004424801c14b194000c,
  0x81da670001d8802208001af0800595014ebd003c08003cb0092ac806e033d90002e10cf740026061a78001e05f0a40028068e2c0006083bb57000090804808016e1000b4082bac8a9f40064080064003801e4f400460a2348015c029250048657894c002608079ff00e16880a004ba38000c0800bdd1d7ae0810217430c00141385b4001e222b980034080064900af50800808000b50244c08006085bf3f00004c80a008046b10318cc8008081052f00013c8012031c40003c0802359006ab880700220980044080026b3de6e0801c08001b151b5c880380802665031c4880be0ae774029c08017c9000fbc83844bf10c016e057b60002a9ec5b4008407c07c003051566c001e857438000408000b508002e705a7e1003c681a38001a02f3140046080006744635880320807e910002e480522d912000120535d4007a,
  0x8005ad420ffc808c074d3400a602014802c008003a900c668800a081aec1000204807428256c00960801981007120803c08005770c97488138080066502dae880100a9d280024a46fd00030084c5050000308030080033b004fb0801e080619300227480360800265097c0880560800107080015d1177cd003604d5f00010080094d10a31080a8080abfb0085e08018d2507001f408084910001e8807e08000e30c9dfc802a046f28000c080094f0126a0855808002950f5f5080824b60cc003003aa64001801fadc003c4200b40020080100f004edc803a0f477000664b4824001a08018c708ea3080340800b990dd868803c080b4dd00639080080813caf000500801c08006fd8461c8802c080addb009370803a08259370002948054080312705da2c823a03e16000fe081275b00223c802201ba2000320801e4901865c803c06b44400300897f930000dc801c03b91c007a080016f046f788108,
  0x813301002270800c03a43801cc0932a0001a41648c000415f2940090080009d03b64c803208000b3080010d0312a1008408103bb003db88004080c6cb0001b0804a0804e7900365c80ba01f768007e0802fe70018ec801c0804d0f003f2480180c34bc00020802a25026ae0803a0801c2d075f3c80b60a7fc000a60800fe902d0b48078080038f00585c801201db200084019c080248037f1801120805afb02616c80863bb68800a635001c003608011c50012608050080043f1970c0803c135d1801d4089da002ee08003770bd1dc801c081a975001404803801f93400420802033000988808e0949ce3000024800c0e06340008080051b0bba5c808808002830990cc800601b4c80024080290306d830800c25f7580062080413501f8ec805413c094004631482000b00801d35055a0080be08000ad08000df0649750248037f340022162e10001e03afbc0024,
  0x803ee100072880340267f00080080268f07d810807e035314013008007d3475b0c811a0801697034260807a16783c007ea31a7000fa03bf64001e8382c0002a04a5ec0266081f4cb001060811408006b9dbc478800a393ec4001e080006d0352c880300804b8500dc08803873f0e8003a26f34c002408003f10930cc8096080143b009570810a57c23c0054080123100295c8138030a0c024cab152c01ce08009f709047080280800c6d0639c080081a915000041b9f48006209133a5000014801608000c508003b3063af9002a08290830002c48032431b0000180b765000660bdf74007c08018c70cecc4802c080ab9d000a7c805e0800827010098800c36972000301000059028380806c080136900bb08801819915800ae0807e2900192c801e07d22000fe0800c318aae7c80ba0800c0b114af0819c8860f8001808013f900dcf8807e06b094003e,
  0x800335005a94818408008590285b480361e8fb8008aa473e4008c080b54b000314800a0ee5a8010204895400020a3270008206987c000808180cb000794807808004b10fad5c801e08011390624d0803a2408dc04100809c5f0008148018517b1c00102ba94c005c08365590000dc802a08007d303a4e080e211ad2c033e46c5a00006ceb07c0012926c90000a11e7f4002a0a7b0800143e0f20004208038e100049c8022086df7f00004880360c96fc003c088dccd00008480f610000650340c880420a7274002c08010e702284c802e23ebf0004408000a301d84880285c52a8018c01e4200026025a74003c614d14004e6881c0004646c0bc000808005cf3ff8e480360802ff5026ab8801008003fd0800427007cf900680a93480010080062f2a5fe8820408000710370e08086c5797c001808015430083248006,
  0xd00d8004c0800209cd7700802c089d9370000e8803c03fb90001e08011ab016b1480160800acf023a788002c949f4001c080c7bd002274812c09df44013e080a8fd000408801a0800b1b16a5dc80366a62e800e20803c6b057d5c80ba0802807002b20805c252e68001c080159729d6f080480811227002220802a08015c50064bc8036025ce00086080061125f36c802408014e30c77e48034080033b032eec80fe0800c2f00290880c6080230302363c80761b11100276083bb0d00003c80e608aa06b00002880a0080b0bf007878800e26f7f401f2047c68008408021fb003850831e1dde6c00069b21a8008208000e3154c7480560801777009548801008009599582d8802a61545c0008b0a34c0040081057300060c803608c0a070000488024564cc0003c06cfd80012080417701212c80145fb00c0048080159b03059c808208010730010c88032080040f01f00c804e0827293000bf8810e,
  0xa728b0002e01b5340060267f3c000e023d580082080463903189c80d2085b8670001b08086c442b40052080025f00fd20806c0831a4b000948801808089630030d88050c7331803220801b5900b6dc85fa08006490081008038052210004e13150400422187b0000408009850161b88054080017b08002410b4cc1000209a5f4002e08002810324608018cf1f50002c080576d00479880420800119076b14803a08011fb04d5e0800c21c768002608066b90004fc806c0800e4b0023b48046407fb8000e0800a49076e74804c080151700855c8002498ee0000ad190940038accf7c001e0809a25000220805a08073bd009d4c802408010c90520dc806a0804fbb00fe1080320802fcf000c9483ae69a810055c06fd08006008064850038b880020e7a6c00303a9cc4000a080042d00c8a0800c0801f7b037ff8800c0800d3f02c3108018168540000208000ad17a9bc8012,
  0x36aa0005e069f6c000680d8b80024080092b442ef0806230e764018c0802bf901d08c80720260b001f009525eb00003080de0800377034bfc828a08005c907346080be080766f0013ec804808003e500defc803c0800a9f005de48020096acc0088080fe0300119480080f55fc008208009d932f058803c08000891df40080180801a05028ef080801f5a90001808002933749e08040080946d0004208020080020b010d608034080951700e9b8808c08015bb002a20800c2699a8004e08091d9005cec804614f160027c080153d0502c8832c277450025c0800f7f01045881321c893c0050266fec00720800a1f0583f0801c08006f10032e8801a52145c00700be9ec003e08013eb043a68800601b11c00404e7c5c0092082159b000ba8803601d57c001e08064030079d08012080869900026c800408039e5010f448036081023b0002888048063c18005008098cf00bf18806c,
  0x80144d002004817c08a1c3f0000c48486c918b001680800b6f09520081141062e8000c08000a70701c0800a195294003210f5b80028075a080036080018501563c802608039a7001fc080c6080150511029c80160f3798000c03ccf0000608008410c4be4808414bf740002080003b1e5cc880460dd4e4001e0804c93003c3080260802333000a84801e0a076800100ab0a80084239e20011a080684d017ba4845c11be2403600a84e4f00000c805c2e6e1c004602ed7000aa080092500694c801207e758000c08072cd01c2e0800a08004e11a3db48026046c00003c0800119839e4880300800fbb0010b880ee9caa4c000c085794d00003c80260804c1500d8c8800604d03c000a4691b8001e524ae4000e0801849000a70805a98134c001e0ac880010e080226300077c8112080162501ca408008021250002a080dd7d003374807e,
  0x8015b5000d5480be080a27900046880380c8158000a642294008a1f2e70000c029208003c080015bad7de0801a080189d2271bc805419303c001e0227f8007601a51400c6178ef00036081a0a50007a4806808047fb035e3c80480eade4001802e564001003cbf400140df37c001238e738007c08000530800265186ab1000206128c00fa605ad802901c44b803786a67180036080009d08002cf0e7efd000a80f3e800ba08001a3068a6c81fa0935509000040803a0801af302640c803e08007090222d080043b4d08000e0810033000524801c0800737023c94806e080a421000208804001efd8004255fdac00a8375984001a0800407041fb0800a084ac7d000264802609b16d5000010802808081c70038a0800608020e700081c805c080387d0451b480402b4f7c008a466f380002082b05d00025c804008006a30035f480142c58a400c4,
  0x8000c708388c807e0387480036080260b00294c80264e31f000461fd5d40014080c9bf000db4809c2016440028095e2c002a08001b139f1208104052be800160801a6b00f504803c0800455008b14806205bf90000407e0a8001a0809faf0001f4804e0995080040086fb8007e080015100c7d487e01473e400060801b731772d0803ea515ac0030080109134916c801c0800edb001adc8002080c83f00179880180a5b48004610752c00ea08001f353611880aa080330700182c800608014d5001cb8800a9ae1d4001e08345770001c8808a080e80100084c800828189c00302ec4ec002e081acdd0001388024070cb0000e09b71400120802b97010c9080240803a79013868802e0800287a8b3c4800e1059b0000c08001072e7458801c080089f02370081220800493005e0c8018047dbc00b20807d7700052881a60832ae500064c81720800e9b0017b883da,
  0x80368f0116cc809608002e703a3f080dcbe1da80066a9fbfc01ac035e0406d60801279005d1880087b4e68001ea79d7400960800f07619e5080300af0300010080019108001c1012091003075a23000083710e00030019c000022043104003c07e65400440800d7905fd5c801e080025100f280800a2ec9bc00087546f40066220010010206dcdc000a777648002a080a3db00936c802a08043e100f75080960803b450394bc803c0804dc9001434800c081e72d0000fc8018080004f0800265048d75001408010fd110bcc801e0800745144c8080641000029a9ba3880200804219027d5880cc019c60030005de2005520f57a40004c101340006083480b000138804e2c324400506f9f74001608002a506c9c0800ec01b7c001e08072fd01b188806a080035501542c800608000ad021f48800c0800469152df0800c125328005450ba700006,
  0x80021d039fd4806404029c00ce0800199008b3080220c95c400080801e89006c5c802a080172320d4a881180804c730161888146080e4d300054481004b069c01700c3135100000482aa4692d800140417100024080490d0018388096076304003408010850e6bd4803e0801c3d003c68801e08001f701271c8024080bef9002044801c9362c40002399928000a0aab2c003002bf44003817290c00b40804d6500056c803a0d24f80078080033b00526881dcc176f005fe17e17c008a08017e100ff0080a23489fc001427681400343b139c000e5c14f0000c0802abb0010188004081012f00105080180312c0005c081b9c10004888078878d68005a0f47a40012083fc0000a080040f9d1f04801a05b3a8004c0800d130d25a080540800427004f0880260808dcb00fd7c8012080bd6b000848804601ad9c0018ceeee40008,
  0x7df10002008000ef011cf080be05f034004a0ab8c00186037054032a124f6002be125b2400646ed264000c082f87b0000848008a38fa4005a08013490cdb4081a21f160400ea08005f3008bf8801208013c3000b7c80020802f11093200805808019c7000a508018080018d5715608008024070003008001b100839080040800e35002dd880240b8920000e08234b300021480040800e9b392bd4800c080135703ca14807808001370a54ec80145ce43c005e3ea5100014080366d0006088028080f8d1005f588036034f8c02aec1f45000060800a574df77480824a1f00001e31f9d4071a10bbd0001808d5ac100006080300800191078000803e088766500010c804e082988003615e7040006074270001c080689f000288802c099babb000020800608017b913713480340810d11004e84801401c9e4000c0800c73002b1c803423781c0008,
  0x7f9d401e608015910a7c1084c808355e7000300806008059e301e3c08048b830b0003c0800e590038e8801e05e4c400b6080003b08000d3075131001e08000c508002e301a0d500461d581800420848a8100003c802624b2180066080006b080009d6ee205003c0800c2500977c80de083ff530000b88066080f74f000e5c8036084c9fd0001c0800408007eb0dc09880440d8d10000c080006108000c73fc279005a08016c30009d4800c08016ed00124c804c07f65c00a2080594b000ab08390033e10033008066290002d0803c0800239012a988020080d19900080880600f14f80064080611b001170800e0dcf9c000c0456d4005e0805efd002c408002080107b4423ac80580847683000114808608004490068008006b0ce0c001e0900c8000c0c0620001e080137b04ee6c810208016b50039a080481af9f0001c080181d02326880b4030630001e0802287006d44800c08008db01c944802c080146b31ba0c8022080118d005c408018,
  0x8339cb00060480280806317000f3c80300801edd08d0e4803e12a8e000120800f43001f9c80d608001c90c02d081680800481004440800c08088cf0008b8803c09b97000744dded8000aa9941c0062081f2e5000df08010080e0170063f080a4080411501a588802e08001f701ef9c80380906dc001e028280004017f4000044080041b08006550062c90024080049300eff080a208121f700178480b209bdb5f000018817615856403ea080001f4e0b18801c0800be9055110803808000830276e080220800283008904800ca70de40114036dbc00140821775000bcc8036082c0890006f88270080087101767881000802905006648809c081efcb0002d0800884fca0000408962c3000018801e08000e5010164805a341e6800127f6c8c000241e040006a0f669c003208182210007b8803401ffe000c008003fb004620800204ddf4001e020de000100c774000320484540040,
  0x1ef4400640de804002c0800191018464809003ad1400160800b2901dc108006080022d0466a48008058acc00280805d670003e4803c0869cf1000054802c1f0d6c002e7b5bf8003c080090700f8a08006080f421000ef480c608076f1001188801408054e90004a0801208008f5020d8c808a0800869004eb8805a0800e5700650c81260223e804fc08010851098f081ce080020b02970c80780871ebb0001a4802608020c50061d8807243328c000c09dc0400ee0809f2f0002408030081082f0050a0800e08001b102488c80be100000dcab528803c083550005a08057d1022f148008080067900a57c801c080010dab24e480fe2603c8003608001cd0b4aac802a080025f536b78801204a294000a0803f7901faa08060080877100b6a083d807f47002180889ad900004081d208d75c002c58ced40010079b6c00123e1000000c080037305bd88802c08004cd080067f005e310036371384000c,
  0x8241e10000f08048082411b0000c0808a0800bb906cf0c800c0f1794003208097cd001d30801601c68c004e0cfa68004e080025108d2ac806225a3f800540444a0000a08af2400440529cc003a0801421003f9081bc0e81880060440748007a04ea84001608092d70111a880b60800977004d8c802e2ccc7001020800ed50102548200168ba402ec08000d308000ef702085005a0790200002120f34001e04fe2000120812cf700059c800601bc700060156c1000220802f45000b94809608002dd008a00801e01d9dc001a0800d21036dd0806c94cd780004080118106399080b40800c6100fdf8803c0813e370017d0803283f354001608038350027c0801a151b3401020810c4f005558802e0802dc500357c811608002b320c6808076244b5400fe0250480448027588021e2e23ac006c080009560b4f4805808001610155348074,
  0x81663700011480060805d41010590803203b63c00ca02d1f80282080768b00023480120a01d00020081723d0008b0805a080079f0a5bbc801c080074500339c80260580e8012c162920043008006d3060480806203fe6c0058080974300534c80023bfa8800288096e800cc08001eb02aa208090080003b0800161353d01001a08476f9000044801015c1ec002c01d764001e061b580024092810001e0803139059ca480521b879000020211b4002e027ab000840802acd0ad298806c0803059006810800e080d5f500012480be08438e30000a8810a080003d048044821608003590f3038819808000c706bcf882b80201680022080279b03741c8042043a10007808010fd099180803208008cb0d4494800a4a2758007e0801c2b00231c802c080064d0c9a1c80160807151003b88801225e654002cbe640c00a61341c000ce1b7d8c003cbd20b4002e,
  0xe607c000205fb1800340445500092080010f0853dc80e80800ceb05150480ea080010708001b101603900140e2340001808069430060508010080112d2009d080446370580060030f38001008032d104b40880623c6b5c00d024ab6c01c252332002be08014cb01e15c8138721c8c000803150400a2080252703a2e080240802f2900336880120801ae304129c80d88dbc84006c0802fb30018bc802e22b3f0000e03790c001cac506c002016639400060807a6500071080840801db70009888022080a931004a648026268b28002a095d8d300001c8060080002908001a31bd56500160800d690a789880d2202f2c000802d15400ea0b2730000408020b90020288020080f2f9002288804e0806c19004bc4800c15280400040805d4f008a248014b3b71400fa08000bf013f50805a02a8940054080e3c50053f4800e0808885000718807e08063e900466c8010,
  0x1f5d400060801229454fa08004082249b0000a88002085aeb1000244800a08026b30198c0801e08001010a17fc8062080011b00d04080540bf72802b8081da8f00045881a84399f80006026d0c00140802b970b074480480292fc003632ced8004c08002c5198570810408001d301ad38808208053ef006edc8494080163904b3f4806608005992240b0801e79a7f4000a17f9400006080006d2486dc80540800e2f001f44808c084c387000044804208003b32666f0803a59787c00500800eb100576480040803ad502886c80067adf18003c46deb00180077250020a0807e9b00057c800803ba1c005a08116f300185880460802eb10262d48038422234000408002811ae11c806e080857b0017f883940801c450009f080920853dc10000ec806c62f24c000601b5d800240d1da0013008001e70ff8408066080181d0ac3148030098543500000c801a0802141001f60800610e9ec001c,
  0xa212c400ee0806ceb00094880b0080831b005858804c080058f02b8608146080375d02704c80820801877041550803e0800ceb0f7934804207e5f0001008121af000150803c0c379801943154100042b913f400302c99d4000a08010e7001998803e080043f01b7e48096217d50007c03ff18002cd0dce0013c3dc2a801f40800a93017f808070a640a001620800f3106528c803222c498007c29fe80007408bbc3900009882566a0f14004e10d1f000120800833cdde7480aa08012cd007fd8800c0422c0003c0a9e980034253620000208006b9037894808a0803c290023a8801008002cf0098b880380cc868004e080632f008b94802a099d48004004a118001a083876d00040480940800067195f548102591bb8023401da0002e256556c004408010a3011abc804802806c006608001f3194c788022080039704dd848014,
  0x80af5700350c8064448af4000c1cc6140012083832d0001688030066c18003c0801d23003f00800208014cb04220c800c67757c00580a6914005a080013901608080620801b3b01109c82bc0800337012b1c80aa08018eb228fb0801e7bb80c00044322640092080021d01d78880160805b2b006c0c8002a1b25800120806db100ab04805808010f33e960480b602c3a8001e046654000c2cc974000a094cb00008080010712b7e0801c01fae8000208009ad07a33c8012080d37b0064c0801602bd040062067cd00016080026b01cb9c80d40800ed500855482f408002773aef148022080009d025a10801203933c003253f04800400802287000a38801202328c0012080064104fb00803e25fab4009c2bb5d40142249e88019a08006170b908c82d408012af000d74806c0803e41001a34801e08a5f1d0000188066080e753003b7c804a16eb380042,
  0x8051710047dc80481c3bfc0074080357d00599c801c03d1c4002a080051b0280508014289808002a7c79440012025f3000e40bbda800d854f69802700800a7b2107e885280800c256c120880cc08054fd002f90800c08111eb00038880044fc0b0003e13c1e400703171b4003008034970408e4801e08015cd0133088014080480b030d90801c08023e3000fd8801a086e9ff000034802235d120007a08020510174bc807007304400241d5be4005a08002e302a0f08006080045500c47480240802be701a52c804aa1ac88000a0800fa70018fc8006080002f5fa9d880188af2b8004201ba440014080090503f6c480462ade60003c0801459063b28800c01d91000a80801d63007440802a08030a90007ec802609a7e000d008009c7001800805a080043f0091ec80840801a2f1b9fcc82ca080156700c9308230322cd0005e0800a9f001cbc804202a570001a,
  0x80c6a10003fc800c080021d009c84806e080032b2673d080300834b91000550801601aba4005c0802c7700677c801c03c80400e4080aceb00209483900801e3d002bbc816e045f90003e080544100f62c801c080160700a23c808c080ac4f00019480181afb54001608014cb017298800e0810a410002ec800688dc0000180ac27000520804e1900b52c806608103490012608014028b58000c2da5200006022fc4003a080048107e0608002080070917e1848066080704f01159080880800067061740802a080044300b964815e08012b3165cb0800c1cdf08001c08000b53f58e084fe08a2685000024846a080d78300337080402c8fb0001a02104c000a0801139001ed8800202e5f400041aced40030080100301c5e4803203a328000c0f0b20001c5da51800965b7604006208005810b1f088012026bdc00160801ab100c4688002080b25b001b7480c00557240058,
  0x805b3d000af8801a08024cd00bd1c806c527b7c0016105930001e02463c00301a370c005a091c200420080078b0d0620800e08000a7373f6c803020d49c004827d45c005208010930c015080a8080a00d0022e083e008001c10160a0801c0824ff10000a8801a4607cc002208000710bfeb08014081695b000148803a0800f0d002e2c800e62ef48003008019b50f0128801621fd740062085558008aba9334009a05e9e000140803e6300045881180800a9f063be880080800f4f003b7881660c3ec4022408003c700b56c80ae01f0d80082080002914808c819a2e1d7000a8080011b080015100eb0100280801e8902c010807215fffc005a17ca4800f00540a800380800a8501470880040800e71013140806201da64000a01ff38000c316470003808ff2000120f6214010e77b5e0011e03c36c003c0645fc02f4,
  0x673d4c0020a506c400281196dc001208024df087bb88048082102b000198800608018d701ed7480362d52b000aa08046c90010248058081bad3000b04809e080fcb5002750800a080b69b0012cc81ee0800713289de08094080321700241880140807f630009b08016080064100318c802015f3ac006013d51c03a6028308010a0809d1500017c807671b5a8001848b53800600801b3700c3a880729081cc0062413fc0003ac3714c00900803e3300087c806e0805003005810800a08106450034d4800206ea88006c03fb20002850ee30005c5e2548009c08034a502c1a080ac0804b0b037998801208005ad0ddcac80f20800b47005bc0811408003a93b6c18805e080529300474c8026932150015c0c9fe8008e083aa870003fc8026060bf003760800b7b08b97481460800ed51d6cf880940aa670005c026098001c080134900b820801408010f14c0e388028,
  0x67944400d20820dbf000e4880540802bcd002380801e080038ba095bc80100d2444000603fca80068080118d0a9d4884d808a8d61000018837a09201ff00001c80280803341001e6c802c08004931d60bc801c03f444004a08040f90096b0805a08003f5005d1c800424b484004803ef1c000e08002770161f8804003ece8006847aae8006cd3e0a0001619124400140c7dd40016c674a000260801b55127a8480660803209010e688024080006508003470871410082080856f00279c80860807c1b00f310802e080d21100846c80320800515047950800a080011908e1ac8030080170f00147c806808006f70073ac80de0199d0012601b424010808006fd002a8c8034439764008c0801f9711c914868421f75400120802867002be8800c311030001c0806d7b00ceb880540806511008730807e0eaeac001208045f50143d0800608008bd00849c800e08008bf14a71880700801b7f0e1438801e,
  0x81d75f000888813208ed1a900003c8102080048b006b70817408019a30797e881040803feb00082080160319bc05b2080032b0d7cd080c8081737d000140807008023dd001620806e0814b400280800d5531323c80020801591021310801c0811507002e08803e9e40040004113a540020080276b0017d4800c0cf91c000a08005290050e880560830d400ba080535d0003388030080010101715880642a1ec0000208004bd00346480040807ded00077480eac44a60003008016b5137400800c03271800060802239012d44805a07f2a803c60387b4006208021950070b882e6040cd400120800f2522fa28803c0802c2f000f9080b0080b49500773080f408075d10012a880200c6418001c717ed0001a0bcb3c0052080008304f308801409f97000047a7f78009217b18c002a0346100010080043f08004cd005011000e080089b003f8c80100801bd703e994804808670c700003c80bc,
  0x80445300350880341b2850008a080005903068482900800419025eac820a0b420801fe09158c001c0800aa90023f48054047a6c000c09aecc002408003a1036f9c800e08335e100079080101295d0001853448000300901e000500801fe7004b808006080079f00ce44801008001b1080046300eb2d004a08004091c5ec0808e0800dc90024cc800cac280400da08004c70047688016080d8cd000624820a0fe2f8002c08005f347804080100482a000360b8e6c0018080cbd50006e48002807f8000a8038c9001ea0c113403f80808ed30038bc81f00800c5b0105e48036080006508000c70fcd21000e08087dd005144800c085b0b500004c801e08011630409d080281000049d01160804e08000bf02ef44804408000490e149c8018036a3c00420800371773198802a0d17d40016085ed770001988008080ab0500032880587046580078096ac8003001f908000c080002b0e9ca08054,
  0x84bc2900008080ee01b26400e65884b800ac080005308002b3033a8100080804177004a9081180801231012cc080f2236fe403240841501000074807048a9a4003c080021dcc1cbc80120802ce305d648800208018c701447480280801697026a84808c4d3c44006608029a10017e0803408012df03b59880500803e65000a888022097b97b000024800c74cfac00120813cdf0006a88024080051534bc30814606287c02e8081ee95000584807223521000460d01f40054080094d001dac80200800851c8ad04800a0202c8001a099a1f7000014802808006c5003a5c807203b7600116195cec00580800aed01613480f2080b9dd00016082d00802a6b002e00801c081b89f0019c8800822c5e8002e0ef0f40012080a35100091880a80800f4f0bd0d880260dc2a400527b7fc8002c16bd60001c09f6d8001e08036af04c68c801e08075fb003c3080481a9e20003257c5e40012,
  0x89bf8d0000188116b5511c01a408003b90d1d4480acabfbc4024e0802b4f053720804c100010f0396a8805608f464008a0895d29000068839601e1f4002a103e080052080079d01af94802c272aac00523c5208000c0807bef000570800844188000585341b000184cfda00030080298f000b408018080011b7282508036080161912063c80740805d67006484800408040db00177c806008003cb0c4f5c8168080041b18275480c80879e430000d480400800bdd009d14819a0201a000f4082ef970002b8802608001e708004270253b500667afde0006c0801afb0015688052080045501fb9c84020665a000fcc85578007808041b7002148802c0b1e6000300d6f40001208014590690dc800410a604001408021a1126274804008005db00c294800683bfe00026086db1300014c80480807879000994804006b99400020800c613ca2808036080775d001f84801e080148d0010d8812c,
  0x8001a300a550801c02d94800020801d21036fec800a08052ab00096080180801cb5043e308008035360008e34e09c002402bd7c0030137484000e1a624000e43dc6d8003c274700002a0808db500c34c804e089990b0000508048080bcd5006980802e02882400020800fad04556080700810c0001208285c5000294807808005cf07c254821008010f1169254857008003df2d62ac80480a0d7c002a080007107d23880120801073004e9c80620d0ca0005403aee80006030e440046080038f0050a0804e080109d001f74801e0801a11031878803861d428005806c498003c1c1c7000500cc310003c080123703d358802e080229f005cf4800e0800fa300c2e080241b90f80016431304006e3971f0000a080001308001af2740d5000c08082bd0002c4806208004c10d53e0802a08007bb258ee480160802309004aa0800e08004e100b4c4800668af280058,
  0x80011b01a3dc80020801ef700fa10800436a4b800180801675001cf8805c0519800076080017f18f2ac80ba0233a0002408047c30224b88068d30a7800ae1079fc009c5bba34016803af2400ae08001f300d6e8808a61759c02160275f80114080150503dae0806401a1a8006c08003979551408038b89270002808000e508002f9010f81005a0800fb30eee3c804208001b76e3e08800c08086b3007ef080f60a112401740805179010eb4831e080286707b3608018021f90002608004eb006a048052ac860000080801a2f172ff08004d6abf8002c08121b700017080be081b0dd00018c8002080afab0002308064081a1d30006188086adb00c001006e58c000e08008f9050e00800401cb48007e02094c0062441ed8002aa6943c001e3134380078ab7cd8012c5bb7a004e6b0f3a40358080303b0151a480060800c6d514fc88014,
  0x3e6c5c001660baa80014080b587000140800c080264b002ca8805a08003590e472481a208001b10e3a3080f80805cdd002fc0809a0800c9d051abc843a080006158913881020800d4f005d948016371e08001e080029500761480360e2140000c0227b800120389ac005608013f90028a8801004fe480014255c10001c029bc800206b7e9800480805d65001828800a080014b4e2d5480b60805449003b48802e0d2f3c0050080103d076174803a03fe2800540808b5d0064b08062048f440280080003d03f69c82120802ae300e3f8804662fe4400809c48ec000c3a74c4004e08023dd006cf8807882fe5800a00800089072bb88002080082900224c80040802a73014d9c801e637a10001408011e700e8e8801849fce8000a0801ca50507fc8018080010d08001a301374d0192041bb002a808002cf01b2c080240800dd50036388016460fec001a08016a9076ce88112,
  0x8012cd0035a0800608006fd08009070021e500b45a771c00b008082090009c4801c08071830087e480f012e8a4004254e3d00024062fe803a4080019105dbe0806a0668ac002c162dc4000a080855d0003608006102ce4007e01ea680074328930000a41940c00321cbf3800cc8137a0002403d6a8002a0586e4042026cc0c002208b98000300929a0000c08000615465b8803e10862c000a080016f85f158800e01befc00de35336000040c238800ea0821c0b0000fc81da0365d002dc08017950e84288018a9b018006e08000e30882c4802e0801db3000bd08014ab3a28000608002f91317448012046928002a237184003401c62c003808020e70e98dc8006020fe0000a0800ac100338480c608000e31cddc08042083fdb50000cc8090038e7402d847e6f400544499740018,
  0x160c580280088e4690000a8808408000531338c080900802a13000ea0805008022a300160080ca080064d00a62c8062550ef800480481e80048080252703d1788048080617900227880b801f278000c0ae3300018d152c0005408003ad0215888194080017b077a50811e08006c50208a48192080267b087c30806e08003970053fc801601a6b8004e6fed84000e0890caf000070806003e8f0004e0804e1900296c80427f1ab0005e0fe52c005608b501900003882e204ea3c019c0800d0389958c802408000590bc55c8012080429700d9e0800c08013570bf298801414f6e0001e0802e1f00283c805808021a1009084801411a5fc00160800a812e626080f2d9bf1401b0a8ac1c03fc2d68d4002e080066509d4b88066080139d0022a4804e08002f500b2208080082ee850000e0802a0802605102a34800401f4940006c4024800320803ba7003494803601cd380004,
  0x845e4000a0809c110083408020080668b004f00802a0c5194003aa792080044080094325cc9080a008016ed00825080f00ba0900086081dcb70000a480420800269434900801208124cf0001ac84d8080292100525c8090080509f01b7d480140808ac1003fbc801208003b3105f40802a080031d49139c8010d8e87400560800137016820804008083cb0028e080680800cb33fe57080463d6a0400800baf0400220800b6f0229808074023b18028c078480003808283450000d080d808063d90009e080be0810a0f0001ec8090072b3400181c31340008082575300035c800c62e00c0028080017f013bfc808c3177c400125e9de0027487b898004808017b90124f880bc05f77000900843fa500031080fa4bdf4400740c4e49b000004802424d96c001e3655f00040091010d000030805a0800ef940146c80248400b400b4083d0c00380921e23000014802a,
  0x8059bd02d6e0800c03528800461bba6c001205548800d2080047f0f407480ae1c396800360801df50028748090080a9430004448030080017f18da1c80de6d4190024c080caed00061880180800683008a78803002b6080012236f7c00084af6cc0016080036d00c648803c080049300ba9080080300e0000a0806f17003b04800e41e73000ac0802b4f0068b8800e66b384005e08e8c00006080bfcf000f9c80d408008690f7c4c80120276e800247a43e0003a0800cc7011e74858201d508001408016eb008e00802412a2980016072024001e080f067003cf080120383f4007410451c00060c16d80030080018500f188801e494f8c002812746400fc0aaab4004e08000c59b2c98803e0800089027ac4801e6800002ceffa4c02a17d49c000c9ece3c00fa0800301080038b00a9e1004a080085139436c82c201e6a8001a,
  0x80078b006cc08044085f60f000038805e080069d01734c813e08001150d7280804408013d5046f48809608004c7108e9c805408008050051ec80960dc778016e81e1f400909ea1540088080277f05655c80060bd8a0005008002ab68d7c0809c86fb780018523448002808002090731e88006036eac00541974fc00424b9c900036080d0130027548062158b60028605becc00ec080642b02333c801808000df010b7c8022042708000c080504702aff081500800029080015b389af1007208004a90e4234807408002bd00d08480280c42840014080580d000b54800c0803c110437bc801c08001250f67d4807208160330009a880240d8f90002c08008150bfff8806a0804633013efc801207f50000020800067080038f02a97d001808077ef0005ec801e08cdb0b00007080100802ccb07071080547e5718000e082737300097c80ba024aa80510080024b024d8880280800191051e288008080800b002df8800c,
  0x8007eb0867f0801e05daec008c2e765c000a0802231000cd88036080033b0abe04800caa1c0c000c082d5290000e4806c40ec3c0020436094001006e094000c080008301c854807208095090001988062080145900a8ec80d00ff3fc023a02a8a000864ef5ec043603f498008a0805921023e74800c0801ff3179a0c803c0800301804f9c804408026cb0fe704803015b05c00060e47d0002201bc6c007e0801115079a10802608419400100801d950354cc801401ff9c00340801a5106f8c4801208003f5008a30806e02f8e4002a08001b700d84080a2080352d008a4480604930240034418d04002608023d50e2718804808217450012e88040218028004405981000120800e4b001cfc802a5fea7800dc080006d03f3c08038a5395000960804801006ed4805a1322f00016080093501e30c808a0828ec500039081da08003a163cdbc831e,
  0x8007f741424080082fa1d000244fe41800d8080095f003098809a0801ddb02151c8018080a0fd00044480360814c590001c8803e080043f0690348046a3dee00026801c34003a0800d2b0718e08032083c9fd0000dc80a80800557110ec480fc02f92c009a08010af1479c0818c080011b1bac38802a38b884000208001fd0f4670803c080457700159880ee08021950008f482f0256634016c076e54015803295c017228509000128250b4000e080020905405080300e8090001c4c44d8001e060e64005a08003a984dcf880620488e4000c08003a1039d648022080bb9700982880562c2324001c0868deb0001ec809c457e9c008c080158300bc7480e406f85c003a0f21480014404390040e08004554d0ec4800c06877c000408329e300009c80ec080026909347c802a080159b180fc880280800949001f38804804b2e800362fa7a40006,
  0x8002871729408024a98518003c0865f57000080801608123bf0016bc800208732250000d0801e817fe400b2060bd000d25fef74007a0840d6b0000b8804c08001f3011280805ca994a80004080023943cbc0802608002c501eacc802e081b4d90000d88074080065500539080460800043049cec806802b594001608000b5080025115ac99000e03155c0018ce531c007008110d7002094802c08003b9004864831c046e9c0048717e04015c4664dc01d0080a8550004548006080023906a978801c0800935012e408056080009507f37c801803250c0054081a597000094800ad3fa8800060806d310013d4803e0a69a0009008013270693808030080049d6c00a08100080064900bca0802c0800427066c688006080f563000acc800cc776bc00040800ddb1de5cc81200800115802c2c805a05bfc8013e0800a4910fbe485e4090df950000348010282b1c001aba1490002202eb540006,
  0xb35dc000a0800ce3029fa080502893c0004808008290043d080580808db5001980800e08433fd00005c801602bc68006001b91800cc0800c5b134e20806c1f0fc8003c0801c3d0086d0829a0806e1500027c845808079570036ec807803a2dc012608009fd00ba10801ea784bc00280800dbd00dcec80380801d5d11e4b4800408013810012e4802c19af2c0022084887b000270803008146e90004b08002080007f04dcbc803a080010101a56880c208027b30032548010080169f253bcc803e0802851000838808e080d6d9004a7c806e080badd002860804c17e698000247b40c00242d6f44007c08000bf26ab948020081cbc700019c801c083880700036c808a080013d05a70880d20211ec0198080193300d65c80200585340118080a82b000ce4804a0826315000e20800a080008b08000e57c7b15017a080fdf300010882b808040a3000d3882960800115080016100cd3d00ca53bc0800060263ac000c0f3c3c0002,
  0x8017a5007b98801c080038b4b1440803c083bf0f00019880920bf274d00000480a808011d70029848030adaaac001608024fb001e1881e20802627001894814e084549f0000a881ee3b1ddc028008ac0f90000548186096c00000c275a48001e1e1cbc001e080003b1106d08026045244003c0d33cc001208001c100b10880280801c731b3bb880620abdb400360802ff9024688803a0dbe34010e02f418000c08002ef071460801a081b947000404801e024c50000a0801091007a64800e9abec0000a0797040026082f0590006e08096080048b05dfac818a08016e122116080180f4b30002c15ca2800240811aaf0000d0843e08009d90c457481fe3bcb8801c886cd38000c08008e10e2b7080c00800a21002e10801008009710020d08084080a81d0010f8803210634c000a08000ad0231f0802a0b1edc0006028d70003603dca4001204dbe00056,
  0xa0dee8004e08008ef49572480641c5f24006e0801e17000ae8804c08056230011a0803206568400220803533002ef8802033816800240800043048df080365f6bfc009c08002334430cc810605148000f8826c700126b44154009a080044f05e11081dc0900280060082d55d000b6882aa1329cc0044080098905e2048012022e28001806189800c40472e0006e0c680c00100406bc003608000a308002c501a179003c098400006603e97c005c080425b00115c8016813870003008096d100a770801a08009a902a1cc805e080119b4365008138081412900057080f8080d5ef00382080be0805bf10019ec810a08011470b5a5082bc0800af304bc1880387d03c800106a420801e8080046901c658802e0803e810079ec8036097230005c1245080004080025f08003cb00bbb1005a02de9400268b8b500058080006d08001d316bc0100c8080152500bef0803c,
  0x40a94000c957b1c001e05aa500098145a20008e080089b00e01c805a064a10023a08203570003b4800e01a4800036916d2c004201d050016812a04000240716f8006c0c4be001ec074b18003a080143b01115480300807b01000d5c803610ca5800180803f3d05dcd880360817a1f0003248012080107b2389f881ce08011470dbe0480de4fb57000c80800257020320801008003d100a140802608194990002d480520beb90005a550adc01e80af8bc00340809043002c4c800e1601780054178f60000c3609e8000cd15690003401a2f800120b93940344027b2c02a00801e07005dac8298d2f24c001208013d533322880240800425433e00803e080f79f005474801c0abba7b00000c801e08000e306d5f080320800e3500fb44801e0800e2f021550804208c39a300004c801cae8a840020080016708001750175f5001e,
  0x77820003008008cb004f8080742aa9880022084bffd00009c800602080800540388e00006080065b0114e480565e7bb8000a14591400180a425e500000c800c0807c49001c5c81100c5cd400120805f9900066880040800ef9002040805002f02000043d3248002a0804c010021fc8032080005908000890c4ae1007801c7f000e43e084803ee08012bf0309fc81e80808b0d000254821c080de290012a480a88c837c0022080064d028bf08054051858001e080017f0800239048dd500020800bdd008278803408eb7db00006080660843fc007e080023b08004b10128b9000e0872f95000034805e08000ef01f5c0801471dc88005a0800a85007acc800a7467f000060801fe7016704801ac96e900034080103943a1a880080805435000578805285737c00a808185cb002454804e081d33b000678803ec9271400e808000351be33480f80800251080061f0093bd018608039cd00a64080641f44d8008a,
  0x8786f5000034805e23f8c8004808a6ae3000018802c080025708004090170b1000a080227f00066c800c04c98c00141da59c003612b17000d808006fd046b40826451c428034e032c0c004c55eda400bc0aa614004e08000f1080028308e491000a08009c7081eac803cb6d924001e7f6548007808000e90223f88054080063d016650801890b3a000060533ac007402434c004008008292c3fdc80060801fd305c760800c080751f000378805a084491b00050480380846c91000254807e080078d006b9881443d92a001fe081c04900011c801e0802e3901feb8800497ab2000140ba9f8001c0835e750003c0800c081698d0000a8806c080077901fb30801e08038cf0068c4803601fa880090080007f079728803c02ab100036080263b00087c80486f8bec00540800c1100180c8006442ce0014a089eb4b000084802c0c8a1c00d654c7c80030080090501e3488144,
  0x8019db02a4548004c193d400446a706c006a0de9000290080052f2b2b20818c080048b0800551003369000a20ed4c0002080684d005cb08430080158301aa308036080397900048c801e080653f0003188018096a86f000018800808003d1061418801e080031d0d4fe48016083671f000300806c08067e5000258826602c0440010086775900003c800e04f52000606df0600012080142f077e3c804c0801d7d0021e4803805a7e4012c080064102911c803a0802f750004c880cc3a08f0004808000618310c0801808006b904ee108104080348100b758805e0801ead002d9c80bc192fbc000a0800a632709c0809e052034002801c7ac0548080377f03532c80ee0807ebb000228800c080014b933c3080266207f400360801271000f38808e08190d300108c8024136cbc000208005290073d080480806949002b00805a7e6374002208003b302ed2880d22b187400381582fc002e5e2a680062,
  0x80035f0476e88036081058f000aa4800608120770006c0800cab9618001244d24c00e00813e010007648196080058f11ae8880ce081058300055c803a080485b0014b8800859f3a800a0080078d0053e881b20a399c009c080dfc30060a481da01f078015c01a0f000126f07340022080aa570004c8800604a13c0018069edc00540801d990055bc801408022db05135c800a08001c90150a880ba09e88c005a0800fbb12a380803808001370361f080d6080051710d1fc80184a760c002a0800a13003de08170080b61b005b0081626135bc00c40403d400060803fd302b3f881aa08001394d736c817c28b7ac0016080169300a4708044155f68001c080055d010e308024080164f023808803217f2c4009a769470000608066970074348030248cc400a8be878c00620804879000e9080a201d25400546808ac000604a0d80016080a79300057c8044,
  0x1dd5400080802a1d00779c80480823e0900052c811e080006d02f43083121721ac001a08008bf006338804e62b0f4003408023c90624e480205276a402820519b0021c08001bb011068808a0801d530c1a2c8024314ef4000aa635480048080079d0a5f78801e0fd1c40032027f38001c0615c00006297f3c00a407bea40064080496302705480ec0803b2d003e7480043d299c002469269400240801c4b000bf48044052f54000c9172240012081237f001a308004080025108002ef03a1290008061e6807321d5244003a08002393658808018080080f002130800e04e5cc0022080e8eb002730801208028bb036aec809e78d4b000240e55280018080050300b0f880040802b31002910802601de84005208022850362a080800800061080014b067161000c273c98009408000b501446080a808006fd60417080840e07180014040e200094,
  0x8016150031888054080108500e9e081200413e0025602f364007208003e56acb3080f60845f1300012c801808027190cd37483840f948c0038080083f04345480122e8b3800cc0800a49011e00804c0802a830079988096ab0ad400c0085216f00029480860febd000060819df3000154800a0a5690004408017cb009de8800a029ae40014080611b000a94801e2b69d000900819f5b001d30806a08086cf002ff480020960c8003003fed8000c08001a51cfca0801614c2bc01b003f81c011c51cf0404f25ca18800cc08122b30000e080100800fb3026f408012080a10b00057c804e15540000180231300032bfed6c0010080058f002d3c80180800e5900129c826c025574000608063b30006b880460806427005dfc801e81e430001408029a70060b880120800f4300473c806a0270f0001408003ad2930c880c4083145d0005a080187b9f900012,
  0x8bc21f000028800a444d14012003ad4c00f20806fd7000730802a0800f9511cef4860c080204702347480640801229000ce4804aa14a18000a0801f3904b2dc80604be4fc005c0f158c00522577480018210dc8006608008052e5cfc806608009f700e850801a2bf514005a080076d00f32880840a92e0000ac7590c0030080a3e700096c80aa08017e10325a8805a46ea04002408006490317fc803a02a1c8002a080919900435c80e40f8424000608105bb004a40802a0b3664003c081a4dd0016bc833c08000e301026c80c00802ff500ea9c80c201d2d80126080fd670001948004410394058e080795700f6788012080048105367c8014080038b006974803005a9ec000c31abcc0012a38860000a6dc0a400080801d6900146c803408002238a726c800e126c08002201ba7400540cfeac001a0808acb0115d8801633cda40032,
  0x8153fd00325c8006294e2000420801741015284801e0f136000042be408001a08234430000dc80180801e6d00119c806408000830fb10c816e08000df08000fb01db510030080b40b00543080326682c400180801c8d09a8348012a2ef68003a088a3d3000024800c08089b300099c80800809bb10002a4803611e300001008005a70f65a08020080661d007c60805a080103f00319c800c080a5fb002194802e123858004208004bd2150f4802608261cd00044880480849a87000058818c080009d08000b314d701001220934400f6080010703a0d08178080007f021c00830e2b4464011807062c0050080c1db00401c802807c734003208051b9012d6080e2085134002c08005a703d88c802e08009d901f698800c548df0000e10ec1400e24a5830005c080013d01dae8801001eb580020063e48007c082ce00036118404001e0800df315ba18805c0800d2d002f8080301902a0000c,
  0x99608400020800049ba14e08018131470002e08000df02718c8338082d2400060808c5d008a9880301dab18000c218360001e08005c902191c801e82e80800760803d4300093c8042967308001a08001cf027d6c807250b06000420800b472bbd1c80a2082aaab000338810e0814cff0006ac801e0800107080021d0cbbc100109694e00042bbc014005418d2cc002049db940052082d22f00009080c85b828000880813c9900123080c008064a30064508086080148d0074bc813c08016b5001be4805035ce4c002208003590179e8802c1d0db00006052c3c0004080658d00357c80020804553001d3880700804d650013f8801e03683403120800d1f0038e880360ed26403b40b17ec0002080001f07820080a80334f00054066208003a6fa29c00960806ee9004398800208001990dd7ec80821c0ce000740803d03000898805e08024cd004b9c8068,
  0x85152900007880140806a6900ad2080040383e8005a024f6c008a15345003c80801cf30ee34081200800d4f08ab80800a0815fcb00195c801a08000710b58588028080202901f12880060b1fe4007a037c4800103b6ce8008608064db005f248024297a940010a3b234000808005cb00dfe4812a080a80b002c1080720803e05000f9c8018080037103f42c82dc0800095080013d024c8500120800557280b00800208058ab0143d4803c080775f002abc800a080016102fa3080200403f00034480d98008008001df00be18803a080067f022d9481160820293000b9884380800fa10048c88066056be400185cc56c00464010700078081b919000240810206f38400ba12a8a8005c316eb0003408291d9000138829a22ed4400020809df100a370806612e2cc001e01a788002808001bb011208803c083a3730002a0800ccc04380038a25a0801cc080811900ca80804e,
  0x356784004208020c500070880486e49d8000c069ab0002c0805297001ca8809a08015c100efdc8132080153d00a5c08020080073700de80801e081506500044c800a080ca7f000690807208010e7000f0c800e6cd250000404dfe8005c08002571a61b08072080115f00734c814e08006f72d2c708138772380018e083525100005c8070080b5c004a08000b5080011b5485710006080059500b4a480180801a8909a58c80040804d8100255c806608006d30161a0805a080036d0131c481760813ddd0002c083f6230a74005aa95e60001008210670001808014020ba8000a08061b5006d44802a080007107aa30801208052db005d54801408000fb23e46c801608010c1000e88801468b4b000040801c3d0015a8803608033250036fc802c0801d390064f483d208598790000a080780800c4102bd90800a08035ef001a0480120f7458007829fe0800060807ba1000da4800608374f50000f080a20bde9400060802a6b02fca0800c,
  0x8003d701b6d8802a1cc2e4003008005ab03f684800c0813f2b0000b4802a080c1ff0001c8805c08001cf115e108054080010f03d7f882aa4f5894006218a450003c080597500425880180800f170145b8801c08001df0800295042db100020802b4b03c91c800a1174f80006080044900d7ac800c01df4c0032080010100df7080780803c8900140080eeaa2164010a0802a8b002ff080d82b5520006c6b9c6801863061cc002208004930467e8805a08011e710fee48032080051170e0a0804e080025700a8ac804608bfe1f000078804815b3e8005a07ebc40006080043f0783a88096674b440140047b2404f208001370442b8800a08001cf088b9c8038080003d08001391060e50058db58140002080033b0b0fe08004bce6f800784c29780056687d24001c08000b30e643c8020400c5400700806d0f01db2c801e01b2b80012080bc030005dc801208012b9001da0803c074b380006,
  0x39cc9c01b208029ed0037a880701093c8010408014d500bd20801e2c3dd400100800035080031313b4ed00140800a610497b480300c4bea900000480843946e4013e01ad680036080808f000db4810c08001376598d4806669bd48039034c4b800360800161080017b00e70d0042081bfe5000888801809577800021ae0dc001e083fc2f000118803601d75c0006220150002811ce20006608016cf0036fc805c9688dc0072080006b02a218806a080024108002c50488350324093da1d00002480200807be9001d248174058574002a080574702b5e0805a024cec00220801f1b009528801a080cc2b00191c801e27b408002e0800a7b0155f4800c3c755400202bb634006008000fb080021d018b8d000a0800f072b04d080860808a490050bc80400800b99004c74807a0808771002e908058080006b100980800e08003d701624483ac06b7e4029008000bf17478480660365600052080239500644480ba,
  0xdc08c0002a06579c002a0804f4900817880541728f00014d817480034083d5d90001e0800809ba1f90000108006052f9c002e0815d130007f880200806e45016b38805a25496c00100800a750038c4800c098f94004a08012df014d8880120955dc003c02827c002a0f3c0800240800d8d11585080480800fbb0048e080240801381000f88800c080028311378080726a118c0012023b78000cbc18e0007e08004b10035d4803c080082105c1348066080582d0147a0805a36e914001c080365900632480a4673fdc00100801c1300227481ca4b6ff80438263a08019602df9c0032080569b0003c8801c08000ad0408008060026c4000540800f5942cf788006c190a4002008001cf080032b037d0d00660800a5714a080800c05b528002803de48001a080df690033048016080cdc100019880380c684800060804a890158b4802e08005ad004ce0817a,
  0x854c4100003c800c081449100077480442bb754003601c54000061875f4001c13fddc003c08004cf08005a7008d0d004a080315d005b7080280832b390000608044077948002a0808e6300043c84440210940004080e8ed00078c8006035e38004e08010bb0012b480c608003b31cbd808078081d8130000f0803e08000ef0353bc800c01adbc0060020e5400585c6a54001e09d230002c0800b11006b988016080c6dd0068ac8030082fb1f00084c804e0801933007cb0809812d2e00058180000d8bdc1080440800f7f0064d88006080004911969c80280993805000024805a05a5e800380800257014b18805e2b92e400300a407c00060e8d4000720800d0f06b4b480f809b64cf0000148078080139d24e99c8106080e84f0002108714b588280132080079d013ac48020d3498c002a063b90003014563000060801df9000e5c8006080384b0050a8804213d38c000a,
  0x3dadb4002c124f3c018a01d0e80030c21ac800200801af304ce08801c080002b3ec1008036b44554000e08000b5080033b0266a900840c9950017a080bfad0002ec807e1c438001184080f00042080048b004344806c0a8d38300000c803c08060ad00251480480802b6f00830480b6050080025608074e7002db48276080006108001f303694901520801993000e5480040259bc001417765c0034081116700033c800808001b103cea4803401d6c400c603634800200e5288006c1ea0d00016140b5c004a0801115002a50801842f260001c08a4c3f000078805c085d431000070800c0802a1d08cb4880ba6ad7a4001828f64c001c03818400b408006071e02ac811a080091d01062081b8080eb3f002150815c12b63802b8080cc8b00495882140abea00030080c96b006600807208007eb002fac807e0b62e00020082344d000aa0800408001d302caa88006,
  0x80094d337ec0801a08323330001e48072080025f040a088046350634004401cda4002860b3dc001408002f902849c800a473bc8000c080035b0173d0809c09633cd000018801e080039700429c804a206d380016686664000e08065ff001520807e704c6c01360802027007d588314045e500010b62f50003603d65c00300800827016044805c03d2a402da080b14d003cd8802a080da0f000804817a031ad00024130c9800203be1d80018080341900654880600b240800280801c2d1803a8802008656f5000038800a08005f3539a2480500804207000a7c80429cd550002a0802f2700fadc801808004270061cc803c080025f01177c801e080993d00198880069d574c005808000b308000df1a57f5002ca5301400e2080060d004fe0821e0857e710002bc8046080103907a6e8816a080160701b6a4804e076b8800900802db301820880180a5117f000008802e05ac54003c,
  0x6569600006100008301b46c80400800f1705c61c80060800b2915fb288048081f66d0000788008b3946800100b90580012080214100ce1c805a3ebd7000200be1f00006030994005e08f619f0000488024439c2000aec709440012208b60007427d408005a073de400e208066010036c080260800293110b4c833a08002e300e70083743f0ec80010080103d1bf678808608002bd7c576c80304dea54008e025f500026080aa570001cc80584d6acc000e08016451909e8800a7ebd6c00d2080003d08000a30413a10008ad9f30008218000071fb0e48044106dd400520b63a000d2080011b269544807a0829a010001a880b2080f47500021c817610c148020808ec680018080501b000948802a0804c0f0010a4800808077f90008cc80e808024f7000c6c802033695c0024158e7c006a08a000d0000188050389b8802f4080655f0004608070,
  0x80202d095268803608049730012b4806201a58800340813c0f001470809e08016eb02f02c803408000a3cd41cc80080800a2122372c8042024bc800540800481d76c30802a18bf54005a4a2438004e06a5c400b435ca4c002e08001f701324880b6080187d07abfc800c0806421000efc806c97d07403b4026a6400c4080cf7d0023ac810842e64c00381c9f7c005408008711e7b74801009b041900000c823408203e7000144815608035bd003de0802c0869e11000058801c080161b002250805a54834c00321dcdb8003a1ad7a4002608000651586a8810e08003b30e8d2c8024083806f0001dc800604ae48000a08001b1c9d5248032080f7d30001908096080013303b344803c160abc000a0e8d28004a84332c004e036578011e0dd97c022a358bb800e208007cd05f7fc807a3ef26003ea0800d8100589c8120080376105e04c800a08000e59248e8814c,
  0x72fc84004a0515300016080015b00d3a4801e02ee780008215e280046c6969c000e09a6635000010801c02a2880086080016f02486c8028bd4e9c002408000bf05f94c831a0807bb30018e08022080fb0f000fe482fa08000c708001fd166099023a08008f505f0dc80186fc06c0008081d75f00013c805a0806d2b01a8008006cf715c00603fc76400045efa94005c08011630018c4800c0846d7100034480100800a6107e99c801e08000c10800241046e01015e080006d0359d48034054a7400bc1573b40072080abaf0006808190080033b714360810a36b1140054080069d1cb64c8010310b0c00420b460000720875a750000cc800e08002cf0e2d00804e08012d1015874801872bb8400be0800af300c0d880500559a8011e0803071028794828a202948019e82d6d4004008018f51b11f4800c0800053080024107aae5013e0805c0b0005e880180687a80024080197903d800800c,
  0x82b5d0004e083d7e700021c80cc0820e55000504800614a8700036081ef170000cc802623fd08002a33472400a8080669b0006ec81c04d475c004a028ea0009a083165700006c83600803daf01fe0c8008088c0c000abdc5b800180403c8004409359000060806e8100281c802a091a50007853aac0003402d7c8016a080033d006e54801c080009708001eb0268ed001208001010163c8804432f720008408005ab009998814808004cf006408800e080acf9001454800608946190000208018080136711203080ac085b0430001388006080327b01386c80500448540004080f7f1000c9c801ea8cdc800140800a61021f408018080055d00341082be12693404441b9bfc00ba14fae8000c6000002b015c6c02808046d5001770803208000a708000ad2cad1d00160813987002fa0801a0222d4002e2999700024080018576ba38800c085308f0000908056080446f0173fc8010,
  0x2359800380802629000b68800427bd00003c08008f9002538802c08011ab001610804c127b48015008062a5000ca8831e3effc4000e04b4a000dc08181970013088056114c2c0010436ddc0038080006d05747c800a080ed1f000348803c01d2e000680800f7f098a508102080050b02797481421df32800f61ba04400140b3ca40028080026b008ebc802a269c70001a08038c5000404801006c81c00440833bb10007048010080bee7008a2480ba1a5b600056129f9400220807beb000270801e08006413c51e48038080189d09ee6c801830ca0c016c559d04026c3c5fe401aa080811d0005908022030c6c01040802ba900569c81c808078ad003d948010448194000208003470b62708016081de7900015c8006080012511d348800e21a7840042613618003a153dec0020584c7400780227cc0160c6acec01c2,
  0x80299b006714822a08068ed00027880881394e8002a081b14500099c8014334654002a01b428003003ce3800340801e9502abd08002081c8af000ae4805e03bdf000206a9870003408004e1070518818210b3bc00a210000354f6f00813003f12000ba0819a47000b7c802c148ce400040817e310017c480200801d891969dc801e46b3b00072baaa4400040800815002394801a20a79000c4080008381d5a88008a77fe800fcb6b8e000962a040400fa050280031a0800511b6d13c814e0806f53009b70805a02c19c000c5495ac00080800d7906a9ac800a08a8de10000c080060818efb001b9c8068bfc4c4000a0f7d100090080071f0041d0806e4a0aac004204d9f002f40800f4f05c43882200ad7a8000608066eb0007ec801801ad6c000215f068001e0a0dd91000014800c08188b90011d4800a0235800084,
  0x88e6c700007880025c10a4000a0800a9f01c2308014688a9800940800ed10f1fe080720800fef009ec4801a58b9e80022019c8c0032271220005a59d424007808173d700182c801c1621bc00920574a00142060f54037a080f0f7000118835a1be44400be080189d0112c880720800427c391a480500803463000fec801e0800959010858806667c9e400640802987000b9480060802bf3063c188014025d5000480801ec50294e0803008006490d5700803402bde8004ec4a9dc000c4b3a8c009c080060d0068048014080e6cb0001848028026a24006854b66c00be0800e6b00e5c880061edbcc000288ac480046037e9c001e1b4d10000c094f4b3000018801e7809e4002a08045ad02fb388030321cd800a2ac34940036c69a38005a021bf400360f05e800c005689800120c846c02f4,
  0x8286c0006080003b08000a70f6091008c6dd1980070079b78029a58053c002a09d35000023b8ec40084080045d6517ac80a60801c27018948806e34a2c4000c08041ef001da480460800eed051168804801b3a8010a08104210000dc80fa080228701be40800e080027700cb5482a4080000d14e3448098bd38d400160803533072180800e04d8fc0078053e04002a036e2001d408071f50043e8802e080170f00207c801e445c20000e19883c00f6080120d001e0880be1c167c006e080075103008080400800199080026501620100840d56d8003c0d1880005c0804541010418801c080377f0368d08072080b6ed00180c801e08d43b30000308072080202700795c820016a22402560800ffd005ca0814c080010f05a6b880460800b1b8afda4800e534ce0006a2954640012044178007801e4c80014080112705dcd0804208008ad019a44805a080e1350039988088,
  0x802363001ddc801a075a280006080108501c6dc801801d4040126083e4a1000070800c08021dd004348804006a8180006084fb4300027c80920db4480018481eb8002e08121e100012c8002080004f0800233046a99009608002770065fc817a080acab0001b8814208119a500399c8104080f7bd0002cc800a0801fe10507788038092a0800f628106c01c0080031d6c036c809c0804723006c6c8048a2411c0002081f16f000530800c08001910309e880b2080006b08005bf04353d00060803d9d00e9b88098250eb8000c0800853007340802823bd700026080013d0191a481b608004ff004b0881ae0800b6503756c805640739000c40800989001c98800c06267000240841dad000048805c303ef000367447f40180080100300f5a480ba0800fd900545080b201c68c00d4083b47d0000ec807208d5e9f00004081ae083786700015c806e01eaa8000c0865da70000508078080266f01dd80800a08008dd0022ec8018,
  0x19ba8000603f3cc00c6082b6f3000090802a08035c30122dc803608007cf359bb08012080011bb201948032c55b280034080eaad000480801801dc1000240800cb9010c688006080151101110c803c0800269080029300a80d002a02c2b0006c080e6f30008e8802a583bb4002a08093f70026d080ea083a7ab00045c80480801ac90026ac80180800119013aac805a08050450002e880260807993005734803401d214002c0800dff096074800cc72d9c0022daa6000024080157f0038b88030080422904b498802408003355c9cd08012045cfc009e1452d000b20a999db00000c8140a346a400340803f6500657c801809cca9500000c80260217180052080033b00453c800612f8b800180835df70000d8800808010390b0368803a22b21c00b4668a3c011a05b27800ba5826e402a008008051bd62c82340451ec0074080927d00aa8c80840814cc900061c800a08000c5085338801e,
  0x80005302b214801e08001f306d9488018080676f00cad880104c01580086235f9c00226c0f780060081be7b0007688080082fbd5000058802e081f7bf000f0c80540b4354013e0800a13165eb880cc08032cb003a508170c4fdf002a47683180264024cc00008080495500f350802802ece00066080010701cdf480bc053294007032517c004a0807a4b000c98804e082d6290004ac803a74dd0800800805d1701a8288006255af400183e7334000c0800ae73b4b9c80220804739002b8080900800067049ce080560217ac00300534ac005a0846a0004c08005953f3e8880024f3a44016025566c01dc0801e0b001744803c089d5c06b48e87b4003008017b30010ac802e1d427000560a5b84000408004634180148006065df0000e0809b8d0027d4800c2d373c003a069378001e047ebc003605b9e0000c,
  0x47df800580800a9700bd78805c929fe000d80842aa50000508072080069d012b84800abf356800c6080023b0694a480c66d6320002a080092b4f64dc802608a700000a1a0b44008c080540d000dfc828213fbd000ee0800c953073d480260b5c20900000881da1e6cdc01960801bf701c12880f60801f9900444c80540808edb00363c8006141168001440a50000100fdb60000e4883b4002e0800049080007177b669004808009230023b88060082448100022880563c10240042080026b01fa6880ea02beac007e04ebd8003068c2d8002e081b67900084c82de1127200348cf4ed001b00809c350012708040039e70003608001391e3cfc811a08140110000f0801844a120001e47f4fc001808737c3000024800c8cdf0c00260b7df000520800d2100846c800e08001b108001b700a431003a08070cf002b8c806e1000011080009718c081000a081237f0006e48044,
  0x1e9c00042080006d02e9748002081d479000118801808093dd00c088804234c4fc009608002773d164880e8cf637801b6080fc73001f2c80e40800593007f5c84340807603000694810c19ed5c01dc080031d004a8c8010080296505003480260389b00016080187f134f7c8014058de400820800727018f18803c08410810004e0805a447f9c001a08000a308c9d8801e01ac8400122076e8000c13d08000a0aaa3c0002008011ef0bd70080420801eef0025c480e8280d340048080d6e100240c80420809caf000288800236ef5c0016d281a8006e16564c01e6083d921000040820e08116b900044481145adaac02e208000ad0727c881ce734394003ca37244002008008e100938c802eae7578002c3d5790000a1035540050136934002408009e300bdac804012306c006208009c701d65080180298c0001c0814aef000a388020,
  0x2c85c001258ebe800440800cfb0061f08034080fb470052f880320a7e7c00340a4379900000c809c0b0b1400242fcc4c006e08036af007640801022e660004a40ff34002406ad24010c32bf4401be080067f04351085c83e2f20000608010af098a6c800e080028110d9a8807c08000a7150300800608370f30005f4800808013f900b174806a080cfcd001050801a7c3514003a0812e39000378801a0686fc0034359c4c007216a4a800300909e1700004880620800049080004f06034d005a080268f045b50806654682400ee0802a6b011e688032080033b0425a480a22d2fc003b4080052f04887880d613791c00360be2c000cc5c2ff800020800eb765905c807e025c8801f808b7d80010080001f8b639880b4080006508000d30629d1002aa60e240014786db400166bba28004a080026ba27dec806a0803f3705d12080120e26d4001e,
  0xa4c124000c06a6d400d2060fd8004e25ebc400240e74d4007a084c10017a29076400100802a1d000e94803c080146b03ceac80140e39840076080010f474ab0800c08001f7026f2880386e8fe8000a184df4004a154120010c08011830de0788308538a980208027ac8010e087820f000024800e03637000280800e270c3660803e080364f00118c801808023a706037c8024082366f0000bc8078080585b017794801e08028490005c0801c0eb428001a081c0370006bc804037d43c00120800517a91af08072080061f1696ec80540800293071c34819210000250e2680802c3c1ac800100fbec8002c3fb5d00060082690002a01fb7401c2091918028008018c1001f3882f0080430f0087588022205b6c000213993000041dde58004a08021fb0009f4801e080015b0133e8802e37a12400a4081dce100061c807c,
  0x3bfa1400300802bcd0010948382080035f04e8b880620800eed5003a4802e080011904a388800e080e831000c14804805b2d4001209a77800640802f6f00e2b080e61de79c0028165e640002078050008a082aa6f0006348010065d3c001404813c001004446c005c089d031000044800c0337f4009c080296f002cec84d80800e59345a44801205236800480800199020c888036081eeb10001d4805a09fa0801dc08001cf023d70801c08198910006788014080014b00ff7080420831ead0001c4801209507800c008016cf004ec880ba5fddf4012408039cd0069548012080023b01d4488014081d159000aa08016080988300b88c80140803d1b002654803c081cc3300182c81480aedbc015808072110117ac835a456b60000c0d9178002e0b7ffc002a070ed8001a08047b100055480100d9b5400d2080025f006a208062080137b080ec481c80822a890005cc8004,
  0x5ecbc00a808002dd02718c800e080011b00e450807835b0a00028080015b4867b0800808000a7023800804c070cc8000e26d0c40030080c6b300026c800a082f563000168806c85ce0000b408006070101e8818c0804859000d80801a11d974004808005d56c8fe4803a080016f32188880140800713018920802a30bfa40580080138b0b8e8481b0036aa4006201ff180072081be65000184800629c278000c08000a303e860802a0800ad900166480c60a6b40001c0225d8001eb3e944000208344350000688064080a475000180800811b7f0000c0e8ee8002e01cfa40020af1e3c001608000e942813080380803cc7000e20800c0812fd70020f880540800f951eae20800408006a30974e8800c1359c0000808003f1003d70802801aca0003815f7900024100002b91b928800c04aff000c60801ad7002314801c276c0c00aa080635f00be888006,
  0x414e140054129154001208326210001b8802a4b5a7c00600903ff9000034802a0afa0000be08546cb00012c806c077904009001ad3c00da1001080172080229f0007bc80680800f31000fec8064019ee4000e022840007008006a108c82080a49b684804cc04ae80002467444800860285bc003c080e9a100041c8052081325b001b90800608496f300003c805a08001a506699080080805689006640802a0801d6300c36480120800773b3385880040800b6f199d40801a080b91b00730c80640800cc73754d4805a983b50000608005270058a4800e11711801000902a8b000018808a080c03b008394802605750800220803e410090e4801e08001c908003d100a12900ae07c7c4000e5d5bf00016030b94008604575800fc080017f6c836083e208010f1003b04812c08003f586127c81d001b15400ba084d6090003d080120800abd11dca48006080065b25d3008022,
  0x81e923000884805a0c2f3800181025a800244c0a9000040818073001fc8801a30ac6400cc0803259000eb480300cc334001c05114400480800fa75b029c800c071c7c00603b63ac001408020ff0226648148080fd2b001cec811a080001d08003d7234c91048808054d102440080e405193800240802203001a50810244a3bc0010221cdc001a080085f41f858804e0801d7d00d3b4804608016db00759080c00804a0f000c90801830aec0002408087cb002f8880067341b4004e5bd8b0002a08003b9007f44800208d208000c0a1020000a080d18100054c809008240bf00027c8164082c9fb00023c8004240594000e29f6c0002e0a4168500000c80ae399048002a080e68f00027c804207e270012c0363a8032a05f67c00c80aa44c00220804289000750800605094c003e082f19500009880640802f57000de0801e080e61d0000fc8038,
  0x11be84001e032d18001a081174f0002ec80b808013f9002d9c806801bbe4007e0800de51bd1c88124122fa00360080157f173ee0801e080a85f0002dc800e08005ab033f58800c7679b00082cca3bc002a947928000808002a503db588004080010d080015d1824c100260cd45c005808009890199ec8062082ca53000200801604ead4011c080015b00dfe48220080444502b434800619bc9000240800049082848803e0454b402560800067323160802a22c1c400020621e80024080890b00d0c08004080107308c3b8801a0800b2d8d59b4801208a4daf0000208048896c5001920800a63b7ce8c808e338730022a0801bef004124805e0803209001b008030080017508003d102742100140800fbb007af8801e08012470151e480580800e9b6527c481642e30e4009a093781b00003082180809c670036e0804c080026b0122288072080031d12f2048012080bb27000240802615d024001c353c040020,
  0x821073000ee8806208001af008c44804808cfd3d00001c8030062bcc026e08acb8b00001880c69efa5400c81073740010063e04001808113b70002648020021b140004080003b13c53c801e098ef33000018802c73a30000420216d400240549a400403749dc004808000bf0f0744809e08618a30001e8804008012df00b118819a03637c055c1e2c7c00263cc9b0003a082bcc005054ff74009a0800d8d06a5d880061baf44004a0800a67112be88024080000b08000ef694601006602916400760802527028ed8804a16922c001c0862fe100005480120c208800f0089ef1500007880900800a13002da880320804d2700ecd4806c08001b70800223025d9d0030080236304784c802a08082bd000238802e080069d03312c803c01ad84001a07c9a0012c0801c09000f58806a0800eb90589bc808a1000089055b6080420281c401225f0e7801de0827c4100048c8024,
  0x8001cd00c27c80380803f7d000a24801e0c1c600118ce4cf001f8080383300084081be081779500031483a607072800c0080368f0005b8807401be90003610000254fb544800a0800d8500db30816808001c901314080320803235000644804c9148bc00300800469012c5480026adba00034083d57f0000a880b60800b89006fac8006275600003008113dd002660801e08047a500f0f4804208003c7233920803a08132e9000f548012080028d72d87880860809f9500199c801008f8ffb00003c8332083d08019c08002a108c280818e6e353c00482b10ec00168ce608000208000e5285164808808000a705ae4c81e208025930032b0806a0eb59c00420800b9304129880500858b41000098807c03ed6000540808e79000dc8802608016552419548066082234f0000e080300812e6b00014080342093b80008080002f2b9198801662eac400320800a3d035578801c1b7380004417b9b80010,
  0x800d130d8840800c080078b0123a8806c08003d1040b9080480802abb0bd6c080540993780036b10edc005a01efa8000814480800223a3d7c001a080052701b8f08040080102b03c930807e2c80bc00080307c4002201a2e00044080004305d908803401a0d0008403ee38003c09ec70001a0b020c007c080e29d0002ac803208004c1224860800a2fde94004e080009d03cbd080aa106eec00a20c75e800400802b330022c88048080024b1d3148805408051490049e0807847241000a8080302903cea080c00800445d7e860800603c03c000c0801241021a2c802658c4b000ea60686c038e08004430a4700808608016f7000b8c80c008c92401c00a1179b00000c801a180000bd306408024080332f002a5880ac083075b000060801e08005951e02f4803008008ad0281f4805c229024004222ff5800280c5ce8002a0800e950fb61c800c,
  0x126fb0000408004b100835880365d5b140018080244d02a4ec805606d4000010087a20000e308594003408003df00e0c48054d517c4003871df2c002a0800b11011330806402d378040e5b0be4023a0a0fc8000208001cd080025700d7e5002808002cf01f8fc803e0805e75001918805e080262700df148162080d4e7006288801408fa17b000020803a1cec24001204516800023b589400120800fe901b02080185c393000245769e8000601d4dc002408002e73c1d9c80040806b4100cccc80a4080642b0018648022080847700450080080800565009fb0806605e75c00a61af62800020800a7501d77c80ea0806b9f003100800608000a708002230a7f450118146d240030209e44017c080009d02d93480fc0802fdd000dac8084088e97f00005c8096080018502a34080100804cf300ada085cc804c28001602217c0012901e18001a0801c33036ae48022,
  0x518b403227578a8010808078dd0002288194491500000a696a8c002a0809397000438802608008410493e4800cc7d33c00480c005c0024080067f0024ec805a0a35f0d000008800ccaeef0008e6306240122080283d029c9082260868def0001448044080136d0366148052496f68006018862800140ffa90000c14f70800044a0f7000080800065080018d2d2f2100c4080669500028880680fe75800764c935c00e008014a100ad14806a08005d1007c38806ea5904c004804b9a4001608009c70428d080d2c55734005a08084ef014fb8801a0652fc003c080099b00265c849c0800a6f012534801810000292571cc80a4080017f0c0a0c80408fea7c00aa080062316584880a82d1928016614a15c001808075eb0097748008537604001808018eb005324804c080001f08005110808a500480800a9304281c8050131a7400c40801aad03210c803e,
  0x243a0004c080481901b828803608150fd000da480740893b400180202f40024547dec000a3389e8006e080026b017494806408001f700713480c00858b4009601c51803ea0801499002ba4801208002390bd4e0800808002a105f9b080301eab50000c085cfc5000028801c180000b6da16080a250fba4007801a1e4005403a6a40446080cf19000928800c0906a000360b186c002408056f300157c801608007cd11b14080082dbb3000405a81f000140a43e3500000880780dfb9800180800c0b006e18803c072190000c29bd780046064dac000e08025cf01bfb0804e080033d23089481360807885001ae8801255bb1c00260619a8007e0816f6f00021480040801b65008a9c802c09e8e40058080006b03da7c81027b271800f2410e2400223d2600002cd60fb8002208002d7147c0c804e08000c708002331585390026,
  0x80045d00e8508108069d8000240855a8003620874c003e080101f0124d082500800cf17672b0819a0800a8b054c64806a474e5800480216d80014080275300f910800403e748002408048f70448e0802c080f227005998806a080102b039ef480120807901000330802a21da7c005c0209b401c208063e900e5408210080a4c30046a0801e03bb3c007c04088400060b2f20004e08007cf003a74800eb901f8003408008f906b040805a080036d00d86c805608010874362a080720c0974014a114bc800420802b5506313c800408048ef00df44803008061cd0059dc805002c99c04841bc3fc00b0745d44012a0801697173520812808001cf01c1f0821c08010a5006238805a080074f0247dc804202b3a00028ca77f000060800c0700b3c4809891a29c00420800a756c7cf0802e0814111001764801a080009508003b9098e410064080094300bce8800c080d2a70013208020,
  0x1470f000120807877003c9c802a01db6800180812acd0026b880063d1c1c0024080121f003624805a05ab400008247c30004608010c9033e7c802c722704006405b17c0042095a00002008003f1054740806408002a1436728800c01d520000608001f700b2ec8048080006702925c809e0db938009a080280708b134806001db740054080a8d700c09c801e08020e30058b08066088a94000e5c5cb80016222a2c00120804ac300d21880c008239800020be73c00a209893000ee0806a6700165c821008003b903573c807a08002ef014fc080602cf780001e08108df000c4c805208048b90196e08048080e3c900045080c8080085d01438082041dedc801ce080887b0096dc809a0807e6700d4b8816408008ef0240e08066028ed40048b6b274004044282400060800035080004f9934090026069cac006a072198000c080f7ff0003c08018,
  0x803983006318800671796c00080801b5507b9648076729fc0000c07bb580006033d5c001e0801a6b00c660802008445c90000a0803c73f7f8001c081d65d000ab0805c5b5ba80084081653d0001d0806a080022d10eaec83c2080ef4d0020a880160b1cb400845a83ac004a0800ae749ad10809c0eaef802860803a2705e9d480082f0cfc00ca0809f2f000258805ac2c5a400b61b1c18002e08000df04a6c480f2070aa8000c0786d000124dd6a4001608003b900afe0803c5997a8001a08014cb008ecc80be0e5728001e0845a430001ec81080803c6b002244802a08018d7005598800e080023b0aa6bc803408009fd04194c80f808007f7041c7480de08001fd046e38822802565802e2080005308002870370dd003c08200830005b480220800925750078813208000c719ad0c803c0800097080032904815d0036086b5eb00003080a8080079d799f808006a51c2c002c080051500abbc8016,
  0x80236b0018008024280c98001417879000340808f1d00aed88044080f0a3001960802a08023270010f480fcc7d3e40012063fb0005e142efc00500804be50002fc8150039e2c00e804ef3c0008080a47500105480402d1c8c0086080179f19332882fa08028810058ac804608039cd001158801213776c00060800139080063d017e390054080094f446f7080560d05ec004ec2162800f60802a250010c482f434364c0058b6c0dc0066a35648004aa4921c0010994f2c008a0808bdb0002708014bdea68000a17df840116022ad8000a05f76c00263564b8002e254394000e092cf0009a0803581058d1c801e08004fd006f6080420386dc00144222c40034080024108e044800203399802dc1b0fb000360807cd50018f480a003227400480f74040054020e14003c080cd510004d48036,
  0x808d230001b08038082d15d000aa0805a080076d07a8dc8072080005316e87881960e17bc000276a1f800460513840012936048001409164000de080a3b7000a248034333edc01ee071cc00414077a08008413c7f0002208baac00c2088448004827b768006004ddc80004080066519d970805408009ef050aa88024031c800006855444011a01d64000a85de2b000360800c73002b448006080771b0008e880a80801feb082218801e0801bd1126e04803e79a9f0006415d6c8003208003011b3014818408583150002ac808c149c0c002e080305b008a7880060a18ec002608130690037708060080174100395080a60817ce700029480540836f3700014480120dcf0800020803d3701357c801c027dd4001a0235480016087267100003c80ea06b5c8047c080380b02fff0805802e680000e0800ffb000fd480b2,
  0x925eaf00000c806008006cd0a6aac8018019b6c004e080031d5235008044080059f0cc188800c9777a0007c080007103dae8801a0800c2f02446481720802911005cd081ca3b5444010823e99400640802d890011ac809c0806251000444803608002a10066c08038bb15d00010080017b320b508054080024b04d268802c20261000160802029000ffc80c808000ef05da54803c02a07c03c48f42ac005c0805aa90118dc800423febc001a080074f01d600801215355c009a08539800a244508c000e084173b000058800a66a10400600841a2b0004bc8038083f965000104812008018490b3d4c80ca08436490002d082b41362e8001e05b424011e08016690a0fb080061a2f8c003808009e30200e480120807c7300961080220800e8f04067480a8223bfc00140925bd9000014806408002b39deaa48030081150700033c800c345f6c001408001cf080045d02b8a5003a0204a80024,
  0x24dfb00050c1cff0004608004ff04644c8008904b8c00420800175080030500e7b100820801051018ffc8038518204000a080013d00f0788018084dd590001088008749678003a33831c003c025404005a05c6e8000c08090df001dd0800608034910531fc803815a7cc001032a8ac00180802c69002eec81fa030c50023801da00000eab9b0c004c0825001000324824613f74001b6b981340036033bb801f20d2dd40026081631f0000f8800c0222e0000c080c27b00630880580336a80080080028d08003a9007b69003667ca2c003c187fdc000a080011b08001e707c6210050080fd0d0004c0808e01cb0c007209e940012e08001f702edec800a0800a67004650802a132b34016408008a502b09480c4065dfc007403b114004e0801ead000748807e09c65c01c2036c98022608078070002dc802c082bed300005c807c,
  0x800ad93608ac804208000b3315df8800227ee0400a2602e90014e30720c065004e1fc002408005c9002bac80844ba66c000a08cf7fd000030800c9063d800862f389c0016080025f006ea080083d2230005499fc3800060805a850004e4801009c54c002c08003c70040cc80360800d13098d688034040b30001208017950029ac807e080771d000930805008016970113b0801022a310002405089800140809f23000500800c939bc8011a2737e4014a0287200094061fc80006169f5c0006026d6000c26737bc000a0802113001698800617ddbc001e5d990000180e76f0000627d23c0026b5b3f8004808016930ed7e8809a01cdac001a08001c919738080e4036a48062a080796900247c802208005093ddbe080420800eed0156e48066080099b05619080020803d3300e7ac8006080044f1d45c08028,
  0x8025d903a77080120803497001224800201ef3800880800aa90a4ad8806c08018ad241500802008002cf00c94080220809b8d00221480083a435c01fe080052903b350805810374000120804a5d0006e4801a0802f830006388022082e1bf0000848006080d50b0002e880541506f000060800641030f548036093b28002a01c9bc0036026718001203f21c01fa03e7a000160b5eb4009e080227500218880100343980014080f8b70057708006080177b1b4f54801c0801867040bfc806002e5e400e60800e3b01fca080ee03b96404b840d9cc00300801a69002144801608627a300007880120800359222ccc800c080050901e30c80c2579868021a816a5c0038b6383c00640d2f0c00561e2090003c1b1288001c0d9d40001e6daa5400240809941006894800c086de3700003c80080800a8500815c80363d53980094080008308001cd021c010072,
  0x5b13c80094080013908001911724a1002a0819f390004ec8098464744013205baf80268083ab7d000198804e0803f910065ac803808009e33fce0c800c0800a49006d4c804e028a4800040802033001ce080d408017e1000b78803a0803091005a8481ca962d5000f460ab1800361bfffc0002080127d0509d88078080303700fed8803c038d1000dc0800bc302c178803014d618016808003fd013f0883ae0440ac01089ffe7c0024080a2af00bf048044042e9c00040746c40012080782b0014a08030083c400014372cb8001e07604c002479d84c002408c16b1000014800c8827cc0024080538f0006dc800c09b155b00001480ac6603240020080123100e554841402a43c0046080033b01f3988054132c60000256014c00ba3d09780198674a68028e080e8ed0011b4802808007cd013aac8006223740000c080007f13012880cc,
  0x26a4c001e08006df0035d8804608013f30040bc802a08022850027d880980e30c8003a0834af5000744808c08008bd00364c817a080019903b188808e897114000c5546ac00080c407c0016080673700fdc8801e03f7740030080059f00be14800262c518003c9a3ed0001e0b653c002808003d108003e500587501280800ce3021db481720dbd50003c07d1d8011a080025901f824821e081b20f0002d880d03b4b88013a08001eb02a874807e252718002208004bd00447c804a0801b590151c080100800c4148e8e0802c0b5775b00000880160804a450017ac805472a314000608013ed0035e880aa4698bc006c1479d4009a2706a8008a082d4550001a480146847dc001679aee00030d9b8400032080373f00871480726c1558008208003f506209481d60826fb9000ce8835808006f10084a88002080116309bdf4802808005e717e7f480480197c40056,
  0xbee778005803d1580012099dec0068126ff400160802c41042138802c080305b004ee0801e0802ee7001c6480401df2ec00300803ea10031748030080006b08000c1046ac5001e02797800ec08067df00c4d0801208007c303b314803c080ac370055548046408b28004e01ab4400d4080009d08000ef085ec5010208005db0091a0841e33af8c0030085228f0002048002081f9fd000200805a1771b403dc222534001a081048900112080244c29e800460b2cbc003001f2b4004e02841000300305d0001a07d0cc000408005030036e480b6d34de8000a0800407a50e4c806208026c30ccc70801801ad80008e1d00f400085f08dc00166b5488004413f960026e839cf4000826f66c001008000250c7e3c816851455400660800eef012408801801f7b800620806cb3001444809c024e440286080e035006e40800e,
  0x80189b01abf4801c080894d00035480300800ad90ac4f48002080ff8500355080640802c8100172880620956c2300001480e81340c40014084d3cb0000ac804c036444001a09acc95000020804cb890980152080a53b001ce4818a080038b004e90800608000ad024ccc8006085e78000e080277f00103480700804c55040c2c80d218b6b801ac040940020808008712e3d7081d0080585d001ed0801c257ad8000e080460304a624803a02d0480008125ea8002813b618008001e2d8009c2beb50016808209ff000e20800a8b07c4007408009f50bfd4c812601a0d8007e08287b30000dc803401cc2c000852cf9c001cb892540072031c3800204daa1800223da93400c80826c810006d480700800fd1044124809643717801400a8778046808029e300068880783141980016084947700003c808408395e300006c811a08009850174c080bc,
  0x8005fb002928804e0800167814b9c8252027ac80054031b30004a080040901747480060310d0002a08000e308001b701688d002a080352d00407880280803eb90401b8810a230e1c00fa0800647024b70800c0802d1f004038807a080b6a50001ac80820800b9b0428a08020452b6000ae08041f30059a4802a08011270d471080840801e71141f08801e080152b045db4801208020ed0033b8804008004cd550f9882160802a8304cecc803e080001f0d7d20816c0802b4b04ab98814010000433a9298820204f19400180808ce90007ec803e081dbbb00060880d6b5635c0104080276d0005cc807006a554006e2a1d68002a0ac8340064080096b0bfcf480140802903006314800a0d41f000b41b34c800ba08ba7c0050080199900190c805a08017e9003860801608016cf05d9e480de08046c7000408803004972801f40809e3b001810814405118800be0818e5900167481fa54657800120804b7700559c8024,
  0x2a1a840028037104006202d4b800180a21d770000088042a3561c0174080102100b1bc834c0b03f400b00800fa100a4248016080033b03e118804202528400de01a748000e08002330fe23c80e20246a800e0a80b08002e020f9401b008006c503bb5c8002425f380112032ebc007a08007610eeb1080403103b0002c4d601800880802f57002dd88080087c8e3000068831235612c019601a688006c0800d8b35d5a08008050c30001e080520901c5348016082332d0003d8803c0abe10001246eccc001408438e30001f48012080aeb900058080100801afb004fe08056081c06f00008c81a208002a5009cf0802c084458d000038811808001a5093498815e3a7b24007608057a90102c0800c08104cb001d288014080531d007600802e0ff8c4031219db80001e01bbdc007207f0e000205a29e0001208094630048f48022,
  0x806b59001908808c080150b0180e08024080023900a8988034080aec5000270814004f9900118080188f09f780807a3815d4004e02a950006c080aa81001928838e020184001808005657d04b4801e0535500006080009d0800115694a4d00e6069028002a0803bff0067dc81720b8f8000983b0b30001e08168f1000d4c802402bfac003c08005950030ac804603ce88002c0800f4f03bc50801802834000402052c0013e0806df701566c820a0800713018ff081a011683000100c9c30001408028d50102b88046072b4c00085170e4006cb88f44005224e2b0002a27302400565ce45000480800b930cce00806a025c8c00780822f490000e480423d2ac80036081d8bd000174809804405c005808052c300a1c4818c01d964006e04d228003c0801c55001f00801c09a592700001880080235780004344610001a,
  0x4d8dc012a01b9c000e01a0000001e9a672c00b2080033512c1e0819a07268c004608033c100b2208020b0b2a0002e029334006e097c1800f6166f9400400639b400544a544c008a0801639000f008186080151704ef84808425098c00a201f5480026080061101828480282ecd94006e0b759000420f58e40006092c9a300002080c4083051500061881f402e1300012080b0e10006bc800a1ae8a8002c080003d08002dd05ab210048aa57f0000aa8510c006e0802e2d03dba0850e0803a6d00366c80180d1a6c003808001cd220e2c802a0a9ab0006c08002a500cab8802a4e5f5c004e01cdf800a608000df0d689c803c080092b002c948032aa7c20000a06d23c000608000e3011d0080f0080976f001c208030080801d000840805c080b2690002f8815c08025ab0ee6f080be080413302397c815608012fd0018d88018,
  0x5a578003a080534b0103a4800e0801dc5112658800c080c3c70019c08072151f0400ac7fd60400e437eb04002029b10c011a09fa309000008804e0800175d7a71c818008001a5080097700901d01c8089273d000064827a0807d090169f881a0080283d01dd58800a08013c30398dc80440800ab50120a48022080403f0520c880740802ea304a7a08040148ce0000c080010120ed5880625cdc64000a79e150004e080096b0044ac800c0806949000f9c8014080d09f0002cc801e030d580094080157d2d35708090029bb0003c08015bb0498a8803003ec58004203656400021303d0026208005a7002bd4802008008c30385e4812a08000e52412d880b4032cd0016a42f634006691e4900004045a9800140801bd90030a08042080230b000c4c80f408007ed0328a480fe08cedd9000058803c080a0bd0032808010080062f03c7e080600801a210039608014112328008808010fd026a4880aa,
  0x25a14000608005f31f05e0803a0d7b4400d208040db000408801417ab200016080074500873c802a08001394160a0801208027190100a480c60c36f0015808011d725a600800a13134c000208feb8006403e5200062080067900b22481060802d9d037fb0803882a960003a02bc5c00149283fc008208023e3008dc080500810ec50015a0800a14589c009208023d5001088806a04590c0008065a4c001e080064701ead8800c0801d8702e9f080122bb3ec007c0801381003054815c02187c00ea0800aa902eb4885940800a3100312080240817d730001c8804208001f31958048050022f9400223fc27001921aab9400481db1ac00260262f0003c080201d02e01880180809ab70008a8801c08053ab00063080260803e2f00814c8018b02f2400246db49c00122f48f8002a0689fc006c031474002208012410019388008,
  0x8b6840400080076d03fd74800e0cd798003c737aa000a05970600020080092b0020608042080026508004fd013d6d0046080279502a990805a28e45c008608132e90006508024080dfd5005a2880540809ce300e1208018080cb53003e90800a0819b3d000954803c080239501341c800c50c01c0036080353b000ae08014080027797fe38801c8a108000380803e8100df3080180800515003860803c9bd808004e06ab1c004067d1b4002c0bb6c40082080041910cf50826c0805dc100e88880fc0317e0000c0800d1f002ee882080dd08800f0080dde700055880420805261002a3c802a080033b08004a90092410032080025f82931c81900807703000ec4815e4d6200006687febc0052ca0b30000e4946bc004019d1cc00140803a1f003dfc800c08427bd000364800a0b75a0005602bffc002208005991867b08080080fc41000dd0800c403bb800be0804ac3038a6c8578,
  0x84085b0002a8801c08000a3080015d0af2f10002364994001e08142270018b0801612e244000c1c9d7c00120806209002e08800c0800455ccf090806e080e4af006584802e080179b0039a8800c08002cf2e21e080120800565587ba4806207cf18006401cfb000904943d0004208008230d6854802414bd64005608001e708002c5011a09001e08009c70018c4800a0806e3b002aa8803c100001d080014b10eff10036082508100023480180801145003f6c803208017e10024d0800a08190c100020484e6062e50004e0b4834006861c184003a08021dd046a7082d204a104009aaba6380020083283d000208801e2da474001608000474ba110811489c74800020949c5d000014800a082feeb00069080020800b0302f2fc80f60801fff005c60800a0213fc003e0ce5900054080191b02031880060264bc002a2074a80028074508002a080160f0cb2a4801a080045d97b2b08364080037101e648801a,
  0x8003a96f0aec801e08f0959000018804801a65800a8436b7800c85458180066080022d01cf3480460a2030003008080030004508006083136d0004bc80384de5f40048084695500032c80060800a61003f08800c0a7f8000280800dc902de10827e9507c4010008001511a46e482660800dc704b80881ce081695b0001cc801c08002cf08003e50065ad000c0822cdf00012c80840813c5d0001d48008080017f00b054801e08004c100aac880120b9be400160c4e7800260803ea1001c24805e0801a4d11a2d0801a0ccc8c00820806e81016a28801427bfb00048088242d0000a0809408011f51819f8805c08023ad0f7300802a0c2bc40028034104000208196390010d880a008bff80012082c0390001ec80060804c61000588800c7ff170008a0839c8900033c8036031d1000bc0800191214e6880480805a1f0128f880a608a87db000084804a48a048045c20cff002e808002771e86e0815c,
  0x8a39130000248470080080501883c802e029af0000e608ddc00100a7617900000c806e02ff38000605369c002a0800c1101caa8801008001f3036e58800695d5c40062188048001c3e2470001e16065c003608000fb13b318809008123bf0015a880740c1220001e080035f00a4e48028080010fb2bf6c801a084e9d9000320800a0202ec000226b05800120c52c401020e2b20002e04de8c00300800a1f0a0c7483962e55b8002c091090300002080ba0800f5b00d12480405a83dc001e624270005625fabc005a0a073000f00801529001f9080fc3b2b280138080229f01e038809a,
]

theorem S0 : RSFrame.seg 52065119000000 52065119997562 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110404114004005115415154415555115515544515145515555554514555155555155555455545555545555155555145555555555555555554545555555555155555515555555554555555555555555555555555555555555555555555515555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065118991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52065119000000 52065120000000 52065119997562 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110404114004005115415154415555115515544515145515555554514555155555155555455545555545555155555145555555555555555554545555555555155555515555555554555555555555555555555555555555555555555555515555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065119 * 1000000 ≤ n → n < 52065120 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065119000000 52065118991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065119 <= b) (hhi : b < 52065120) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065119 52065120 RSData.cov b hb hlo hhi
