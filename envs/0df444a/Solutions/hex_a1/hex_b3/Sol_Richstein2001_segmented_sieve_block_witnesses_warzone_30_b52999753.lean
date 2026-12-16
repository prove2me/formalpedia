-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999753
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:49:27.175918+00:00
-- url     : https://prove2.me/submissions/f1929a46-e9f0-4f20-b948-ba972dce4372

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999753. Every even n in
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
  0x6cc20001272261400a20801e890f5a58803a083bf7d0002ac803e3060e80064d15d4000446ae1d800a00d5888004408058b500041080160801a3f00d884804e08019990322f8801809feb8000608007cd002184801203fe28007a080092500682480660799480042062cbc02640800445003e6c8334090c26500003c82f07cfb7c002a0800ec30029608006080c1450005b4802a03e140000c0239a800100230280012061704003c080e8e5001584807a08013490cf2d88016080034700c30c804208000e5080067f02770900c0dc94e8000c0d5db000020800af300de7c806404e72c008604fdd800400800bcb001e488006080e21900060c80540800623011ab480e4039c240048082f99300075c803803750400400b457c011a0800e87025b188074441740001e0acf1c0016037008002a08010bb1517f48012080007f1ddba09634,
  0x80020b018ff4807ecf07000078080043f00697080281c11c0006e085866d0001e48072082df83000200800ca7c96800a00800d2b005178808c0800fb357a8d0801e08035e700082480b4250f64000a0801b05017838800608004d51cf7dc8018203f4c002c99ca0c005208001750f05a080fc0803d73048e28811009f238049c0803a31059310805a08012af2f7ce4812608001850371108036080096b03fa2c8020076ff4001002b05c0084080145907503c80240801a170089dc80060801e2b046c3880440805ddd0027e08078080146f004630801e0806439000c4c80160ad5f8006e081ef67000b9c802208016190027a8810408f9aed000020801608007b52b54bc804e08001c108002230083e90020032f78002a02818c0024a969fc002208031b1000c18805a08003fb071ab4809608079cf0040c880c00476b802121f4b9c0148080eab300020483ea059a900146019e74000c1b57a40066,
  0x837f850003288042080451100b68c800c0803e65000ab480660800d8d276710805208000e3080015d012505004aa4c6c80132082fac70005a480be08009fd19f248807408002390617b080fa071a8403687f3e8c000a08de09700001880780802fdd004578807a06d2dc002402632c00120800c7701f528801008002090383588054771120000c08003470444a88012087b60d00002480d40da494013808022f704819c81741ad53c002808c10370000248024080009d08000b501d4fd004a08000430800059102f59006402f3d000620a1e9c00582074d4000c52ee34000c0802d890058a4803cc7bc9c0074ae0de4014208035dd029418818e0827eef00053c80dc08004071ae08c830213d8f00004b89f68003608015d700f8648006080759100a650803c149778003202c2fc005a1ffe4001c00800bfb001ec080800376400064080065504b43880260857799000074800a0801073036168800e,
  0x129e1c002a0809f770005a0803210a75c001e0a3fc0002a08020ab06e68c803008002ab04a0ec804004bd7400260b8cc000f081ff20024439aea8007a1c5a9c000a0454b000320805a77002a04801e9b5df0006a0800af300963c806206183800880800b47001578801e1ce11400060800b7b1e38408008081b4a5001910811808001b100ae008072082f20700071480260802359034df0818a080c313001f74801a38583800180b6657b000008802808044a10130f88260080144534cdd880100800d130095b8800646e6cc00140802e0100095c805e031cc8000c0e3b20000e0801d71000ecc808808006f11353e482ac08001eb080032901856503120802f090008e8802620b42c00540805cd1009e148012240fe0004e080062b17cb6c80360f4ec8013c08001992ac1e0803e0319fc004e09c3b800a0080038f080045d00e9b9002a082004700030c800c0800167080044f01b72d0032,
  0x8004cf01953c807208065fb01c80080181310d0010e080149f24d6bc80244f6ecc034e01fd10032a080004f098e2c8012080022d08003a101c879002c0800779221800800c0800a570130e880300801b65009ea88006be384c001039282c00140830f950002b480100800593002814802c3c0acc007c0c3dbc005c08db89500001480a808002830149bc81000800097721b9c8074080031d1a73f480b20f3d50057e0800d131bb1dc8036080016719dff88052080064700486c8012080047f033e40801a02825c001c0acf14001a0435a000e8080025124ab308068a2100001480803341010e308042080016112a734800608017630043e0800e081de4b000274800604f138002e08003df031434808ccf812c004808018b3003454804c08007790468cc80d408934790000dc803c03fb7400160801e25008df0806c1445880050080139f016828804e081878d000c048106aa1bd00354d778b801aa,
  0x807c930030988040080103f31ac8880ea1d6a6c0176080260b000ba880940e1a5003500804c0101795080160801efd000a8c800208008595dcca08052080044501a85c8068c1a47c00480a468c003008605fb0000f480280804333002acc8084065acc0032080001d08002870e1a010102080ddfb0002ec8082049fc80252085084b0003cc804402a454001c01f10400540800f0d2c9154802a08003474b7a88807408005cf036010805808000e3014700810a0808d0b00025c8394080020b00b70c80180f9ffc001808003d702f5d48020063574001848f164002e0800a7b1add088050078c0800e80811b6f000318812e95b88c00361abde0000c08000132b374880480800d791a6ca880883ea6d800361535f4003008a482d00003c8002041b2801ce08001a30180a4817a081208b001048801e06776c004608000ef07158080240804e9b03ab18800e09b2f2100001c800ccfec740010,
  0x800029080011911a8250010081a9950002ac863c082a79d000b948096082102b0002888006080857b0033cc801808000df03be74800e0818013001c008046211fbc0014081e04900014c800a0761b8002433fe70002c615c58002a91d76400480802e7f0013948010081259f000dbc804812a50c003208000ad08000df0937610090054680006a3a578c001e08027950202b08020055330002e08014bd00c89480141b707c001e080118d001f108034081498000e08513a700005c8082037bd800b4a16280009c1d5038070203345c017a085bf0010e0802359000d2c8012080576100ad70800234e1cc000608000f101160080067bd9ac00ae4492b8006008ef257000038800a08246b5000114804a080015b0cf3d0806608010210414748096080049d1e890880284297f80002a9a33c0058080058f04d90480080803d9105d2bc80060826fd50003c88040080014b03b4788020,
  0x800ce35c1afc802a08131e70034d88096024ddc00520c1758002c71378000a61e36b400361b328800065a0054005608007db005d7080160662dc003e023098002808006a10ea258800e085066500005c802a01d1c800180800acf001898802e080092500936c80360801d7b0d6ad081701b9910003a08006cd1acc6483380e230c030a0889e5b00004880200802b55001168806a08000e3120e1c8032080141b004420801e1c9f1c00220804b4901aca080600800065080009d0b8ce1003c08005e701fc98800c019ef0000808009eb0f0c8080280801faf01ae508008082ea0005411a4d800580606a8005c11ad30006a0804d1b002304807a08003730070a88012ab9cf400a0080022d9f594c804a094810000c0841e9d00021880281cfd28009008013370300788006080b07d001344800e0808f1d005de080ca1e927c0072082eda70000a8806007000801a6,
  0x800e5706f564808c08016c3001244810e0800b6f021aa8803a4b5e8c01040259ac0066085b2fd0001f08072091ff23000034800c08060bf020cec806c2a2d64005208004633ef508801e080023904743c803608009c7093510807e08006c50113dc800e0801e250124b8802863df3800060f9204003c08000a755887c804a10b3d00004c2e0c8049808004cd055c38806c0c0180011a03e8a400a817f4cc00122ec3680230080007f08000a30386a9003a0b4e04000602df48006c0800265008d608012048f6c008c080c24b008444801e08002cf014c088030089d6800180800f5b004168808e080244d001974801a08014bd0b60a880660801b9100b18c804241fe4800060bd54b70000048030085313b000034802a08128e1000388805408083dd0010f082203b0550006c0d171801ee080d981003cd4827a0809e53000498820a08043e70003fc801462d3ec004e08107b7000610802a,
  0x81213f00019880b008018b30012c880a00800925008a18800629e26c001e08000c704e3908032084040f0002bc80d619068000b00af5a0001c08005db62a7f880b60800b2d01705c8070053904003e080a1c3002ba08076080017b01a3dc80202dba14001c080041b00bea4803c08040bd000d14801e086030d000108817a0801ad500099c81ca0a8c80013c032838000e080109d0f806c8046080134f0028e080140802e070026c881323a902400c4087dd40096038d60002ccd7b18000401ca4000180800a3d01ecf0801208005775a4254801e08022e5136230806e080260f0c7204804608000ad04837881980801a7d000e58805a28776c00b00803aa9004124802408002ef00a99c800c2253d4004610e6d80002083d94001c984b4c00b00b7f45700000481561225f0043008006490d3cb08008080de29000460802a085752d000214802808001c100a2cc803e08031ed0034c0800a,
  0x8a46c8000ea3cc84004608107fb000540800e083df4004208011f500b0208006d5a60c008a0801a510018808012d15574003616349000280f0ae0009251c8a400464daf3001160808b9300129480de0800c1100b7e880468f979c00200c5b363000004821c080006b080016f036e2d0264080189d0541f4800abb7208047457dec0001e08024c504613480060800e212ff6e880301874e8001a08008bf06e314803c2d434c00102ddd04001e080034705a0f08086c6456400308edaac000a138c900060080010d08005e701b931000208006fd010d9c80640807115004e0c804e0801a930039d8800601afc400744aade400120385700082080088307a6948060080045dd61b748072084bda50001f8802c080c4870007f0804e13cd2400e820c7b4000c1c9b3c0056383920000a084075d0001a48048cdf68c0024081ec07000204801e,
  0x8027170414608026080335b0035b4805462cdf400962ff7400034080061100373880aeaf56fc003201b9980034146c7002000804faf02de30821a0b54dc01d007769c007227a3d800600818941000238806ab1669c0084085352700006c80d808008dd167f04802003a3540012039728004c913b9000681e3aa000fa080b6e300024c8122080024b0cc778803c0801639032e30800a11fdfc00660801241005550801408242090000c8800408002bd01f9e0803c1966c8000e08038b70005cc810828b6340046080631d000450827c080011908003fd01c8490228080a907002c888008024e18002408797470000d0800611551c001e0814f21001568800c0800ed1002590810c022d5803ea081234001e883458000c2551b0003808147bf0008c0800c0806d7f000728809c08001fd725530802210185c001463a1cc006a08bd3830000308024,
  0x80e8ed0003c080303f9de00018407f700008080004908000590380e1003a0a88bcf00000c80600800e1702c07c801808004931128fc806608005db2d6630801408618fd0000c88058047da8002008001f308af98800c77af4000160803ca70009e480380800035064f64801c3ded14000c08006a301bc24808c080137b001cac800a0344b800b4080033d01b6c08062a00c54028c080055d01011c806e63bcf801f2080247d060cc483d80813069000634800a01dd60003008001e708004250267010036141a44004446858c002a04dea8001e5dfac40036171710001008008830f2550801240f4c400140805a850005ec80160804e670030d88054080277701a0d080e008011051ea1b080160b0d6c00182dfabc005a08098b901050081740ad2c800d408e0ecd000010801c06e7a80048098358000c098970007e080184d117c5480320816c61000cd08022be33ec0006,
  0x87e07100016c8012727cd00042082f1c1000134805408085fd00200c812c0806b5700148480460800f590e71e085062986e4007e28bb38003008009d90241d88016080024b02906480920802f4b01e8988004089a6000540c592800060febd4004e0803745035e5080306b49f000180800853bb7400801808003a10afe90800c0903a800181188a8003c5924d0006c0800b93005e08800c0800b1b0016e080f608040db025a94803035619c000604519800300803b890386e88056872c0c004008024a100072c80020ab59800228e689c002a080010d820aa08014080064100e3f8800408057d30029708032060bec00a820087c00d2080040901fb98805a0cc28402d6c986a804ec027c2000c00856f930000a080041e67c800ba0551f40068aa34f400040804e2b000ad4801e080e917001230800e0444f40016080041b042d688024,
  0x405b1c003851c13400241d95ac002a56fa20009c0f0d18019e089f1a3000034829a29e1f8004008036ad00a3f88012b968740020ad755c012008302bf00008c803c080122904f7a481cc080041901190480320407e0005808024cb0235b080c00800a630cee50800208051e3033cc48016080018508005810093c100600800b2d0dd400821c08361b7000528801408003f1004e20802268f46c00780a87e7300000c80801dad9c0066080042d1a79a08130daff40014c0800a85002a08810cd94970001a02dfac00040800c2f970e0c800c08406c00e64909d0008e08145430015b4800c0a2e3400141607cc00be080160f2688a880240cc510004408097d300c26880180a9233d000008802a0c96640028081cc3300009c802c57dffc002e150b400062080102100324480106b7864012208001cf024148805a06ae5c018c081bbd70000d4803c,
  0x812713001134805c4bebb4000c08000ef08001f7064bbd0012062818003613dedc007e0801079019c3080780def80017e031b9c002008009716ebccc85e0082f12b000114817687ec98008a083431f00008c80580800e6b00b97c80140812f13002d3480d608003fb52ef00806c20e3380062086f8c0016080314504a628801e14373c000e1eb660001c0de9d80014100004f1bec80806a080673100867c803808017d5027b548018022eec000c774b2400120803d79005510813c0814687001a8880121faab400780802653002ed4803008079b100a08c8528080010f01e474805a080006508000b5c199e1003e1842c402920806f170102c0802a8cdb64001a0659380066080028754e0848034081e15d0000e4801e0619c8005a081f2cb0004148026080017f761df880121d1ac4002a082ff23000050801801a1a000401c6f20001a0a711c00040802d1d0083c4803c,
  0xb7ef3000400801c09009b10818e08019ed01cdec81ce06d4d8039c0908e00114089ca8000605de6c001c6d18740048080436903609c8018350544001e0800dfd0058f8801e0d35fc000608054df0004b08008080195b0686608028195d50005c0565b8000a690b0400a2081293b000240803c1058e8009c08000b3080022302f6d1000e01b11c004802f164004e10006650059c880be0800277005ff4801207f968002a08003d7132774803056fbbc002008002418bb7cc806c17f624004e080138b00f2c080ac08000670a02a8806c088dc4f00003080d810faa00360dbac2000fc0434b8017a2761bc020a3a4ee000480800bb700255080480801e71031f8080140a6228002410b850001272875c002e080890b0003f0801e08002b302e044802c0815b0b001b5c8006794c50003c4d535800460382140090,
  0x80177b006468802c124af0003408000fb080040f010cf9002c080774b00f1f08070080dbcb0013b080500911e2d000050812604393c052c32eb0c00360801c450009c0801208029e90641f4803c0801615057c9c80020800301026c2080101d928000027f2074000408000a3080028701f08d0050080009d361b4c809a02a1e00096086b15f0000e48066089e68002a080312700228c80b008045a30420dc806a15fa2001dc080079f039d28800c10001512858508058058f2000120803c89001df4809c08017ff018d2c8008081f96300022481ce08001af0121a8820e0284c400f803cf4402dc09928c00843798c4001608065ff0095a080180803d2d000810805a4ac0dc002a771ac800181738c80036088a3a7000024808ca25374000a0842f5300006080920f6184004c0801cc901163480a8d9574400720809841001fb080b0080024b01fb108054081619f0002d880300800c910015b8803c,
  0x696b200082080064d23bf44804a0802e030024f8800c844130002a0ca1fbf000004803a04f5d80002b5aabc003a080055d0276f0812c059bc8041408029ed019a1081160800ad900f86c8048080033706d8a4801008054190005dc80200b752c00a29f473000100800301073d708008080040f080047f00eb6100660816af900242c801e0575a8003c080bb4f000e6080662ef7ec001c080033508253c800c08088fd00122480441f1f44007209c0a770000088010080009704ce78802a0b751c008466798c00863206f0005208019fd000dd4811008163f100076481ba0959ddf000018839608001a50e897480305c5bfc001e0800011080003597a131002a08002ab04e51c801e0800d8780a180808008039ef024b808078080102b46c7b08022a922f4002c08017e9039d0c800a08079f700066080600800fbb003c608014080bd6b003e78816604b144016402b2bc0060080009508000c1088f3d005a08004630542f08004,
  0x2aaf44000c9f4e54002a0203d000f8080263b000b808030081f6eb0000a0803c08126710004d8803c0801e0b0a2670805e0802983072fb48008823cac01060950e8009215c6c40046080013704c428805c06bdd000780803e11003a0080420807807000c5c80180807fc30009a4801208007eb016378805e02af54004a08073df0029c880de080080f018b14803c0804ce10008fc80700805d17000684802a5bc7d0009008043a50024f08060080499700615080080802beb01b68080a80800df30057d08084025a4801ae217ee401c40b3e540040149dfc001a97feb000880800101080013301c98100967e6abc001e080363700d638803e080032951aabc826808004bd00b40c80d833423c001a080079d013588801e053494006408017d5000bf4803601b9d8002401a3100008080a8b500562080ca0800b6f85d4b4802c0827ac300065c80063d99d80076081b59300185480ce,
  0x823d7700009c800cac8e4c0032080013d0248d8802a08003f1007c84800c0800125084a9c80460ce0d0008a080086900708c801e080023b9477c08026080169f0041b48016080249b00fc78800c04f71000720a94af300000c801a08015650014d8803604f1a4002a031bc8012408003e50067b081c4085ca0500014881da4c5fec019e09e957b000008824c080032b040100817a89de4400162344200032082b3d50000648016097470000c09a9ce7000018805a0800f2905886c801e510c780024080008308001df0528010018080079dda373080721a62a400ce0800dcd163630800a1a436c006c080011b01af94802608010f3000de8802ac5f53400a66b2938002a08009890184d480140351ec000404ffa400064f7928000c0cea300006a4c5ec003608001a506f94881d6850dec01d2b8282803360be5b4008008e48bf00001c801e0746200142,
  0x8002d7a28c40823a08030fb04e15c86ea0800527003348800c04ea200020084dcd50000e0801208047e1010aa4801e0804a7d0006408030297aa000ba08009a9002054801201c858005a96cb540016080017f080046302bd29001209cb7c00a80804dcf001d4c804a08016970df2e0800403652800188c4408001208189cb0000b480020801279043000801c9a12f80068051c28000608001bb02ef54800a080758b0016f8802c02f480003c08647b90000f88024080238f00a640803c08001851527c880166434dc00240359dc001a0814a290035e0804c08004a91d959880a803d218000608104ad0001d4801a0800ec3099bd88288680f1802ac0800593004930836cc9d3d800700307c8000e0860a4900007c80045811cc000c814d0400fe081c5790000e0808808199450000f080120d2c24001808001e7019404801e0be080000601ab5c002a0801ec70230a0804e,
  0x809c67000bc482be080000b080004f277a4100662e75140050074c3c00b470983401960801e01005c40800208077c5000604817a08017b9004478802e126bc400301059cc004e0800955a2dd70800808013370561e080b80815ea70018f0806e21f95c000c09e2cc0022084579d0000d88002080025f00634c80220813a2d0025b080320801537002d748120080dc610050e4806a09a7e6f00001881b85ec828000c08000c7070030855e0bbcf4009c080198100166c800a08011fb182bf88014081d55d000140802a01ae34000a080009508000b33498a90032044be4001c07c8e4001208009430555d88084166c5000447f7878000406df8000ce08029ed03e75c800a081cb250000908078080112d0082e080aa41c17c00280ee014000c083254900021c803655e4f8001a0802a6b0c21dc804608092d70006188086186694001c04cd0400500b8a6d1000004800a083d2790003008060,
  0x1b063000ea08481a5000144841608000c7062710803c381de801c6080096b00a74c811a080078d7691b8803808380830000c8802a08007cfb0027c801008003d71043f48018396774003c081c8bf00054c806e7ab51000700800ec3013e3080a450d668003604de94002a0801f99005bd88022080642700ddc480720800d2d00cea0803e5f3384002e08002230075a8808a08000e3080041b042ffd004208012b90719108018396b40005c2e817802e80801387001598829a0807efb004a248252081ce65000260816e85c38400341616940042a95b580024080011b08002e700dcb1003608002f503dcec801a0801d7505ef708004020d18002a080018d02001c8026b247c800226264cc0012085702f0001e08030080001f080010156b8c100362919fc00ec05b484004c2029ec0032080015b00a900801008000671a4d208020087210d000020806a08cf1c0056500f200030079dc002c2,
  0x814c650000e480120801dc500aad0808c080222b04d318803c080078d15dac0806408b9b5100001880260801a690062d4811a2a61580088080107b103cf880a2080023902e20c800e081d59f00068880104b2aa80078146b08006832b1480094083e8000b436e148033c329a60000e0800b9b001b7480041eebec005409c294001a0801b25005f208018080017b010550806008140830002b0802e0807bb300024c80722dc930005c080096b12e0a880940800e7d00225081740823987000078832a08f8b6900003c805c0b374c0024025de4002a080074b028000802a08188ab00022c80160800a63026580801a59cfa4005201cba800560800ffb017dc48006080a10005a2d7e4c002406421c00a2081bc55000b5080ca0824065000b1c80380801e3d007ef480120c8788001008007450c43988038080221b0264588034080001f0f7bf080380802f290005e08072a1ddb40196,
  0x8adc2f0000308012080659300116480a8080022305b914815c080341b0249fc809205476000be080561501b54c81260800985025fc8811c085960001c0219a802e408006839aeb60800cb77ec801de0800cf7070b0c81925027b800242a8d60002c080138b002a28800a10641c001a08024cd000700805a08199f300070c80240839cc0018082946d00005c800605cd58002e08001c91b47ac8098118304008408007d324e24c801c08f2ca7000024806608002b3484b908114d16d480066087ae6f0000548434081f58f0004fc809a0802e7f002520802a2551440032023b88000603eb0c000ca8a574004803d5d4001008000d3488a3c80140805f27007bd480220284580194028b8001ea790a64003e0805441000b90804e0800b510018bc8004608dfc008c080061f002c84801c38016c004a0804d83006d588216190a2c00280800305007764809c,
  0x800d210082e080500824ac1000100807628ccd40014082cef900020c838e02aa50003203285401b04a56fc0004095d90100002480e6080058f0029d880d609e5440002211d6800f675f6d400541fea4c00040837fdf000114803c5dc0cc0024080a54300024c80300800449080045d00a8b5001a08139150009f8805e08001f361a82c8164cd214c00a21fa450009a0800463005c3480d20807f310005e8802601c57c0010080834100114c801e08002f58db6d0801a08043370016648100080658f000ce4802c080463d0052ac80ee080015d0232c880300800bdd6b17c885660800e7500b1ac804c0cb814000208001c9a014a0802808000c1012cf08048079140007405906800181474a800062befd400d2061988005a44df3400ca080001f08001bb0fa7d1002c0805551000328802e150edc002608017770017508084063718002201e87c001a0800d131290d08040,
  0x51d29c004a5716c0023a0ca4440138080793900070480b408b5cc100002c805e0800d8161b2588014081e90d0000d080a002031000cc180000d27d5d8801a080663b0008bc80400801163004b84801208024df00ae60800c0805387005b388020080038b916b28801c2214f000060802e0707475480140fde3400527c8be8006e080020900f9c48012080c719000bc88070080026508002f90084a900d2040bb400a20c5f70034a08e1a1f000034832e080079d616440825a08000a30203b48022080240b0037988036080457d015b64800e080107b001240801008000e9018ae0803238969c007e080cd9f0001c0801208d5aff00004480300800829003c8c808e5992200002706564000a08010510157f88006091c18300003c802601b7300072687df400120893c8003402eec0002a389124005608004b100dfc0800a27ef3400b408023830536c4813456e594010608000a308000ad5e7e510018,
  0x7b7c400f65bbfe8001e081afa7001fe4802208005fb00d428801408028030114d0817a0802a0106f89c81c208013f31b9e788054026150003a0801e4d00357c8020080010d571a14801c02652c002a22a2b0009c1b1ae8002a0805dfd0237b4801205a5a0005a080354105e9d48048080019132a69c8096100005302c370801208ce96300003c8018080010708001df0499a5005a0801ecb004b4880a4081a7f50001a080ba143ecc02e0080064901188c8054080063d00f9b480060825f7500070880362148e4004e0a809000060a69a400020819b7300172080580b2dd0002414e69800a4080042718eba080600edce000580801d230a28708038c49880006041434000582e4850007a0c4834003610247000deab02840316080e675006888804809fe935000018801e0801ead006714801a080021d01949880a008001cf01f398800e08010b106135480126970a8003a,
  0x8638ed000154800408001af11580c81a0c43b140016219b100006080024102e41c80060800db70023888026021f44002a139748002801a8f8001a05eb8c006c3513ec000454b0ac00bc01afcc00400749c400120a906800d81221d800140355600054081ab550007e8814a080028301edcc80aca3a1b400060909c000c00807a230032408152083fa730003d4844202686800660c05340020080074b1ad26c801208032d104bfe88046080422f002f648020080253d0614bc8042082898001e080050301e7e480540858c2500025c806a3ed5a000080831b85000770809cdc69d8004e107464010008055ed00318c8036069630000208096d100d7cc803a08014e31f6a2880c608000b508000df049c1500320800d21462e688198080ddbf0060e8804606bd9c000212680800040801e8f01dee08024100000d3d9cf88084080033b018e1082c6,
  0x80c45700033081040800757015bc880701830a800081fb988002a08006074949a480540801b2502917480121a65b8001e02398c00161dbdd0000e09ac38700001c8022080139d0e9910804e08000a3080011505256d002a08002571d298080022091d40012c16648016608000b3080024b02f10d01f8080435700f90c82240806c7d0011a4826208030790115b0812e1fde3c009c08a6ec00300809311001744806a080102502a048800679eb7c000e08011ab020e60805413b0b800400810c33001b78802608016af00123480820800df32d20588026075424003c73f48c004c20cdcc0012080062f00ea788032c0c194002a0529d0006408077b3019ea8805604c414005871397c00f0080055d202e248020db770c001c204ec4004a080514700a8e0812408036bb0010088350083cf7900006882dc0e8ac0010c0800761025068800608005cf00bf648002124738005a,
  0xa4c9f4001430fc7c0010ac8abc00480800871033324803007e00c000e08000c7080044501e98100c409beda300001880900802af10072a880260ddc8403900803d3300d52c801c080ac1b0001a48002081689d0008f0808e345564000820fcd400bea990080012579414001e033a680030080009d08001b12b7ef900064fc4c4003c080ed6b0029ac80140807133000a1c802208e8307000018800c081531d0012c08032080051b012df48016080142f2a3450800208006bb00a18c80d0089a540060080099b0238bc803c15a0740018c744b400140a5e2c010e08023f30eea6081ea08016ed00681c803c0804e9500fd2c800608026c300d8488038080491f0008c88004cb5b9000140831e2b00008880f4080b56900630080602501400438080011506705080c008000c508002e301275100c23bd5540006080b24900064080540801a69190c2880dc08000b508001bb185521000e0803d1f00595c80ae0806ac901f0a8804c,
  0x27da1000260800c83008854805408047fb00392c80f40a58d2100000c812208021c7046f10804c08000b50297d8802408007db81beb08008083baaf00026080ba08029f3003eb4801c08045530003cc802004712c0018080380b05d11c8078082c2ab00074c805e08116a10005e880926adb7c028c0800779924dd4815e02f4e0005e1d541c003004f08c001e0818a9d001c088062080564b0059ec8016d199b80008903d2804140800c2536d0608018a3bc100082080014b0159848002028d480016080365901aa9c8048080685700b67c80600803c110005648030080397900a59c800c0a97f4000c0a7d6c00060525f0001408005bf02d038800408002bd018c60801a01aecc00400815ba100066c81880487fc02520803aa5008c9881b0080d3430003988016ca7784001e080078b0ee9b08008095920007005d300000c0800a931eaae880143c4540001c08000a72d2dd8805a,
  0x80065b4b68a88010080033b0897d88002080b8eb0069c48030080025f00a5dc8028282ef4003052d0f4001808002570117848014080021d037ffc801e1c7a80008a1883140048081cec00280785ac004e08003130d11f08030080ebd500255080d2080002b57237c828208eb48002008018b3000f88852e08031a9003604800603f4c0002807d6d000188400c0002c022b580010080037729a37880360717cc001a080cb7100032880042767e0008c17fa58005a1702cc0060048f140024080247f00478480760802029010320802442f618004808000291236a880120802add009cfc80840800d69010d4c80140800e753e957c801e082f5bb0002f8802a081a3710000d480e21f81e0021e01df2401de1badb800de08002f50ffa8c800e036950005808009710055e08008080457d00b9f0802808003b3becf80802c0802fdd061078801208038dd0011cc800a,
  0x804c55018a5c80380d427c00341fcb24019203db4800260901b4001c020394000e2f9bb800287ccbd8000801f01800120801073151d548010080667d010a4c806e080cf550017c8802408064f70026c080dc08167930007088066080456100d71c80060806c31004770802c08604130000f8802410001670cecb0802e080083341438480f80802c090013f480ba08e9d230000108600080042d1088908010080016108003d102e591006c0801fff003798807208013eb003d8c8014080005973a8f480160800e35001560807208001bb0561cc80060bdb700018080009544928080780d07d0008608014b1000d1c803008d399d000014800a080009703b010805c4948a8003467fd1000560ae5ec001616bca8000c0805789001b0080309315600048080099b0023d0807441ac58000c080029503f85080acc4eeb8015c08010a304a70080021b1574001c12093c00380802f750030ec8006,
  0x800f31000f1c800a08001eb034d58805c080010f080013d127a0100d67be40c00240806a87002634800208040bd001138808ac7dabc001e080317f0040d88052080f44500204c801e204df8005c0800685021320804c08007cf003048814a0842d850004ec823a294780002c04a078003c02a7d0001e0b140c003008003cb2bdf84802408041e701d414802209cfbf7000018803c080034703b4f08044080030550a758801e08009fd18a20480a808001c90359d4803408ab14f00003c80da06a2a001c818dd9001b60866ec00d23c52c00060080dc6f002d80802e043164003608003f5a61838801e08003d102361c80b001b3d4001c080092b133bb4809c082eb41000984800c65ee9c02880805cd70262ec805c0805cc900116c801602aba0001e0801bf701170c801a167870001e08084cd00038c810643573803a4080089f05a5e0800a080141b00bde4804408012790d02148018080aa950002148058,
  0x80003b08000470d1f710072080340f00063c80360800053080032b06d8010038080a6cd000fb08006080871d00061c807c204ffc0036465a2000960802c810046448042080017f0b67f0830ed3cbc4003008d1b9d000044805401c5dc00060c58400070080006b14622080fc073f98004e2cd33c0014080589700049c800c2afe84008a080043f24b3788072081ac330001dc8058839f340014027adc00e80804eaf0056dc80360801a03015d80809801f4f000a008000d321a2f0823408e158002c0ad8700528025900001008002778bc1a0800809909730000108064021c18003c080ac630006308006944a9c001e08006471507f8804a08008591ec694801008006790036b4803835863c0076080008b08476880200800eb1019718803a29e83c0008080788300260c801608000d3084498800616e0240092032a38008a080da0b0004b4807e0800fbb0179c8800605938c0018,
  0x828d0500007480285f2f14001208023630028c880320806bff003854805a08034d3002e90810618281401c80453cc03921f3c300340081683d0012f080303c38d0010419ab88004e0803b11003a84800a080d4a5008958802c082b5d700094080241442180016081e8b30004448026223300000a050fdc0026080009d10db6080340800c950039a8805a080010d51b6ac800e0803367003388802808003290086288056080d4e1000bcc801e080130d0025d08004080017b03ac988038080efad00377880340806dcf0008d0802a0800281b128d48254080143b0079f481ce0816bf1000188802802daf8005602084c000c099d69300001480280817275000564805a4e85e0000c21fd38002a08e077d000054802c0cc61c010e0806e030002c081ea0806a75000eac8194160a7400a69871f80020031ee8000a2723c400aa2e6a30001e080836500df8480040e47bc001e,
  0x23168005a0a17a3b000014801c08005150049ec8006080917b00021080321a171c00040805261011dcc8066080018508001b700ff7900143ba1f0001208002dd5bf7bc803408008270fe754802c13382c0004081def100045c800c08007e101e3fc801e080249b0011d0804e08015f70011f4805c05d304003a0800125031c38803e1a6b0c006608039e50007c0812a8ae6ac04860800c9d017b20800e08016691c83dc802808000b3080030101d97d013408001bb0405c483d608003d1bb5660801e08103cd003d14801e08071d10004c8800609942c00320b52b8006608306b3000104801608001cf222c00802402c7d8000c0820bc70001e0801e0801e7102dce4800230f2e0000603d60c002810be64000e0808447015c88800c65a710001241011c003013040c002a024028006a0823bcd00066c80203a46d400c608011630011388054080006108004e1049fd10006927e740010080517100ac8c8044,
  0x8213830008a080202a2920001c08327dd0000a8804a174a0c001e08457b10000e880120ca1d4001608002f5963e8880b42788e00002080183b00098c80368ac130007052a0d000b608073c10007dc81360819b6700046883ea08010c934f2b4801a08005d54d5210800a08002e76e931c8032080073705f398805e080012502c52c804296bdd8015c0800269021300805008057ef0006208070080003505f28080aa0800ec300148c800a0802e0704981880b41a9af0000208049e1003f2c809c080013d0109e4804802d97400040643a40032081b52f000818803a080205f0127d480120801e4f1332608068081836d0001108010038310000e021ca4006407ded4001e08004c7080062b003a5101160581d4002a03d3d000460800607219f3c84a00800da3001364828e0801073000e9881420800e95015d2c803008009a9c8af6c801e1bc288001a3782d400be0800e8f1b01c8805c053f20003c,
  0x804c79008d8c807ed4dc880054080077900577080480804eb3004a20802e08005c908005f3003265001e0840d5f0000788048082745d0000a8801205ab0403240800a1f3f0c8480b022ab6400c608002b30800419020aa10018081b0e3000430801c080f137006018803608c999500005480560807a9f0006e0806c9c4e980150080092f0246e8808201e1bc022478e5b4001608001df07a97080081267600070081bcad000300801409f028000608009a90065a48018080052f0051ec8046080bf33001110806e06e27c005808001cf08002090af02d008a080012506d8308090080008977e5f0806208009250031f4800630f3800064c51a08000e744b5c00be080153d02e3e0805c22d018019602c31c020a081c8af0005b881aa92264403260800df300ed688006b55734001259958800100800fa7006b28800e080d42f000d7c80180800b893f7d44804e08f09af000050800a827f9400440270dc000a,
  0xac5af8003c2bc500003e08d58400460f4ae80012080bfe3004d1c802c080051b003a948028029c64005a036798007408013bb01de708294080259d01d7b882f20818f6b0011dc800603e6e8000c081e3b90007e080507604c0002a080017b01975c80941d2ddc011089f26c00c620648800fa080003d165324814a0806803000c90800602328c0002080024b05c800803001d360001808006ada215d0801002fbb000fe023204003a08031db012a2081fe0803d190041dc81c2080d199000d20802608012df04caec807ec0d4f8005808004cd018528801499b440000c080302303123880460800da301088480929b0ca80034080028d219ed0845c0500880038526ce800ba0803cdd014f148034080040909927c8002026c38000a83670c001a0b1440002a08005d512f2cc801608002651be34080e0110d8000060801f39000e6c8030,
  0x211700144080031d0ebe28807c4f5b70003c08065c500a608821866e18802aa08003c70250448018080eb810027e480ce01db2800460215ac0020c8e094003a0806b1101eac8801208000530e133c80c8cc1d440046080008908000bf03eb3900a40804b6500052082140800455007fc8809e08002d7012cf4803008085f900033480221514e8003208000f10279048012db161000122d57bc001cafc1c4007a5639c000040800f6b00157880080800a6f058948802e318a740014080357d00821c802a046370002a08000d31c1134807608001850f5550805408000c527772880cca02c3002781ac660029408008cb30441880b80285d80060080a63d00bb0880020802ba500880c804e0816ef10000c880b8081ac1d001cc8800608002e30ed594800208115ff0001d880526d2d440024080035f02529c802005f4dc0048a8298c0054080024b00766c807015cc3c0096,
  0x8000a7032658800c169590003e1148b40046080132d033df8802608007090053d480521cbe88003e148d8c009420000076c999c80b4080157d00bbd48002080153d001618804c080040f7c6d70805461f4e800186e3ec80032025414009a08009ef31260080ba083a1ad0000548018100006d32da8c8062080bcff00435880180417e800280800fef002898802408010a5004dd0801e08182c90001a4806809c9c4007808002bd029c2c801018c93c005002759c01fe080590300c23883a60399b400141173f40078dba604004c0804ccd01089c8020aa740c00240802d49001e7480a0080118301aa84810a0801d89000940801008006a102076080300797400048083d2fb0004b0800808003d11412e0802e0801e9500a95c802c0f88340016080083f053ac080800848f310000408010080032b149fa080321a281c007e08029c3002440804608001a504e8f4809017bd4c0032,
  0xb6880000e07bbb40048080035fd3cbec8004080d76b000144806c02693400300809f8f0006cc800e1b48f800364fc06c0022082b6e500013880320800f590037948024080d591000194805a080337301f4f880060800397080058f009c35001c080035b00587480ce082d331000548855c0800089210cf0804e0808a5b0143dc8002080116f0028f080d0280bf000140804e2b00f628800c0237d000161ae3a400203787c401c802d35c000a0816e430003c08008d5eb300018068f00004c081ecb3000df8809c08020ef004e3080420800b2906b904800ccead14001e08173830001f8806605a48c001a3520780096a34d8c00640800c5b008ebc81760aea52b0000088148194478006239531402820800d030b23a081fe0801c3d0046e480700a4d36d00000c80b4080848b01332c800e02f9c0006a08000e90800151219a5d0006080d2a70001e08048080015b03d2908066080031303de8480ae,
  0x242e44000208c518006a100ca40032022430002a10fb1c002a08acadd000038802e0804847001dac80242c5b9c01dc06c1240046085d91d0001e0800e080b7d30052dc80e420ab1401740f589405ec080247f00954c803002e3a400060411f0001e08190610014048006080179f020aa8803c0bc9d0000e3959d4000408124450000fc8042080015108002b302cdd9002608098c9008c6c803c7e745c00340810421002c04804e0800f531fc1a080020802da100155c804e25ef800070080fabb000120800e080385f00c52481380b51e4000a299a0000502beda000520800bfb010ca480d808004fd01c1f48006080009708001152e1701000e01a0b402b831bcf400220402f0002a05b64400025eaaf800883b2938005c080142f08165080be0801a050119f4804802e0bc00b608011ef0065f8821a038dfc020a0816e710009908168,
  0x80481300660480421e7418000a080063d18cfcc805c08b1f6d000044805a4b7ef801cc5b3890027e080019901393483d60374b8002009d68a5000008804c080041b046b908026081001b00037c80700488640020080742d014aec806408015cd02847c804805052c004a0800b8d01c1c8804c0887e9300006080ea25ed5c005605756000180806485000f708006164f8c002e47b87800081797e8000c056ea0000c0800737034f788076be5384001e0992a0003208007130037b4801608478eb000390805c08005b30081b8804c0300c000a417d17800fa08041e7000594800e08039ef012da8802a19e04c029e080007102122886084813a8002408000ef04150080300802ec100202080240800823002428800a08075b9000a44809605dbb80044081a101000770800a03edcc002008002410800665010205001c3236f4000612d6680006080bfcf006a5c8060,
  0x5d72e400140800c73003214802a08070ff000518805a05c054001608007d301a628804208001852a7074810e0219a8000e477f1c0082215fb800d20800eb70c82d4827608009e31119d881762aa37c019608a6c27000030801899d800000e07adbc004208002410f34a0811a0d82d4000c083092f0002d4806c0802b3d0ae40c800c0c75a400240810d63002df48036419930001c8472180002080c27d001bf4809408000d3149d6c804a08000e308001c102c75900240805e49000370808e4449fc00f601e888003e080017b05e31c80480820f0900040c802a080119b3dcca8803602758c0046081c4b30005d082fa0800049080031d037f15017a08037f1011478800e7b0c740010080011906bf7c8036681cc000429cecac001a555368000608000fb9a1ce4803408114890002f4804408045f500876481a208000ef01bca8807485bfa0003008014e70bbc0080280841ce30003308002,
  0x129de400b4a74814001e028d7801a208001250157ec8026081b389000578803c0442f0001e08033c10048948030080111500598c801017edc4001a080004f08002f50d2c81001c08052c3003b588146080017b14180c808824903c005c08074b7000314800a0819e0d0004e08140080267b0010a080ee0809ea1000b7c8020065e1c004e0802d07006ec8812a0800a7501d8ec801e255588008c03a600003405c148000e08028d500067480060889a7d000050813e0804e91000fec802e0863ff5000198801824739800904732f8006c08004c7021ed0801808060790009c0804408018f502a84880a808002ef0057f880300801279000d7885dc0800371106ed080ea0801d3f006a6c80fc14255c005e0800e2727f6a88066080017f08001990a80fd00c6820ad001a604fed40022d619a0001820fa9000360800061348234801e080ac37003588800608013ed399e948068394b04000606ba200016,
  0x88b7c3000040802a022e1400240f55dc001c0800ffb04aa3c803eae727004780800bb77ad30082ee080006d08003d7021835004402f1bc006008000b509e46481c8108134001008008db8d408c800c088bc3700006c80200223dc001e0801e2b0d2e4880280801e890690a880060d3dc4003e08001cf08a040801602f67c0062080803f0014308042080067f01c6dc800c080f689000604803024883401300800d21009c3c808a080007f0268e080d201c67400b60831a35000070805a114e2400d20484e802c4077e7000b8080025748f90081bc0801693068ce8803e08001cf0242d480d0100d94017408029ed0bd45c80020818d15001280800c20a8a800100435a8002008069e5000638804608ae34001a08eb76f000038800c080033d077510804005f6100068080095f0040a0819008001610222c080840810a03001428835658a164004c88dc04002ac004200002,
  0xcbc73c000e08bd581000040801608d7a40032080281f0691108006083b5d90001cc8064080312d056d9c80122c3e0800d8080048b004428802c0800c730053f08010050f70006e03040400c408003f173d0ac800808042e300979c802814537400240801f0d03e39480240802405129954800c06e87400300800fad0b5fa48168080015110e92481740800101165ad4825a47748801f0080a7bf0026e8828808007f701e0d8803c3143d000140b8b58004c0800115a9023080540800061080008307498900063d71b4001a23741800480dcfe8004209904ad00001c805e080616f001de88008302758004e0805a4d009fa4801ed626b0000c086cfc1000028800408000a73532b0801a416c0c000c085c4c008e08010af1762f880380239d8000c04f70000ca06a52400361d250000600807b35005940802608711c700002c802a4b4a2000181138f00018,
  0x802e6f000f748370ac4d3c004a0801aa7035a40800402bba8003801d548006ac87054007e6b45b800080ec8480010080012522c4b8801831d7180056080042730496c801e12305000641fa8f80012795e34000608001e7993dc8802a08816070000b4804a080011b071d70810c08007c9038e6881fa141e9c000a082d15d000390806e41073400460276a8003c0bd87000e08812f00052087810d0000248128080064d08006cd00328d015c0812d250017e48036080023b02dc98800c0531a0003602bd9c000408001c103ddf4815c081888300038480120248700218a61020001826ebb0000a178a4c0036080051b03405080264d89c40058081debd0004d4802a01d2e000200800aab51c4a0801c0802eb1053778801e0301ec00360804067002f40805a2e10f403f820851401d4081b3850004ac81b008613c10000dc801c,
  0x80a34900477c805a062fe80158080050b166628804608038c500071480124e60480038080094d0021f88186080d565000b44819c2d5ba40020080067f4d12e4807e01cad8020a0812659001cfc8090429e8c002808020e703558c801208004436464d080662afc0c003005d384000c07ffd40026022d0000a808011a705825081740803e0f0021688034080580f001ce080500ae940004c08002873c35e880fecca324005e0800b470124b0800c08071ad000ca8802a080645d02373c80ba08002ab02a330801a70f784005a080661d00072880a60800d2d0014dc801808000fb08003370162b5003656b2c0002a0806997003bc4803e03e570011e56337c000605077800120adfdc006002d06c004808005b302781c803608002938dbb3880088cc488024408c432700003081d608020b901550c8070a0b6cc004a0829afd000590805e363324003208006d9005e7080de,
  0x9b940005006dca0006008b03210000a0801c08005177b286880720813e370013bc80d408cc95b00001c8004081e8cb00008481be0802d65000538801e01cc8400ea9f55a801aa0850a59000044829a080002f08000b504c901001c40ab38003608000a31267ec803003384c000208008f9002f68800682591400284166dc001e08001f7010ce080840802e85017c28800c10e6c002000800a7f0037408114070468003408000c702f9708012080143b0f300c801202eb18005a08000df057c848042080da0b00027080d8080011521408080020909c400580537b400e00b8b717000004802e0804f2d01f95082280802821051a20801408b748005a0baed400300804c0d015f048064080f595000a14811a080038b00b718805a080014b1acab4812c3a149c00564a471000540803cc7008a08801201cc3c0238a8e574009c06dfbc0006080157f05b5908014082889b0001b88046,
  0x806c05005d848050035444003a04cc500066b81fdc0044080244d0070fc801807b4340016b878e000240800af10192a880360800d3d0227dc805608001fd04df80827404df28004a0f138405ec098034000e080614b00e890801c0800623ddbe18801807ec78003c080219513fcb0800e080177700b434800c11146c001208012311c7608800c08009770062c08052080a7c900131481a00d45540022277a88001e6a80cc00061755900002032d34004608022210ede40800c1b38880008020378003008000650db32880480bd6c8020a0b6a7402944d20cc029e08060cd00075080080825c67000320806452dd48000e08080bd0025f4810e080715f000220807c4738c8004208381790007d481023ea5a0014011a0e000128e3474001c080586d01f74c800c080038b07d58c80020a199b900000880160821c2b0010bc801e,
  0x82692f00032080ac55a4a80002087984d000184804e08029750008c8812c0802d4d000dd081980802629000aa082ca072d540046048cc0001894df10007e080307d00246c808c2bd404001e080748d000bc08012200ac40016477c3000064f90d4003001b204005ca731f40028080c4bb00021c80a2081aa070000d880b00800b2d011b78802a08014a1003a0c802801b3b4003e08095210012b8805a5dda24001c080006703d194800c08002bd15231c800c02771400567da7300018ce61400042086040100026c807c0a0a9400d20800c9507d1608030179640000808009253fa93081d8080017f08003fd02ca010278526b7003c08a0ef0000640ed7c0064080003b0800445133fbd003e0806faf007340800a55184401460801e070066e080c002bca0000a05427c002a4373b8000c06fba0005a0800b6500e43c800808002f502458c801c,
  0x2a7bc000e080878f01567080dc024618018608154b7001794804e080017f0800265077f11005c022468003034893800300447680024132070000408083b9000d6880500800d3f001858803441190000126fb604000c0800101c9c264803ed9e5f800dc083f9d9000510804227816c01f40801499000acc80dec696e801e009c338003a0928e5b00000c8024128c1c010a080062f053c78804e08001bb41695480c4082225500123c804292c250001808003b947eb0080320829ffb0003f4800a0800c9d004cc88050445118014a41d2e400d20832bcd00011080be01b2f40012b9c7f0002a08004c701fefc801e056580000808006cd0025f080a60807e7d00051c803c08047fb00207c80720806c2901ae38803c170f1001be080016f024344801608003131542a8805a01a4b4023c08139bd000164802816f50c0002080bc450027f88010024f180014,
  0xa800802400801f0100c628801608047870008ac8014081babd00196480180806b410009bc801806e11c000a080010732c10080321555340052190b180048080cd510087d880c0035e68007408000437b2f00800401b528001a0806c6500cc4c8066082538d00054883ca0800b6f0b6a3c816433844c0024a0ee44002408064ab0006a480360573200004086cdf1000138807e369a14007842db54009608351d70001808090045120013801e4b0002c080051101b6f8800a06a1040062080118d35cd40803c080006b408628800a18843c001a14e400007215e89c00880801a05010bfc802041655400640245f4000c081fc27000324803c430efc002006cc2c006a08038d700d7a0812208004ff11d4c482580801c1300f6f4822647e6e000080272500066854fbc00fc0800833666dac80640800805097ddc800c080007f021b1c8090,
  0x54d2d8000c055e000014083cdc700009880640e739000022a5924001c08003b30800427012b95002608004e10c14f8801c08003cb67641080b04b68500028080ee000183cf63000b6080067f0025e4801c080015b0c1c4480060800805006fc0846a08004bd04051c81da0800427011bd8801008002231c2cd880bc08002a101c8a0802e088f71300008480e6073268004232f7a401860801dc5114808804c0321900008373f40000a08ac9c005069221c0028082c7400060f03900038053fc00018092c49d0000108120080015d5b2b90803c03d4a8000a080addb005274802408001c900c21c80180803d6f03d8b4805a0c4e18004e0800f25030e94800c08011d70570b4801e080460300ac9883de08078070003e484a60801d5d0007a0801ed9b43c00160907380060080019108001eb038ec9000e26e604000a922428000e08010a5001da4800c08002a10100cc8066,
  0x802cdb00402880d2023d8c000a0803ae1000f90803c0801df9001638809615c03c00440801cf3012a8480a00c7d1c006c088ec5500002480201912fc00e40809c4900200c80a608052db037ba88326084c90d00035c80181383ac0090080bbf700892c820e0801cf90007e082e80816e070006f0800c080006b0f08e8802c08008ef009ee0803a0811eab000d8c801e0ab8d00014041e580028080eab9004c0880060803db500080480509f45740054081a77d0004dc8064080061f4f3284800601b870007808004a9079e60803e080137b00c7c4805a0801247009970802a4d4c44000c1f67b40054036a0c005a0809c3500063880420823b490003dc805a08017bf0177b080a602f4cc04b238818003120804c67000cf48010080315d0009fc806e080165510a7a08028173070006c4e1ab80104026bd0000a09a32c003e4fc6a00006b9a604008a2469800034,
  0x821d510000b4801e08001f36149a081d409837df000018805c0800f4f5f1e008004085fc6b000048802c080006502d0e0801e09109c0034080290300459c808c08074e100689c802a0b09300010080617900e4f081440238f803360847d4000e22da200066cf8744003403efdc009c0336b4000c0803dc900657c80508fbf4c003c08004099c6f44808201be40002003ed80000c2093c8003c055d30000a085267900009c8038051c34001837aa4c00b404b52400ee080007fac57c880b0080184900371881ce81e624032e063a200062088a0d700007c805a10d438003a08000836a467c80440800be90b8264806008006f701f6048022054e88001e083424002405c70c000e029278007c082599100009080f80800125261ce081ea086367100021c803c080061700b25c80120800af1057870802c137f9800521e291c0026,
  0x115da001400800cf704f06080580256b0007e368c1c017c02287c003603059000189ec4a00046042eac000c0bf7e400620800e1d069628802e0804531000b94802c025cdc01980830685000a3c802806ab6c00480800649013c5c804ed34b6800aa111afc02dc080378d005ad480fac6cb580122a32d7c006486241c007e08092cb000570803278253400f008003e500b69c817808006471076348042080015108006f1014f290014080049d9166d08040080048b0086708018154f80007a0828c6f00062c80720817e4f001a08803a163254002a16b720002408016690017e880300801645005598801e03c66c008c080ac37000634816c0c570c00ec0803d33020164807208eb10012c153ce8011e033a14023c0dac8c002a507890002e08001eb02e974801e121cc80006080a4e1004cec809e0800de511da30803a,
  0x8008530064bc82e80802363001d6480020863300052058e3c0146208c40024408000a3991ab880780800e9503e65880505dca180028087e09d0000a88036080514700036c801408091ed0037cc800a4a26b000020eda7c00120806c910002388042579cec003c08002b309fe8c8006080010108001073d840100120591940064080143b003c54803e20eac800ae080202709695c805e0800407753d8080440803659030a48804008055e700682880240805a85002850827608235cf00099c824608004b100634882a85010380048087cd65000128801e0e0f5c00c40c4cd4004465f14c00044595040014adc0cc001608001c107761080180801b6b000900801e06be8c003e0af438004808006bb00a14880640803c6b0018f0802608009f50a1554801208002dd01f48082d00c0b600192080cabb0010548094133af400240803bf50017dc80060800ffd004740805c799c280274,
  0x80064d08393480120800d3d002040806c08b1f23000078803c25b1b00054081da3b0001c88042080c7d5008e4480548515a403fc08000d3018d5c801408006bb06b3d480ae0315a000280201f001380389a0003c1028b80008080023b0071c88024023dd000d20497d40018080493d000b5c801608000a305fcd080149089680046080067f00783c8032080358f010888803a8b1934002a08004eb0031b080683348e0007801d630008a082f76d0000f48042021968006a08000c1013df4803694f428000208010f100422c81547ede0c00787de434028808224bd00009c81620801ebb0342a880a20805e13007fa4813a080e2d900017080cc085797f0000388006080064706c4dc8006080151101b5c080100802051112ce0802005d460001e07f49c004e2695a80018080061701de78826202dedc001a08000974232e0809608000350f6b448076080187f02ddc88042,
  0xd02bc001843915c00340854f4100003c82ee0d6560000c082247b000ee8802667f6c4003008087590096ec8004080804700089480062271d8001a0803d9103bc0c80d808007371268bc806c086c29f00005c800c0805fa1012e6c8012031b70004603ec1c004208000490f2280809e01a62404f2080010108001eb01672100180804333006bf0800a080d1410079ec81e808026b303514c803608033f105f4208064030858003036796800620d11dc0028228f6c008401b744016e0f96c0002a080421f0047048194080796900115c802e0809a550044e88014080020908003d700b2c1004040ddc000261d491400ca097ce003740dac68000a0d4a54000608006831b8508800e0805903000dcc804008033d300231c803e0f6d40004e912fec0070080094300b76c8026080c7ff0022a8803408000f108002a1027e1100742572180016685fbc0008022fc40004,
  0x9e36800821532f40078094df4054e0a3dd7f000008800a0a455c00180808b5701080c803c08037c90046bc80200217c4006a1c65d8001e02f904000808001190b4f44803c15560c001808323bf00091480420841ab3000130801014c31000440803c1100ea28801e0803fcd00050c800c08010c901bb9c801090845400aa080236303250081d8073890012e793324009a9a14c0008c0c9b780142abd4ac00360800a7500fd38803809c608001c056fd0007a0800641002ef480720801a2d000d5880182afdb8002aa54c54003408000e338e6ec803e0803805000dd0810c036978003c0820f0b000e40804e080017f3362c480980801e4f00106c803c038e1c0028080334101125c802a027cd8027e0801369036bbc81b0082d7c7000224818404c83c00060804289000378801402f5400082080004708000b525782d005008014a10191ec8024,
  0x800335009934800a9db66000261d74fc0066080658f006928801808013f3072a48800a08b4ec500009c81a40800773015a748074337e94001c09b002300000c80202f88d40012096fb800420831d4007e08008db041618801608b33f5000054806e0800a6f01b770806612c074007e8613e80072080c037003bfc809a0800be1010a108018080032b08003350278a10080080010d0640a080d0100000d080004327de01001401f4a8003408000bf01707080443d140804600800293540888800c080024b7e45f08014080267b000b68802a08735dd00002c808a080125f013d8080c60812b7b000cf48018080a693000bb4801c08000a70407f481b808791fb0000648004730b6c00180803cf1007f2c805c0802d4d04766c806426e5e40054080115f002bbc801e0801051001380838c0800ffb006a58803c0a5fe01000010800c03c3580010116598006808011c50528e880040c2220006008071c3003c6080bc08226f10002788030,
  0x836dcd00022880080622e800522ddb6c0128080245f0014b480169dd4a800661de35c002c0b10ac00040a4f04100000c806209918800a20348a4000a1191f000500718700048082a901000080816c185958012e082fde900058c80be08000970aa370806865e100015c080022d080064700e55900a0081afe30001c8802a0800b5d21a89c8014a2cb5c00104bce7c00260800c6d042e208054085deef00003880ac08004251b9a2081fa08014e3119edc8016080000b540000802a0865bcf000054804407ee5c007e08115d90001e880d208530450000ec811a14ed30016008009eb005c70803c090dd05000018842c165e40003236f434002208097d90001c8804e08007cf002f64801a0803119001e38803408001252b4b208044080205f003878800608092210043dc800a5c1a080068080bd5f006a78801e0806a8d005824800c080052f3e680480760ebba80216b08f140044,
  0x8025bd0009f080c2082c1a700005c811a0803ae1002fa88052dddf840048043d04003808003738be6ec8064c37bfc000ecc205000046e61d800420cc32400420800971004560800e11acdc0058080020904a6c48066633d0801140947a000a8359f70012608016a9003234830e0802c35001078804c083f6c70000f081260800371037c8c801a080392502daf080cc0840a230002c88030800b58001608000bf0373ec816e08005db01db5080300802d1d0029d0805c08008bd001ec8805a08129d300076c801e02d93800121b6a64000410125c00020800a8b021ad880280800dab0fd1b8807202a14400fe5b5c28002a080153d0036f480720bb4b000602ac41000d010f290047c01d4e8005e966e04003208036cd00c298801c08069c1000e408032041ac4017808001b70130bc816a08039cd0464d880580677b80042097262b00000c801e,
  0x80050300322c8010093e17500000c814408001cd2883b4816a0831211000208843c0837531000390815ecf2fbc0022080032b06765080180804d9b002e808014081d107001598801c2d8160004407e5a80034080023b114f90802a0867a2d00018c80061d06d0001403da08001808001f7280ec8800c20c9600022080153700129c801e08a960000e0810a030029b4801c03d89c00501f2dcc00043cc7bc00120800e950096c08096da9b1400122b971000c0022c50019a0bc8b4b00000481e601cf10054008006550cd33080669399bc0004080006541c514801e03a26000180800c2f031350800822bfa0006c080094958ae48803418f420001e12cf3c001e080007f163b18801e05fe74001403424c003a026490000608001372782d480180808ebd0097ec807ea40238001a08000e50130c480285717dc00180800f4f144a2c805a,
  0x801f8501e8b8818208046d5013a7480765ce18800140807121007190802a08023a700088480120221680016038d9c00260e4920005a194ec40052046ed8000e081a3d1000194801e05d830001009f8d000961cd96400262b679800d80800377008de88132080016f0800337023dd500c0080013d01018c80123421a0003008cb3c9000040803c08045bb0070d8807c022950001426916800ba0d01b4000a08005110a812080ae081d86f00141c808a080406d0006908018084c000024b9ed5800a802968803a8d02888024c2f2980013ed4772c0020081cbcd00011c8016081e44b000138802c0dc340007c41857800323b31440016081e4a30002888014180000d2b667080780801eef010820800408004a910d3e8801e080068506e9f4807a080051505fe88803c08077d5001090801850af40005408024f7033b18815608008ad00c27480e4,
  0x82bcfd00007480c40802a65019dac801812dca4007208003f114a180802a071ebc00260309a0002a7f5db4000a0801ac90304f880660800727003564802426b82400180248640014022c9400ac0806f61018144804e243ca8002408e7e1d000030802408004c13dce78801a080199910b5bc804640030800446cbfc0008e0e5d1c003004a334001e7dfe98002008000b5080061101e939000408008e90234c0807e0830ed70000b4806c0205ec036608008331c96e081bc5c4ee800920801d990b006c80242ae134004c08054a900d41c80b401aff40126080afd500027080620801b59000d5480dc0800e3536fa448074c9b3a4001e0803aeb039230800a0966159000024801e64f980010a145a740006173ae000f0b23b8000160807243016644806208a108d000050800c2e3aa8009c020d4000820818ebf00015c814a080058f0d29788240,
  0x2cac5400080831ec002e08000bf08000c503504100240800eb1008b38803216423400460800f3102b098803c16dcd0010e084638d0004ec8014082a41f00085c800c2e504c001e21f6e80088080120d1c49e8808c0281500790277ad00006da145c003c080220900756c80480800b8da39eb4804e0803d6f000780806e08027e302a634800a080012584e130805013f1f0000c0866127000038802a01afb4002808bfe51000084801a0800017080008b3872010004938bc800680801e4f000fe88004083561b000060801e080010f00f1bc80aa040030000616d9cc0034080023901b3b4809683ef50003e0c45dc500000480460d4ce8001408002d70082c0801001f1a0001e08004b103df44816408003e51247fc80300800d550019c4808e08092470002a080600801b2f0f10e0800208089950021948030cef20c00c0040a2c02d61b16d006241064180028080024bb11818800e,
  0x7dbc8003c9fdce000064f0e3c00740802bbd099f2c802408008a500373c8028080009702f094802c51b4c4001e02a4c0001008e9e00032080b26d000334811a0875d8000a08000d30800223106dc500bc080465d005bcc84960800a630033308018034c2000ea2d7b24002408000df199e3c801a01f43000a80a8f80002a080028d3644fc801c0ba7ec002a0388e0000608018491cc014800271ab30000a09a773f00000c80aa433af800ee375b7c0030bd4f8c008c57b56400e832cbd400aa080079d0ff7d0805a0807c190002e4802a543958001c08035710004b0802c080867d0002d88012080a52900511c80d0cfe1e400322fdf5001de080018d011f0480ec0be37c04f62cc4300086080309502670480220819600032064894004608007cd0410d08030025ad000364a32440062238be0003a,
  0x8a331c007e3b0d500042081c7ef0000ac804008001911754dc80060425a00074580c28004608004450800851003a5d01049069ec000a0802c59017610801e98d4ec0050080091d083f2c80580317dc00900800d1305901c80a8080068300e664820632aec8023403a4600048080138106aed0801e0800f252a31fc800483e77c006001af1c0018080022d041f1c800601fd7000720c0a74000c25dab4002a04a340003e9c9f7c006408000e3026a3c8068081b5ef00079c8070080024b0070bc802a08135e900079880f0080b4130002b8816808055b102530881d60800a7b56a0ac807001cf44000808a10ad0000ac80340801327051c3c806808018710366c4804031032c001a0800883014cc080160800cb317a804803e034b0800841ec59000187af0e00456080008b07067c804c05d86400f808005fb00505480e808014e3074dfc80e61366d0001c,
  0x80ace10002588084081545d00051081f2080089b09a95c812e75be9002b808073e701742080180800449034d908070080bed90043b0800e185fd4002203a950001a0a778c008208000590510d8801a02a1b4000a1c9fb00044080181d08b43880240808e25013460803408035bd002f5883f00800419005b9880020800065040a9c807608020ed0a48688158080766901616880100e82a80014044cb0004c08001330298f880aa028cac002808001c905298c81280c8384028c053bbc0038057854007c080696b00045c803e17c6a800300ac2caf00000880300d3108000408001f714b1a0800e24edc400780800b7b0014e48006885e3800d0080061150aa9883980800b65417cc8810c080ceed0023a0812e081bc730000ec807e080a7950001788004054fc0006c080012508002a105b339001819063800421fc764004e08005953c8e68809208008e90024c4806008024f50180748264,
  0x8077f90089c480062c1420000e026104005a8f5d50011a080055122e9c482100800de524f73c8010101034002009277b100001480180806fd301f024801079172400d21fa838003008030a301843880020800cf700e8e4801c34a4fc007e27951000300f513000140801319012b18814204328400062d4c68017c08002830781408292080b58d00185480140820bab0003a480820801951232290803c8d7998007a08000fb080014b097b95016c0800e7503297c82a2054bf8002a2ed6b4000a0801349077880805a04a664009608004bd99246080a4081c83d001dc880b20803e0f00dfa480120cfb70000202a57400b40636d4002a0657500012053cd4000c1b1b440010662c7c008408363c5000204800608003cb007f20800e0caf4c00a8080037706f7ac81200c02540192089b95d00005080040dbc480050080050b0086c88088,
  0x8da1c700006083ce3722bc00285f2bb4000c080038f048bc48032769988003008168df001f78801c0311a0004e080064100c93c8014292f3c008818347400780946a4008001b1dc003426834400120800871006570801e0800dab07d214808a0802d89035e8080cc0800e59001638804a08037490502348054253a9c008208001bb00955882cc051010013c023b98001a02298400300caa517000004801603928800021e08bc0082080097103297080560800f5b03f8fc8412080017f01b30080080801b37001c1080607eeab0001806f20000180808f45000a9080660436c400b22cd7e00020080005915e7e080045393e80006080035b016a6480423ab3a80054080078d00696080061d3c4c002a080871f001d40806ea60c5400fc0800cc700895c806414d6cc039608007eb0072a880380a83580130080dd6f000108801e,
  0x3cc52800060800a57651d8c801e08011150844e080680800c6d00d6f08022cb7e94014a2769180090d57248005c02b6a000820800293080074f005f7d004426034402a008054f70002ec800443cddc003c08001c900e424801a0c6320003a0801d9f004fd4806e02e510003022e250003c08005572e16488142081558900078c8012081d72f0000f0802620789c00480800617002684806c0801ce1136d8c8100080123718641481da08033b901978882040541e0018c08029e30006188008080db110007e88010080006706ad28801e66f93c006c080045d699fe4801e080015b1c9cc880ec0803ec90164f0829a0803e09000934803607d290003608dc3fd00001c805a0800fd30011b080c00800b570e9ad0800405d07800680800e5723f5488012081768100274c80160828e3b000468801e08013df01659c800c03f474004a08078ad00dba08018a7c750003008000430cadf0805408f5b80004,
  0x8035a1000930802a080078b01d39480020824b390000f8801e08712ab000044803a0206e8005c08001e70080308070081cb9b0011108144a06b18014684e32c00940800fa73fa314823c080417700048480240800e35027164803408008bd002f4c81461322600034080029500e4488186080c70d002c4c81ca082b98b0000f8800408080c900309080620800683467f6c80545ffbdc0012080c3c7001d008010080421f038160801a3dcb6400be8ec170005606b7ec010c080c0ef0003e4809c080524b0039cc802c0811e1b000124802ed37b80001e0800cb9055b6c8038080dea700206c80de080074f2932d882ee081bc430008cc803a0eecc8002008067450005a8805808007c30072d880620207dc000c17661401560801b7309643080161b5484008601b7280372133ae4004e0c22e8002e09c2640024078c6c0090084700b000084802486cff4003c080d6bd0001a48036,
  0x11a8c8003a024084003c08022db0e51ac80546bccc40014dbe3e4001021bd24005c080020900dd2c80280828e190000b4800e4003b800300976e8006a07cadc003608019ab099f18801e0800a630019748014080fbc3000e448012080019108001bb046691001c0595f8007a080c9110009c480cc12a0b4004033a5e4001e0b3e50000c129a08000808017330852f88052041fdc00327f7740029426f818003a085bf850002dc8036080862f0014588066080082307098c800e01b2f000a0bd4710004a080756b000214801c08001c90528b4804a080999500d450813c080004f08000536919c900f25530cc001c0800aed00b07c80180448140036080007103168080ba08002d70454bc80ba080012564a3e88248081192f000ce8801c32bdd00048080009508001bb08b141001a7ff1fc003031b4dc00521845480018080063d00da888038d0abd8001c,
  0x5c6a3c003852e1cc001c062b140012664b300030021ab0008610cf04001c08004bd03bd6c80123fe3b8002c0819009000530800c082cea500026880103ebae800200803d6f0026088046080d6af00011480440801df5004bdc8130068874028884b184025803303c0408148b0c003c082ccbf000144806e043a60000679c96c00465e4b38000e09080c0036521cc0000c0800a4903b998800c080042d26dfd0803c08000ad1068f8801e080280d00df64804c01b62400746d19bc00544af5dc002e11ee180054080040903c270803222f1e400525dbcb8000c06cbd002d22578fc00b20801c8b0039188050082858015608033410006448060239204044208779ad0000788008080023300a1488016381ef4011c064444006408020770026dc80500e26ac0036034790000c,
  0x80010108001cd01d18d007c04eedc00320801505000c888006048db400284f716c005c08263030000f4804649f8a8002610787c001c0841c650000e4800608001cf10a3288032080403f00523484e60a66d8000a080e6750003248018080815f001adc802008003fd013ec4806a0800923011d0080260800a99002354812410000835d0a5c801e08055f3000690801e01c50c008646d218006423d9600014080358d00deb8829a0e89f400707ccf7400080800f2901aa2c801608001911f7cb8801a05fbfc000c0809ebd00085c803a0800d3d03f6a88056080041b03b5b48022080017508001990bf3e9001ad6dfcc00f0275ce400580801b3101422c804208013450033f080c0080d04f005910851e0800b6fb2e38c801608039ef00664880480803bff0038e88014772a30015c08039790050a881f208003550406b4800a080003b31ae2080a40f0328000a086001f00009c80188055cc002c034d0c0010,
  0x5cc8c0001e41ad4c00ac080492b00657c803208023bf0014c8808e16aa0c004e0807b370004b081440800cf70046f8804e271fd4030c08080a500045c81e608004453ca158806e082f705000a7c805a03f12800100800463005928801e3b83a40032869e180042b64fa4002208002d7809bb080420803659001c5c802c13607c007c0800115069714803e080020baa3660801e08006470b9a6480300285bc029e260ec80032021f8c0006080139d060038800a8c60c40074200fbc0004080177701e69c80600af10400080811be70002b4805a080125f001af0807e226d9c018a0800fad045e40845c860b08004235280c0018cc1ddc000e1e0f08003408001a5017f7080020803635004654803c02c764001c08cfa6100003c801e0801f0f000960806e2db93c00480413e40082136590000208243370002a483420752f8002a,
  0x4d3c4000c6b54940050080230b00f63481f82dc0a401aa08013af0070b8802e06aa04003c429e4c0030a5df14002008001330946c4800408017270258cc8092080da05003ae8837e0800ed1001ae4805e112110002c105b68002e01be1c002a06826800e45ade60006661f1ac002a0801aa7059e80800c081006100091880360650940068100052902faf4809401b15c004a05fc900028080bb3d0004e0801a08003a97cd29c81728e0b4800f808032090154e8807e0832a5300004c80b8337d1c0176080028100fac08372080134f01613c80d808017b91093848028030804006209b8b8000a080254b0007ec808c212b4c00220800a7f0070988002080031d2ab7bc8028088d3c10000cc801a0800eb1028be080340801df5130db8801e0800c770064a480c6321db0006e29c674001608eb87100004880260800be1088e1481b608008ad0067908078,
  0x184280000c080353b001478802a14e84c0046084df050000d8804e0826491000c6c8032ba93e800185f8f7800546b227000f408004cd05a5888014080079f01cf60807008001c9021e40801a0e2dec00041f07940038100cac002a0dc9c0021001a72000d20f56a4000405199c003602c32800d8692658007e08001f30583a480a40452fc001824fe84036a455e50004208105e90001d48014066cbc00be09c438005603592c00100800cb90a026c80b402d6cc018e6918c8000a29ea1c0038081392700118c800a019f80000620f094008a0804333008220800208000c124a9dc80cc01e5d401a81734840098848104005a08061e1000370800403dbd8001408029870377e0807c08005930047888002080082913c2d4800a7552b000b4080035f032028804a19c4840148,
  0x827be300099c804a0804bad012fa08162083e7c001008015cd000b4c808a0c2a4800140800ab5041200800a0d476c00320810123001ca8803a55da84002c080029314b78c8006c2b550003408009236c3bb8804e509a2400b6080002f22fac0804217920c02022211d800381bdb38001806129800940801b5500e1f081e04ab9b000201db9d000be95681401e2080019106bcf0803ac67a1c004408003d705538480a0080003d83502c80fc205194004e0800049034da0800804e5b0006616eaf4001c088014002408044ab002cac8026030028006a0851dc004278342001280801e4f05609082dad9e39c002c08009890069bc806a8c07300012cfff240014080402b00287c80460d92780092080070902f3a4811208000953043b08356080386f0004cc807608015110bd58880980801039001918801e5a991c0006,
  0x39345800220417fc0002080119b0033b0800a183a8c00721e21a8005008920ad00012880480800493009e9880a808227cf0010d8800a080010f0800125017ae5000636b71800261f67bc0078080074f12ee0c803c3aee74001c080033700b004808608a1a0006c10667800580802f4b003c78808a06a53c04d008025cf001e648370080280d07f0bc802c045c8c001203b258002abadd1400460826d290003788074080549d024b80804008001010800119140d01003608033ad05294480c804d7d400062cd958009408417cd00027080c8644d40001c0c2ad800501998080004080074f02b9208012080030102a984800608008c304887080140800c9d89f3d88028089e42f00001880b0170308004e080146b142fb4812008121c10003ac8106a6d73000429afa34008608010b103dd2080ac1c936800ea093d5c0414023364000208001250800679018aa9006a,
  0x80187702a49c83960809e870002308046080000d080011b1e3e1d001e080022d26a4088044081133b0001c080ac080003505a16880086138f800100a0a88006c0826e810008a0803801f6100070080715f009150807a08821030000ac803084fb0c00be0804fff008ac080440b3b417000008800a080147500285c804a080e4c70008b08208704a0002fa08005650034a483f0080022d03b4b480120800be90324d8807a0a3694004808011050d3e4c8004080027708a36c801a080230300423880360801169185c3c805e08024c50544e0806608c2a61000054801e4eb7a800540800dbd0157b08002080040936a72c800a080664d004b78808009ff50500000880360a73a4001e230b30006c0727b8004608066610022ec801408022a30056cc80a0080a3ff00a44c800808003e508b78c80722031d005b6080220900b9ac813208092c3001fe0804e026de4007a0800b933b46b0801e0e4e44000c554a34000c0800a210140ec8036,
  0x1ab1b800d40801b59012ad0800604d4f400be021d6800c81d01c800dc0810c8d000d20808c080152514b798800a080018500e7cc80083917ec000c0974fb30000148012080004f080051109dc1900040801421000ea080200800955049e20803a1bce94003c080635f000b34812e4d336801840315f0012c2f5548012e2c1d04022cbfdf9c000c21eb44003008015650221dc80aa08009230230788084080010105b550801e08010790016ac804e0812143000c08806c0bdd40002208003a102e97480260803565046e10806694597c0066bceef800d003e3e8000624d6d400248213f400441e2dac003c08007c300435480160801381001848809c08000350666c0803208000a7080016703193500f008013af3456348004080929900ba3c805002fb940244152f6402e80800503507f24803e0849945000280801c024ac8004a0802c2300d01c801e08006070b2978801e,
  0x2fa8ec0004080010d5a5c7c8084037974004a1af8c0003a08002e708003130176dd0030080107b342a748026080253d025ca08028081cce5000270802002995000360ae6ec00d003f23400320835f9b00076080125b4ec4001c08047870022bc80204bc40400180802eb107ff34806c01a2f4000c0822e1300028c806a08006d301743081b021eaf0010a39625400a051279c011462d1a40008061e74001c0838a8f00012c803008022f711cd0c8066080042559de408020080004308000c7138e810024085c7b9000038802a080006707a42c8072916c00001008003e5006ea08014176fd8003c08237430008c08028080025701bf3083ba023de4004a080160f0229b8806058263800240258a00064115d28004a3d92f40028954cfc002c080434f0038448018469d74002e25ac7000020997dc00ea08000470800083052dd9005accd54c0076,
  0x424850025e080006108000b50449e500d201f27001f20800905008b548016082235b0001e0803c0801639016f0880186eb3f8000e0801d9500cf5c804808001f70076ac821603e7e0017a6e0d64002a08054710121e8802e129b34006ca3b42c001809ff84002008052db00d8dc801008000c7dd62ec805408021af072ce4800e098d8010000108010166b3000240800fd900a7588050082fe610000c8841e0800aab0088d4808a080227300d24880de0800be100261c800611d8700098086180001008004c100eca0802001b3a0004e09c522100001c801002064c00a8080035b03513c804408002cf01f9dc800c080eec100028c803c0e9734000c3cdc240054140bfc03ba08005270079788024089896f000080801603df2c0030280000396bac4805634f7f80040080031d1c0c688024080128f01458084ac40ff88005214b7c400560800a4909d5c88070080012501b0a8804a,
  0x50d240030080013908003010388ed036049241400e4c64854002607b2c8005e09408c001a45dc88002a12bb040066042598003c1051c0006c197b58007e0801d35000e5480460800685005160803c121b4800183f72d8000c01eba00072080132d06e454802c0805597003334802a080815f002b108060080af27000230804808006dfa8bfc0808a08002d7071fd480721236c8004008169a500100880021e6dc4000c0817ab9000814807e08039e5000dd080060800dc9003cac824c0803aa90026148058c2f2a4003008006417d043c85605e645c000a0800e1d0014e880080816ff9000b08800ad4de1c002405b8b4000608001b70ecdf0803870d140000a08007b50b6184800e1bb83000a8071540001e08085d300108480340802ecd00b27480421bc85800503180f80004d90830004e0807e470027b4807e08006adc862688164,
  0x801da5000830802257d314000e250010008a080118d04cdec801808014b7034ad4806408011a5000f9c802c9e67c40004c1422c001a1513100034046938000e08b7fc00047e644400240800313030e04801e0560a00014028508000a0f035400263a35f8005a038bac001e0d0928002a11c47400540800233012b44817808003f5a31334809617d6f000a80798c0030e0811461000c048240080413b03b5c48162080cbb9008860800a081dd9b0000e4803808003f1751e4480124768a8005208000830800647039865004a08020c502678080220800293331494801e02460000020815ec0012081831f0001d88052080092303f5ac804a0453a0004608003e5080064d00552d001a0800c0b012160801601f2cc005a07470000980801a03002ef0809a8df5dc01c208000ad024558819228233c0014080a88f0001548016284ee000d2,
  0x81714d00021c807207704000ce2732ec0012080015d22360080424c32c4009655d8d000066508c40018061d4400467ee3b8000e080074f003d248084180d1c00820800d87002ee08050080e55700014081ce0817849000734831e080597500462880b204dab400cc08044f90025a4801ecbd0f0001201a7fc0018032fac001e0def6000120801229010c2c802608006a100811080460808e7f00189c809009896400060801b5902dd988048080016140ccc880840816b490008a080d80285f0003e082574d000d5480241cd45c000653b820005408021a10040e8800a080f605000114802019ac44001e080069d08007270026990040080068305fd78801202a2ac00d4080326b00b8dc80222874d8002c233ec0005208006850046448018080435705654480980363bc002a0805dad0061d885c808001c1d2bef88438080062b01d118800805f7080054,
  0x81c0ab0006188014080010d08002b30100410004089c5a50000188072ad52fc00b6080166901b328800c02ecd0002a4283a4000a03ed18004a080134900113c80be08037ab0122e8800e1bee2400ac080134503060c801e08015b500265880b06e1ba8013808061ff0002d885d0080015d00db3880b408037f7001a9080cc01ea58000408009050592b080502282f0000a0800ffd144b948042082c0170002e880b0c59e78002229a804001e08011d70013c88018080240b008fb8809601a22c000e081a6a1000ce0803c08018e5068698800a080013301704c8024080042d191bd4801e0801169007410800682a4b4003026a21c000208008cb087620803cd5e3a80076305484003cb465ac01e20805d6d000400802e039a440348081f36300021c8168087924004808001378827bc801a080020b019880811208066eb018f0c800608011150027f080ec01bcc800460803d210386f48024,
  0x80031d017f5880a814539800f208004b1005d7c802806bd9c002008270590002a4807c0800fb30e11ec800c08100b1003cb4804a0803871018dc0807e3b2c34001c080327503054c806808000c5066154804608002ab03e730817c06d2c805320257dc0008080222500152c80780807f31006cd4804670fc380030115338005cbb61b0000449e1f8003808005990dee6880280813c25000438801e080758900182480180308ac005608005cbc70f1080be024c0c00f00800f1701926c801e01ef78000e0800b3f66931480180854d7f0000448006080048b0044608024090aaad00002880220801d5d0055bc8036080b07b002bf88140169a48000c080038b0b01d0803408bcf6300004881040801f0d0526a080960bbab7100000481ba080e2fd000e40803008001b10125a083780800dd506eaf081ac08042b5001d78809a08022ed018594808c08257b10004dc801008038d502e704802a5aca0800322db0a40046,
  0x7b4e6c000c08026ef00d3a48026653e78000a2de784000e080118d07467880760802b9700a53c81020800949002bc8825802d5b8039c1c6800004e0803a310004748080336ed4000408050ed01c6d4801239dde80020548f38000608136c7000e84802e080a7150005708030080021d0800565010a11005c0543e800580800871366df880380c3968006611e52c00ac250e84006c4b79a40140083e0d10002448030086559d00003480244f9bd400060a5988000a080085f00954c802c08001f7080021d0aabc50024081f74017e080015b00bda8817c086980032201c8e400061b9db0002a080a421000abc80aa073e5801240702c0003008004cd02a1e08008080ef450034d0801e08020b1008a5c80360772580046080227f008f4c801e034560002c119098002408928ff00004080460800e6b2d8e7480320a7f50004239f65c0052,
  0xb4ec98010c879720030c08018770d5498803823807800f608d55c005808000b308003e5024f6d0066080038f3247b0808a02d0840006080138100ce70800c0243d8005008016bd09a67880121cc0fc002e0bb608004e080208900cfb4840834fc2c001420e444001208019b10141a0800c0834235000058804608002e30116dc802608003fd007d90807008009f502a6908056080123701b7c480160711a800080809cbf0011f88054085831900010081260b27ec02f4080082700453480cc0379b4002e0648d8006e01c4ec0010080477100963c800208043c7000aa8804608001af090624808a08069d3003228800e0800a4900193480040800b3f60bed480a22445f000181468e0000e080b16500025480d20a4ae0006a6ba81c00060800d2d0a5000803c08000610351d8802c63cdf0001e0802a25002dac806c08599b30001348258091ad400d8080bf930018bc8028,
  0x57446400982aae4c00580800b1b0147e480800f5d8c01ce096a2800c0025d4800280807c37002838802a01bf240056080011902aff8800c080661d007160801c080090500ecb880120bad2c002a0de7b00108b9f9a000c27fa174008e08001bb21390081c248f0e4006c080041903ccfc8362a1d46000120801d210035ec800a08001e78da5a8803c3a2f90000c08007e117da9880120dd19c0026b44ee8004090ec58001202b59c00aa080580d003130801008021fb0d3b908018080489b015de0802408006cd0c3a0880380802aeb00218881800a1a7db000008802e12e43c005028a5e40010080392f001644801208004ff005e988050bf159802520801319205c7c811801c11c001a0805e1b000340800408002dd005808806c37e06000500836703000140802a080038f008234802e08096fb0005d080420803a6700d6bc801a026f480090,
  0x1e4c800380800bb90029d88018080244100399880280826b9d0000a8803e08008dd0abd3c804e10687000a00800a5705a09080320801f7500e3d481cc045c84053408001f7b1c35480c6080148d000ae080080800b295a9fb0801c028b48001e0d551c000273bc980048778798000a080026b0189b480207feefc006c04960c003a08000891f984880148e1480000c19ef68002a0814ad300230c8024080f0f700116c80d00806fcd001c74811a0800cb91e67988126020784001e08033830023708014463fb800363ca24c0024080102512e62c8024080050314e54c803408000474a2cbcc02008c50c000608005db192ff88090113c48008a02102c020a08049e70003b08364043e7801641171c0009c0537980040080097703cb288036080001f0b553c8006080177702145080028f2d5c001c08047b100084c80320354100004080128f2de6588012,
  0x80ed3d001e68808a0802f2900c284808a08012fd3185808076080a6cd002bbc800e08009890550e8802808092bf001998803008002770d83d88032378fac00ae2084c801804e8e4804d20804513011a84800c08203d100095480620821fbf0001e8808e08022390b23bc8026020aa0007608173330014dc80187318bc0012080899b002be0812245d054004808002690091cc803a080857b00e208804e080265900f5dc800e0a4260002207ac04006e1f81c000660802dd301e154803014564c00dc120a4400e0081c09f000b84807006150c00c80815adf000d64813008002e306329480f20337480058080004f0800101112c390048080010f03df68802a028ac40122d632d000520d833c011408006533a12a4810e0896e801ac08002f501501080dc080e48f0022c8805008004c7019288803c03218000180a2970004c2734c8006008003b3051948802602167c000a,
  0x14f098000403dda0005402119800f8078488005408006bb1709208396080015100cc5c856a0800025062920803408000134abcf8801e1901f4004e83fee0003c0800dd503b1a8801e0808e8d0004d4802477b944001e0803457000c1880380f584800ca13d964000203c7a000060a92a40094080508300516c8018093580f00000c80080f0e24001819a914001c0801ad706a1f48008083154d00008c800c080ed55004994810c0800cb5001554803c080160f13743c8014080143301c2648022058620001808038c90005d080d4081297d000c08804608078e5002274800e080031d005f6080280466b001da03063c05360e70700058080001f080038f11418100cc0813711000138809c01aa900026077f8400040800209bf022c80c60ad43000c80800241089bc080400800095197340801a080044f141fa48040080895700048c800e08003290182308006062bfc001e,
  0x184e80004e433b8c0006391558000609914c009a091ec5b000018804208005cf004434804e080189b000eb880a2080a10b00a5b4803e0813f990021b8801c080041b070080813a0814fad001ad4836a0806b23006678800203311c000c01acb4001e08009f746112080700809409001200805003fe60000407add80018169f380146081341d001ec48082060d9800c824b93800100801169001cc880500802231002b288006076a8400280800bc300693c80780800b3f8e560c80182066dc00f6db7c2002580803109001b30841408000b319b0a880260800a6f02adfc800c080766900476c802208006fd004b6080900802a55003cc0800806fc7000460800529c107dc801418dc4c007808120e9000514804e9865d0003c042808000a0801aab0749c48072026b8000060803d91000b64804a081d18b0003e08084023e180040080010705cf8880320800a4900194c8006,
  0x805f0900036c80b01ebb1c001c05ce5c003806323c001c0801f0f00a55480a801a4b4029408bd55300003c804434dbe400420800427005f38811e0800511005f64801408325c100076c805a081ae9d0006e0803408049e503e92880080801625010bf8809008080e1000d7881141ce62001da08046b100041c801c0800ef900a0d4801a0802f7d03550080340807211000258803208000bf0166348036086054b000098807e139dcc001c08051e300b544803619c3080008380e78002212aa1c00680800029080018d27134d00fa119490007a08018c1004c54805e02fe20004202b14c00960800125575fd0806e1f813c001241b57000e25b4e2c010e7cdd900360177e70036208001670ecca4800a7d29080008080c9d90004b88060b897380042765ddc003a080017f02d0908006119ea400320804eaf0103008018080588d000dd080884f56c00020,
  0x800e9b04d3cc81b42b93d401a608003a90048588012b30e3c007201b910001e06f4f4002e02bba800180dd86800300800239080023b06bc8901565c70fc012c05801401980800557014ab481fe08011270136c88068080085d002018804c0804739002a30806c08008dd227f88805c0801b310015e080280803605004a108014443c9800cc219fb0015c1958780082080049307d28c81dc080406d006db4801804c664000612ce20002a1728d400040b0cf4004214af000002673924004c637efc005a08003a991cdd0816802dea0018c0803f0b00187880960800805059afc805423e29c00389b4e8c00120801613093aa080c60805243000ab4819008000df02718c80020807b77002fb0800c06fa78003a080009703ebbc837201ddc0003808001e70d07f080185832a00090024880007008005e701b12080621000557008c548010,
  0x8046e50047fc8016080006b235320801209e130f00000c80aa0ccdd8008808003e502c5c8806c21a8c0008c0805539000bc8801008101bd0001f8816208005ad1054d4808c19930400a815b7ec01800818b15000ee4815a0800ceb0075a881705af2680018c2db7800160800fd10166a4804a04a7580028ba8748001a09f10c003a08137c5001f2080260816097000154808a084c69300020081b40806caf002898803009a098003008347800021a725c00f608423b9000088834e08014e3075784807811813c0040793dac001445494c00ac08001df9b20bc803c083d0c90001a4802c0b215c00040291540042814500003608364990000fc806008004bd227f3480065ec7e8002c3acc9001800801afb0157f080160923c400080800cbb01fa1480460808ef70011b88054074d0000600800c6d02bbc0802a315b640012080553d031248800e,
  0x3573c007257fa5001026a62fc003e735d9000880340800098080471700d0f08682080cac9006dd4806887dfb40016596f70001802d720004208002810cf3cc807208001df5a15d88048146478000e0803be301ee0c80360802bf9026ce080482be0d0001c089da80038080188f002338806008005d53395c8801c0800b990094b0800c11e24800a8085328b0001988002187964001c080139f256734809c080007104ecfc816408004553e90a4800a0800db7001c988002109964001c2990640008071ecc0016152ac0003208004099bff8c806608a15cd0000b0800a080166f00a314802a0800eb90021788038080063d05c5a8804608015cd0084e480f206285800ca0439bc00fe088645b00006880ac080015100d7a0811606bfcc0142033450015c84cdc800480800029080006508e1e900503a653800a20770e4004c28c26c0050,
  0x1d1564004402ebc4001e6d8f2000ba085583100013c84f002bbe4000e08015f70075b08028080038f3144608012080001f08002a171820d00020272f800341402b0005008130b70002b08010038a90015e4bc1340030080599f0004f4800690ede800100800ab5067db88002c12004000a08005930036f080061436ac00ea08049d3000810803ed4762c00ee08067e50011888032a5d114004c08007eb02166c80a2020238000e43360c001087f29400660803f590007b080024a8b2c0012315c98001e081215d00029c813cae4f44001808074b101749c8296080016f2bc4a882622ebf0c006e2f1aa801080863d25000238809021ed08003c085d1eb0001f0804c033768012808054110084b880589921d800b4080019108001cd0e9b510014082baf30000b8806c0801c99067d90805806d5c0003208022b70194cc8028233d0c000c,
  0x80002b070bd080f40804bb50234488084081d7a3000180810804f3b001a608004e14ac7d48004052c8c050608000b3512b1080482dff80002e0800047080023b2941ed005403dadc00440801e950010548016b5c938000201eac400c40c5634003c061134005a08006170732308002080ee7300013c80640cfce4000c031b9c006e3c5770007808024dd00202080720808261001924801608004eb00cb7081520800e3b04d02c81002da25400b0022024000a0804b6d0039a880bc02e6c0008e9b10cc002a1332f0008a08005fb00c06c801e01c200000808001eb00835080160801fa5023eec806e3eff080136dbb67c000c0cca14000c4b43a4004208004a90752888012080008301ddfc80a408007b5010dfc8006bf26f000340800a390502f8805a0800f6700a4c48018239d3c00240801537000b0480a408718c100003480a808023bf00275c81c0,
  0x83ce9b00006c802c01b9440010080044f00357c803608013df00dcf8802c080006b14b5a080060a5df40040080357101fd94800608024d7016b188018756528000c08005fb4b4e00803801a1d0000a080026b02709c801801edbc0060080c9970059c4800c0800b6f011fdc804808011814e1c748006080136700160880680538d8003a04710c007a0bafa0001c0443580066080c937006d14815e0a17a001c008007e1011d60805a1ac7cc002a080035908fce880080a7654d00000885f80b353800300b4288001e21fd8c0038080d26100016c8012cdd348016e08010fd05ac4c8006180000d6e39c0803c080007f6108b880040808fb900f54080200810d63000280801e0804a57023adc80220804357054c008030080080f0083a0802a080357703461480080249f4001e50ad000088070bf0000208006c50e13ac804e13d8d00082080431f035394802aa807c80044,
  0x8003ad00570c800c795f24002601e2e000060800f4d051e2c800a02f100000e08083b100782c802a1f049000600807ead000370807272d0240012080097793c81880520802fd104b3e4801a08000a70800209030d91003c5dc3980046080374f02e20c800208004ff008f688048081aaf7001ef880120806377000c8c81f2080bc3b0001908156080547100187c8594080164500cbd480704a340c005613f7b0001e081122500112c80520397b000360801e1702b95c809608002c5b6b128801408004b10b90b080242cc2e8006c0800bfb003e508028afb8a0003c168318001a03e9bc0028054054000608419800188e33c8001809567f7000018802a0802a9707614c80906ae72c004208002390f7080808c08076df000f288084179960007002a780001808008ad049e90804a34ac44024c9ef96c066c080025f020dd4805823e28400b603d0f0000a,
  0x185f54002408017e1001774800608003c734baa8800605f4c4002a08041bf0188c880288b2768006e0800b7b0089ec8058080890b000654844c08010c90038cc81980804451013144816e084ca93000098827021642800160ec4b400440807b7100039480460b0628000c08002657bc3c080200860e93000100806c080016f0732f8803a080066500890480360825c2d0000a8805603016400041a8f8c001a1fb9a0002808000590b1810801808005c99c15608012080207d00201c803204b7a80016084f6d50003e48030080010f042d74804e0800dd3002e5080b6080004f0800175089ef500160803be3039d38832608188830000ac802e0800071883170801410d1b8000a3688740030305a6c00da0825fbb000820809a0d1c4c00d80818ead0000b484da100005918b1a8803808b355d000038804c040e0000380806cf50101308052080a8b500045c807a13a5b8000a292b5400261e9db8000a,
  0x801ff300135080067076f4002c0371e400100bfc04003674cd60007e08011d100579c800208083530006e0808202574c001208017ff11e998801e0804aef0009b4801e080296500150080c0080016f08005150142810032b35c7c002a61c348001c06ccf00030084bb21000030800e080832100043c80820822f9f00093080624519c4006c02188400220801813229bf082961b631c01660807159000f18805a72ceac054c0559d4002a080007f0800097039559001e08002957713fc800808002b30544b4807e0807efb001f10801e419554002e080172306bb9880840800b110065d08048080013730d1a0800e073eac002a7bfa70001e0273bc000a058b6000362186dc002c080132701a69c8010080015b0261fc801a08058bd000a28801c080135d3e4e1080200f3610001e08ad5400f00420f40028082d21b000294801410bae4003008018e50013fc8018,
  0x3140ac000c4a412c004208003fd01050080141b7738003c080060707916080880801dd7000ab0801a056dc4001e080023b0096a080481ddf10001243826c002202f7a800141602400010080095928d8e080a4081f63300042880e2080624100b3c480180800c892ac69c8006082763d000078803208008697130a48064080277706a89c80680800ffb0d63cc819e0c08e000f00800269006440863a1ee4cc004408108ad001d7480ca0801b310440d080600801025002550803c02374800b608032c900cb84801611862000147580480016114d5c00181d622c00483593dc000814dc7c0028b081ac009c7d7aec00260801b25002408802a0802d1d000e3c801c0834e290000e4815201b6e80522080025108002cf03e825022e0804855008c38801e08082f90149a4805208013eb0a945880960802335003d8c805608079390029e080480831ddb000070801c080e8af0009d88084,
  0x4f47980072080307d039e9c8054080024bb891448078080636d0020ec827c083511300011c843c0832a95000204801a01a768000a0960e2b00000c8020034c9c00460800d85037a2880a85974f8001e08001cf08007730081cd000c0e96c4001e91408801582c0f48006a080146f00da3480720e0370004408007cd00afa880280808159016c988048080051b016ae8809c0800a31d6bc3080440375b8002a0809cfd00204480461ed9f80012079ddc0014080222100bcec802208038e1001a888012080002b15fedc809e0800eef0014a88024080bd9d0003b0800a23f63400060856b000a808845810000c080a40c2b48008a0b4e9c020a168d3000dc4b7608049408010f100a990800a087f54009e20c7a00070603fc00038085b44d000050809408003fb004a5880480823323000258803e03a90c001c080007f04176c813a0800e212f15f0804008011814d3df0802a,
  0x800cfb041e48831e08057070004e482a60808c39000410820a080023904ace4807008005bf006564801208003df93214880240800e870038d0c00631b57c00081f414c002a08009c70035e080100800be93186c0808408140db000c48805c7f2280001c22c8a8001a0801cc9034b04807e08027170af4a880d82543d8000a08029e9009894801208004a3003690801808000a7130800803c0800241053d788032a3a7940058080125f0013ec80900ba96c0068083f09500004c86280808ee700027c80b037d494000410f44c004e1e1530001a084b6d70002ec80f471427c001e08024f70041b8800c188640009c08015172b6c6880020802e37003044800a080095f0050d0803808009ad1ef2008028038d90001a037bc40022080014b1fd8c8809807cdf8003408000592177a080080800d87078410801608006230b34cc8066080042d07d1a8801408004930c6ef0805811c7c000c66b6bec00fe,
  0x8001e713fca48018080fd550017dc803608001010165008006080009510956c80420803745078e10801808000b5047ac0c06809322ab00001080229f8fdc005c84e86c009a080031303c9c0800c08cd48001e08072ef00030c8098080020b08002c50183dd000c0387c4009c20083c001608006a33c66c0801209879c003c6bbd040014141694032e46cce000c80a7097100001084aa13b8540042318b7800100ec838000808204290007d880460c3a5c00560801169004bb080b8080f8ff001aa0803608004c10800515004a7d0006080183b22b018803e080029500f7e480640fae9c001e0815e45001428803c08002b308007d300591100300802195022b90800c08142a900016880120802c3900771c800e08110c50006588048c1fb680120081fd2d000aa8800a08033f100810c805007b7fc001c28e54c000205feb80046147cfc001a2c31b80048080b65f00660881c68b6fd40032,
  0x801b9d0fff3c80020805381000590804e4a12e4001e150ec80012080ae490015dc80600802dc7001d0c800617a9080072030244007209e8a000600807bc7018520801208054f7004b34802a1aba7800641477e000380804b43004510800a080010d5826cc803c8c418c027e08026cb00585880ccb909f0021a080055700378c815275b038000601a30c008208a67800621522c400102d0c0c002a080005908000fb0c6cf100086bbee00100080438b0040e0806208d0c4004608025ab00129080f808000a3080023901d7e1019c656fe8000608007093fff3c800e08047510103c0800c0803413006128803a08005d50181a480967997e800300836ccd000258800808000bf01d8488006080404500f9048004092d74500000c805caf36c4004e090a30005208016b501b86480480a9695100000c833208000b308002830398c901da081a25b000094819e080b5ed00239880f038fe580016,
  0x27538800d8084ca5d0001c88090081fd870001088254056830004208001eb012494802208056750046988042080430f000f3c804e08012b3009d38851643e6e400fc080eb070002dc80663274f800540225f000141646d800060800c419b58c4804e02d08000600890be9000040801e08005e70044bc801814d254004e10001c1036d58804e080033d00493c8088080062f08adbc80740801ce10081ec8034080022d08002f50126fd000c081a0cf000144801a1b2290005409cf871000008803c068f90009c0dcd4800d208103cd001d24800c33722c009c084a49700005c801e1160680006087181b00013c804208003fd2583e88070448ed8002a096215d00000c80541bfc6c005008020890e31bc801631eb10046208006a1798dec80d810000430fab9c8174080f91d00012c8048081ad3b000c24816804677c00ba080050300dc8080380835a4f00077080100800cb305bef0800e2b6a840010,
  0x855d63000064806434d24401920298c80002088486500010c8078b79b9c000a01d1c00068080634f000790803c08011d1171158807e02af140004023e140054082355b00006c81386caf2c005a0801ab1078e5880c60c3bc4000814995c004808021b503b96c80a8080359b0006048018021004004208001a500a028805408079b100589080880800469016bc080860bb38d5000004807e08009714a4368804e4e8b3c007c08000e5037df4800241f2a0007e8d24bc00f0080ef63000e7480122eb1a0002e08338170008dc806c539e5c00921a192802f80800fad009138810a08007b507b9ec830a082662f0001508042080582d015a148066049020001e08006fb012cb48002080159b03e060804202e4cc001808010a50024bc801c0800095035214803c0802c57000834807a0800151031fe880127ca254002207416000440455a800243ec8100064,
  0x800335028e50801c2b0188002608022850e8114809c08004cf19d834804208021130007d080e80800bdd0287408030321ea00030080d289000600808c080222b028468814e2d041401ca2c7ce800044c5870005a0800853037524810e1372e0001808001eb0820b080ea166c2c002601af900016cf52bc00305cdd5c012e08315730009e8800c073150000628c3dc003002334400240800d8d24ddd4801208039dd060898803008007cf051bf88084080275f022130806a08045f7021d5c80380809c650002b4850e081484f000270800c08004070142088072081c9f90000cc80080800ad99e665480780bf6d4003008005db00b4dc802a084dd3d00004080120800c9501f93c800a10795800265bd99c00ac0802063019d3482280abe06100000c80060e2ae8004208004250236ac801433a27c00b40c052c001c08001371ad054800c081cdc5000114801a0803929008570801e,
  0x80025f00732c806808046a9012f448148d2344401d00a07cc00f4082a98300017480380803ec90034348004266d3c00ea0800df30069d880980800f67008dc881da08026ef008f6c82a03e1854001626d9480020ce8dc8000408016f900b880807a033194006408016f70edabc80020801091007340805208000ad01fbcc80360804a81015e70804aa5548c006a08e5faf000048801a32d3ec007e0801337002558803a08007cd00561c8060080671900060c80180806e450048cc801a0802f45005a80800608005cfb7a444803c177f14001e0805d47010540800a067f5c028804c854002a08026ad05395882be0924240032c43888001608016bd09c864803008004bd020694809c0dd034012603a8780060081222f00283882ea08008dd0019ac801808005ab6a991c80700807ca3001e3c800e26ab980024080c7190009b0800c440ee800420807a59000214803c98879c0036,
  0x803a2700925082d663ec8400ae08005cf010208824a080011b080045d04551d007e0460c800140310100004bfcbf800540811e5d000fc0800c08a8e83000078800cbc9bb00014ddc25800100800b1b01bf188006082e6cf0001ec801ebd9f0000320805135003cbc802e0800b5d005640803e36037c031c080025908003730319bd0066080005916b840802a082afd100068480264506a0003001e7400004080319f0146e880085417f8003a080026510ff5c805047986403c00800b9b02bfc4804c1d75dc002c11cfcc000c08049730064648072080364d03f838800a080422f0045e4801e0dc9c800240803e4105ac30807876f7a001d45a46f80038045c08000a36f8c4009e0b3608009c02ab000016798bdc003208000b52ff210803ca17e08001c080b85500aa4080ae081f303000264806c0bef1400cc080a7ab0015fc804a0992f61000020800a,
  0x89a4540030080471703ab44808208002dd00516082b403ec380004080046900f6f0807e080004769acbc80180336b401400850801000074813008001a5c072fc801a080127d01175080220807d4500086480360805fc5000300804e82e18c004e080fef300244883180800c31001ab8807808002a101006880da08000bf05dd64801e080ac090001e8803c0596c0000c05e178001e0800af3001f04802808109b7001284802c092acbb0000348012080071f0b10e081fc080003504a718830008d5365000018802001c4f8005e080706300108c804a08015411abfd8802e0c94a4001805576400320800943001f88801608001df00846c803e253c00002a4749bc004c95004c000e08002870800313020cf9009c0804f6d001f40800c080019908002e706ebd900f00c9ed800a208069f700680c81d4080f6cb000b6c807e2985a0007c037ea800120816405000a8c80e407db74008408018fd19c56c802a080094d3439e08038,
  0x8006a19853a0801653199c000c0800d3f0022a4800e0800823012640807212328c00160800425008790807401a108005416bc20014808010f1205a708044088dc1700011881b60a2fa400220800287031b48805083697800702e7898004e081b27b001944805a12a0c80024080b81300984080988fc5f0009408001c10a3d888248c6ed5800a204e6d4001808548a500020c804008003a90b7bac802a0d77f00038080010f00e7e0801808153d1000ef0800a08021f5000eac8054080280d00b40c81040800cc700c6f4802a0817357000e38804608017b300362480c208000b308001b10d488900be080279d02193c83f00ca53c001208002d71ea39880720806ae100027c804a02f0b0001608004b102d21c804e0800049047d4880387dc708011408921001560ec11400ca080001f08000490d8f31018e0b1d94000c080158300145c801208001f7080026905bef900600808ebd00035880220340a40008,
  0x80121f06cf3081080801a51143b208018080a49b000630801201bfe4002a31ce4800503f05f8003c0c4ee0001008007c3d816808048080075710dd30805a08262930000b480540808d5f00f0cc833e08013270013e8811e080568300030c80ea0800a4930ef8881d608008cb017edc801c080671300249c8012080016708002e306900100620e7f34010008bd34003808104210001f4801e08044230019f0802a7078640016a51a7000260800a3d007cac804208da639000040800408002230396a88074080009508000f122f191002818d20001ec080017b048cd8804a08e4df70000448060043ef4007008023ad0c18fc813208076550003f08284080f60b0001888012025864000c08017f300267480106f7404001808005955b01dc82640a2178b00000c827c100000b748d1c80080399bc002a0808a79003db8803c080040f0db920803c60e48800e8524fe8003e0bb58a1000004804e06b200002808030fb03cab08008,
  0x803c9703933c8050080064702b714801c024714003812970403840d82bc04c008607df00003c804a22fb0800360809bdd0026b480367b1be0000c099698001e0800e093e6d44809ab1ca08000c080003b26c28080480800851004d10803228a7ac00060800b8d002480802e02939400da0825253000310804c0949680006062bd40008083b5df000164802e08537df000060809c088c5510000488012055e0c00b004765400b8080214f00084c8032080d4830001308196155dcc01400342bc028208003370555a0817a06dc4c00600a4abc002e02c5b0001802ad200060085b1db0001e0803009dec0003238f7a4004c08000473fd8b480060804f3f000e88801e08067810138e48014a9d15c00cc19d59c009c0800293069a6480360f10a800f60813e6d00024480221c75f8000608002235cc5748032080079d91df988004,
  0x45a9b0001e080051b00870c80062f1ca8002c0809d3100bf30805804812000c20801997004414801c95f15400120800a6f6736808008046e700034100000b5e29788018129048006c0bfd0002d20c8f5400e234249800320800773006a0485e8211dec000c150b3c00180802b3d0007c4805208006fb06c5e88048085038000606b16c00420802ce101ba68801a3aca8c000408046810198b480329d6918002839835800086f3818000a08c9f40026080010d017f48810c200e2000560800851d62f1c804608bd2800e4284d6002280801b3b05f6d0806c5f4a68004435bc90000a4d89ec002c08020b101648c8024080100f48c3bc800408004a915ab9c80260802a2500f0b880660800eb7001d6c800a1f5fa8002c080495501f99080169bb824000e0800757076988804e0804d33001474801e077e90003a,
  0x80118d00746480140804dc9000404803c08026d50520fc8024070c240028080015b0276b4803608004a3124fe080b00801b5503d180836a1f7d2400ea44917800320800b2942dcdc80960803ebd001738801608f034006c080949700024c819208033f1058f20802a02c87400120808dd900034880de08001df0ecb1480f0961134008408257b30001bc8102080683b00b1008056080bd1d0089ec800c08001670fdb4c8012da79f80042098104003a080006b2e8ae080204242a0005410ab48002404da70004e55c8bc003008008f58f0c8c801c035f04000208004d55e8968800c08002cf38dc20801008016250cc1808020080469d00064080300801d7d00a360806608426190002bc82a60803f410006f8807e0575a4049801f2ac000408001f308003a902a7a5004e0800b5d002778800c080a7bf00426080240800043080008b1aec09007808006c5002238806c12e9d0005008006d91bd570802a0a1f7630000148016,
  0x80010d02ac7880380826087000c08800410560000aa0800a850024ec800608003350092e080520a1064007809bf82900000c814c4e640400e40807a0f00245c800c0808a5b0103f480c402c5ec00b40800151080025f02b94500e4080181300717c8546080020b0659108050131dd0001806088000122d79040030080268f001024803608230bf00011080580c40e0001e081fd8f00102c800e0800e9b48fc288064173dc0006c0800a9f004e18800221fd34002828229401340ec764001008216af000204802a080001156c3b88008088895b000098803c0e261000a60801f4b01056c80b06342dc01900802629002c4c81cec53dd800d4031be0050402fa68001034ce18006c08000b50467a0806c0802849034968800e1362d40006080062b02bde080702742c000064e7524001e08e0c80014080605f0054d080100801c33002b5080683416e0002e,
  0x81a93f0008d08036080038b04e81c800c0676bc009c0801ca3055adc804e08002655070d8807e0803a630004a481fa0805c510012e88046080152501f28483960818e2900009080060253a4008008015cd04cc64805808008716325a48030080037300528c80240801d9906acbc80240800233080029501f825002027d6cc0028080283f0151a4803001bb34002a080003b080022305c2e1005c08001b70644f8807e0613dc000a080221b038388800e7b7b3400181a32b4001614262000021083f4010e0801337003940803089d0a0000409035a700004880420800bc30576fc809e08b45a1000098816e080148d11e454809a8ffc8803860800a21003034808e085f6d500006082c40bd768010e0807db700030c801408016250f6874800a5361000008081fc09000a30802a0806f9b001054802a0f29a8000a02a36c003201b790001610793400500a5034000a0feeb0002c1f64d80010,
  0x27cb9800160801a1116c854802cc5a2bc00220801cc9008af0801e0800a85228804803c044bd40008066314001e0800f4f01fdb0803408abbd7000048800208563170000348012080181d022b80802426a4e8004608f76c001808017c90343ec80381401bc0052080003b0a11a8808408032cb0038a080021edf24001e0800925da05a0800a33a85400120801ba70a17a8801408009050217c080840800ab500323880120826d530002cc800c0800db70b3ce480b20800827004bd8801e0272dc001a08028ed0102688042080f3d100014c84c20801aff001a6083160a0be4006e080871d0001e8803c080055d002ae0806c19df980004080006519dc4080060806b5700021c801208370d5000630806808038b700044080520803b5302c27480600a4e5c00120800c9500ee6880740295d000b4080046305ebe880281c9a88003208005f301045c804608323330003a8802c08006497455508022082145100009c807e,
  0x8037610005a0801408018fd01911880940806673003bd080b40802c870013c88036080a91b0004bc801e080007108000c503ac8100420806053001944804831313400a24182d804220801b4f0018c48112040bc00402080103909ff24800c9872dc00260887adf00002880041000035a645b080140800b155f39d8804008cb980014080153d00ec808040080024bd4a00080200801e490007c0800a0870e490000548014adc33c004609f5bd10000188018a5b688005608004cf0a2eb4800608004ff062750805e081df9900045c802608001df080058100a86900be0b40e4005c0d86c4001e6f6538005a08114d3000a1c806408004c1228e948026080c23f00013080240801bef001088802808019c70017288020081458d000a7880fad81bfc021608026530010f8861206d6a4006e0b078fb00000880460801b23005bd480021265d800120800a990184f4800402e1f400140804b3b00beac80fa0805111021600800c031b180008,
  0x8006856b8bcc800e08005fb019ec8805e5b68e4000608004bd067650804e0801ee300414c801401e68c004603e400005008001cf020860800ad3547400bc07c394004e05382800060225ac001e08139d500331080540801c3306a16880400826111000f18800608046c7002574808cab45d4002a1be27000040807fb5001fc8801e79af4c008c03874c0078080298700246480460800bc3001368802408040910013b080140811167000898805e1f10ac003c05e32c0776081d41300099881202416d80006070474000408142e100042c802a05814000e408039230009a880a20807c9300039c8006695028000c0801bf7047a30801e08001d3015a14800608133cd000138800c08005295f59b0804a08000c1012b5c802e080048b0056408032d0b4fc00161f80f0000801a8600022021dd4000e080020b040640800c08306890002f8801eba0d4c0046,
  0x8001cf00fbf480200b276c00240856731000214801808001df07750480240800119068b94803639ffe8001c080015d0104a0806c080071308bc08800e08045d90042748006066ca0002838efb0002a0801d410a39bc8020081557d001ea48024080051b4dbce4805a080034700e0808016080002522b3fc805a080011908002650bee61000e06301c07120800101080030105fca1005415aa8800723d5d2c0002084765900007080300801f6701cab0804e0bd40c001c08036590010bc8006085e471000030800e2ada840022318870001eb33dfc001208000590800191046b9100620ca16430000048028560f64006e023620009c3d0c18001c08022a3001470803c0800d010023b881be0800af35038b4801008001df229464805a0593b8004e08010931c9a7c801a090020100005880465a06fc00140800443a541a486880800c070067d4806608014a124d9f880440817ffb000640801e0802b69000f6480180bb1240010,
  0xc46b0000e081a61d00014c802e08004070afff880560337ac003c0813729000244804060948c037808064010003b4847a080d56500075081040801ea1013388800c080009d0a52308012081ce190001348006231d40002e0311640050080003508001b723aadd0082903e400002024d04002425d504005a08111fd0007c08004080056503c97880440800f950018108012080512500034c805e080052715b3d080140c8d08004608008210220a480200925ac001802b294001603e580000e0800bf50624ec801008006d903915c801e1404d8000c08106c700021080560814d850035e4801808001154bffbc80120803ea103449080a8b9c860002a08001bb3a0c64801891a8e4000a0800b2d12eb68805a0808ba900239480800800b8d0044bc81ae02fdd805d00801e890038b8801408ff48b0000508022086187900009c803c0801945001614803025bf3c01c213c650009818c7a0002e,
  0x129f2400301d0094002439c294043e08023b1007d88804e6f7fbc006e3f4f1000420811d77000af4805a08af67f000058801003cbe8009e1604d4004ec8b36000360910c5f000034800408000ad0b86d4802a384168006613fd640026026d4003f416747800600800af100193880380805e57002d88801244f27c002e08078dd00100880324e8da4000a049bf0007a08edb65000014809030a32400180800eed012b8480180ee1140082035ce80012080085d0071348144026db4000802ef9c00168af81000560809793002c7480300c1954011e06a5d800b003ccf800e4435e6002da080124100ca14800608bacfd00006080145d3fe8002e081f75900119480620821f6500021880ac136c80002a01f6ec01044ca97400460800647026238800808008bf004bc880540732e00028,
  0x80b6830001ec800805d8bc001608000d3043a28801e99146400ea08039e5000678803863cef801620801afb00a11480e2080004f051780808002d380002e081317b0025d48068317bac01982e507c03c403ccfc001e080227f0043e08080025fa0005808004c72836b0804879afa000a80805f3b0002d080022738bc004608001eb0381c080420a6c75900000c801802406c005c16054c001032cae40020080543b0003c48006026e780052086020b00003c8014080129700af3c80d0080acbd000f6c8042632cb800b00390580022342e94000e08007cd00e828805e119a3c00200800419080051b007e35001e0801069039b80803a081d5c009e08002ef19c67080ae08059e9002f7484140f6fac00543e6f44001c08000c501b4a4800e0804549000830804c02041800841290f0003810f3c0000c080077301493880580803037013ab88006,
  0x2b27b0004a0804ccd016acc803c1e1714007e10bcc800300801a2d00f2d8803c0cd990002ad3eb6c00900ae7dc0352081a8a30000a881440800cf76b2cb080021b265c00641ddb64001a080265304d710800a28000030800061722cd5006816ad2c00060df480003c020828003c03b0b000a81736c0000408dbe8009c080130d024000803c02fa18016a080006523ea9c80a00521ac000c081224700060c8042080017f0143888014080d5230022f0800616fafc004e080267b003968804658527c00500807f6300e00c82da080024b1cc21882b40801ec1006940802208003fd08005bf0049bd00320800eb700b21880400397f8001a080658f002c4480280293dc00500b2fdc002a08000d3080075701702100820804c61001be480361c1130002c0800449076b68800c0802cff00334080d20cbda40070080c623002ab480eca5d864000a0800985859ef08006,
  0x800089080023b036a7501f4080098902388483e21333e0002408002f9008a4880c040d928001a04f454008e1136b800f098bcc80026081ff0d0005bc803608004a3451bd0800a08024d9001a1c8044092454d000014808e0833a57000858806c080b56f003a20802c16416800184b47380036080394d05b06c8024091449700002c808816a7e4003608004d500c97880180800119080018d00eb69009e065af4003009dfdc017e08001676e29e0820008aa8af000020811e080115f3fafa4841008125e7000134803408062db00353480123a4298000608002e313ff2c80088532a4001e081c41d000da080940cc67800180800d031aa198802607d4dc002e6d1b20005c0ac328000408007d30a18e0806c12f798007a080489b00088c807e05f078001e085befd00017c800c1a663c006a5ec4700006080007f01e234804e0807381000228806c0800dc9002df0810e25fd640252,
  0x81680d000bfc802e4839780068080071f016978804601e3e40014d985bc006a2812e0000e0b85f7f000004808a0800dff238d908378052600000408350e1000048809854cfe8002216fe0c002a081ddbb0000f08018026400007e706fd4003608020b100175880189f31c800c0c7657800140805b1f006f40801662ce8c00c80801ca313979c808a080c0f10034d0816608050ef002034807808000e3080010707e445002a0800ad925fda080f208014bd0276bc80760808b0d002a30803c0801df500a0c8802c08002a501ea408054080cbd500035880180803419001b38803a055d34002c04159c03c003a77400e4080029504dccc801c0808f15002274801808333df000864813ab1ecf80004080019905349080a808007e1003660801295601c003c1000011a31ae480143d29c4003c0800a97278e3480160805a950007f8802608136e50015c48022560f5800140806217017500803a,
  0x8018c7001b44800c106294019604863001bc393048012c0802263006240801a2a16f400c010f5a40048043c7c00240adbb4005a08029d503cb8081c2082563f00016480160808cf3000c30802008010e700a7f0801c08003471c18f8801208002570d3b84800c08037a3001dc4800c90fa14002608002a5005488801c0b8c80005c08001bb025738821c08005db0145f08378080094f01f8a080180800815003590802a01b61c00400c31440018081bc710004a4805c080161b001c1c802e0e7a68013409559000e8082122f0001e08152080011b031a2c800a7d6628003808012531a472880640801d87003150806008001c9062430804e08021f50032948006093aa410000188018080ff0700031880184cbbb8003c068af0006608000c11c1b2c808031003c002e5764980200085fb4b00002881600a8fa8005c0846403000290805e080033500a83c80de08008c30bdb288002,
  0x77ebc0096080006b08004490543f100061a9f1c007a197ad00052db99fc00120c9d380018464328001408083b1000ef0802208005d508535c806608008db0a46a0800c138a98000619c554001ad1df38006a02b50c001e06b418002c080033501a8a080ea03739400900809ba100052c82b210df18001602057400c208022ed0380d882c2080036d1bc954822a1f26800090081040b0004a080462f8314008002a88c00220802e6f06d95080420ce8ec000809afc3300001c80180bb0c40046080038f08004cd00bdc1001208796970001a4800c487404001e025b1800060240fc0092080a58b0020c8810808018e50009e88022081123f0000e4808a08003d7080064d00555101380802b6d023f40819808418e70000f080501c1330001e05e04c00220b5c5000383800002b3c0e0c00a08271a9000384804a062e780006043f6c003c,
  0x12f0d8009268c7d4000a08014a110a5e080680a464f3000010807206e4ac007e0800c73023b30836c0801c4b1e8f98800c08000bf018dc0801004ba20001e0c5ab40098a6b01c000408e3d6500006c801e52791000180315c0002a08005a7005d0c804e08000e30240f0803c0800f5b0015a88002080094f4b12ac804608024670425b880260817d190002ec8052c010980306057a140240066abc004e074d30004a080fc61000134800a0399d80056080075700fdc4801e7699a000368402840012080285100f4108052ad2aac0006080022d027720801808008290629108002249f740024080067900670c801e4f9e0800640d386000200e51e000ee080040f004fec82d82cb7a4056a08008ef316240805a080010f01d84c805a0246380046080e615001dac801a0800ce540e81880040812dd300033080180800419066720803808208430000d0803a,
  0x1cc64001c18de3c003c172c1400ae080ab0d003888807408000a701a4b08028081c05d0001808056b4731c004c0bdc54005a057648000c0804b6d0023d0802602bafc00361877680072080276d01391c801008000d30d4ba480440bcd28f000004803a08004192f9dd8814c01a02002ec080078d0181c8809e0802e3900443c814a08085a5001f48802e037ac40038020774000a080010d0209b8803e080026900ec74804c0799a4011a7aeb30004802d0c0009e080316701302480ee080041b045d3881640890d7900002080d0080afab00a740810a2817ec00840807bef00062c807c080364d0015fc810a612038024455e51000360b82b400360802c930a4418800c0bbda0002608027170740e4801e01c838009cba4f6001e0167de00040080064101ce60800c08007eb10ed9880a428e940006008001d3269080803a0235d400ba,
  0xc788dc001e080f21b000f788012216474002009e69c00220805387002dc08018080f0d90014d0800c0ba798005408211c1000270806c410c28000c0802135029460805a08000c5018b04803234a078008a080746b0007ac802a095cdc10000208028080abd70003f08054080038b01c03880ae9e463c00080210d40028a6802404f4080a39700286c80160800107badd588084080079f03c1508006097bbdf00000c800608000df26f35880ae4ff74c00f2080f11500011881fcc270c0001405574800100a75c8004a080012500ce5c8010083714100006c8018080644f00039c8002080036d32dbb0804608006170544d4802003628c002a0808065000970800a567dd4004e085b5bb0000c0806608006790143dc803c0800ec305b1ac81f411c14c00187293bc00420e6b60009002bc4001ba080020b010c5c81ce08b305d00003082d20808c53000bbc801e0da0300006,
  0x1ed02c0038080269f00c68c80ca03e3a002061cdda4000408001df0800265019ac50006080568302dc00800e19db04003c07d8b4007005ddec00ea0802d07004908803250416c0016080000b15fb58c0145800002c01bc4c02208001f701d94c80aa145c2800a008154fd003018832a659c64024c08010510657b48014080395b013d54803c0800ae5084e248012491c18002a08142c9001a9c801c1c238400180814c4500044480187f5d5c003e593cb0001c0815b890017888002080164f07a6848034080102b4dd414802647432000180801867006d30803c0fdb280022094011700000c802014934400780b23f4002a0a1a100060080143b00143080b8080005308000c10d158100562a2f8c000c0ae8e4003a02191801b20801e070d7284810e080019108003f102781903c0ab2d880114287a20009c157768001c0d69b0003e080065b00272c8088,
  0x22745c008a080460901b64080060eba6c0004425034008008357a10000dc8142080011508001370134b9010a03f9a4002a080e0b7000140807201aa4c004c0800f43033504809608002f510e07880da0801549005f0c80ac08a0fc02e40978997000014808a0463100004273d0800085259b8003602780c004c08006fd0c939c800e0d6b38000a01da6c0012087b3290000c0804408000bf0bbc88808e0821a4b00006c80240804ce700720c80666c8658017647d29c025234194801d24b768c001208575b1000030801e0802f090044c48044097305f00001480a208005111d8948801e1d4a3c002e599b50003808136330004a080042a93a80002cfb944001c080163d0db1a4800c080582b009bdc803e4baef8028c0800427004d7080c22bd80c00520800c892096588032174f1c00a2146c6000d008009858a78c0810404139800ca,
  0x8cd6a800200212c8007c0400e001b808036f700125080100d6bf0001208081a7001a6480c008009a300378c804e0800bfb001a108192080017b1dc34c8426080016f1da4e080c80800b150050308048021880007e2acefc005a9184d0006487bfb8001eba4c44000803089c001608b290002a264bf40008083ed7700051480220802e5b021b58808008009850322b88066080044300444480049e27ac000c1b536400120800e71003498805c08006831b12a0801208320e9000134802a080580f001b58800a0814db300210c8078325adc01e808000df05322483ca06264000c8080016f013cd0804838c2a0003c080025f155ab880040800b650016e0803c0800a81568f08801e080141b0016d4819e1b33900138083fce90003c08062035014002a0256e800040800089080010d04d9a1001a0803143000bcc80666287e0000c8d7e98003a080058161f8848020,
  0x80fa070001cc83dc21f48c01b208003b9101798809624d504002e04914000a2080118302afe48032184d1800120800f5b01a6b4803c0857f010002cc805208073e5000438801808001cd027e888014082d8b7000100804c073cf8007202db64005a08004c100beb0808a0801e490338648026080023930d130803457a998006608061ff000594801408003cb00d39c80ae08006b940dd3882580249e8040801b1480186630934009602d64000760807e350051848042080124103ff308054064428000c080018d195a50803008013871857f080140801843039278801602dc6c00320c744800461a796c000eda5e7000120801ac9199064800a0800125031ab8801e6e622c001e0802e33000660800c3fb598003c43e7500018080127927f1208090064440003c1322580024080015b0f4080800c080107b050c588018103248004434cb10004c,
  0x166ad8019802f3a802fe10cd1c002a4958b8006e08f1c400f40803dc10254c48254080109d005c6c801804bafc005a080df010001a8802404f8d000400800f6b002f708006080013301cb9c8018082542900084c80083ee87c003a0800151043e9080360800515251b8c801808054a90030cc802c903eec00a6080356f008fd08066080ff4d000b7c801204404000060b6e74006cd20bdc002608002951498d0800a0571d4003c0800101035fac802c08005ad027d248036038240000c08024290356388138032af8029220a684025808006ad3ddc7c802608001cf3f659881d208016ed01029c8122cc93700040080be250007b080de080bacb001e3c805c06d1a40030094f34001c02b4c4002408000b3080013302f75500142c82ac001894257400060832417000058802e080109300e9ac80961b52b0004e080c4a500024c81c40800f31506dc480b4,
  0x608c0801660d3a4c00f6109950002a040d94003208024c5009c6882c808a5ef5000048835c08064210004708042080015b2f153c80720805aef005308801c0800dab0d0e30806e0819340028080ed070005dc80847be6f40030083c65f00003c80120800373004e18800605a33c004238a888005c05969000167059e4001409d9c4005a08031c7003308804e089ad4004808015c51347bc80ba0e7a180288083189b00009880fa08003f502ac8480c20801607000d40826403b6d800400800b291f39688006083c2ed0001ec80da080009708000adac779901b00800e1701b89880280801dc5005e988026c020540028027594001e08008db25f4d0802a080316d0187ec80140edb540028080467b0006b480500c9fa7d0000048022160c8000180802fab00f03080124ccd7c003208000bf0c0aa8803a5cc214005a08377b9000120800c12a548008a55b3fc0056,
  0x5a7e801b41a9a00000808002cf08004cd00c3d1001808029750253408042080501d00542c8070081ca69001194807a01b9e800760801145301e848002080467f0009c880285d3168005c14489000040814d3700031880024e523c000c0806113000614812401e15c001a333fb0009a02cacc00240801cc9000a8c800c08509530003b480d2080cee3001668804844875802d602b0d4046e08161e700018080f808008e9069070802acda59400065937100012080f35b0033c4802208096cb0030a880260800943008df4801c08188a50010ec80780807d03003c84802a0e8800005005e0600090080001710e5c0802e08022090d5f0c804a080023300b4b0801e084ca2100031c800408000c10cf81c804a0f7c48002a06a514001803cd9c002a0803bcb00e1a0817edb6d14002408007d30022bc801e08000a70c46e0801a086ba6b000194801c0806f8f00fbc480260800eb70028788090,
  0x3e2c8072e1682d4001c084024d00030c80a208008c3116130804441a4d80034080042d007d40803c0d7da8000804b11800120807d4d0050d4805a6ae9a000220803eff00126c806696b190001a593c9c0018080183b07828480180804337006cf4800c08008411d9d7c801cc13f74003208044650093b88028029a48005c080002914aa0080360c5132100000480580d84ec0084080c00500015c81440cc3cc01680807eeb00e8ec83da08000d304c39080b4,
]

theorem S0 : RSFrame.seg 52999753000000 52999753998280 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010514100414454144545514055550104515104015514455551514504554111504515555514145505415551155551514515554154155555555554155555555554554555555515555555555555554554555555555555555555555555145555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999752991808 0x0 D0 7573 = true := by decide +kernel

theorem F : RSFrame.finOK 52999753000000 52999754000000 52999753998280 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010514100414454144545514055550104515104015514455551514504554111504515555514145505415551155551514515554154155555555554155555555554554555555515555555555555554554555555555555555555555555145555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999753 * 1000000 ≤ n → n < 52999754 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999753000000 52999752991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999753 <= b) (hhi : b < 52999754) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999753 52999754 RSData.cov b hb hlo hhi
