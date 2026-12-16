-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065108
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:28:22.579026+00:00
-- url     : https://prove2.me/submissions/f6e193b0-6206-4cde-a91e-90a56079715d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065108. Every even n in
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
  0x558dc000a0868c1b0000488152210694000a0804bb3002550800661e834001e01d9880036159264002045101c0024080181307e7fc800c0800a63002854807806172c0024c1b0640130074f6400200dbafc030c0800517049ec4829401d38400600815b150017d4804803e32400a608006831f73288006404d6c001208138cd000318802a0800e9500a8cc8032031a8000a00d11c0006008000c5080013901c981003008001c9019860805a0803c9705ba9480d26a4958003830642800100849a17000078800208001a5029c14802e0801acf005868800e11552c0034d07364003808046e502033c801625f90800840805e27017fd0802408000df0151f8801e0800eb1058c1480122102e8000c08012c1009ab08078080017f026700800cc91f38005a06f12c00d203891000383c6a600088080f70f000b70806266f964162a,
  0x80058100870c804a080188f001aa8801e611164003c055db4007e0808a0b006e1880102dde1800060de7ec0002080465d0003c8808208005cf80c8ec804e08004d5a825c8846a06564401b61037480360d65668002a0800551858f7480044dc1cc003e080015d02b480800408011590e97d880180800b230329e880180c2ce800120805fa100ae248048031404001e081a0f3000fa8802408022e1005160801e0800c314440cc803208005fb00b840804046df40000667bda4003208003fd0bb570800a0801591002e448006080469d009ff080180800047083d008036029d0c0038080017b08002230203ed0072080109d02d940801e08021a1005fcc8028080260f00498c800c025e0c006c0801a2d00171c80060295c8007e08002f9074844819e086b80014a0818343000c0c855e080b69f0006f0801408014b1000c68802e08016ed0140f48024236514000e08000e5345ad8800408001f303abc08002,
  0x80243d031858803c01b940008a0801a2108491c80180808f3f007244801e080364f018a408010080544900bfa0807e04f23c002c489d1c01440c64857000004816808018d103059c868e1f40280014044e30001669f33c001a037d50006a080064d00a0448006080009d11f67080120800095080019906cd5d003c081042100228c805c134e6c00040800dab001434810a08089450055008016080082308c1e48012080008901b7b0800e14f17400280807b3500390c8032080ba5500016080120807bf1013d24801608862af000030804408019a300d9e8806408009712d8dc0807a080c0b5000134804c137b44021c78560404a423073c0204080b44900861c80e408004bd025824801a080050b004af0802a08106d90001048004067f14000ed68d88009070f2c800120804ab101dd1c80120646f000060fb4ec002e080db110025f8805a0e94e4002c7f1144002416f1d40094,
  0x80010f1f299080600800ad903b010800808013f3261f80801008002c526ca60804a02dbbc0088081fe53001014801a080026b01bff88046081dd970000b4804a08127150008088004a46b20002a080337f0355d4800c08079d9002694801e08008f5005418800808007db4c76d8807208010fd00f524804208001df00f8c0805808000e308000ef01bc3100480800125ad7000817a08019930c92f4828e24ac5003f00800617002df081feb6e194002069a9ac001ebdb308000c08009ad003280804c01f7e8002a24321c001a0802627004520800cb53ee8000408004bd011040804a0806d0d0047fc800c30a2dc002a984dc0003a08007bb3d95b480ae0802abb035af080080802753007ea080063fdc94002a08098a7007d0080481486d00066083234100014c8006403558001856e2c8002208002c50854c4802c10edc400100290ac003809244fb00002c800a08058ff001698800e4b658c002a,
  0xa2015d000008801c0800c9505f8b0808c088b2e3000058809c1fe9e00034080c6b9000168803c1b2c40000e080004f030f7480060808911003688806c149d40000a08009770d980c802408162a9001bb4800e059a98002208003f502694c8062db1b40005802f25000f60a4f90100000c812808011e7036e84826208276b50002d0822a036df402d408007db004d348006080d6870030d8806c0801bbf002970801e08018eb05d54c801a0800f251fe2c0806403e628003808004a366b5188028080004917f838808a1080cc00140800e6b000f4c802808007d3156e94800c61efe4000802067400060802fdb041608804603e934003801cd8c003c794704005e081f16f00040880021274740048082c7a30003bc81ce0804e1d0036b8843e0803f0d0092a480a808054a9003374818a080021d8ff9e880320800af3008ecc80240800049052dbc806443c8fc005c08002e7254a0480120800c07001618804c,
  0x8004fd112208802a080efc5003f3480720a3d60007c04e708002a0806c55000654804a08bd74300008080400800a7faa76008068080047f02f6b080060802e570129c481240854f1900021c8048035acc004811b8fc0290080014b021a8483f0080010d053864802208108230002b8800c080a295002e20808a081549300039c80020802d4d018c38802408002c5038900800408014d50125588122025cb4018c2ffa440028027d440002216f0800ee0794dc001e08d450006e080011b06ff048012154df0004c0447a80032100544004004d484003c0a5c24003c084356500009c807a08571d50001908036a7799401ae080041b039bb88350059608024a117d5c00180ab294000c0803fdd0005c48008841744002a0803457014c788040080c145000198806e1e185c00220801ad5015cd8809c080080500e190819e68052c00aa94a240000c,
  0x80ac090005748060087a2400400801105007c2c804e080097701af408078019d7000300804eb500f3f0807a0801b3b02ffbc801608005db005f70800808008bd00244080b201bdec015e0803215020360800610bc94006008008c3002a94801c08001850531848024063fcc010a08002391f70c080f460b62800aa417be4051a07daf00008061dc00070080b2ff0001e08008435230007c0804133012678800609b0b3500000c80180c6c2400660857e4700003080380803cdf0460a0800a84f9cc00140800f170036ec80360e075800e40846eb9000110801c057378003c08004cd008ac080320806ae700053c800c0804a03006a0c802a05701000580815d630015c0802a1ec6e4029c086646f00003482800829c9f000114806208024b5001bd080164f29e4006208022b701450082280244d0006a089c94007a08002230800407007be9000a0483b4001208003370072f0808c,
  0x80f17b0067a482d208c930007c2c0298005c0800bc316bca0801c0a882800382efc780022081ac35000084802c04c9fc0048080a7ab001ed4813c631d3401ac1561f4002a080b7d10012e883ac0800089041eb08014289a38004e0806b87000ae4800408001cf080051b00bb15004e0801e1702ed8880a4080003b965de0802e06b1fc005408008db3c7d1c809208050e3012728800408190fd0001508050085ce43000170800608037a9000e9c8016080033701edf8808008007c900417880220803001003e7c805a08007ed019920803c080010d0183d880740810cd3000280805e2066ac00500801c2706ea34801008000ef019b54804e08003770347b880200803e87003b3880124a1cf4009a5457f0038c1ba288004e080ac7f00025480cc080883d0046fc83a0080029316c614800c0800905275c348026295ea00012c4b5b400280806d73004b2480060e3460002407c12800360805db9000fcc8008,
  0x80263b05432880240864aed0001a081de9497dc00c04492d4003809d3dc009a080275505ad808032023b4c000608035d50034d0801607b4a40042082a9eb0007e08048024090007a08002d76bef24802408282b300083c85c2be8f3000500802ed300dc308030080c9530070d0800c076718002a06c4cc006a0800061080009d6b7331001e170c64004a08001c906ce0080a80802a130071f0809699d124015c03d8740036904ea000420800dff003e6c80283bc52c003008032e901767c800205db380052814b84009c1afd3c005c0806ebd00053c801606ae180024081b21100126080b608001e7042e3c801c1e507c000c080e76b0007bc80148b090c00b20800059080006503a3390084afeab0002008000e301f37080460b1cfc007e0805243000e58803c08003ad00b670800634446c003231a72000100807bb301770080089691d0005e,
  0x72ba0004801a7f000200805e210020b0803a6e7b1c01d408631ed00003c80a8080dd690004d4837405a13c0142026ec800c8026b280024064960008a0800557066a348016080206909ace080140800a9f0201e8801608002510e8e6c810215eb680030081267d001758802c08046f9002b90801edadd940058080c697006054803008000adcc6dec801a08cc4d500007080100872d000f8061640003608000e90800185065e250066080a033006bd880dc01b810003233c04c005488b48400de257998028008066f500aa28803009653b5000018803e1c053400160800137121c80805608000830800097311175038e19c9f8003c0804b430018c0801e05103c003208032750009e0803c1021a8008e080280302699480360803c1100162080f6d06344001e37471800a208035bd0069548014142b74003ca9a94400706d92fc006806401c001e,
  0x800959099d4880528ec074000801a9540034080227506c624802a08099950005e880d2ae39b4000c0e1a74000608027d107edb080620208e4000c22aeac0034af1f94008c080d0850013648016080815900736880c20808a2300d49c807064026c010408e1d8700001481e008006c5005f3c802a03d95800460800119132a44804e3fffc00066080001daebafc802a08037a30022208162084050500018c82120800269006868807e0eb984022e080092f057fe080de0804c01002e6480401a83a4003638f5c800c608005cf005e748026088b71b0000208048b513f00016080786100645c801e080137b28a238806006de7800aa08009ad063f64810e080017f00af8880cc03b120003a0801db70e6d0c8030080051b08e1f4803201f288004608001f700ed3c802013decc000a0800f5951d038802a08000e5017f94801e047778003c0800b15005d008006081593b000804802a,
  0x1a3f401a03a0594020e08002ab0f43f8832c080abf10012d0808e080ad3f0002ac8026086ee45000098800c0801b55007cf080121feb84000a143ad800065a372c000e0850d0003408003d10230e880120cb97c00620809749000be0803454b3b800380b7568000421fa80007408000bf080025f0fe16900e81764480198633f480204087d0cf000150804a0806d4f00070c801008002a50a24448008525ebc007e0801183027bb0801e080531d00257c804609ef269000018805608017ff000a348042080293f002648801e092e3c0016086c35f00009080480800119017d6080863b357c00960821b5d0003288072096f08700002c811e66bbf8001e55dbbc00ec0c7ea401a808005c9003f54800c0abdec013a08334ed0000e8806a0801ebb004fec81b808014b716e25c81bc0800b5706cf8c8028080036d007c44805a080722500a458801808034a5007428802c04ea900114,
  0x8004270d14fc802a094082d000018805c0e5a200006058bec001c910f2c00360801b23000b1080140843f4b000058806a0803b1100081c805406d41c003e061f70003a08004a338123480b48e6914003e61755800d6a4df9c005a3b52a8009c08001fd16e5a0804a25292c00a2087e64f0000c88180081f0370001d885ee085a23b00011c800a080023300658880060802bfd0055bc80140d115c006a0f0750003023ff7000060b508c00020235a000220802027010cec80240f11940012080313902b410800c080002510ba088002080151102471c8064080c46100908480020801c3d0008c8804c88ca70003c08003fd05f98880260535240016080035b0846c080780827c9b000690800e080055714347480a60556680032088fbe5000064807002184c00c00973a49000024814a08a99000bc023c18002408011a1004a508022249ef40024,
  0xc5361c00861ba6280028a8d9f8000c08004a30918c080c89292d000040814a29000138803808014a1002968801c98118000381130b0000a0801bd10017948006080a14100b6d08030084c3f90000308068080110508c74080a20945cc300002c82c208001334300f8814a0ac7c402600800427996a84808208059b30095a08042080078d17afb480aa0c4148001203388400a6086421d0000a8801812ac080084141420006c08015bb001008802008021f1001dc8802e3bfd6c000e658d50004e0808491004264809642f0c8002e0803ba700b37c802c02690c00a802191c00c60801c8b16fa9880fa08009c7080c0480d4080121d0013c480ae5c9e4000e22b569c00d408005d114ba8c81360c41e8024208168fd00088481a80245dc004a25a000000a0800cb90014c480200362cc001808010030a4ddc805e026dc00024080222b003a688006,
  0x8fd04400601542dc0018080150b012fbc802e621be8001a0b02ac001808122f9003fec803a223110001e09b2b4500000c802a0800f310029a0806008000c108000df443d6100620800815002354808208016d9016a8880cc08022090306c0842208028df008674835e08017f5000fc0801a0800a1300218c800421a73400080800e2703fa0c80a801f0dc018c7997cc002e26e71000180800049057480803808002f50ce0908030188830003c0801d870c5858804c08014e307c9e08060080037304c4a0800c0800edb026238801a08022b7005c8c808e08006a1048dc880b6080014b07d33c80104c649400840805e2d0223448090081b3ad000a748024080006708001a53b31fd00980804937000344805282dce801b808024290084b8813e08001a305b294802e0801a87086160811c0afcf5f00000881740837e5f00004080cc08019b10fec0881f8104ee8002e08020b9000e64803c0801387000f24803e080025f13d0a8806418dda00036,
  0x800b89001f3880121614240008022d6c003a0e1e40003608643b700015c80480bbf5c019e02cfe80072c2becc004843b15c001a0800bdd00f46080540801ec5192f9880180e2a7804aa34f034001e0823a8f000bc880a0077c880026080dcd300292c804601ed200078c1e030001203a5e4003e08001af31259080300353b0003c08025cd00efa880186ecee80010241f980024020ca0002c080c8cf00788880f408018a7082f20806c08001fd0acd28805008007cd058b38812a48093c002a080a05b001680802008000c14de4c0801c112038000c086d68b000090815e034664012c08000ef08002e306f7e5000604f6d0002e0800ce3065424804e0800e57008538803009b4d803ead3265401b00805e07005a0c80142e27fc006a080158f05a8e880020800aab006b848048066c640064164664001a080f56b0006688012,
  0x8156f500019c800438e5e40032080906d00071880183152d8002e7f8b4c0072b3f388010408001cf08002b300a901015a0800f0b058014803608562000f2080092f6a25bc8310080032b408f3c834e08007eb0153c08014081720300053880540800259009730802892d36000360bc2ec00e4412cec00080ea9440006331e70001e0800b2354af6c8042080260b108d3080120800595173d94800c0802b8d0038a4801c291144001a19b358004c080004704f0b0805008005170ae3d080040802cdb0006d8800ebea05c006a33e32800a839b62800aa0a5c34002aba41c000b808d5793000030806e0800c6d00167c810804f46c01b61d80a801020829dfd0000d480b8ab9dec00240801e8f00234c80380800b15001b8c805e11a810009c080005908000c7066769003808001eb1c4af8813e08000bf01a764818001f53400fa08cec8001a0803eff02babc802e,
  0x8003a9005d2c806602352800be080020b4d2c2c810808002590ac0ec800e080e4e90006508004b25b28006c080022310923080480803bc300b16080262052c400700819a3b001b3c802abaf060002ca8e098000c0b49b000221fd16c009208001c900e67880540f2560024008043bd00046080d606ed9c011408005f344280c80180816ef10011ac8014d27b640082133770002680a78405262e3c680018070ab8006c0842269000270803e368e9c00900801da5001b2c800c7035dc004008017b90254ac8008080065b0b32ac800c96ee0400287fb5dc001208054fd02268080bc38213803640801db70026408072083d553000054803808001b1a82a1c801e4829f0000c0803a150400d8803a0c8a540074092a64000a988d8800245308e0002a0800b5d00597c800208001d3082b888004080689f009a808020080d5fb00014080ae,
  0x5df958005e080007f08001cd09a08d00bc0804b850068fc82140800cb50745ec839608003fb3a6fe08026080051b017084803c51a50400126628d8007e421b94003a080c7c10003a8802033b70800b26bbcbc015603178800360804e8500240c80900800b6f0019ec802a081fbeb0011b8801e01b30c0062c1baa800103524e8000257cb3c0012080f60b0003b08016080139d052b0c803e080008997a198805a41e004003c0810601000cac806008e4e401801be3d405c4086a28f00003481305c3e8c001ab07aa0002401a72800240800133046e108004083602b0005888146080094f002c24801c6a560c00980cf31400340801d9f021d14800208077ad000248802e0ad034000e2743f0004008019cf01afd0801408055b1017c38802e080e1ef0009b4806c20f1b4000c0225840078d818fc023408015d7005f4c837a0809b270064708096,
  0x95ca100034080116f000cd8806e0802abb0079ac804604c98000e008004e1004dc08036080061111bff4808a0803b39003d40808210f194007a039d88000a020a8400a804d724001eb69a18012e6deab4006ab94528003606fffc00081d572c0012026d8800ac08001f705898080e082b5c00010787260000808025d900107080180803fbf02a0a08030aa4b00003a0c78540122039da8002412dc000040080004363108086740800137080016100d049000c0800101080018d090c81003c2790c8001c02d870000e09c453700001c8028080085903bea4801e08001a308003c7017d490030068f280182345f4c003c08075b900096480068ffbc0002207c2fc006608000ad280b9080960800b9b0013ec80260800409014db8804008003730357d880984e0f68004215f43c003c08fd9a500001480760801bd7000a208024080099b010c088038,
  0x2d40800120801367002c7c80201a64dc0004cff024002a047388002a089f0ad000024802a31860000fe0a5274002408009eb1953a4802e287ee0000c08084130009a8801a658b44002e10c7b80030080263b000a3880061a0bec002c08743030001c4829a0802573001ac082c2080728f00503480f011967c00369c87300042501ad400725c0868003c080007f08001193708f1005c0800acf4dece8813008079a3013ea880ce5b705c005808001150b8d4c8014033fbc007e087268f0000588024080bf93005140804e0863bdb000034807e23eb080064080078b00dc20808c0800a570037888004080201b0008408048563790001e08002950800653007b0d003c2b25dc000c0802cb3085c74801208008cb06fcc080e6080214f00292c803a0800d8b0f0300801e05d02400d2023e2000b45b0188014c59222000ea050c3c04cc55aa9c0032,
  0x803d2100042c804e08726ad000078807808ad680044027a9000ae0c8857f00000480340801bc50038c48056080036d86cae0848a08001331b8c3481a608016e50c9d00802204a9f400200801bef000a6480040628ec0014080955d0031e4800a930f480090081816d000b88802c080128f07b4c0802a5a1fdc00220804325000408800c08004c15ee750803608014bd00d83c804260432000020d33f40012846548003608019ab0993dc81aa0803167008cc8805253ace400146792f400700431c401b80d53dc025e32492002b221253c00540818ffd000cc48012032e30003419f3c80006080012500fdd4804e203ca000c008000e539e5e0803206971c004801a264008a0801c990581d8801c0806a4b0046e0800e0800593029f74800a08050290007b0803074dc90001e085e1ef00003c805440ac1c00d833d59c003c0800851062f3480ae,
  0xda6e4004808080c901358c810e08018a70026b080b808195a1001e6081d676024c0334080017500ac748014080a6bb000434800c54bfb4010608005cb016ec0804404e098001ecfb084005834635c0014193984002a115df0000a2a3b04001281a908009c0260a0007e0800b3f0092f4801816770c00ec1b9cd40108081a50f000184802e0800a7b88dd30806e04f5ec00a202fdd001540800dff27613880e608000df080011b08ee650016d639b00054116808000e0831c400f6191500017808004d50055b081b210f1fc0070071f3400c008016f90d8d2c81a61b97000030081e3cd00116080a248ce44005a2e63d8000a0801e7100117c80e4183d5c003208000950800265045389004208009a901051c800a16a2500038213ee0000a08039a70005048012085936b00013880203399080366075e24001c,
  0x66f80004006390001f221ce1c00320800fe901866881f2028f64002a38d080003c20db380244075480019a0ad74400522267b800140801b7305cc80801207aa14001014a5940048a2fe7c000c086dea900018c80200800943015fac80361035c800280257e8000c080046908005ad0034810090a8a6e0004201ea8c0152080258d002b78815409843002f0080d2e300041080544583d800100eb0c8001e019b540086080052700b8a08088080568f005cd080f8030be0010658c08c01a615dd380010465768003e08001b10403e4800c47018c0042528c70000a445dc4000208010c90012e8801e080445900526c805206e388004e08047dd014604801204ed08001e5e289400240800cf1013c74809202f350018a08036370071f4813233f3d80026080042700cf7c8018,
  0x23d000032118484002208017e90016c880a208005bf0156fc804e08006fd00466880120f5ba4001e73cff800140831573000190804020b41000360800cb50819e4801870c5e400020800b6f01657080ba033ff4000a08032d1005898808408018f5001bc08044bdc568000a18c504000c0805b9701b54c800c1d808c000e08006c502e62880ccb864c0003a080285b0021fc81e8080496d0003c480b82ba3c4013e08000650800101043cb101920817ef900015c81c20506e8003e8fc3a4009a9ad928004a08786dd0000ac804c080424000c27548400300280ec00320a9d50002a08067e500143c805a08003350fcc888028086622300007880500800167011288801808001a308005d500d2e90004065100001e190c7400b04b05e4008208130b7002ca0804a080099b0019ac811a0b0a6800a0044fe8004a0c7bf9d00000481a426c044007e,
  0x8017c9003194820803ae54012208eed00006cf7cdc00360803c65004a18803408001af49b330805403f9d800147a08c0009408211c100049880620806e81014564812a08001cf6ada00807208027b903201c8012082e5b9000078807a08039290043648006080049d0116a880c408006f101e7508032080016f0b0bf4803008221ef001024801c0802d3b01278c802a0810321000c6081340821c0b0001b884bc236b40001c0804045000438800832a128002e028d7c006008000bf02ec5c81ee08088ed00080081e60800ed51828c4808a080026b064760800a23250c000e080be8b0001d08016080dded005124802408003b3048a448002046b980028bc8ed80012080048b006b1c808c0b5d2400160800af301e540802a021c54002403daf4002a0803941000ab0802a080148d0041c48050080fae70035ec80460353d0013e0802c69001efc81b8081f145000c2c80427cee6003180457900058,
  0x47d8300018132a6003d20805e490081d481020813c0d001c4882020816e17001dac824e082ef3f000608801002d618003601c40400300816b7d0009cc80083a7744003a14eb4800360807c8b00509480240884b95000024800e0af973d000008802e083502100009c80381a20f40010085cad700003c80082a65e400280754ec002a205788003e081182700091c80dc03c09c00440804325048b5c80a808010850062bc80ae08d910002e343734022a06ea200178080092b00e4f0816e08002c51aaf3c80f808027c1025dec801208017d502cd80805e08dc3c007208014e7007e60827808002ab48c290801802d340000a080e2030002dc80d85701d400de080281306d8c0803208002b300bbc480060804135007cd0804004aa90000808000250f5b4080160793bc001449b3d40066080109100116080b8080012500fcf081a008000a341f710804208050ed031e5c81d4,
  0x8027ef073b3c80feac833800660bd5719000004802408001f70420f482a603f7d801f821d6880030080067f0287f8801608001fd008ab4800601d2500018080033501ca40802a0801f4900105c804a066c6800061afa140010080004f080028102f3dd00180d3a94005a0348d80014679ea0004c0800f7f30a6388002080215f000e84800c081cce70000f4802808103f90001bc801a057b4800280800125071e08824c080789700048087c2060da40024032fdc001409658c0054bffd34001c087a2f7000174805676e2000006080de4d0003dc801c08006f14004c4800208017e1000ef880302fac2800162a6a8c00080c8504000609cad00016080044500396c8012080076d003b40803e08001610e02048016089ff8b000048802a070b5400a8a5a2b400300c510c001808038e10044dc805a080329f0024f08056084795d00008c80300807e7d0059bc802a,
  0x80017f080018d0642d900a8080a6cf000468801a02ac94007c0d19f40030021c3c00020ede3800308a0ef8010c08009710d55d0808c08007370908d8802e09addc005a075d0802cc080006b0668f0848001ddb000a208049b500052c80060800083b336c0800a0844c0900021c808409641d100000c803e0b48680064080b0410008a0803202576c0006080079d0b38d0800408e4709000018803608001af05d5f4805438e52400960836e1d000108801e0ed6e4000c08005170f61ec8012080021d0800841006a5100aa045ddc0028081443500135c80aa080007105096880660f4f84001c0e2674006e08001f70a5e788010037818004208047b10220a4833e0801039370e98800a1023840024843b7c002008308a7000214807608150f1000870805a08085a300210c80360af1d0016205b47c02961fe0a0006c08003ad6673e8805e050cdc005608032e90004a08046,
  0xbfe08100000480100800a133faa648006080091d003f3080140802c570a19a88132080002b0c22cc802a08006f105d8b080ee080e423000b7c84ce08001af08003c702aaf94008086a9030000b8802ebdf2ac001208064a300073880d40818d75002560801c08070ed001638803208082df0014848048088f9e100007c800415186c00026238d8001e08003a9012214804e080be6f008030803609dd6c003008020ab00553c81c2085e8000220345cc00a808043a500f87c8062c40fb8001232ec3c0052080003d069d208068080145925b5908004a9cae80014082751d0002208018949db000060b3b3400100800aed002d0c80620807673000ec0800c080017b080028700cf89003a06a49405100814dcb0002f481463b7e6800300a4f191000008814808f2c8000c08000490800407035d010014080001d0a8c58807008009d9003648803815f8d8004e02e0dc00481928b4000a0800ad9008e088054080673700ada0803c,
  0x80098500cd088002bf36b400a008001a354908481045dd39c002a08041930590688066084db3f00003480180802e03000f5c812408000ad04f52480624cf7e00022039564007e080008b08001bb0904e1003808001cd00a03080042e075800c208000bf05e6f4803a0c9810003603e784001a0806d5d001a9080c6b975fc00406963b4002037807c043e02f96800400800aab381c18808c08055510059f0801e02abbc000a3df9200024080240b04981880a8a51ae80014080bb43000ca0801008001eb7db7408240080039704614081ca08003f11b0af4807c0800d01002a5481140800a9700b01c800208000df02ea18805808004a9012858807e08054a90005ac8062093178002a4fc3cc00123e25e0000a08000bf080010f5cbd65004e082b7f9000870846201d64c00060800fbb34e96080147a6d28001e05faac001e08011c3138280801e1aaf1400420564400012,
  0x8033ad0010a48054b04bc4004a08002ef08003c700cc590006038864002e08005170a6d108036a3ad9c003008016af0019a48026080add5003728809a0816813000114807e08258a30008e8853c0806e030041f082f808035770010e080122e4034003e080025900b2c080340800463007b18804e08003a17844ac80200bc95c006a0803565039a6880aa01cc34000405052c003e080be93001990805808006ad0680a08044084f5b30001b88018080005908000a71e3509003008004cfa45cd8800c080606500043080c4a01838002a0490bc0006080c577000138808c08e7cdf0000108010080003d073a1080622522b4016e082ab3b00007080c008059f5000550806608010250035ec8082161d6000061485cc002c087bbc00162d67b000080800cb300134080760800c8381d38c804e0800dab00130880060850a470001d4818007ded400e608016b5021260820e054da4031208003e5033ae080500800139080032b02be81001c,
  0xc99e8002e081d197000084801801d58c00440197440048092310900001c80060800679343538803488d2e00048080546102dab0803e36632c003a0800a970590a080062344440002080252700a370800401f9080026080289701612480661a77d0007e22a18c002205ba700018080071f0e8200801e080d4810043ec806008005fb18f0e4801a114ef0003c08002390a142881180ba01800ae0acdb2900000c8008085e46f000284800c0b392400b408214e50000bc805e138d800014d2fa8800360f8a2c003c08af0f70000c48474080306700054483b2297198003c08002a108002c5007951004808169990001e0800c3b4be800380b6908004c08130eb0003008024afec180014061d50005a072bb4000a0801b911dd5588012112cec00020805fb30028a080180800cf733ead0801e06215c001c0802c9308462480781226dc006c,
  0x801733016440800208079ff000c8c810008006a3256ca480c806ac6c00d61d9100003c080004908a198800c082a7ed000990805a08000650314c4801a034be800b80851280014b2c9d0009446b58800d405ab6000880805761000ff080027fbca4067c080305b0004d48044da4bd4002a1e9c28009c0bd500007e0943ac004c482574005a2a7c680048027618003eabc27400280817d0b000aec800817cedc002431e8fc001e080006b08005db031649000a0dff44002a18b0a0001e08030290023dc802c0760b4002408000610278bc80580b9c4c00060a6b78007208096d10001d480140251e4001808006a10a0c64800608009a9004b8080700805747006ae080506000002770768c01e59c3ec002a045d70009c9451e800c00800925002558800c08001a5009760859e2665ec028a068830000c,
  0x800edb378960806823c930000c1f4de8001c080032b01ddc081da0812d55000e3480120806e15015e2881e025dc5800b401dc4003740800a81095ff880240800e9b149a1080960300ac003c080042d3431cc805231ab98003c1cbb70006e557d2c008a08310430000a0811a37291400480ca457b00000480100302dc001437139c005808001b7012504809c08014a105d5c4800808002a103202c803c08d32dd00001c804608008510054a8801a057f64003c080ecd7000cc48016080021d17d18080500ebd20005e8a78240012094b0000b00811bc3000620805e3433a4021c08004eb0d626c81221a6db804fe411824010cd5c24c005408002870254948008080071304e4e4800a6d33c800727e527400244b459c000803cd54001808019990bc63c8012836f08004608026d500396c802a07a448001a080009705d4248052,
  0x816103000234802401f8cc0032025cf0003008008530080b08016332c94003c602514009e08433bd0002508012335c5c00ac080002f0533dc8012987ab0000e08000bf13826c80a60f4998008a08000c10171cc805421a59c0002085ae4b000238800a080063d01d814801e081067300073880147136b001020801c090045dc8030060b6c0022adc8c80008251618004208001df0929fc804c02de7c01501147d4000808000c5045b8480461702800006082147f00009c8026c17b48006c38bfd00036042ae4011808f178300002482a2032090033408002bd00bcb8802412a44000602184000158b61eb0007808000e9080010f0276e10058024cf0002608bcbfd00008c800a0800f4d003930800208000b308001a50921a5001208011d11b884880be05e1dc00784eb6dc0036019a10002608165bf002b64804c080094902e5248006,
  0x829c0f00021c801e08294d9000c30803208f3103000014800a63df08008a01f3bc001e09a9f8005c0819021001f9080dc0800713082758800c080d8290003008014080021d4a0a6880be04548c002a03acf8003001ff98008c080151100331080be081ff6f0000e4802a085370d0000c08018029970000c0512e8002c342b200148750c9002420824ec5000104816608010910075c081400805f1100254080e80801ead02b6b080260800047080018521e68d000c0807be9001cac8034080276b075294800c08181f10000e4802408012bf01845c8036080024b0b7c488044080136d049a9080a8135380006608a20650000bc80b2080463d00573080c808415010001408054080017512cd7880060dc0b400a8335eac009a080009d0a8cd8802a05664c00d801c494005a084ff090000f080200803841000d90805220b434001e1779f0000e081c835000d3c807209a09001508a80b005aa,
  0x8000490438a0801c21aa88003e02227c004e080341b0004d0802e08007b5004e5480240828a5700021c80b608012bf005540802808005d1041f10802008080db000310803c3676280006080040f003cdc80401e4ecc014408001c102bb6c86260b58e800c607cdbc001e0811923001270800401e7c80008113648000c08006d900572080720803c1f00e59480047f57a4003e195b78001c05814000200801127119f8080460800527008cc48012026eb0000808013eb1502c0804e2785dc000a033d500048080137b01428080d40b36ff10000088012080010f08001f300f4c5010608b90800da08000c79f4f3480d6080089f00583881148c6d6000a80800277096090810a100002b23a70482ca0220e800f041ec78000c08145cf000230800408005db0057788036027f6c004a231b18005a0f0a9401b00d18cc009403df74000808120f50017d48028,
  0x800043080006d3f6025000208a79030000988028081577b0000a880bc5951500028c2f4c00264080072705a1c883aa0801fb501a48c8052407580001e061f7400503df69c00100800f4f00374480b60e02b800580cf318003273eb4400340805fe301b42c800e0800095046880801c080040702abb8806008008f90096d880420817dfd001e8480f83651ec001c0d6b3c00260800761c1f19082809e27100038080215b024520819e236cec03c008000ef0800359040e1d00343afaac001420000050800065481f5500d085170c003206eed0003631690400c0029a4c000a0804061002eb0801204e2040012160e18003c0801acf00f2d0800c08f067d00004880a206e8a400a81975a4000808000c5144434801e080075178f6b8800a080115906a914809021d4f4006e3d4b2801b4080315d03af2080361c529400bc02d7640012b489f8003c,
  0x782a3c003c08bcb0300005480120800e87024018806204404403ac184c74002a0830c3d00025880080e49b80036039a34010e08004093130008442080036d014a6c806608021f1073ef0802c0975f800f608004630cd4a4803608008bd00a40080520800059080013718360d006610004e101515080120801d87005e7480140476bc00181d94d4000a080098f6b4600801209686e300000c80500803e0f00bb9c808e08002770800a3d005b2100361b17340020080084101e0dc802804239c001e08029d70364988084080013908005ab010ce10260080029501432080c01427e0032858eb70002a08003d105031c80387c4b5400220801c2d023808800808034af00d228801e08000fb0129bc809a52063800aa0e2354002e3070c800480800869009618802a09294df00000c80129fc15000660803e2f001ddc8062080060dda1b80810e080235900149c813208002ef1b3200800a0a8949b00000c8024083ff770000e48024,
  0x8044bd004d80803a213804004808002cf035a84804862a9cc000c2e1cdc00244f22ac0050b92ae400b408001af122884803a0375900060b1141000241cd65800480803c6b031c0880ba11df84003212e4a00268080470f0038d0808c080021d58ade8804c0800cfb001c2082068502ec00ea0821acd0001c0813e26825c005e0801697008b988012080074b00be74802408009a30e53d48068083d0c100064c8024080356f0012f481720801c4b00936080a2080156b0681b480960800e752d17708084a3a9e8002608116e70002448016080002b5a3c30800202d4fc00604bd96c00b2080006708002390885d903480800fd30191e880c8244b38001e080614b00a7b4808e080169f050cd0801404ac68001601b02400a80800977001f2c80ea0800e59006408805017501800240345d000460411cc004a4121b0005a15d3f400100812c010006cc800c,
  0x72a660015c0800b1b3193b880a80822a870000b880340f1950004a08042b501c8748216103190003408001d38617f8801e0839ae500012c801e08051d3000a50801216364400320803a51000e688016050dfc003c028adc009643e6a8004e01c5e40020080036d029c0c81260802e03020450802e68eaac000c7cc9d4000c046b6c00429f90c00030035b2001500b49c0018c0800fb55db4488122080c2210002e480900800e8f001dfc808a6f70f0002e080468b00075c802c454244002e08000a7043860805094dc80000a0800a99005c7c811408019ab01b2f4804e2d58c8004208007610048b4802a0802b9700e1f0801806c8a00068097be1f000010816e08035a100043c81da08006d3139f4080462ebad400423901b0001aa07ef4003608005c90e8630804e0801421000bd4801e3d8698043e0801fe1078fd4804c14e29c0092,
  0xb94c34003a0802bfd0023a0803e080049301fe9480a608002cf0d2be88002094444002a0805e31000d40807608e56c00487753d4006c0454d4004402dbd4006403aa4c0086245d7000780cfe60002a08000ad08001e7041b9d00ea080ae2b003758807208006b9003f2c81ea080079f007d408134080046300cf08833608011c3009aac80481378fc0102080073701157880303ac7a8007c079800001208025f90016a48012410e380054081106b0006f0803817be2000160808f1500e9048006080032b0af6f8801808002dd100b78809c0800805032d00803c03055800240b1840001201b5dc0030080011b043a94803c03f78c003e11f2e80066080112d002c8c804208000c102d848808a08039b3005a5c80180b6ccc001c08004a90049d4824cad184c00c28cf1a002b20800a810305a4804608a180d0000308044020e180082080004308000c103d8250002,
  0x8005cf383c4080140801115001798801808058df0006888058080079d0047288050080061f4726b8800a17616c000c080f20f002ba4800608ade000622398f400ea17f168006c0318d000480b192000700802e9708730081dc08007c9014d98854a05889c0122083b7af000170802424eb1800581629d800d205accc0018080166900318c803808059e9000284800408002772b8ef48030823fd400300fef1c000208000b50655b880721294240012277de0007e080277705bd8c80061429a8006c0804dcf000580803a270c54004a0825cf7000aa8801c8b1940009c08015d7161c5880780800ffb0011b883440802803000a9080e208004cf0060548324730d64002c8845cc00d2080093500adf88042082ab8f00029c802e0803c970417a880140800ae700c58080301f516000c00fabe0000408176b9000198801e0806e810007ec8024019bcc0020,
  0xeea2802160d7004002a1f6ea8000808091670002688042080e1bf002d34800a08005ab0104d0809208005d50043848024032b7c001608002517a245880380800bb90013e880ae0cb1ca3000004802a03e34800420802ce90b935c801e080048b0e526880300b01cb50000088004080001708000710a3291005a0800ef900435c800c08000970581ac800808034c9058744806015c0f40004080341901e894801e0800779002550800c0818c9d00256880501d01380030023a68001690a9a40012080294709d0c880980a614800a609b4240008080033505785c8048080b80f0024f484da2d92a8003408a0879000030843803ae600068101870000a08087a10011c4802a08000fb405a38801e026ebc00080801147000f2c800c08011f50053fc801803a9f4005a0956e51000020803a08000533ec694803c5accfc00060802051001cf88056c98bac0030c4348c00ca08257d50006488024,
  0x802965012838805209ea0c00720ce5b000180800b5d032e808078081c91f000ed0857c080bf8700085880ce3c4e94005e1f80c0000889b610001e0802fcf00080c804e354a8800400588d8011408015490a71f08014028fe80072080052f690a84802a0d5710004e160474003c13fc0c003c0803e3305680c80ac080042504178480c80800b11045a6c802e0800b8d415c80801e220e84005c0bd8a4003a08000c501abf880aa09832210000148352080004308001158525a1029608136f1000124800a052860002018fd6000180424100010080138b00f1b0802601d744008a43ffd000b2080024108006df006d2d003e080247d011cb080129399d400040801fd30d416c8008089e13500008c802a0800f17002d8080ba0b747c0016080a057001860802a0800f9500c3fc80565526e0003c2c2738000a0f9264003e08544f10002088046081ee090005dc871a,
  0x811525000af880480244c80018152358006c029ca000505bad800330082150f001060800408000bf02383880265134ac000408006bb004b9c809c8bfe84003e01fc90003a31c3ec001218cc1800c008002ef06de48817a01cb8400180800be9003c9c80380800c7325b88c80280802c3901a1b48002482830007203dffc004c0800209391c148062c30a70005408041b7000748808e0e81c400060809e8100c30081ec0803e0501c39884340801003006d40802408055970107f8805a0611bc001c02db1c010408006df0134b480120802d43001ae0801608072c701a19c80020803a03004f90807601fb2400b608000970cc988804203a46c00521eeeb000d40800581002b8880d217eb94004c080214f005d0c8026081c4ab0000808010ad87a0002c1c5a7800160808d7900189c80c2a1658800642ccb500006086f2e900012c8026,
  0x8005cf003b0482580803cd1027744845c0800a85002274806c01d54400540806ff700255c80b00800cfb00216480b8093bf7900000c8060ccd614001e0ad6e8001a0e715400540809e0b0002a480405241b4007e80b4d000020800fb50bc4bc8030081043900010c807e103fd0000602860400309526240022081a86300024080200800709078f80803c08441a3000478832835eae8008ca8e2a0025e0c64f950000048168152e7c002a0701c0000a60c354008ca6214c0004080089f052b54801a080bf7b000398806409aa1000e0083047f00007080e40b4e68003a130344004e080085d026448800244e7ec003a082a4a3000180800e08005cf002cd480460857f610000d8802608072430166348034161c0400240e307c008412d0a4004a0805d6500134080300800ab5009c2082dc019fe80046080aaab00015c805a2663880018,
  0x80059f0543888072080991f0073f4805a08003a1374b90802e10065c00de301a88002c1bc5c000a608005c90bb8b48062081397b0005b081960262a40050be5b5c00940863f050000cc80020a8287100000880420a96b400be08000fb01ba08801e0801b65015414800812cc7400be068c1003b023a0d0024c0c3208009408004c708a6308036080050302d39c805c083c1ab0000448004081304b0002ac8072080002f20c940801a081aa5b0001b48004080004322a43c80260801ce10377f8802a080631700bddc80420863e0000a08002e32c5944801e06edf000060805bb100554480060800bb90125e8804408003475074308034080032b038fb8804e10000590a949480840800d0f459e948048080170905e14c806208019330239b0802a0801d7b006f4480100800b8d006d44802a080e369000348801210001af07d70c80540a562400b008059b3006a848118080015d01aeec803c08019cf00dcbc8032040630015a,
  0x7efe4c000e08000fb080015115eb290036081651f00079c80ac4d08440290080393d0340e481de08004bd1a5db8805c0800065062a20801c08005d502b96880840800449045f608026083e3bf0000bc80a62b7a1800180d1c58007861399800c20a05f4002e080275f0ae348801a0800ac104567c80600800443089fe4804e2b90e8000a037e0c002a01bd500020080019902aef08070050df00062021c1c005a081842b000148803c04b2c0000c08006651db9a88154080009708002a102400100080821125000c70803a01cd0402f029dd0401540800d3d05a9548066080b88500187880066a3344001e08004eb0ccf6080120800565025344801a08002e70260c8807e080489b001784801cc1d94c03b6032b7801360801025017904803e933a000054b5806800043617700002359fbc003608005110052a0809c276b1800045669a0001e06a3bc000e,
  0x13c24c00ba0800833001b588058081eba7000cd8806808f2e8001ecd6ed400460806449002e5080241194a8001a080346d0004fc80540806a75016334800c5ccca400120c9a300054a14fb800340f4f8000120801a0500e43c80240800aa900579c80c808302db000634819e162848024401a340000c08002bd1187e8805408235b1000300801e08001b7015d5cc01403690401c667f3b0003208005ab005584805808000a71c311c80121abbd8001a0b44ac001e049c18008803a72800720804d9b00465c81580b530400780826f8d0000f480fa0837297000120816a05eeac00520824de1000108802070af9801300801237050b08801a083a42300004c821cce7784001008082df00774c808c1c3e8c0046633738015667f6a4016a3efe48000a0615fc002408008157d42048044db56840004a3efb4000c,
  0x2d7dc00040800f531a6334809c09505d700000c808c0f7dfc004e08021d705a5208012080230b01e49c801e080e6bd000140807008002bd00cea0807a08008c3001ebc801c08019b1001a94808c081a995001634813e08000b50800305065ae1023e08005bf01f7c4807e0802e9d000ac8801408000e508000f125d50104ae080013706ffb4803208134810003408010060ba00038080016f01a45080280801ec7018420806808007db19a53080a00800a61004710801e97bf24001a080d4ab0006e0803c080085f108f88804e4388cc002803987c0014293374001e080068399c238814a37a74c0052080166d00b220803e0800e090064ac800a7e6f90000c80db8800068740ec008a0800905027138801e08093a700023481fa13133804c208027d1001994800a0800bf523c07080780242a00048150b70000e43d2fc0036080062f004688806430eb8000120800df30031ec80b408012d1032c1c8048451fd4005c,
  0x80b0cb0001a881e001a43800100801795020b98803ca64cd0005a0800c31010be4803c03d3ec000e080151f0e4518800a03aa7c001e265b78001e08076df0158f4802c0cf874004002fa0c001e03e388001a4bf6dc0064080021d19fc148096043fe000420b97240194ce3a6402c208047a50004508090080046901a010805a0813fb7000fcc800c08001eb38924480320800665017b6081600800257080042701abe100600352e0002c08015c1004be8801c130bf000200809bcf0002b0801652f2b400860e8ee80070487d58004412e6300064d7a558000624a974003804aefc00640801039007e5480020810111001ee08100080010f3ed420c19402adb8016608013f9014d84802c0801f49000f34807e0800ab5141a1880dc08018350e6fa0826c0346e8007005f478010e081022300020480240927f2700000c8020076cb40018,
  0xba478000a37baa400a20947dbd000030808a08001f701ad9c80f21c5268001614fb14001408008e902540c803606f2f8009608002b31ef0d4832402c2b4015a072b7000cc08001c108236880f208344cb0000c4813020a9e4017408011c325d0648032094534f000028800408033f1008fa0807e024fcc002c080033bb7cd54801027ec64005408130ff00365480061b87a8008c08024430541a0801275ad9c00481a5a2c0018081da67000b0c80b808005817637c4802caf8344000c08054eb016d5480581a96ac006c0801393004b3c80aa080006504f100811808001b743a490825808000111748a0816a0802d0702868480f00800fa7000e848016082e7350002408008169b1000c608011ab03d75c82e20243200066080003d048cec805825a2a4004a080f5210065f080280822315000180803012f660003608001b1033c6c804208002c5024db080aa080052f002e7c80ea,
  0x8047c3000744800c0800067080031d081a150074080538f00257c802a08016af06685080220806faf00054c80120814c7500073880560800617009724806408024c5000b1c8038080033500f124802408004ff07ab84808a3d1818025c2c42100182034b9402b603a6800150080079d0037208060137ca000c8081348d00179080e208000ad05ba04802c08046c9000b2480580810519002c6480380800283014a2c80660800b8d4f3dc880042e8a8000380e49d0000c23ff38000c08128d50000e0804c2d58980014080002508000c7198f210046080006702cf4c803c0802b7b00300c80320801093002af8807609c350100000c804808006fb2c7a2c822a090698064e17cd74002a08023330b25e880520800b3f0ef63480060800d870383e8800e080063d28516c806c0b327c000a08078530003c080800820ed9000c408010080051b01b1e0808a081db61000d74801a0fd258000408016550455d0801a48e1f4000a0803ee100b2088020,
  0x80285b024a04803c0783340058a8f3fc0060080305b04ee64801a89b2c8002808272c5000348805408027ef0370b0800608088eb014a3c800e08112b1004fb8800a0800d1300fd8c8042080982f0031b0801408c9c7d000028825608894890000fc856a0807d3300217880680fdfd8000a035f1c000e080e16100060880b208012710b589c800c08133630017dc80620811357000de8803c08003cbaaaf508018083796d0002608040080169300b8208048056c700054080340f000828801277144400260803c4302a238800c1385e0009c138e78000c3fb650004e03b69c001e080155f0030c880c40800407080078b004ad102f40f6b58032c08010fd034090802808000b506bd60805c107d98022608001eb00a584800603ce10000893ae80001810e1d0008406167800a620e0a4001408005650e33b48046023d48008c08151db00019080040800c5b007de8801808008db2ba388802a,
  0x2aabc001802568c00420800cb38d60a8806208004810036a4806001d47c0058080509f0023c480960802a2500a6388026080045500be3c800a080d18004e0801f4902c76c8084080018d00fd5c81da08000bf080044f03dda101fa3f279401cc0800869016404820a0800083036540807a3d02dc00060819c13000140803c283d68002aa406bc00d80b783c003c5346bc000aa2d968001a08002c5433114802e0808a4100b568809808005bf00a768815a0800f5920406c80745019340012040748004c081181f000ae0803e13fa9c0016080006708001510349c9004e041244003203ab88007608000350926c4c0e00facb40088211b6c01dc082cc03000724822e08000e59fb8888034099240007e0800e215ce464805035d874005e96832801760801b59007b64800c080486d01b6d4800a0800409011490804408062e9000388801e0862edb0000bc807e09258fd0000108006,
  0xbe8e8003c08002ef2ee23080660817333000c34807808ccd5100001c880a0800029298ba0804808006f70d5b30802a2f9f6c004e0394600034080007f080024b0f85f9001206c68400f205ce30004c080b25b000258805a0801e3d000c6c809e0fed68000a0809f9100444c80320804a7d02dbb08022080561500714c800c08028bd01a13c801e0807eb9001b78805427915000480268e00002af93340028872c640020100073700394c803608133810001a080100800fad050400804e055b0c02d208284d7000940843e400f240030080047f038bc4800a082ffc5000390800e0808617006a9c803a080002908000a7086c41006c08011d100d1588042081f36900018c80240800e750982ec80de08082b10089a0804e25146c001e0836107000078802c083131300007080c60800c075556c4803a0800e4b00a050802a99a434002a1d85180068080065b0109e880240a56d000280803f8b020e20802c0801a6b0344a8808e,
  0x845e8000c02a8a000d40e49e800280808f3f00eb68800c02a690001205dd8c002a084ae01000048803608146b70016ec800e2e6e50001e0801b47002e6c800a08026ad001f8080482466f000080d56e00058133350001208b59ab00009c80023d7bd800461ece04003608002591ed6508042245b4400540d8e94001e04c1e8004208000b303f53480ae08093f70051a880260800c95001a248030041bcc0034081f7870007d48056080d44b005db8853e080012504b21c842601fd40001201aa54000e10b1000018858f100010083734b000390800e0275cc00360801ab9077578802a08169570012448012080166d006fb0801e035f6c0084214fcc00360b3c0000640e3fe8002401a850004e0bbe9c001408023e30d4104802e025c5000180805f63000ae08050080003d080011522ff0100100804ce10073e0805c,
  0xdd358000e08467b900007c80160800fd1004a1080140421580022083b3f90002c480800851c310001fc8012063b00002a0359b40042056788000603f70c00100c9edc0036019c5000bc080c829002a288058080002b052a58800c08046d50026d08782080570b0023848184080089f023a6c801a080bd35001af0806452b7f8000c08529930002d0806c05f0b8007a080d6430012d48018080777100140c8010080000d08000ad4fbb050012080325904edb0803e080463900042480220801bd90412b08012397644003e046b700006080220f06faf480541d30cc00183b4bd4002eb0787000060800115558534801e0805fbd001e7880087f6f2800a6080082707347c802c0833e510000f485c4080006504556c813214f1b8009408113b700024080061b65c4000e03d7a800100802b3f0169f8809c100001346a640802a03576c004808004e10f9fcc805408003cb01500c801e,
  0x10c03800907c795800563a6a3c001c0d160400300801079008a848198080de3b0001bc801a31bb60000a2267ac00740edc4c0078080bf87000cbc800c086642d0001b4844e08002e7019200803624e8a400240800c77001e0c8006a6f2c000320801d2305632480a80801b2f0bbb2c800a0802309004e1880480800eb91412e880080812239000298802e095a54006846d5dc000c080217301023480a0080010f080011b179f950066268ea8001e513174006c08002510c9c848032020e90005a0808eaf000e9c80e47ee1c40052080007f0919b0806c084c04b00010880720801eef18b3648032080285d00b350808408002e300569882c40916bd5000040828208004630194a482408f78d4000401f59c00189c3354002a369ed00096341dcc00721da72000060800fb500f38480120800097018870801a080071f0d94148022133a2800609e2f6800f0,
  0x85a10000aa08001fd30d9cc8016080f15500108080140853b4f0003588028080098f369438809c0801c550bd6f080860800d8d001304800a0800329005e50800e08250b5000c8c8016026598001e10c14c0054061d94032a3000003714cf0c0540800f17002bf8803804e068005a0808a6d005cec802203e22000d40439b802aa0804d0f002b148006100bd80032080074f03d8948004080ddc50069fc809208013690232b88078033b1800b408004d518577080462be0cc000e08010850079e8807809be305000008802a082ba690001ac80b20db720006c080002b06d998802a0acac40048080392903e7cc81b21bcd4000060803bd105af44809a0c708000a45cfac80052056afc00500810e2b0029d481d4403694022615060000f20f0b3c0094080066519767c808008001bb08001fd00d78d00b40a28fbb000014807608627bf00006080060800bdd0042e4806208002cf022f308034,
  0x1e5400036add87c0048979cbc00a808041ab0031a480a2068970003008048130043b0807806d6e0000208006a30553fc8036bd7af0004c080085d001e788014286e50017495420800e8080041b0da148807e08001c908002bd00fe4d0002bbe148002408016690018708070158d30003e0db8a4012a080007f036600827608018c10088a4814c4b9dfc0048191e9c00068656a0001202030c0064cdba74006608054df0075a8804e6ed4a400980805dd300076c81f20aaaf8000404b15000064164e400180800293077bbc8102080042d013fb08044085928004602666400e0557cd402380807895004164800208034550050d88012080011b06ff2c8004115f5c0290080738d01336c824c080876b001a74805e0dffc8003894cb280010080016f00b3e8804e0827e09000dec80c80451040010080063d00531c8036,
  0x8001f300aed88062086c1910000ac808803db3c00120801c1901a1908024252978000c080337f01fd10853c0372f8002202a9b4001e1ec07800240801181039d50804808001f700ab00810e0802e57002b2c803e0930c8006432c9a0003608001d303c2dc800e3b360800100805f350026b880146930b0001601e74400f078c60c00f20982c0900002081f005b500000606972c002608019ab00e3488010080eaf50001c8801a0f1abc0012080017b058db0800683fc54006617c8e802340803e2f04d87081aa02bcb4001c02516402ea082b441000cb0804c0800f4304648880440803d9700c3d080880802173001ce08030082e625000300808a0800a39002544800c080006d032d24801e080026508005170156790026080127d005e9c806408002330800335040075001208001f30706e080141c7198003c0796c0006408008e9039ac8802c080ea890002e0802808002b300ff908048,
  0x800e870065f081c0028ef0001208000e90800119087b7d001e2be7b0000c0861180024080ece7000510802c080169f00114880061e5af40046080059301a1c08020b93c0000b2080096b1333ec814003718c007008005d5712e24805c0801c4b00f3ec81fc08025810008ac801e080062300b3108044da8198000c0800059178a90800a567bc400ae7035c000e0023d80002808001610558f08138454d40006c8a346800020ce98c002a048830004e080159700f60480409bb08c015c080585502a27c8044080032b15fbe480960815aab001658802a0802f0901a4d481920802bcd008510801c0804e5f014178816a080009d0355f4814e080e1fd0005b880fe08403b100005c804261c6e8005273413c00d208007450193208014500168004e08099c00640800e7500d2548194056764005a087f4e70001788076059a9c005047dd94007808015490047a4800a,
  0x5a360800788a9bf802b00801e8f1039f8809808002b30576b880a008018431b05b88120080944500022881be080156702d0c4803c07025c003c0a903400100decb40012081e3a9000288800c0800551007f50806879a06000d20806b9f008c9c802208178c9000318804808006d3002958801a01f8ec007608006850023b880382b8c5800060789c4001e0800313050ff08072080262706a97c802e0800f250456f0827821856002a408005a708008cb002fb90254080735b000490801c0810e490018188024080d30004a08095f900073c80a80a13005000014806604bf40001c035e08000808013270010d8807e18e954004c2afd14003201b5800064080003542c4f8801e08f7e9d00003c809808f1ab100003480ee02af30006602ebfc0062030b6000a00d0b600012080a4ef0007d480182fb0bc0014080bf930006c4803a08007cf5338b0822a474fac0276,
  0x26b860037e09650402ca80055000de26366400140876ba9000034805a080047f0093288022028b0c003802ae0c003a080012508cf108026164b6c001609abb79000018808c08191890002c08010080d20d00012080721933ec0056088eb000408e2c3000084daf80004e033c7c003637ebd80066457ed400300809e5300061c801608064090007e080120803299028ee4806208016f7028a78803a08000a74b1a94811c080071f03598c80f62830a0028e0801297118f6c81d40801d7100715c821c471bd4000c06a984007808014cb03e9bc804604d6d0000606597c000c037f8c001e085a5710000f080722509d40006063240006c08010a50e2ea880b61965040052080a493002808804293138c001805d75c002008001c1073bec809c0c8e240004080033b3571148024080087139b304802c0800d69079e048186,
  0x8000470e2b00801a08016e1006284800409978d300000c803808019b1006f7c800408004556fbb4480721101a8002004a498003408001330582c080200806f61004e80806c07aa380100044418004208404170000848014cc7f84005450830c0022080a0bd0097b080081000013923600800a08b254002a046d5800600588a80014080121f00121080282311200042080035512795c834208155e3000108854808015bb00f8488036080594b00083c806a080017b00ff788026080115f000cdc80541454cc0012be5eb0001615675c00300819e0d001464803e60de08000c027350004e0800e27001744801052a31c003208001b709bd508004080683f017b98800c08020b90059708012081b4f10001d480060266a000200800971005aa0803c080042502e5b8800a08000a72edd6c8168080003b08004450cf60d0014084313f0001f4806c104164001e08166a300041880d2080a7950003ec80e2,
  0x80061100dc2c827208010a50818f08006080d013000c44801e06dee80016080cf790001bc800c08000c16e043c80422ad500005408047710003d881aa0809a7f003bc48014081e347000a3c801808002bd2ad13c801229a8a80052080230906ed248056080048104c79880c61cb70c00280802f4d001d1c81740807e4300029480a8080010d08003b902886d03d4931d2400229bb968006c0803517049020802c299b58001210fea4000c01d87c000a080012505c298802c2a8a2000100810903000e40801a0901dc000c40b8e4000c10d474008ab666c8007007bdf8001408022a300094082700802ec1000ce080ca080025fc3191480d41cbc94010c080045d00f744803c02a3b4003008029f30b3154800e0806d9300ef48800a08039dd000b64802a080043f03e010807408006fb007eb88096146be4038ebf04000036c100a400da1feb20005a0823b850005848016,
  0x73b504000c08003976f9864804e08021c10c30f0800808034910061c0806a08010fd3e4594812c2606ac0050080016108005b300d7250030080368f0765ec8012080036d01a81080640811a5500043880e008006850d97188040082a0110008b880681258d8007e0803c430021f480e20800b89001c388030571c98004413f510000a08330850001a480d408109990002ec830a0212a0009601a07c005c2eae34002808003f50a24ec80660800a930037e080082af770000601c51c003c0800a390558bc8046d5d3800110080085d01a0e081fc08003b303160881c4cbcaa000661c98ac001609c6d8002408003df2932e080fc2d580800240800107491ca08050d3a0c0000a3850bc0014089b2e100005c80404104fc0020080166f00304480b4080091d07a7ac8234083b5fd00039480e208057a1004a7080120ca9bc0074080037129068480ba08006f115979080100ad250004e,
  0x20edec02fa597eb001b67cb26c01088e57b40022386f7000321fb49c00228c5d58000c080015d09c870807e50940c002a038be00002080374907eb3c81180800a1f0022d48158080c019006ecc806608017b901dbf0815c1062b80040084870f0004088066080bcb90002f4801e08012c1002bb080240801db30181c880a2080092300519c804e08006fd028b18807208024d90751ec8044080e29d00055480460805a4d002910809c0f136800500801223003f88801e0297740010656a3c006c0805a1300213c80fc76a8740152080b2f9002d58801c0800017127d70800202773401b0080312700169c80ae0d05d0011e08001a5080031304cf5d000608043bd015b5880120801e2b06b214800c6cab9c002a08044d7045738800215686c00b40812be30033d4807602e140003004c0e000a4157e8801c8080425b011a5882b61d3d84010a02eb080082,
  0x822bbf000f1c802406bf5c00180806109000434802446d9ec001e0800dab0022c08028216630000808009770017e0801213243c000a01fab8004808000592be258800208108df003adc809c05b14402e243880801240825fc90000f084221bfa64000aaee658000c40092000300810e5300048080201cfac0001e05dc8c00300805aa900031c800c080fd51002d8c8046080033b08e80080447cfd38000c0800dcd1ec26080ca08006f701d6c480840198e4001e124ed8004a08009899d43fc800c0807fcd003a8480760437d000662ff0940014080059f6bcc2c8036080079d00ab1080b25c334c03022e44c8001c08007e101bb708032051fa4004009980fd000024803c06f3fc001a0d8d60001e080c8a100033480160802bcd001728802a038d6c00141f5e0c00a620a210003e5e5aac00760800cfb2500088032,
  0x906135000020801e0285c40022080285d063c60801a08003550071ec805a14d308009a080f9b90003cc800e417608008a0855e5500008c868808014212796548050031f8400600697c40010083e08300045c801a8f9d500046080017b00d05c80720535e0003cce9ef801340be4c000060803f370038ec800408019a300206480126475f8000e081d18500007c80040567cc001e0c6f18000208013af00445c803c0803aa5000e2482ca08057c5000e0880220277bc00060a37b8006c0800fad162a508030080118d00da70800808106c900040080040802291001c688098080982900512883be08006070103a482a008969ad000024803c54c264001e080030500ac6880140b0fb0006a08000d30902f4805c1dd00400120809521007580801808169ff0001308012080490d002fec80660802a010ca66080060a4f24000a080002b080007f220ec1001e47f874015678193800ce,
  0x82ed3b0006e0809a0802047007d4c80261bc9e000162ebedc0060080ef710017ac80182335ec00260512f800a20a8cf4005408064f900bd5c818a08004e1092e38827c080003d46ce00811a080062f00bcac81100800b2300268c800c0b8f6c00240801b4f00f2bc80040534cc00600815d730004ec80e0080004308000c10660a5004208000670913c0805a0800c91047054801e032a500034080035f74761880600806ca100028883020801a35000f74802e08097f700022880122a606c001208002e30ba180800208ac8a900002c8006080021d08003a9007a9100540c3e680006b41fdc04a208d2f5b000018807e08001a300981c808c081ac47001ff4804029f67c006c0d80b40230080a39f00e1c480240800fbb00c14c800c080076d11abfc807c0897a4d00005480300a5591f00000c805a081cdf30000c0801e04eb040066095748001e08befbb00009c8008081518d000efc800c08031c300c94480400871c45000024801a,
  0x27b6400bc084928500009480160800841042450802a08020ef0d6824803854100402fe0841ce30003f0824c0803775060ac880c608049b500963c800e02177000401e0f90002c0800c9d33f1d88048080001f1000047339cb900d0080aee5000c188056080033501865c800a0e6568000202be94003c6386fc0012080569b001198805e7980b4015208002770111988046081f18d000f3c80309b52cc00146704a4003408ed8a700003c8030080011b00de54803279415800480800edb01a97880900800c5b6a67c881bc08011a747eae08108080ba2b000ad082d60e218c01ce0750f8001c0ba570002a080095f006cfc80120800095044c88801a41a454008208002a101026080187f5c30000e080b5bb00275c802808001eb1f6d9480783b5e3c006c08001670ac5e480120800a8b013c988032080385700ae2c8022a5db90007808001f3021e40809c080eb0100049880ba0f32ac001a,
  0x80010f027fa4804008027c10019448068b2d4ac00581f2f8402c004bae400227adea0048e9d5e74002e08047990065b8800c0801e2f0019b0801e08029a10010bc800c082bef500015c800808019a903685c80960800bcf6d348080700803509001b6080ce08245c30010cc803034a564007c0800977819f3c8020bd4c94007c08231c50000cc80321bed70000c32999800465527ec018e08005bf0505108096080683f00037480160801a35019fc8808c5401a000dc6b52d802c6083c16700051481380808a23007c8480d208108d9000178800a588294000c08ea29b00002480bc128c440010d2519c001a08f408100001080ee8c0e2c0032080017504c3f080880410400078080317f07b4b0800613b1740014080013308002770589cd004c4a3f1c003e01af0801200a8638010208000e9079bc48010082395d0001148090162f0c0042053d000006,
  0x8018fd001164800cb5e594000e08000b508000e3025b41001608001cf9c0d748036081a53d0010088018081dc51001ae8809008f5dad0000188026081590100094c800a080954b00df9880c81ad5d800ee02316c010e1c14f001440802e3300085880e60802cef0498dc806007651400b8022314007428e5540282080121d47a4008090080003d06056080060b165c016c0a7e07b00000c809210efc80012080195b00172c8004080118d01c0a480bab40288000c08002770063608068081a02f00017080ea096314002806e3c4000c08018ad0021fc80120808dd3000e7080725f1f3c03aa08006410637b8808a2f336c008208070e500042080060800e2700d86c800e2329a8004609346cb00000c816803e55c003208002b3112928804805eda8000a10ed5c000808018b90e713c800454075c00240fd6d40038080b8d50002b480100800b930035348026063e3800ba,
  0x8001f704449c80922f91f80064027600016a9254cc0208080336b02634c81280804bb3000454800c08002bd043b5c80f04f3cc40028276834003c080024b67f1c4800208003fb0d71c88060080abbb002d6880220805c0f02058c80060269b8002008ece390000288028051b5800180805cbf008bc88014b4c050002408099c7001fb88004a45a40012c0806ef9001368802c120c100040808bf0010e039d2c005a080018508002bd0110410240080038f0045c081e20800455019d8480180805003003be480180801c55003224801008073e700351c80140803139000a6c8088be4d6c000e0a068eb000008820e08002ab00e754816a0b8c48000c9d6ee000780800869322010801c08052eb0345d8805007f618004642315c0020080120d030394801ca6de74005a080bf8d0004208024955b48004808e5a8001405f32001da6b143c009608ae9970000408166,
  0x13bca001aa12af3c0004080a855000e048078080457d0020648002080041b006710801008002f50096f0803c080232f066af8807a080293f0331248052019ce00056080003504306c80220801c2d000810803210339c00540801271013ae4802a422e30000c08006f13a52a8808211ed1c00a8aa08d401da256410007e166fd4015e1389b801a80815ad9002a788030080018d02a31880f008031db00dba88240022d28001a1260a4003608003350cbee88004080028300e700810e1e225c006003533400020235a00016080038fc33edc8032c814d0006a08001198e5c84800e067f60003c23406800242e4c20005a31f1cc00220800b03004ba8801408001fd0500c0800c087f080022c9450c000e13f5e8002a08047ed0118ac80240593e400ca0802cad0016c882f4080148d06159081b25a664c000c0c4f6f30000048064,
  0x8005d10196d4801a154e700028b783a0000e058aec0004c9b7b400444f685c004e08001d3079ee8816008064ab000d98823401e15000cc178d2800b05bbab8006408135f500057080bc09c1d803940802b130b421081e2ac222c001601c1a000140800f290015c880160825bfb00006c806803167c001e01c880004084390000080802cb30338b0800a08003774003bc80180a1185500000c803002cc3400148c91c40048087f031000074802201e9f0001406cba800e80800161080025100c3790350080518f001b98805e08002f90179f4803201c178008248e76c002616bae800460800f5b000f3c850a080033b942ac88002080046943d8dc802a083a25b000310802203edcc003804e70c0018497684000c1f9474003408163610001bc80a20808f990002b88078205218002c10d020004c080127d0196088134,
  0x800b470a866882760808261005ddc800616efd000100d99b0004a1161bc001001c2cc001a40a03800ac080202d0007b08026080651100170c808a08007db0800815001ff1004829c0c0005208001f3025974801a234418007008000650d8018808408001eb01908081320804b13017bd482e467463c00d608002d736ceb88050080095504bba88006989a5c005e080bdef000240802407921800140956a3d000010803608008c3c4641480dc083b1f10003e48062242818003a08006a394c044800c080057700ae9c801e080999b0023a08020866f20008262943c0096c4f6b000a2080224b0083dc828403f9a40034080655f00a9ec802a3f706800b6190e3400ba0800265337f4884060807ef10003fc800c01be34004e089ccaf0000788020089aae3000038802e080161b045b34808cbc3314009a0847c650003608044049f48000c6d1680002802a8700006,
  0x4682cc001e03912800100852cc10000a880140801445097ff08004079d28005423928000263974840004b99f7c007411f24c001802f36c006c080007f025784802e2162a000500801ee30023c0800409c678009c0800f2924d200801aa84bf4010010bef4019a105478017a08009f700824c82860805b4900c67880260807a690002ec801c0968ac001e0801837161ef880302e2a08001e0800047080009572ea3d006608007f70e01f08314042d4800c0080144d02ec48803c0ebcd00004080363b020ec8801435ebe0001c08066b9021a6880247547a0003808001eb05021080583460800050485420001208a593b00008c800407061400f6080006b0fd638808a042f84005608076330033c880240a4ec000280eac90013a080064d02da2482f801e9e4003c09dd6ad00000c80963716280054080393d000540811c,
  0x41e848008408006bb2c3b20803202310402aa080aceb0005b8807808040910032b8805c02ef00000608036ad00a12c808e08001678aebf88002080095902b4748036286d780004080002508001252efda1002408027530781388006120294000e0800445057910800a0efe44000607e99000620803eb9006f4c806a3873d802184a121800e4869e4002e6080273500b664807899275400a40820c7d00007c801e1b4100002e080003d047454808a080049d301b308152080110b02abfc80480896dff00004c8010080246700ef04801823c37c004e080085d180c90801208024af0d860c81fa0800c5f12c638802e0975cc00980800167150d8480a6045a800020080050b0dffc080aca0f3c800ba5bcfec0056080406d00068880183e0e28001608061b5002b5c80144930f40160080001708000970da97d03c8229b4c002a284f200064084d4f70003d88056080016f08001e702ea6d003c,
  0x35e68007e0e56ec00a2080002b121b7880440802683011e7080de080005308000e503a7b500d20802a9706a81081800803ab7038210803ca943d80096080185500122c801c081014b00018c80982b644400d808777bf0001048040080155f000e7c8024080015d08001bb01145500fe08de2cf000070817208034ff00399c802609d88000b2080282101181482fa08008055757a88006035d3c00200800b47662a4c80349d398c0002081ee090000d0800408006fd094b4880420805ca701ddb48012081a2190006c081400802b310277c080c40803611018138826cd79fe000a663c90c00740448cc003c1131a400161f675800b002b118004008015b5017e6880120803be3000f3c801208000350d6c208020080c455000320808a083a54700004480a2080078d1b63b8804808030fb03911880481a3fc8003001ae18022c080b213000d50809808001eb368440809a0261fc009c0832ae500030c81760818a4f0001788040,
  0x805855000d3880140801d390019308046081ed7300018c800e6caeb8008805eb4802d80869a57000038806c08008058e3e10802208024d7001674803c080038f0075fc8014080147500e1ac800408003370076ec8054080be09005e5c8032124e080016083c8e100026480380558340046080000d1790d0800808001bb0151a0805208295d30000b48090080009d080010d31701d007e08004b10113a0800c0806c2b00022880080807b0100f988800408011450273f0800e03b41c00400f7464008c0801525036d3c8028bb782c00748c9dc40214af5744048254df78000601c00c000c08008530160c48070080001f106adc8012080314b02b23080240238f800540800c9d012600801a0804577009184829e3bd1b0001e0803c1f007cbc803603052800745c570000060804d41000374802408010250389148136080006b0b1e40800e0c88b400883ef79c000208b93d7000070808203ea9c005a,
  0x80758b00147c83023e9b880048469438001057aa58002a04cc44003ead62880010080061f02dbb880300800107080043f023f59000c08003f103d2c08086080015100b54c802208111ad004c5080180800fe95e7ac080140802e0d01e03880060434fc0004080061124bd9c803c0480cc003806f31c00421ed748004008006170035b88050746158013208092d50031b4800a0800e9507c0808018084a58b00003080c8081eb290001c081d2080493d0006b486f00803085002f1c80de055f80001402f9f8005a019cdc001e0801d63002e288066024064001c080093500306c800208046c70138a0802808009ef029a30803202b9c4001203f848004602399400123d8ee800a2080008b080023b01b56500920802c17087490806a080018d017c4c8044d799b4002808017c900156c805c080157d000c348010086ef6b00003c806e083e971000190812c08006b96c1ee883ca0806c59005d848036,
  0x8c781f000020802e083378b00012c80080806cb3012ff4808e08008291e09d880c603a83c00ae01fd70002a072fe4005a08002810142c880320800665174b24801801ae9404020eec70040e03b0a40046080011b051bb88014080a3b70010008016221694001e9e73780018089e029000018802a023d0c003c08014b10032dc80264490b00046080040f4b951c80200805e7300238c800a0805f7701ce308014080006b028e8880160816ed90001d4802a09a3c80050140768007c080160f030ab080140800f590022188106615684008c08007cfb218e4800a06a1d00012080154300e6948006080008308000df19c3e100242800003adacc8806e0597a400280803173003534802021080c001c1a1684003c04752c001e069f00000c0485b8005a071424008a08007c9007620801208004e1044eec801e080ea710009c0803e01f1bc026a083d93f000070818a,
  0x24871c0010080166d2b9074803c083bc6500045c80240815d630001d48062080d34b004be0801293c1b40034080594d0005ac802408039bf00f2c4815008008bd3a065c80a463811c002211f820029a080c179000ccc81140a425a900000c80cc92f79c01a608005171b6f2080d01a7cc000de0519b400a202b740005c08001611c47c880240439400036046cfc00541127b40010647e74002c080044f019aec805a4000002b0d520c04208080ad00023c800a080156700c858807405bb80003a09675c002c7851c4005208721e70000908038038ea0004e2a02fc00480803ec5023ec481ec72adfc02ee0806a4b01aec080e2080247f05ec5c80c201d27801900800a81009af8800201f09c004208015171a8b5080161e6bac00421e0ea0006ea3a3240024135bec004608044ad02a0f0801414c57800b20bdc240002,
  0x8023b1000cfc802c22cb2c003a08144850020588050019f280058033ee80038080f02b004778800a080097100e87480361171f80024080f4db0001208060080028d01b8a0800e1d03d400100812c71001b6c800208006071e2960803410c78800080800bb94d1448801c26bfb000180800b5d0176408006345abc0012082e90001a024c1c000408001994db2cc802a21b88000980ad45000461eae0c0024b40c840020081ad1300008c809a080017501b5b8809eca093402c40801a11029b94835abfcd5000280804fa900444080840805a1701c728804e02558400923b6068000a08325a900051c80180814add0010748032080009508001cd173391009a89145c002a0803e6300451880ce0804b770003ac801603c1800002080010d44d01c804e8eb9e0007602ae04001e5b7a4800180808a0b012078802c372b300024080012500d8888012,
  0x8001df012a98800c192c900032085f1550000f4802807d64c002428d5ec00020802ab907f030801820a340002e05535c00140805029007a4480703475a40164549e8c002a0814ea5000dc0805202d53400d208051f7001038802a01c104000e0a5007900000880d8080227f000b488064080109d0094b081160f4f940318080e36300028c82c40e970400960815d13003100801c241b480018019c38000e08009f5008edc8004424ee40002080a4230002b0800401a148002a02d654003c08003d10046148008721124002202b6c80002080020900aafc80280800d2100c1148024080073702c2a480541c33a4000e09528800164e4e54005a080132d003228818e08002dd56debc802e0257d0006808516b500004087660803605001b9c812808021c7000d9c80362a083800166b20d400140801db700082c800608002092df4d880b2,
  0x30e6c003c080620900698c81442d2fec0040629f7c005410e8dc0008080dca900058c804e0289000060080208914e34080d8080396b0018b080de08003b900f78480420806949000c1080169de5040030080ae130003cc801e081a6ef0004f880244083c00038080f8a10025d0803421b4a8000c08006f1007f508038080010f1a446083d695e284006c080260b005514814a08000593b5128808c08a085500005082204a289000680808fb70004a080420800653009f7c806a0799c8002c1a86d0002419e21800300869a9f0001e8807892b358009002d8a8000a0803a2b004b8480ba08001e70cc570816a01a84c00a04682dc00d42e0934001c03f00c002a080305b030d088032080c0130039dc803a73acd0005c08008212ba858804c02d840002c08018d10009c882920822cfd0003fc824e08004810d60d88154080091d055c80800829dc100034,
  0x802173017bac802808001a57516a480140a2334008e0803c650008708014357c0800040629a001e80800ceb005110806026b9d0008e4b5b2c0098080095906c77c806c35959402d01694b401f603a4a0001e08002b30745ec80060789a800360e0acc002627a2e001c0082097500036080660279fc0008080042d01ee14802a080007f08000f10caa310004a10e380090c88518000e08005c904021480100be11c00182f0b14001a080003b987c288064030c60001e0db1bc0078363ffc020c7134f4003a0812dd500061880bc8d6470001005e170000e4fe574005e01dc88002a080035527483c80540800d0f00150c803222df78040c08013370ec640800608006bb006d7480149cebf400520240d8000228775c000408021dd000a5c8024080421f00039c8026080244d02b94880109ac848016a,
  0x45ea00072678bac002a03b71800783b6898006c08044f9000360803e0807fc300053c800401f53c007e080103f1bb8e0802008000fb24e560814808000bf10f7708036080a943008e14811408007cf91125c81fe080010d013ec082a0409b00006c0800a9f0105188002044374000c080aee300758c80540806d73004ffc802408cc9f500007c805808293e9000414809608059d100f840800662397c004a8749a0001202379400ac1b20f400488219940008022c1c0336080010fbf55f88060080047f005ac8803a5a2c0400660804aef0070f88020092738006c3e170000b2080f281001b9c801a080111500b63880180800c8900201880100801e17000ee8802c03cec0004256ba0c00646c9d7400902ba9f4004808005e7004614807a71905000ba7c459c006a080664d00022880860802ddf01d044802a01bd7800e8080285d0033d8801a,
  0x863dd3000038807604a724007a01a738001c0800b3f002e20801215cf84003c01ca3400300800a7b17d594810e08002a50cf9d8805408005c902cfa080200802e2d0020e0804e09d5f4034690508800261a7a0401500805297003ba4801e389ed00010080034705c670801211d81c005416481400244ca6dc009c093fb4014008348ef00013480360b7c680016032d84003ecf1ff00028080024b633c0080080801f6705e01080401a2fb00060080025f080040f0078f1004e0801b41000c9c812e0fcc38010c080013d080029302fbe100fe08003a900679c826a08000c51153f0836608037a3017a34805e01e91800120805dc700fbdc80960800ec3009078800229d6ac001e08058ab0053d880040818bd5000390805424b8380014080413b001820800a08003d1005bbc80560822ffd0009a0804207cb4c001096cd1400146da27c003408001c10637bc8066,
  0x8073c90014b483ea080074b0f4c288016384c54001205fbc8003c080004908000530bcc11000218faf40004080017f08003d1009e650024084aa35000054806208000c1028c88804c080009506d8c08068030490007e07e814002e31db080008d5c6e8001c084e8cf0000f081200814369002f70815eb0f9cc0286ac945801760803aa9001cf480101cd844005a08014bd00fdc88012411d1400140c62d40076084b7000485a4140000c0800a39002628802408005030171608008080004f08000b36ae8b1002e0568a4003208556f30001f083e4053548000a08631c002a081dc4b000420801e0800b890ba6b480061bf4c8003e080018578ffdc80160b0d3000320801d71000c74804808002090225d480c60800025080062b0e11d101e608003b308003d7006bb500040e136c00980797440072083c8e9000238830c0800d3d389350801603825c00200813e9b0002fc801608000a7080013d06efb90050,
  0x4e098000120804445002d5c805208010af22f7b881920800259055164829409168c00020c6268001c080063d064650802608004090d46d480180585ec002e1d017800a886e338012cc7afd0002001b530000ad6581c0032080052f0200f880540869b6b000070803a086f25f0000cc801a08001b70b7bc8800c080170f08e2b0800c0802ce3000c6880065d7abc0036029200000ccd2808022e08001af1b09ec80246d1ecc008e080006d495f48805a08015f7003a5c80481475dc00141ba93400d008001d326febc81e8080374f00223480960803e8703a960813c08003fb0174d880380811ecd000208821c0807d3b00f500800a08012d100fec4801803321c0078080457f00135c80680484e40024badb7c007615967800140805e2d00bd20801025db800054080037702269882e2080011501cd7c8012034bf0003808000e9015380809a9d92b40020,
  0x80991f0001a4800c08a9cc300002480b008005c900fa7c80d8205f34052808000c10184cc8132080090700f848817a83cf9c00d80808bdb0139f4800609748ad000028801605379c002a026f880038555b68000a08dd86700003c802a07fef0000c0be30800440800b1574ff30801008040a3002610809001f5f0001a16fcdc004004aba4004e0198c0004e17ca9c004a080003507a750800a2413a400480a9f2c005422efb400f028368c00784d3acc01aa01986003c62d5d0c00200be29eb0000048042080179f06a1508054086ff7d0000f8801608039eb04980c80380cec8400161cfaa0006c080009d080046903e8c9000c029cd0003e03adb4003608004272128d88028080178d0033d8800e0acc3c000c03ba5c004e4e7d3802e027c1c8001a238274007208036ad000770801815ef200030,
  0x8000ad080010d0cb9c100048d5a480020081154f0001788054441c7000841500b8020202489402100c8f94017408008270996e4801208000dfa0e828803008022730a2be8802674c7440016080022d00bf408026080033b006ddc80660800ec304fee8801e2b1e0c00220803be300118880aa51c5a4008208027e3021810817008002094458108052089477b00006c8012023088004433b26000180800161858d908010080144d304e908044d3faf800721725ec001c0cee8c03ea080077900571883fc735a2000560802a130d8c1c8006057c580064080100f1bdc20801e080653900384c805608016a90109288070080e1710037388008080091d103d088030080038f33a618805a08010791b5744804661bb58002a08004a901110c803201dc900054bbf2680040054468003219d4a40006080017f00f238801e08005a7042b2c800417ccac0092026dd0002e,
  0x89c38007008002a50ba768802a255fb4001a08003b9008de0803408011c50ef83880060816b3b0002dc801e084c300042072954006c081f46300018c8128080017b08006a1010275015a08037f300741080061700ac002a0800259011370801202286c004e080210d0fe0d0805664f364001c20e86c002a082604b00019880180e21880020087e57b0000c8805e60888c0324080201d00243c81c808245b9000e94804a01daa0002408092bf0007188054064e50001608022a30006cc813e072648006808002ef0066b8800c6518e0001e2ca27400060536d800b40374b0005421e5880076080006d0cf9b4801a75fb7800101aabb800081f1e78008404cbb0025c046068001a24328c00fa6b7f3000a8080021d41418080963aab5c002a08000c718ff0080800cfe00004e08837710000648004ab3c24000e,
  0x28960004812af1000d2054ecc001c08000b508004cf047005073a04b280005a04ea0c0064080bce10001a4808c0808e25000c94801c081e1f30010bc80020a609000040801511001728804a08239c00340801faf008994803c3183b400a20801733037a10800c080146b0028688018080e6210059588020080049d107ae880120eee2c004008002870800335016555004208001e7a84140803206ab140028081a0f3000abc80560802c9f072620800608029ed02b8a4801e0775d800160832a890000e48050082bbc70007b4800a0803dcf004db8801e595f2c00b46f05ac005cb7e9ec01da0807a0f00d20881aa080919d000934827c0805c5100295482be72b12000a60367bc000c2b19340020080109d00b0fc806408045d90009b4801a2b1440000608000bf06b5048022080074f010830801a05f6fc000a2137f8001e05cfc4005408002d70089f4803c08005a7094d948002,
  0x222cc005a03a81801160afa540042052c7801900804e0b0087d8806ec9e1bc006a0800f7f51079880141bcfb0004e080570b002dc4808208daa41000030800608b8b5300002481046446d4003c080195b0893ec805e109f0800540805ae5003d20804201a8a4003c1cd634005a0a8e1000aa03b74402fe73f62000a416bcf8001e080ab0d0048dc80220843e7f000108806008002a10154388002080355101dd94800c080127304276480425ac898005a08023f30042ec8126080030111d8f880240807a050001d08022029de4001e080028101b7508060080045d0047d082fa0800a9715cda480260546b000780800b6f02b88080360800b03c5b2f4804e08005bf0052588016080120d1c289480aad5b048003c0804339004a80802808204e9000f3080300f6090001e0800fa700acbc805408010af19449c802c08103cd001c5480600803a7900041c8058020c940062,
  0xae298802dc080269b01275081ce1ca5ec008a0802cef01d4c0802008094b500020080248401a8008e0800859007c74800e080050b089480804c0802b8d00070880180c496800680801105050f0880360c0824003006c82c001636b6d000aa080412100ef14801238e8e8001c08001a301f5c0809c080011b088a8880a808068570004c881b608026c902934c8044080067910dc448006020a8801320a7864000a0800371b2b9c08012453dec007a0803feb01407880c62d57c4023a161c4801da080039700bc54823a08003df010000804c03eda8001e0800bcb0115ec804208004cf06ecb8808615649400249ebc0c00100804045028b54801262211000240801ec11779a8801e080156b09084c80301497b4003295d368002e08002512b86b480fe0808893005b3081b00800d8b00d9f0801c080545500adb880300803509000618804a08076db0004b4803a15fb700012,
  0x935bc00541992ac00240fe7a4000a08002a501fef0801208761f5000084809c0443c4001eafcba80006080049300a0148032050758012c0801b65018dd0808413bc8800160800443004a9480a8080522700672c80080801ab9000c94818603e3f0001c02d588000c01ab80002a0800fef0027fc8024081ce610006fc815008000b35df45c80ce0804a39000e38808e08006ad009e9482f069743c00e2080334107ef18806e080b5690001548040080055d80919c80260281c0000a62d684000c01f9ec0012080c3cb0001508006080812f00dd34806e4bb39800180aa79800300802fcf01a06880340805387013a7082a008005d506cf90801a08001e7080043f01093d007608008f9106590800e0805d5b001cdc803c027a1c001054a914003244c468000c192f8000480801f01001790802e080230900320480420a1430005a0815adf0020c480740800ddb00148c8166,
  0x1a14ec00200624bc0064875dfc008c08009a919e2a481fc38f5bc02f408009550017dc80ce080025997191882dc0800c6101e3a0801e0808be10006dc800a0826d050003f0803c57a3f8007a08015bb007b44802e08000950440e8800e77f0fc010803d0b40052080493d001068802c08000650800067037f61003c0903b80036084372100004c804c019fec00c69c6b28001e080020907ddb48002024cf801140800a75091910803a080048101731c801802c0dc003e7c615000240985753000028800a090b09100003c80780800c890049d480121354e000f019b6c00162c7bb1c0236080043f1496b083e402e91800242a9b80005a08007614fdf4480180451ac003609db9570000108048080003d053660800c0800f310070288094080002f08000ef08f161005c080006702aea8803a081574f0024cc802a09c8a0004e08001cf47c3f4811a1bbcd0000c0800a9fa32fa88092,
  0x744e8017a230dac02bc02e0a402a00802047011dcc825e0813f250000c0801e460f74002ad63170000e1a959c001208026c9000650802a0c3cc400880806cb3000a8c803c022704003009177c001a08000950d7b0080280804337003f30802408016c300403880320a20bc001e08004fd01d3a880520640ec001a0802e8500a9f080160800a1f7016c4800803d72c007e08be453000038805a0800277007f3c810e0800dab08b028808202f8ec01648b270c035a111c9802bcaac250004879806000020800551028ae4801e0504a0004e08043e10009ec80580804735000594800c0801b7f00308480082d2edc00341cc794003c0ff56400080801f9700be6c800a08006ad006558803c1335f000fc08030b9013128800208024fb0041d480342cd20400063bd6c0003615f1ec008651ec7800062f46d40004,
  0x6aa90001c0802f7d00dde88006080130709ffe4808c044ec4005808015172c7654805609ba85b0000088048080905300048881020809161005cec80188fbc9c01fc0826b9900047480cc08015c100f05480a83f1fbc006e0801537347f088042080247d00156480b81aad4401980800115080038f05cae500c0d1088c03ccd6515c0014080702700065c80180803b11001a0c8006d483d800602c77e80048192da8008e20e0bc006001d22c00ae263d90001a086337d0001cc80480801271000c7c802a038ae8004209accc00300853c290000a4800c0804e79000f8c803a0815ac300253880060800af3002934805602251000488abf20002a08021c70041e480120a4788000ca0567000060b1814002a6b62100114100d08002e081345100162c804203ed7800a809d47c9000018803274cb840048be1d4c00464176480098,
  0x8004bd00b784805a08001c1080049d0106f900440810ab7002b908010490b900030af6290003202ce54004c0d52ac018205fbf0001092e9b0010808066290183c081621b5874000c0801a35000b7c800e080023b1de108801208160b10000ac803008d1d1f000014800a625890018608017f3000b0480e00b890ab00000483e20800335018ae080cc1f189800088e5f58003608000b318c154800608009fd0028008018031ed0002e080804100038480080842c19000194800a080004908003c7046a11003608079a30035dc803825e32c0054080064901e694804c080063d04cfbc81ec0803833027f9c8014021b74003c0802c350012d4802808000ef7b249c807a08182cf00206880a8d53d8800540806037019e8080640347b801d4aeeb500168080aa3b000540840e080065b00470480080e91dc002a08000ef0c27408018081f9510000b0802e0875640002081eedb0001f080126c5174001e,
  0x76a514005a22f57800560804253000884806608009f73b3f00801008004cf00ff60803208005a7016ccc800408044fb0325a48336117c78022a79a80c003408083e9002bd480d479821400de4fb4b8002e02aef4002009ba1c020808009350054b480f20820cff000b08809a080007f08003ad0246850020081f29b0002448016081a2c90000a8805608095210003a48082096cf61000018803e080013904ee6c80360802a8902a2e08004da5968000e02275c000a01f3080066078cfc001e9bb1a000862af7cc00660369e8041e46ab74000602f1c00002080112d0460e4808a0b45c80004080006d0542a0800686478c006c10992c0200080281f03a78c828e0c082001540801f01166f68804223b02c00200258f4006c59cfcc008a0786980016080042d01278c802c12fe0c001008a61a100003c80020369a0003a,
  0x957870005c08047a500f448800a1c6b8400bc3c36bc00061201a000402c136000ce080e90f0009d4800443c674006608000610a4190801203a77c00300801c27016134809e08002f50800593009671019c0814e87000168815c080018dc87c008312048ec402ca083cffd0003788032084deeb0000ac80425001a00018081af030008b0801e0b9b40b00000480060cfb38009c0b81f0001608040f90005ac8024068fac00909494340062080006d0377a88030080a9390009b8802a08008530059ec80180f6f1c0078c29fec0004080008904a10c801e0805aa10159c08066080013906c87c80322530f000e8084540019a08021130471ac83fa081589f00061880020800e1d01a9cc80ee0800c250037c8808c99b920007c0803fcd007e78809e426034000c0801b55002eb48012080009d080010f1eaf9100341c90980050117908008808004cd20f23880301924080006,
  0x80021d0800419025bd5001608019fd101b808080080068503278081fc1573f80024080115f12144080180808357004050800e080193100e78c803a08000350b0b80803c082ce010000788008178f28000c0800f0b00226080ac080138b1790b8801e0802bbd06272480780803cdd00113482061d15f0037008001010374108050080a5a3000190800c34b518000a058884000655ced8000c08041ab004380800e01c2a400280975fc00120800557465cf0800801d420013026628000500802b6f00b1e0807801a0f000280800191c6fba0800e24439c0024082b24700031c80241d8e04003608004d548deb8813c16a4900008080008925ed008028109170000608e8a5f00006c80cc0805f57009c6c816a54891805e80c32c801ce080440b00109c805a0802e25029678800a0f9f5400064124b8000c080015b057ea0801247fe140018080023900f1bc804415ea2c000a,
  0x800425015420812808004a30488b08138081edf90000a080460804b0b0012fc80a865583c007ebfc448002608ac5f100001c801c02360401340807f7900bbcc8282bf3d080244278490008a0814cff0000cc804a0803be1021ce881020818697001004800c08440a10004548006080132709884080108fa720004208012c102ea7c800206045800b208002230833c48054080977f000d2c80ba05e30802f608b1ec0022162f78002008002230eda188004080592100c1e080500c4a80000c080036d00bc98802208000f108004a9017f4d017c08006cd33ea94823408166bd00069482f40801b9d1f2ba4803a08092750004f8800c26ffd0002408000d305179880a81e4b48001a1181ec000463d86c00060827523000b70803814230000223ac9a4005a0d12f80024066e40002a130044006c08092bf00641480020800b1b16d63081b0080207d01f33080220800a31b6f0ac8020,
  0x802db3004f588028026c88000e08052730092fc8052081b52f0008b8808a0215dc0006081cd99000318800615bed4003c081a8a30009cc8072080457f002ac080420800577044c3480303f7b3c00240f690c005435ff940006082acdf000060805a3943440078108c0c000e160f60000a0802da100741c80080800c7700f49c8034080517900324c80624d4950000c3f7e58002808000c508000e3280ea90078d6cf38010208016cf0efe5c8050080010108002511036dd01180492b4005a084d5510002d0800202dc040046bcb260055a080823100fbd4801008023c900d824800cc9db3c005008001f70082b4800c10d89c00766303300026080036d0432648108080100f006c1c8010a1613c003c0417fc000c0800071ab651c801e1341d800140312e0008e1e0f0c0002038fc0002e5f625c003e08051e3000ae880307375a80034,
  0x110bdc00420807fb50111d080120804fb701f1ec80060800a570083c08018081b29f0002b080640800b6f05a46880020c6554005811cc9400b6516cc800b208002230968dc819a2024b0035a86df1c0004080033d006f3c802c0800df30e8304802808003fd00dc2c802008005810caf6c804008006a100e634809c0800049082884802a7ef42000140ad8d8006a0828d650006e481b22b5e000048080451102f150804e152d8c0058081770d00083480500803f8b00f79480468c02f8003c0ceb80008008003c72c7e80802e0811a1f0002c48042080013d7978e080120800c0700485480200800f590cfbd480340801367000bac800c08017b3271524812c0803437001d94842808241a900088c80fc79defc00661b6590003a0800469082adc8050556a2c00ca0803e09003e28801a09b264000a17eb600006080dc6100036c801e10582800060800de70d8234803642d9e000a4,
  0xba046400180801933001da480ae191480005a021f04002e04881000381cbb0000160801145009f6c801e08021b505f7d88044080046900a0f080fc2e08680196a6437c0024169f74002408012af0a57bc801e548b20003c02d7f80048080097109ba4880620802531000d348030b02de4004801b3dc012c0800eed048f448396085460000c19cc88001c08003770094b0800c080065b0ce92880120801bc5006bf48056080c8db00077880900845839000068802a05772400521b98700452080169f042b548016080028d065040800c0800d0f0aa71880080827d8b0000c88016c8e584000201bbd800040823cb10004e0807a1c9274002802e20c000208003f10310a8801c080006702ec20802c052e980010080008b0313f8803608389630000e4816e182220043808025bd013fb080181e6d80001e081db1f0007a4806204d7800006,
  0xa6cce100000c8132819858001a09c27a500001480040800b650020c48008080bc3b0040dc8042080130d000da8807e0a0814001008017bf00146482baaf938800b816fdb8001a0198a400241c35c4007603c390009e10edfc00300801efd000a1c80a0035c1c0038091d94d000034802e0810639001ab880020800119ab7f6c808808003e562d21c8060080004f080010fca398d01080800419043eb480d44de93c028c1100f402060800ad901655880ae083022700005c80c60801a2d066e508028062b20001e08070a500f714806e0800dc920ba68804c6e9e50000e0f05ec002a42be0000224cfcec0050080566b01d30c80c4080413f008754800e08000ef16fca880180ad9e0b0000088034080303b00072080780803db5000b10824c080014b010398807e0800d2d29d8ac80240801e010212948224080095500417483580803d3300053480140801c8b04463c8088080cf9d000954804401d14400a8,
  0x81b49700055880cc0830fdf0000c0841a0800b7b050e14802c080338301a0bc80600805245001c9c802282f4d0001208001fd05e4ac806208002f500aaa880cc019750000a08003b34c2bdc801416409c000c01b10400123d5e1800600488d800fa433e6c005004f1840046c2e3c800140943a5b0000108010084c8370000908008134c80003a0800af115e94c80620800481135d8880d208003b900418480640800277080040f0211d5002c0800ed1002644801c080ff07000b04800e0800a99001e10806cafdfc800d208006c50149fc803a08001390d50c083600803d37000d8081fa082496500008c80967617e002261b795c0206080004705fcc88004080004908001cd1e7b010002080132d09067480040800161080052701e265005408001c90e523c80147805fc0028100000bcf461480200804357000b74804e08000a306cc68801c0800025080009d133441005408246dd0009a8804402c75000d80749e000ea842e9c02e0,
  0xc152c001e08025130177b08042a495fc0030034474002e08001910f0e70801e0cfbf4003208050ef001e70800608059ff000ab480360847e3d00027881ae08244f300057c81ee08196390003408034080243d061e188068080ae4d0018c880126f61e4002e0801981004fc880381739f8002e12780c000808067ab01676c804608002b301b2a0800c42e208008c040330000a08006c505148c8008086a24900002c805a080ecf3000158800631ba4c00a002091c002408003d104ef0c81ce08001b102daf88050786d1802920802dd3052bfc825202a780000823f030000608004a9006c04800660654800240451f0003608006a30024ec80969d82d8001e051d84001028b66c00d401c12c001cb08fec003020b2fc0024080074b05322c801ad0e26000280a1a90006658b354000c5bed2c00443c97dc02e6,
  0x1eaf1800480ab1ea3000008806408d68bf00006080fe081387d0002a48052080005908001330bec81002a084b44f0002dc806e045b90000a8ce194000c2e61f4003008007b500e334815c0800509b8482c823c02e4fc03cc0800b5712061c807608032cf00813080380800779006460804cd06278001208038cf00051c801a02d0d0004c08002655ed8388012c6e37c00260af4d800960802353000d8480220935acd00001880560800e5727bfb4801e0802f510174d0801c28501800420800b9b00a3ec800808018d900205480160800107023508800e08004fd0a2394800a08001b700ca688006080094f47001c801a08012bf0c537880522e2684001a0852e6500029083180804a57000320819208001b108002770715550076080003b10aa908018088c855000060801e83b41c001a3f3d10001c080010d080032b07222900481800005080006b56e72900482069b8002a0800827001c14802408001610256d480de24d9800420080009502a3c0801a,
  0x800c610125a0803c2c3ce8016e08001f704572c80028c3248002808001b717f1488008da6b280054237d4000060e405c002808304390001a4812208000fb1356a08058c84b7001b299c5ec003408001f35cb1f48012080008915b280803c01ccf800324ec724007e0800305a4b77880d80bb6580018080136d36d4f8802e0800757c56f1c803003f1bc03c60827617000d8080020807907000334806602df100078081480100074080703559200042912d8c01200af9bc00aad212c80036097640100001c8066087717100013081bc080051100c668816c173c40001215b274000c15e2a4000c0840f0300005480360eb3800038080112700b030807808019a9000ca08060232ee00580ab6ae0002a20808c0054080056514dfe4807208000df133c80801a272c24002e080028702dff0806e1db33400f00806e9f0029cc80de,
  0x8000fb125f2880026ecfcc00042ce62c003224def80034080184900b8b0807a72d9e4000c080120d01a684801208002814ac000806c080033b08004ff0067e9001cafd6d00002086a74002ac7f4180046d0197c0074080075757cd048156080694700c8c8865209679e10000248042080006108000ad6bf6d1003202d0d4006c080d96f000634801c0808b9100281480360800b113588308042080319104af4c8026082315f000a6080240b180dd0000088040080f3c1001cc8801e08086a7000ad4800e0ba98000460ba6540080a673a400549b9be400e4d782c4024608039ef012b788018117428001008060df017088801208001c9010df48012080026b0a46a0804e90663c00420b4840001801d250000e0801c19000e44806608010210082588402271514001808016550fad24802408013af000e9c8040044604001e08000470c32708018080002f08002bd052a41005401bd3800fc,
  0x802231115db08262080017b02d5ac824e08002b33453d0800c647a58007808013c30e98b8800a9bb20c007a7b850000060db8d4002805a444004816326c000c0811a7900180c80120800e3b03a9f8850c08034810167c08076080149f0022ec802a147d80000c0800089080009d034369006e0805e85017884801008001670cb2148014080085f007f94809a08076f10041d0803808016cf22b4608022030e4c004e04eb4000660803edb0008048006a6b828002a19f13400022e1a10001008001a5014550803c082ca670001688014080083f0034d0800a08043eb0003fc8048080006d47547c804208032d100a6988038080021d0079588030080063d192cb8802408001e7070db0804608001c114900480ea16fa1005660a9d0c006a01f3b000a276c95c000206e96800461b987c00b40809185004df4800e080011502b5c8804873eda80078080f4c3000118816c08003596a5d20806c,
  0x81a22d00025880302081280032459c1c0022106e6000242cbcc8001e91680c00560809f9500a09080060804fdb000b2c80a2080079d00c320804c8aab18004a01f994002401d60c002a0800029080060d0919d900480aed1800a20397f4009a080024b0aef9080ba23f004008608071000ca080004708000ad1fe295004e0805cbf0209a0801a080e4eb001bd4805a080075708de98806006ecf8035408993d90000b081aa081cb71000f5c8028cd875c00660216600012080026502afcc803e0803d970085c080163c41ac0006020268009008d2b800de080001d3a0e0c822e080554f0115b0801e0800955009774802408000d301473c801a08611b9000068801e035bac00120424d8002a0433c4001e647ed8009608008150051448022a04838014c080004309a6a0802a10002ab020c54803a063fd800b605483c007608003d100f7808008,
  0x8000a33f30308006045e4c0044a47b0c002e0830cad0002408078080019141e2f0801808003fd28c02080060808d5f00171c802416cbfc001e0800287010d70801edb1224002c08002950e717c840608055ed00039080721197e4003e08049690100f080540800419b08408808802c028009e34cf0c01aeb1bdc0009c026a18001a0810a4100055c801014067c00c003782401d408110e1000dd48014082361500017c80160800bcf010ff880080800df300435880360419b400469c5cd0000608010f300198c8050080692f0062d4801208003f508006850039e10046081707700110480741231b40036080071f174c80800cd9c8f800180807883000e08801005a078008c79ae0000b80800c9100bcd0820607cad4028048978c0006826db80060080233502ef08802c08008bd04c460801e08019db00637c80be03bec8001e08045c700306c802a08000e91bdde88078,
  0x5e1dc0006c0dca580048043e18001802edb80030080ee19003af8800c08040f9036e1080aa1cae34002409f68c001e080f3670032c88054cebff002e8081001b0000e0805215fb940158080142f0043f481c03e4aec015608051110008a0805a376c4400e00df94c00180801ce10041848030080e15900454c802a082d4f9000088801c076a7000900800d2d005df08006081411f00012c80a403ee64000604c4f00022090c9c005a099e68500001880240819e1d0000f0804a08016ed007a9c801002ca240018081a3f300057c802408070ff000d5c805c08045af012ff4801e79a75003907a58d0047a080089b044d7c800c058574004cc9846c0014d50b6c002e0802cef02b218806c088b645000030804808005990039c080124b9dec00067ccc5000b019031000183d89800006039aac000a14cca00018,
  0x3615e4006608049e7037cf8808c080017507eef0802808000492268c08072b93fdc00240c11c400c60800061080010f1555f9000e01b05c019c05f04c063c9bf244000e2d54200024025418003a1003d4000c080293f0a602c803e9eff50002810000831abc808008090f8af000050802a02ba74008e04c2000060080006703e9408080167bc0004c64585800bc0801051001970801c0800fad0146b880864d86640006065360001e09fca4003a0818ca1000750801a083042d00016c800608007512050d0800c6a9e08005a185f6c00420986e0010616182c00020941f07000010800c868d38021c03adc001360802a890065c484ac080204d00f4c4806c081564f00040c809c241f3c00040a5e0400140b5384002437bf4c004c080366b00e664800c6a1cac008c0810ae9002344806403cd740012,
  0x8011a70e12048038031c3c01c80801edd001cdc81d2080006508000b5082cf901ee204cdc00b20803f0b00c7f88026080159b0084bc80940c82d400140800f0d5d3c44804002fcdc0050080b9e700684480d2080071f09a4c8816808001c1008888802e080157f0508ec8192080ecbf00016880300802861002928800e3419d400582d3ad4004408002ef0f96c48018327df4003092f5f400040871257000114800808b685b00001c80061586b0000c08037f100af78800a06f75c003c0dfb2400182ba3ac003c0801271002964807e01bbe802deaa4d24048c08001af03ca84813808041bf01c64c800408d81c000808132050017bc800a22fc9800120800823066d8c800e08057e5000658808808004270a6248801433a1800018d154b0010c058b780062080021d2634dc808408003470340c48046080b2690004e0805008e54000281e5df000060882fd30000848078,
  0xf39f400e408001c100c40481de08005c95e0500800c2c56c800088d8a58000408010b1007a1080380af2a00046887a6c000ccfaa1c005c0a83dc00163f15a8001e080091d0097148036080004309f63080665c8e240018080069d12066c815c0218c4003eabb00001668e4dfc00561907d80006199d2c00820977b800500801fa5000778830c0801669003c40809c08f278029e05a74400120802c870522a8800ec2a2440078080008923b5ac80100d083c005c08000610800107041d35004608008210da59880ae5b050c00782aecdc006c33aac400661fe8b8000e080c2110018348006080b0e100092080040803023026298803e1b8a8c00160803be3006e10808cbb98f800b2980f94005c08008bf63925c801008000e90242048036886fb000120ec25c00ea0802597000df8808c0801c19003920803a,
  0x800665499aa883c004ee0800040800b510a6f50801e0800d3f0ab3b4823a3c38a0015e080137b002c848072337300006408001b106afc8801eb9880c00240800c31005ed4800e09d98800fa080083f00d11c808c080a729004acc801eb1f9b0008214f754000e088990001c45a8a80008081a73700024880720814d53000f348046080215b000738808c08023350390a0803a234c5400720580c8000e0dfb8c0022b489e802f62f0d1400a8786e2400e8034b0c012008014e30090b480b4126684002408002f900fa2c801a0804f6d0024b8807216c97c003c08013ed3641bc8040047cdc002a026688027e80f894003606afa0004203ea040004081b18d00093c803c02037c0026080028108005f300c53100e4833078016e325bac004208fcc8007005902800d80801229015e5881580801271015b1880d2,
  0x690bfc001208314030000a08186298d6c002a08000c10335c0802808061ff005e5080480853200024080076d0304f8815808075d100af188022080103d096f9c80ba5e5db0000e03020c019e0804561007d4880ee0800139024414800237f0d80160082b73b0000a883200af8d0f00000880120a8d84004cc020ac003c08008db2b8a8c80b40800dc9002124800c08001b7375dd4803208003b30073a0807608002a1033f9c80241015d4003808109930000dc8004086f415000024800620929800a40df6a001120800c110023f4801808003710665dc801e18a710003202bc940058d78764005c152fec010c1bc89400120955311000018800c7347900012080167512d74c8002080032b00e3a8800416e48000384358f000a00800517029310802c0feca8001c08001750adc4080623a627c001e081b557000140805a9786dc004e549310000c,
  0x1e2b804dc081228d0000e0800a0834da10000e480080802ed300f3d48034070d04000c08002772366c4800e09aaf610000208016134ebc000e058bb8002208033ad0089ac80320801bd9000ef08054d4a6880102024dc40012098a1b10000208048035390001e23945c0022080e5cf001f50801a2a0f1c0016080059f00507080080813d93001220809a0cd3bc0024080059300459c8044667cdc005e080035f8a26a0801e0800c9d29904c80380d9354018a084efb500006083901ed8c00008080529d0004d080340911e800fe04a23c019023d90c00a20801025442cf881160553b400a6080092300363080083db56000c6081fc4900105480300800f25003ae480480803841034f1c80480800c730138c48034080599f000d44800608001af01d2e080c00809113004c2080d8080232f058f5080980dd180001808049e1022c1080061401f4000c02f5fc00b4,
  0xfca080002083684003408010b100309c817c2b5c04001c08039a7002f0480629163d8001c0801d6900e6d0800c08024cb000ca8801e08000a703ad04800e33e38000360828991000bfc80160869b99000078805a0801b6b003f84800e080195b00ce08802e080066506dd1c802a084618d0000a880e408006851a90a082f60812d2d000a9483ea080050b01a8608052081270d0002dc8014c74c84000a08000110800035199801005a080c6cd00033c8012019c080012080417700207c801eb19be8000c08006cd026f70801e1f181400260800067080008302c9f900e202d8c40026309748003008061c90002f8803c707740007864c0d0000a08000970454d4805a080ca8d0025f8808a080055d029b14813a080026b024a00801608e6f3f000054803803d48c001e152638000c08530d700007080a032bd70001402bac8005208026f5003e7c812008000c723cd9c80b40a2e01d00000c809c035de40186,
  0x9afc1d00001080180800ffb014120800618d0dc004208013eb0094708054080068300267880120800355168c748066159638000a080266f01ab5c80368000b80114080063d06ab90808a080070900b46c80080803325006ff4806601a26000060805411017eac804808000670800161035df500541d515c0006dbac90001625f0140002080add1002f208030080999500a600801e1ef41c002e0801c8d007458802a0800923059de480b608040f70009f880306b6188000a0801bef01683c80201b88f4001e0831319000068801008004fd008e688014413470002206c12c004409e78fd000014802a08007bb002b3080e408066b50054388028080174111eab885a80821a090001d881ec042d10001608000e9080027702a2f5002a080009d080041b01a55100140a5ae8002e0f2c4c005a080980b000528801e0804b0700f1a48068080385f0005d480040e223c00960800d69003e8880020801f6700e16480041f71840042,
  0x27eba0002a080037101589c804603f0c000260e11b4022008042070006e48258080ce4700075c8080235924000c080074531420c802e0802c81000f90800e089633d00002c80960e4808005a7b4e8c0118080f68900348c8254080471700d2448066087b913000050806408032ad02bf988008b2610800a2093584b000014800a080170f005640804e090c0970000248024080139f003744800e04cfc0005a01993c002a1dada8002218c774004a080033700c0a0835e08011d7017afc81101751d4004c14796c001a08003c7016ec8803a08029bf0055ec80625d8180001e7e2c14003408000df24c47480300801aad002bd4806c080d033000b4c80ba0802f4508d15082ac08017bf1bb56880200302c8006c26e3c000600800779206b00804e08000473ea2fc800a08004e12ffb508002062224009619fca0011e08773e300003c8300087c22300018c80ea0834cff0003f08020,
  0x5b758000612ef1c0018080044f017fdc80500b459c0018215e540010023a9c009608088cf009c0080120ceb2c002a02d678000e1712240108121364004808023ad0072bc803a0802ae3026c58802613289c001e08002930bbfd0801c082973d0001f8801a03698c006a92d15000360a2fb4000608002590061f8802c166b40003c6f7c580060061468021423b1a0001e081a465000144804409dbd4001c080521300039c80f20800869001b8080540f97d8007208001f3d62d54804c089c4f90000248056a26e3000f4092cbab00001885cc344c50000a0888f970000cc801e0ed060000c080042517cc58805c08015cd003e50800608010e706a2f48018080b8400463e5ab800300822997000708806c53feb0003e027d6c000a0806251001680800e08001c1377564805e08072110003a880e03fcbd80024,
  0x901340066061558046c0800ae5001b90827cd81de8007408006d95bd2d0801e085478d0002cc804e316aa8001c1fe5a000363f22a4004224aef0000c08ffb110000188044080002b0741d0800a345774009602f0d000540800133033bb880320804fa50014ec8024080262900079481980800043064234801804d9b4000a040338002a080358d00363c803240bd900006080022321fe4482bc5c02ec0086080006b03374084a42aed68001c080267b0030c080a2629e5c000c0803167001674804e08001991327f880c00815f8500130880180800443009ac880500801f9900f8c8800a0e441400242bf7f40008223c9400d0080060d00a8848050080597b006c5c8084080dd9b0074e48030100019935104c8034080dd8700060c800858942c005e085ee2b00003080129fdac400ce021190020210914c02ba04e368030a394d1c0006,
  0x800ab5001e7c801c085633900030c8032082b0bd0007a881980803be300729884f604c65c00480802d4305463c802608058b500c7c0802a080386f03776c803402ba64001208001bb3782a0803e08085d500079c804608001a5bb16588096071c4c0002035f68018025d18800540801d7508f38080580801609004fb0800218926c003a0804d050003488012cd0be40018080005307c76480500800ffb0027a481fe97d5b8000a08003f51eacd4803008004e190d74c80de06e41800440800949072b5080b808080ab000cc080080800409003710835e08502c00060800b7b93307880c6080127900a6ec800e080013d010340806008173d70001008006080095f22cd54802e080116f3a1178805408ecb57000030806c31f90800c008c5f8100001880bc6f6160000a434844001e08004494008f0800827cf40003c174c38000408026d5059040800e03d4bc000c080135d00562c80120389f8005a,
  0x13959000920823e810000ec82bc2aad04001e088188004a080d5b90005848006081241300410880040d37d000c801fd200058080bdeb0006908018ae5580008c0663f8001008000c50a75f880900812f71002da8800808005cf0d6e288042031fb4000c0b87cc011a0ad706d00000880e4080079d2a6e8082520801bd9009a84801808010790016ac803c31aadc00343a6ac40012049ab800240800f4d2e0f20800608002650dd07c804e08011d700c9488054430bf0017a08df6fd00003c846e16a7c0000e0809da9000484805e0800e1d09d248806e08010a500df648046120f00000c6c8aa8000e0665fc0036033e60000c0436d80004028740000e1485dc001257bc00010e02d6f4027a08000a708001d301a2b100300836a0300039080444e801800c0174d18000a0808cb100195c802a08000e503b5e08018148d10000e,
  0x5660a000060806c290007bc80aa5e5c40001c08009ef2a23e8801408038210112a0803611008c000a08127b70026a08006080023901a574804808174d1002274803c100032901abbc800887feb4001692a270000c02df48002a08001af078ffc80bc08002cf007cb480640800a8533b49c806e08022310041a886400801bd710e948804801ccf8002408018771f4730802cced65800a80805e13000418802a0fa0e40010080061f65eadc807a087bf95000020803a1267a4005a08000f1081fd8804408385b1000110807e7590dc000424a854005a1d4168000c181320000812b7d0000a080015b027b94801a03d37800360dd17c001e080006708000c70246a100480800d2b85697080460800d3d22f59c801e1e44e80050094408022003b778006c080026501be10808c0800925176f988076080016100a71c800e5781b0012a078c24003c080060d010134805a,
  0x808b210070f480100800067080045d07e7bd0030080042d259e54802408007270276e480200663dc005804ad3c00b01f5f1401e0080358f0143cc8442098f400078080090718c2d08008080fda900584080422ca71c001029a384004451af4c0268022a3400181de7040014080ae5900a06c802a08000d3080016706255900100809c01001c98800cb67660005c0801147004dc8800a14d60c0014223754002204e078003e0803fad03a73c80160c7e000006bfc76c005448d0bc00620800d2d045f88800408002392c5680804208001c1021174803c085484b0001a4801817ec44000e08b0180010cb08380068257d88001857f428015c0a0960044a75ae64031208009d9048838804c0826e73000c30803206cc8c009a2417e8002408013490013b08018285600004208023e300f99c802007b6640042104a98004c,
  0x13485c0192080d50d003618805623ac440208080008b0958bc801e080141b007da080300cd380003c08000c5080016f18e389002008002cf1d2a1880f4080823f0127e080140a861f50000088004542f7000a4290ae8004822128800a0080008b0efdd8808002d8c800480801c8100321881d442b96000882c9b5000200800c954349f080fc795088007608006bb004e84802c1df5b4002e3ec178000801e388006a08000bf7714a4801a08383c30000a08046080016f009e3480a408018770b72ec816c02a39c000608001fd0209e880d808001670226c8808002aa480088c7b588005a08000b308001010191ad02220800af3017250821c0432d800780656580008082db1b000748815456aff0011a0801af300a17c8032080038b06c81880300800b7b063728809a0df8fc000204cbe0002408049e5005668808a0610040006023c480028cb94480086,
  0x826bc70009dc8016080017508001df01695100363b5194002408044fb011f648014080154105d26c801c08001c94de23c801e08007510057608066192e9400e43471e402cc0844b0d0004fc800a08013bb1f1ca083a208000a301e8648032080009d046bf8804c043920005608001eb009b14800c0a0eac002850586c006008070570008dc800208005151cb6c880bec5b4940072063f7800b40800c6d117b40802408005cf2e88588048081f4d50000d8806608003050055bc80b0080021d1d3f6c801e08025cd028a0080183ffe90002408009eb18f998802a1dd57401ea080a0fd000c6080022075b4004e080254b029b40802408cd31f000038809c08009a301a8c0809008127250004a0820a0d765401260800ce50863c0825608031390006248012080062f00af50802004df50004608002a5080033b03075d003e11504800300800a9f00d888802e3c07ec000c080f7d3003cb48072080121d216690803608001eb080052701db750144,
  0x2cf4ec003002c63c000a080013d0906f0805008010c100f050801e06a8ec00460805dd7011e68801e08000bf08000ef0549fd00440800653153fa4801608082850056b88008309c280088104bf80126080335b00075c80564a426000ae08019a3028da480343416c4000c08001b708001e70473f50096081e445000dc880b48af99001c4080017b0f65d880100363a8014c081cce500157080600806a7b0067f080e208002e30ca104802608001df05ada0801c080035527fee8800808000f1a879b880be080076d00914480148fa86c0040082bd470000e4805643283800e248d9d4002c04c1240496028d4000080802c930a2fd0801878e000005e08000a703345c80b6082a7ed0000c880580459d8002402e6e000d8080417b040fb0808470bac8004808003373bfa48801a080121f14227482c4081c6f70003dc80ba08018b90045f8803008031f705c72880480723c800220ac4dc002c,
  0x100000d2ad5a0c01c08015f701f5788036086ff490000fc80440e0f9c00d02624f4000e23bd4800160802c5905451c801a08022390048f880f00800d810824d8826a08020b9000ae484ce0241d80006081d4f100011c801e0800d8d1fc400800408004cf04c188801ea0481400140ba707100000480160f8d1800ea52f7dc018608018670010f88006080032b091adc806819c7bc002438b88c00163c0588005a08006f19a9ddc805c08017a5066bb480282627c400260802069028a30800a02936400420809ca3002e08800c08000430976808030080091d0235e0809c08003b9c9a0c88018035c58003c0800c896ce4c08042080042701655480060babd0004a080078b007f0c80223fd30800560a16ec003a08002814e067880060f8e2c00060807381009120804e0a004fb00000c805a08003fd00399080c6080021d0800595012d2d005c372fa4001e05bdf000c40a456802a2,
  0x8000250800779061d71001a08001c100e2f48072080049309b33880120b080400be0c2b3801c403e230003a06af5c01340801615081ed48030021d0c006a04b480001a0a9574004e080043f0047308022080b7ef0028a48152080049d0131c88354023fe000600805a9500ec20801e4687ac00340800067080048b02fae5003c1b10d400c60800a674a1768805a080103f0079d4803e2ac8a800b87ba15800063c95c4004404753c0024b9683c00105de01c003608008f5001cb082e408006b905dda881cc351ed0002c462de80010081254b000d3880367aaec4007a080181303bc18821aaa5cec00240837dbd000084800808035ef00261480420803299001588803c0801cc900eef080220803d8500161480c806b71c00fc40cb64002e082093f00025881560805093000714804e080371b00168080080801c4f00bd7080100f105000268460740012,
  0x5979c008a0800b6500174080240800935007488803e0534440004080013700f5f4801a0802543047a40806c0229b8009a0801aad031824821c080933d00045c823c0f442c03960c2d280102061e7c004608000836a24f8802abb9e2401320800049047730801a080eb610004ac8010080010108001e7071ebd006208b84530000388022080293f07ba74802a0803f65007c20804e08007e1036bc48014b73a64000608040b100b9908036080127300335c801008007f7004e9c801a03bc50001e0cb15c002e180948002c08007b502e9608036029684030447c12400ea08005ab42ee0886200806e7500d4688042019ccc00401c21ec0024095a0f300000c802c36f9640058080156705715c800e08ca680040080690b001bd8804808002232f1a98800e080003d080006b0dff050018285614000a08001d3026f2880320801aff04ce5c803c2d84ac007202036800240788f00010,
  0x80673f004230808020a890001c3a92d8002c0f1ac000a80807075001af0802408061550124e8800aad579401bc090f4db00002480120341e800120f89dc00840800b5d0043bc80a40802dd3000e5c806c08005a70075ac81ba080083fb32a88807e0800e1729679c82d286d298006010967800220816c0f00009c8030189174002a08020ff010da080140800eb7003c08801608546490003548018066b7c0018080096b00179480027aa368001808000bf49c1d880b8a91da8003210c39c000608027af058fb8803c2653a0000c080c9b50002a8808a44f314077a087380003c080085d173908801006469800180801f0f0b31d8803e0887f530000d4808808084830069b4803c0836c3500021c806c52848c003608008dd1e6870806608090e90004bc80560213b800460c4f2c003067110c00141aec540054080144500289c801044a7ec0024,
  0x8002dd04cb308014bce46801d40b77c0005a0815aab000c7c8046c98e800060081421f001140801e08003a13e2c748026080122b027cc8803450dc30001e080032b02dc3c80ba080134f0131a08090019800004e080010705d20483d40b9cb4003a4e7cf8001208005db0026dc80202b681c001c030bdc00020805cc300b7e8801c08002f51d6c10804a080f6cb00025c80123b9a9801244c9bf004080fb820002c0851b5900006880046f2d00002a0805df1006684803207e2d800180825865000388803c08113950000e080460808ad10019448054080015b00e55c800c081495900054c805a021060002c080205100389880060801367003efc805a17a6b8002208004c10037a48216709638033209bad450000148016074f88001a080082323501c802a080047f0091008030080d0690007608018080769f000350808a0380cc0058080077301c1dc814008025bd000a7c802e,
  0x8003d702811c8006030cd8000c96f3c0004a0c0a4c0012487598000c085f18900011080540852bcd00036880b87012f800080889e5b00002880840800b8d7057c0802808001b7019a7080624db55c00160804c0100de008042081794b0008948510081041b0000fc80446809e400120800ed10014f0804e08004ff010c6480ae02a028006408fb6cf000030804213d46c002c01d04400420808acb0004f081c8072d0001c808001eb00c710802208005cb00a674800e080017585e250804002a150001226f46c0062080f8ab0001e880343f4440001208006fb07db44800e080025980d5008046080260500423c8050082afb500028480520800b2d084c908030034f50002648a6ac00181c9c64004009c1ff500000c821e08013df0d04a8849eaae62400580804a5701b864803008051a300ab6c8038085bb070000ac80403bccc400241318a4002c080786d0001e48016,
  0x80005908002a5151d0100702e4e20006c0802ac50009d880720a6edb700000c80600800241006aa480185299a400060800061080009d031309006e080166d08c1a4803c0800293ab2804800a080001d08002e70b7c01003e229b04015c1431c4002208004250081a8800e08150b5000b8c8054084dc3b0001b48084030a9400f00802fa50078f4817208004bd395178807e26d93c055208329090000a88042080015d041ae4802c088654003c0800c950011b480420ace8000840800c91005e8880280800347036678800c6e29b0001408179e300012880121146bc0058080006539276c800e08062d500ffb88006080041b092bfc8028146a9c000c699c5400e4082ecc90006fc8020080739f000adc80120837b23000268803c0800fb5018da0804208000e9080030101cb45001c080597b02451c80ba0363f002b43f9c3803640800b9b002b8080380801b310107b08076080657100894c816a0802f83005390805a0801139002c8c800a0666d80012,
  0x4f590001be115bac000a163b9000260d2a1c00b44c940c000c08000d3080013701d77d004e2855080006080095904745c804e089c11b000020803008000b301ae00802801b3f0000e03b66c001c0d179c001e08082c7001e60807408003fb0061b8829a03b1d40120080017b00c5ec81060377e80012080033d130fd4806c08002830084e4800c2af894000c12c8dc0090d750bc0276080007f08002f905dd81002a573dd400f8052a9c00d606ed300012083ffdd00012c801e08003972730308012080393d008b5c80140800d0300113c8036375058001e299ef400fc9a66ac001c08001c94199f480086f188c0082080001708002330a7f59003e0839cb30004dc80d808034550192a48028080079f2008bc8014053a6400ac2653a401ca080229108b478813001dc5801b6081da070000b4805008002a130848c81120801877001a88808c0586400060,
  0xa571f800eeb3633400f8080028d2f3624825008003370df9bc802a08018370de8e8809c08005150075f08006081556b001bfc8042080cc910069008026080187701193c802e02fb38001282a91c000808286430003ac80cc0803d19008594801208000c708001c11dfcd9002494646000460800a9f024e7c801a08277670001a0800a088bc69000024801a08031b10020f8801c15f1200038080332f00377080060d36e4005e5f1f4800140800c8302b58080fa047d8401fa039a58023a0801147329344830c0495340192111d48002401d7a0007c052a28002402d12000184faa30005037cd90002a16b2bc0010080fc950004ec80120800ae515d788802a0803ec90016448032080ce2f00064080360f28940022081e0d30000908066d2e39400620800dcd189e00826208016af0a4544806001ec3c027c0802f110062ac804808003b901035c80b608003710ca5888244,
  0x80eec100127880380f1cb800ac08004b14560f0804abe928c0004701f9400421397d0001a3bbf3c01ea08003f101b0a883240809f610051c08026087cbbb00004480b208000ef048d50800e5ff7ac00540800577005edc800408027c100114c80600802e570005ac805a0245d0004a0815faf00119c824a03c738001a0800ac10c7f64801208007b501db9080700e2fb00026084a7970000d4801c0801e7101656c817c37fb04001e08024050346e8801804fd38001257307c003c6a4fbc00067cc76000420de20c0040080010f0800119102fe5002c0e3974006402fa240032080371b016e58803c080035558b260807e213ed401da08001f30193d0808a080346907b1c4818608000c1071750804608008dd18d0bc801803aadc0036567d080018c12e580002080665b0021ec80580800eb700132c80200fc07401f008005ad008d5480183d5fb40116,
  0x1ce94002a2cbc60001208001990420f480ae08c8b730000208216080012509a39c81c6aa3ec800926ec84c002ab60210002808016db242ca0802608006fb3d103c80a2176330001c080060d016d88800c0801a030729c080140802f5701aa688016080b9390003b4801208003730127c8805c0800aed3e3db08208072a8001ec087f8130000a8813a08948af00005c80282e7db4002a08203d10000f08008080008b044380800c080052700bab880cc0800b1b004af08060080179b042b30800a129e7c00080804937030cac80160801b2500b7c0805a03995400863c5200001808029a70012b080160806ac901c50c80e0169bc4003a0800f7f0cb910800c08011ab00148880d817db5801047a882000a8080958f001690836c08010bb0128788010080009701ef78805a0f61bc0020733414006608008830414f8804c08001bb0bc700802a08015d708d1148032065758000a080016108005db00cded001e,
  0xf70d0003c08005935f84a88076084339d00045c801e5396d0002408007270157c880420806ff70014dc803c0800b110bce44800e0801e710007f0805e08064f900606c800208005fb00ec9080700802ff905187080aa0800a97015c74805a0800923006f08849008033d3026868804e02d9e400200788fc003c08005cb046dd4800a346980000c0b5fc8006601e6e4017c1427a4010e0800151055be8814401a300006608005115752c4803c080049316da148040080062b5412b480060800841140370801208002c50145ec80d2022e18000e0803835001654823a080fc370000f8801604c59c0204148584000208007570ecf60800608011ef1516c4800a0dc980001e0800ce53ffb7c801ab34b90004008034910125d0804805eb00003c01dad800080800b8d0043d88040241c08017a13266c000c1033a400e4080064100281481d608031430077388184080a7ab0005d0803e,
  0x806fe900095880640800061036a20801a080144d19a474800408000df02424c801a,
]

theorem S0 : RSFrame.seg 52065108000000 52065108997880 0x410400000110500114000114141040415451054415555515550504555445115555554555554514511105555450555555554555455555551555555545555551555555555515555555551555555551555555555455555555555555555551555555554555555555555555555551555551555555555555555455555555555555555555551554555555555555555555455555555555555555555555555555555555555515555555555555555555455455555555555555555555555555555555555555555555555555555555555515555555551555555555555555455555555555554555555555515555555555555515555555555555555555555555551555555555555555555555555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065107991808 0x0 D0 7551 = true := by decide +kernel

theorem F : RSFrame.finOK 52065108000000 52065109000000 52065108997880 0x410400000110500114000114141040415451054415555515550504555445115555554555554514511105555450555555554555455555551555555545555551555555555515555555551555555551555555555455555555555555555551555555554555555555555555555551555551555555555555555455555555555555555555551554555555555555555555455555555555555555555555555555555555555515555555555555555555455455555555555555555555555555555555555555555555555555555555555515555555551555555555555555455555555555554555555555515555555555555515555555555555555555555555551555555555555555555555555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065108 * 1000000 ≤ n → n < 52065109 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065108000000 52065107991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065108 <= b) (hhi : b < 52065109) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065108 52065109 RSData.cov b hb hlo hhi
