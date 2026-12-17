-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065470
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:12:06.180176+00:00
-- url     : https://prove2.me/submissions/ea3b614b-10c5-4924-abed-4a59c030d1e4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065470. Every even n in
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
  0x81415b003850802a098f3c004608843ad00003080ae08003f12179d4800e036418004c0801633005b208002082faa90003ac8186383dd000ac08000e908003f503697900126872ac000207bdd0004208252e50001b480180871c0900002c80062f8f700034080139f025f08804808022bd0f1d58800c07d58000420801d53003bc4824e080fd0f001720846c777318005c08148310009d0809408f2c8f000048805c1779d0002e08e4f400720800a67003f9080320c889c0024300df400540804c4b000bec800608031b1000910805eca30d400da0800779005f20808208012b300d83c800c080c763000144801a0803dc102c470805e080703900090c80440800257008b54802a08013670862a88028080078d39e628802408004270800527008ca1005c0b8138000c080078b0063708058080d315003ea080320911b4001208011a105d4a8804803771800780800fd3017f78800c193040002e080095900855c9636,
  0x8003550e1b3c803c0bde35b00000480d00821d4b00011480d2b19750041608e0c400f4080d4f9000d14806208ad203000028800c08001250a6c0080121bddd4000428866c0074479654017e27d6b002a6cd8ad4002c088f71300005c801097368c002608065b9003a6080045f9838002a0800c0b036e64806004e87c0014bb9edc00720802a4f0087888030158648001c08005ab06c2a0806608002f9029814803808088a5005ecc816c0234fc001abd6e08009c0803c89054760818c261c680192044c84001cbcc85c0020080102502dd4c801c02cf4c00120800a21009bd0807423e348005a02a1e400940c6fcc001a08021f5045c088028080c5950001388006082963b0000e481144e2064001e1bd398001e0801afb004a4c806e0801edd0cae408436080971500a7ac8072093c9b1000030800c08003df06d788803c0800269005ca08008,
  0x1e83f001a8080033b023e80824e32a0940094080017b032604c04e08039b30046e0802a0802d8900396c806e6ff31001a401d2b8016008006d39b0568806602f034007e6a69e0005a36969c00080805dad003a94802a080c5c3006fb8803a0809f95003744803208027950014908022088b8400200f08a4004e0de910000a08b33bf000054803004cf2c004a08023d500263880e2080121f0026348020080b8c10002fc802428301c01e40800bcf9b003482be0801b9d03bb088026080187f0041ec80460801997091b608042080368b00084c811008002bd01250c8148068544026408000e5080062b02709d007a08039e5005590802a082c0710000a4802408018670077248004080005985ed7480260800925171640806603c734001001d8bc000e66e49800360828fcf0004b4800a080010f01aad880020800c770208dc8052080161302ab10803c0800c89157d58800c08022210aec008078080f6350014d08032,
  0x805ca70107948012086d90001a9c6f3400520802afb0057a881700389480070080568d000438804a01ce5c00100800f530246e48002100002fa564608066080123100109c805a08d28d70000208042080161305b70c810ec4f540002a080060d00e2c48058021bc4003e04cc4000a2089389900001c80061b0850019204b2fc000a0747a8000c08011634b6c608030080109d09564080600812c1f001f8080427bccfc04a64d4f50027008015d705c6b0801004719000360837c450000cc80960810d35002fe880360800e173ed02480aa080e7dd0003b8802a080091d03736c80040804b25000354803eac0580001c0802ecd08f898802c08009a358ff1080520316ec002446d8a400480804b07009f84803c080065b00720c80140fdae4003c2d52c400dc081bd3f0000848060080142f008acc800e0801b2300be18808a16957c001e259388000c08003a907a0e081c8,
  0x800c9500128880fa20ea94003008016191a7ec48042081af53001740802a080bb9d00038480800495bc002a0801ca30015b880280800cbb0421f880cc08038b700129080140800d69001cb880609c0b0800c008003cb078608801e0801357001b5c81a2080127303e7d8801403962000340800be10a2048801e06ab3c005a08003c7014ce88012085e6f900003c801805277c000e0800d8715ae3880e8506dd803980807c3700bb5880160911dc000802227c003a09f4380042080001735dc548014988124001e081d9ff00164080222cbe0c0018043464001a080975d001858800c0b6f800048082268b0001d081980804c7901004080e8080019108001df02331101521c8f7c004e0814bb7000f70800412cc480056b8208c0018082619d000934802408005c922af8c80340e7f540018081a3f300027c8006080690b0005a0825a080b64031c843f6c013808022870187a48018,
  0x97838005e094dc4001a08005ab022cb880c00803fd303a948803404f23000384ad58000900800cc70dff608024060a1800220530c4002608aec8000a0802333016cd4813e08000df10f6f880360809287000eac801e08447d90001b08032a9f97c004008002d702ebcc801e08000d3034fb080f00802ea5002070803e1f4cbc021608010f303983881fe080824f00de64801812e7f402b254c77800100801aa7004cf88026081cc9d0015348064861b3400480800e3b00a92c80080990f2700001c801e04ca48001608323d70001748026cfac300016021dbc00c26363e0017208685d500018c806e080095919d1a080700800d8d309e40802a53bf2c001e08005950eac3080080348a0001627e574003008006471e25bc804808021fb00b184805a03a83001ce04c22403bc08006ad007bd4801808058730075148040081975900024c80200d3c0c01da,
  0x800cb92bb7b88052080066508d9e48014081594d002b9c80064a021000420802b310025dc812c0fb884006a0800c95003fc0800808007510028d080cc080243d06b4f8803a080258d01b68480660800d8b002c588012044a0c000e9876b80072081573d001bd480be088af310000488084080bcb70004b080200800199136c10800a062874005a0800e710042d8855808e878012208124970005b4801816bde4000402922c001e08001e7023040800e080748900370c8012080046303d180802a080051501e05c8184027d4401da0800443008310800808006df10f060801008002f500cfc0801a0468f400300800727005c548066026fe000280800e3501899080320613fc00462294a0000e08023b1000d64802808010210028ec8006080181d0226388062bdd7b4002a080017f00da9080401d229001fa08be44d00007c815a0800bb704639883ce0816d4000408006f7008f648020080949f005f8c801e,
  0x94250003608008050481f481360814323001968836203f764000407395c000803b65c00880999b40006077ca000122bc614006c080028104a13c801e0800de50bbd2880261f4e04003c19df2c003602bb28003a08002e300d41c80f80800d3d0d0294805208000a301ca7081160ec47c00960805c4d00059880669dc9fc0064084a74100021c81e260000027078fcc00a089e9b900005480020802cdb009a7880040801d530433e08024081843f0000a88072080398b0173ac85b406613c001608001370196e080140803b110441388004086075100027080181f1ac0000e082c56900007c802a08ec90005408043b5001348800465f2e0004808002a104e4b0801e080210d0234b4808c080020b4cc774801809f2e4004808100a3000e248022080283f00481880260812b7b00055c80a612a5600068082478500017080a001cfb00552082da8100005480900e87940002,
  0x8ac280082080277f093f6c802001b37400340213e401da08032990079c880f008017a500ff48803c080815f0004e0805617f344004c0803bc3000b0480320830ed70001b8861c2da380001a0800a7b0055dc801e08010a5481cf0806408005d1003f48802a0801511000c9c807ac7f700009008005ab005b608006080014b031dec800a080004f080017f55aac100080821857000070801e0493c40016ae08e800303c4fc8007a0801f7b0024948054028bac00060371c0005419deb8000c0800e1d12e08080280e1ff0001208000fb2d51e48032080fc370008c8803c0806a930006b08036080346d03676480e403ea440018080031304456c802e23ac300032a0ec2c00709ce5bc0024081278b00273c807a08026810025d08078780500004697eb7c00e019bcc400ba0e1dc000040802f27000be8836c080002b08001af056d61003e08007f70067e4811e0801f01004368805c,
  0x6d44d8000e183f7c002a0801efd000de8807210734400280803fad0026c48044951f340006080b5a30003d0806a26c55c00720cb028000c080004f94a70080321c60c400640d4364002a080580f02b6808006080f17b000dbc805608004eb0302a8805a0824b0f000ee4804e08009590023a8807608095b100030c804a15d418004e0803a510105c4800612479000b858062000b004b88000340804807023c5880484600680026083b8b1000604803008016330b3044802a08004090dc168800c14a0d00042062ccc002e0801951001170815808034a5002d20827a080061f3f03fc805003902c007808010a31d66b482e20801cb709ef48819808062d7014608804c0800359009db08006b16e1c00660803a870080b8801401faf0001e08cb0c003c081d1c10008ec807608002f5007350803008002d7019950801a09c867900001c80047fcb54001ac4c9600024,
  0xe58480014707800002209bc4c0038080051725cf7c80e2c222a800442bf90000780a391000c6080329f00295483be0800cf1001cc88066dc18ec0036080130709e3d0802c1bc39800f006d74801e4080a5a700027080e60800b29033b0c8088027edc00b405fdcc000c38f16c001e053fe800e0080048108378880041195b0000c14719800140803607040330805408087bb00d1088018080061107e698801608000fb0123cc8062053c18002a115f6c004008003ad03e8ec806e01df68006a9b93940168080067fcd6dc484860800d8501180882703425b8003008005cb0f35e8807a088fa3b00002c80280800dff002a9c8080544444004e049da8002a1e808400400800c7715e55c80500819e8b0000ec80240801c45001edc802a09efa39000008806c08003971f7200800cc036f800129221ec004e73b1d80010,
  0x20b840004036f54001208008ad342d6880427a28cc002a080026b00b9a0803608001d3c5b59c80600e66f4001408001a31fc3548036841460001223425c002e231de0000207e824007c686e1400c802dc7c004c05c904004e410a60003c08003fd1d70a8802c0800ffb0018508118257d6001920d29fc007e08000ad0cabc0800e1ee7ec00460f9fa800180fc408002c08012b90011f080dc6313f8058e043e9c00c6a35690001a11de8c0096080afb7001ff080184ccd20003c054508002e3aea2c0002bb72b8003604be1400181826a4000c0803d21037b2c80300204ec00520801ac903561080200a8a90005208003d708003e50069cd0080081273300030480067d1aa00064083d4630000a8801e08001cf16ded481381b194400bc09a15c000608043250062088040,
  0x80eacb0009c0801a080050b01502c80a20835e6f000058800a080855100024c8060080374501596c84c808089cf0004d4845208003df0235c0800a0b409c001a0a77c80012080055704526c801608076550005b88018056e08000c08001150800445014fa1015208003970482bc800c26c9ec00341837440026089cb75000050801224f5440034085ba4d00029480020840e00030093080000c02f888006c08236c30007d080464461b400200c72333000004802e080f7cf0011e8802a081169500198c805003bac4002a08e5e0031e081f435000dfc800408000b5015fb4803602cc100140080387102eeb0827608001fd01ed1c82b808038c5005e8480cc0801b65002014802a04463800700800509005ce8800810ea280034120f90001e080033700fd2c808a01c200002c0803a31000b78801008004810f5e3880a80807e9d00631880060801b470079ec80420800edb0f2b988018021738010a,
  0x801d71002f4c800c1c72d40018094049d00000c802a08207e9000960801403c4880078080009712dfb880a0244cf8017674b3ac018008e6ef300004480360808af5003cb0811e080032b81b03480060802d610006a880b008026ad000758816604f8fc009c05a264018c08062830014648180081f65b000b94801205f508003210001335593b4807008003cb13884c80aa095cf0003a080d1c300014480380e61640106020d00001e0809a61000dd4802005342c00300802ff900193c80540834de900077c81da03198801d808021a1000ca880180456d800620adf3c001208ed000168080ae9d00451080ea01a5e40226081de850006f08008080f89f003e00803c08001c170bb78800c080052f05b37080060d738400281856dc004a0f1e8000226b9b8c00060688b000060800cc79121d4803c0800a9706d68c8018a35ec40008026dd40016,
  0x8116ad000ab482620800199165d5080f00800c6d8605b0848004e6f000780200a000020802a01099224803608276bf000110802a232774002a223b8800065974f4007808147910000bc800a084fa05000288810487b0300022084012100011480320842c310002688006080139d000bd480ba0a2287d000008802208764bf000114803608008710146288006032f34006e0f49f00034080199704e22880140804eaf00cee0800a0819a0b00047480c001f71c002426c7cc000e0812ca10000f8801608013af001b3c80aa90f968023a08036e900383c8358080004908bf74800c4433ac000803415c005209205170000188026080069d007d3c82a61096a00040080018505d06080c001b060005a9b160c0036080003d08002870ece8100666a16ac00020800e87006490802408001672f7ec880520800923b318ac8032080867d0006e0800412df9800128b89fc002a02e1a00012,
  0x80043f0130948036106568001644181c000c0817063000264810e1a09e8000608037070014c48038080396b002be480100823e810001a4800c48ba9c00060804bcb002628806827d168001c051db00050080a22900a4b0800405d1f800562e606c001c3ca1dc003642580800120829baf0001a4801e08456b500007880aa0804859000424800a08000bfd95b70807254b6ac00aa080b79100588885dc3b0da001ea0800b9b0eca248006b5b6c000300800977040aa0801808004eb031770801a0bfc655000004802e08054c5000c6080420800167075c9c806e08016b5009740805a6a50a40028080030129d11480b608024410aa1b080ba082dc470002b4805e08000c712a1a0801402acb800a05e36c8000c5f5620003c08000ad08000f103e4d9002c97caf0007edc18f400180818c5b0013fc80220880239000060805629ef1c0004019fa40030080042700ff3c808c,
  0xb0f45c000625b2c8008408287f500016081501f29400040080024b0bb7408044082f26d0003e8821c080002f05d700801c05f2980054874020003e080cf55000acc802e080025709bd48801208085d3001b24802c06797c01f60800f250911a081680828bd7000270815007ca10035c080136909d0a880220800a6f01cb3c8032080112d001c308004080030501b888800e080616f002bc480248bc1740004056f9400a808001010666fc8014875834000433abfc009203789800340800251046ad08006080cff100476480382b453c00286b9f6400c819a1d4004e81b918007602349c00860800aa903ef208030087482d00004082fe0808baf004b0c806e04b128004808038990005c884aa0901cad000034818c0800a8b0359e480040803c6b000594800608001cf017ef880840835e1b000090803c0800269022338800c08026270342c0801e13b09c004208001759c6300800e,
  0xbad484003c080016f4b05b4805e0802173014e20802c5fe0180010080031d085d58805047ef18000a0800653070a0480902126c4004a0800035073480801c100000708001194a0539003c03a6b0003602a03c001a383330001c0333a8000c02e0e0003c0aae3800189313f8004a08578d50000a481cc09b6340072a87308001207e75c004e080b3270005e880485fd138002a15adac0056080665b0003688034080c06d0013b0807a083c1870000948064081f4bd00015c820a08000f1072de083c60800e75053a0c80b4080136700189c80360800727002ac0802c087c78d000038800a0800061080011b353fc5003e4855a8001e09a13c001808151cd0035b4801888bebc00d23ea9c8001e0c3ee4007c080023916884c801e0802a5500de1880ba08055270003cc800e04313800100816d7700103880b4554d90001e176214001a08035dd0626e08096,
  0x80a6e7001eec808a135a600018afceb0002e03da7c0048763df40098096e54001009441c000c045ef4001a0804e4f03317880521fa784002c3e1cd4001c080026927846c80c608002a108002d703202901400803b2106b87882345f4a000276084d01100004c81200800ddb02ae5c803a08011f5009060802c01bb18001e08034010004948022197748000638b11c004e068460005608023dd00111480a008033a30058a480ae080baf10003d88020080059901cf88804c0801f510012c0809008ed8e90000608056080c0b3000ba48028080061f04761c801e080075702c628809012703800380826dd70000c880fc09292090000208010330e400006558c9c00062a91f8001208004c721330c8024080002b08001fd7f95e540260802fdb0991d0800ad0563c004408006410025e4809a0844ca1000060809c080083325ce4880c008461470000d880aa1dc0bc031808066cd00064483a8,
  0xcf4b80002a081285d002af4807e08085a5002bd080420800c7700135480540652c400b405aeb40028126a44000208006f10292488018d56a580058027258030eaf94cc003a0801aad0034688102080002b08003a1052a9500680c5a64004e0817a3b00033880f601f5d400781cbd640052263ce80134080017500c980810002fe80001ec287f4004a0b0e70002e0d452c001e35ecf8003c04f32000427c12bc001408008ad007e2c80cc06067c00cc0a412c01560c7c18009420ea10005c08005cb017db884620828fd300034c801c080208902c1b4802040ad5c000ac19b1800020b026c0010080106933d524802a08002a5007590805c0b9f3800c4080006d04d850800c0800649006378804808031610061c880180800b5d69772880f0093851100001881b2824edc01d408340330001cc80f4078c0c0008,
  0x80011908001b104e0d1001c0800815066918802a21f63c00480802d1d0b1da480060800641d5c078809e0992a5b00001c800c0fa3fc001208ca7000040800a971b7de880120804561024fcc807a08003a901cf10800c0b1ed750000088022053b5c00840801709008214804a080210d009e6880e408014cb032db08064080156500547880f23f75a4001c08022870039548174668034014a0882a6f0000308114080016702a0a8839c0803611001b908026080028306353c802a08002f9058fd0805826cd000074080cbe9001408800c0807e6b005000800c08000d3080014b0158f9001008003ad00b5f8803207d0540070bf589c00080805f470084d4801e0c885800040805bb1002d308006080037726039480020801475000be0803008001c907b64080f6071c84007698ea28000608003c70068348038080281302cf3c801e0247d000180816fc9000e008010080152b0fd0e0800e14a694000c049624001808c9eb700005c807e,
  0x8003f5948c5c8112d3a610004e0800b1164eda4806c08005ab1cadcc808c031a9c00b40804f850067ac803a1454b8004a03f40400de0808d5b00f718800a4ab5840014080024133d05481f00800e57001af4800e080002509fc20801208001b70288ec816e1cb3a0001006f0c00056a0535c002a077cc001e0080c881008e0081680801e8904ba70802e0448140050024f3400f4080018d00971480480810f0300429c806c0828e050001148006080062b00874881e0080ee19003f18807a080d27f001cac800493578400240830ebd0001a480500800757005adc80180800cc722f06480d8080189b00bbe4804006b76c00240801bf70204cc80180800ed100dcbc813e08001a304836080600801843001920806e0828b2f0007348060080030544cef48036ba545800100801a7b001848801a0800c89008354802805bd4c005a1c94400018080ff1d0008d0815e0801e4f000f7c8694080d5df00036c800e,
  0x804db102bf5c801408002e700e27c81b602c248005e08016ed10dc4c801e0801727000fc080740800907bb4a58804c08019ed0009c0805a0801ba701379480540804fa9001e6c80600800685012ce481ca08292b70000d0808e0802ddf00122480903d47240018082e3fd00090c801e384d380044080061703b7e0801e5725c4006606b42800a008dbb8009c0804eb302f820820003b1a00028671970004811ef8000120800517010dc48014080016134e5a480ac100002b9ec10c801a08004fd017ca88196120774000e0817b7f001f6081c298c53400662639f0001269bce4002a0f13d800720813163000eb4819809b14c001c080a4b900aa64802a040a58004208004a9020424802004737400dc0801517000b7c801201b8e8004243e12c0054c22e9c000e08067030012d0802e08f809f00002481da05c70001c20801faf000b948002081f4630009988042,
  0x614bac005408003710435dc80280e4c84000c4123d40024080040f023154801e1148100012272d3c004808001f70a698c800c08000c75476d480260801327000cf8801c081af8f001620805408003a900a878801208000e50115bc801208000e3080024b0c47d100c068b410000c5de1d8009c08007ed0539a0801a080098501d0bc800a0801127001e188012100001708000711a57f5002a1df8e0001a04d9cc007c0854d610001ec808c08023b10355b480cc0dbb9c0024080118100ec3c8136080080f59d6f0806008018b901293080480802cad004980809c080990d000288805c08049730016d0811808004a906126081a608023c5003d3c8016084888001207b77400320808bd500b5a0804e02bd2c00e8a9f0d4006601b0d8004a073e04032e12a9c8005008046cf001e58801e080642701be5c808a02ca88003c09ec500046045ccc000e080022d67b2a8800435a420002a,
  0x801237005690801c03a06800240814d37002010800e136ef4000c080282100170c800a08004bd635538804408001f756a5808042082d8c90001348042019ac8001e0811a1d00017c802208016eb184a8880800819def000458801c08000df08000e5030fc1003001c56000e002fd2000ac16d6e80114511da0069808068d700e8f080a61a2d9400a408001df00b7dc800a05c958005a080026501af94800e0dc628001e7c7ce400306d63fc001c0800511088cbc803c23c1b4001873cf74001e08006cd0f8c4080600803c1701ad00802008000e90143c0803a080388f001c14805c369a0c001832d70c00223ddd60003208137f5000934804601a190003608003d708004250055bd005ad4925000b0082969b00043080f605c1bc007e199e980462093a76100001c833ca4e3540028080181d0015548002331948001e01eb84004602dcf00056,
  0x8036230032bc809402862c002a081b4e7001ad0801a0801d95000854800c08003ad08004cd0061e5004608000290b85d8800c081ce010004808098084a9ad000290811208007456001ec8308646d44001e0801979001ee080300826a5500008080640800ae554fe28800c08b74730000608006daceec000829f06c004c09e7def00000c816e2020b0038c0801bd10014688022a33ecc001a08002f50669808072038ddc00240814f8100030480706af02c0008084453700005c800a0809301000bd0801a35623c000608002bd012a70800c1f17e8002e08383930005c48060080092f00678c80500800185213e5c80a615423004fa0607cc0004080396b00053484520801efd00b39080104b9150000c0801a871c3bd8802a081c0010000e48036131da8004a0810f790001fc800a08000d3056610805010573000160dc644001409027400880ab75c00540803ec3012bac8012080076d0b43608008,
  0x511940022080044300d8c080060627b4001208001c10f6570801a01d294000403eb74007408026290042ac805e05499000de36a25401a408000e94a27ac803e080326b0278b0819008002e30139b0800208e39a1000074803c0789d4004608001a50c7e188126080a91300723c811c1e7e4c003a04a1f0046403e4c800100800c9111fe688008054908000c08354050002808004080003508002a105b2d9000608001f30189fc803e0800265010b7080240800d2b004238803408001611b3b408012080034777d6cc807401eebc0046613c98006c08004c7159f90801a0d2184005208010b1090ee880c2080166d000a9c818a0800ec32d3ea081580723500142a05054010e083342100015081dc08001bb08003a903b6790054080bc8f00085080720800c6d06e6b480480802abb02abd4807c9129b4003808d14fd0000148082040a100054080141b006e88800e22c40c003486694c005c,
  0x804bf700078c805409398400ae080008b07c80080623c2404000a08004cd4e1a888002083508300005c804e01aab8003a0800f250038c480388dac6c005a08024c50084b0804c080037700bbf8810e135d44001e0801a0306ea00800c0800557002b08800c080169f00ae9080801e56b001680801c4f07be0082c2148f2c001a0801c2d01aa288046467a24003650823001560802a550336e4836ead1968006008001a300b2b880060802ec101bf448040081181b000c24800e0800101141f2080700805fc502418080362c3e740080080344500a18c80520800347023f70802408018a7057a088044100003d6860e08060183f2000240808fb7001dd8801c0814065000420803e080326f00062c8040080947b0005048018c9c204009802533c004002a4d4003808007eb002314804008066b50002c48032069d9000360548ec020e0330d8004405c660001e05f89c0030,
  0x2fea7400220cfcf0000e080abc5009d3c804608001cd02c0e88014082a235000a608010082487b0000c08006072b940012081f12d0003f080068c325c000608002b3099eb8805a085056300015c81fa080010f08005ad00f551030a3011ac002008de685000014805e0801c4b09e7c08062080dc99001634801008008230033fc8066080708d0002d0806ea3fcb4001e08e8e55000028802a0803ee100091c804c080260b01ba7480a20800cc702bf988044aad74000a202cca400288004e4007a08073c90099b8808a41ac440160080028308004e1006f0d005cbab76400ea08174d30001d880220e64b4001208001150f663080140812fe90001b88036080f521000194800409a914005a025b6000e008045e30068e0803408592f100004880ba08010a30396848066313b18024e01e0ac02884189e40304084d5cf00027c80146904e4003008000fb017e1c80588682cc001a080246b01f2c8800a,
  0x80161b0049d080c008020b101e370801c76b798001e0a1728900000c8066080025100b8b0803624ee8c000608009f5292cc8801208002570513b48036263c28005a080035f006ccc801a0800dcd0048408066083b159000154805a080430f002e40811a080590302d85481b6080396b005e6080d2080a4d500763482940848c6700006481b62af0980022357eac00660800af3017ad880ae080033500dbfc8006086bba9000090804e028f5c0012080134f0c6570801e0800761027dbc801808016a903aeb480260800c07120ba880700803fe90009788054041a90004a058654001e080002908002831461e1036c080f8470021f8804608001857cd8bc80747cd20400580808003000a4482300c2ce4000c0b474c0010080c42d000564804ea948b0003861fb80003c0802af10007488058080cf190022688024085e3ff00015080561778ec005e197bf80110036bc801ae080087102952c80c20800209027b98805a,
  0x8305ef0000f8800c034e10018a0800e5d0ffaa4813a0c8068025ec943e400040959e4100000c80a2080015b783cc0807e08021e500a8fc800e08007db07b4e8801c080006d049410807408071db01bb78800a08011e711f94c8042271b3000240800265220f3880624ca33c01241c2384000201f238001680a384000602a12000080aa27000469ba75c001a08552250002f0800603875c00045d3b4c00540f8d0c0138080c8dd0052448102080470f026ee080ba0800373032034806e080059513ea90806008005fbb7a750800408000950cdcc88012084550500042c806614c1a800680a7d5803e2d85e5c02360801a69000868800c0837f4500014080180205f0007808000530800355057021002209200fd00002480a4081fdd5000464804823d80c003a4282b0000c01b1f8006247bedc0052d518f000b41e3348009e62e6cc007e,
  0x801ca50066a8802a0800fd3233cc4808008004272cc89c802a0801b6b0187f0801008008dd01a5b0801a08003f100766c801c08002d7012ef48002398ae000949c6e5800e4814890007a0801ba7005f0c803450c33400e66b9458006005ddb8067208000c52bf28c803010321c002a0b2ed0013e059224002208006a3005c7080140803dbb0107c8802801a7d8002a280a34001e311cb8003608006410065ac801e080004f049080807402df08001008001e70800649007a59006c080004308000b50922e1001e08b369f00009c801e0801471001818809c04a250008a08045c700042c802406e0ac002a034bc0003c0800463006b58802a09c39f300000c800206da90004267d5f40018253f0c001208008152a7b9880ac08ae04d0000c0807217a684006e0805f95000880807217c02c01f246abb8003a0802e3900185480980801f510262dc80581d1c3c00fe,
  0xead840082180001f61815080a80815a990015c080f80808f59004f1080be0304bc0020080028105d22c802408018d70008ec8016080078d00fd2080080800aab001ab08018595520008e02cab4000802f93c022c45024c003c01d9dc000e07bb680154485460021e0685f401d2080007f0800083605f41013e27354c003c0802af106fd2c80023633280040080222b03d57881a008000df22eea88046091105f00003c800e080103f14e3a0803a22140c001407000c000a080f9370008108092081713100046c800c44c44c000a0790e000260800b039974bc802a2eaa4000f0080022303bba08036d43c7400400803d1f00069c8078094d20300000c81d0044c9c017e094e1805244bbc200064976f08005a06c4bc00180caadc005014046400100801f4b00102c803c0800377615ef4809818d25c0006080124100fb008034,
  0x8004190da92880061d7054003e4bf3100016907d7c0092081b077000140801e08046d50003d4802a6c7c100048080ea43000d60809a080079f040464806008018131ffdac80441b822400103720fc048c080076d00735c800201c55803be08008e104d43c8066037f20002c08013df0017088054031820003a080010d0793ec8068275014001008008bf08334c803208f2687000028813e091b5c00340800aed1f6404804a083b1b50001a0803c072208002402c920001e0803509003944800c02f80c001c080010102b94480300800029080082906c4a5001a01e700003606ad540040083ae3700060c8002090d4d3000010802408001c108002590411b900e8684a380138083bd4f0005b883440ea100001c08006231d2a28800e054bec00060db9e00066299d5c007008000b50159fc807808019971a495480506cdb8c017a03089000220344c4008c,
  0x8008bd003e2080340fe508000808005d102769880764a829c0032080128f0059d880400e21280038a3e5f8003011f75800480800b2358c988800a080033b03d284804a0800b29002cf0808859f4c0006205246c009608001af080033d01def101aa0800821006a0c806c13eb2c012a02d2d0003e0800ceb075af4806c080030122dabc80180a8ab4001e07489000f4080092b1b661880060804717008ab48042080006d080016f214b49003681d9ec002407a36400aa979ff00004080150b076038856a080785900029480301ec624002c10a0bc002408099910002a48072080307d0004d080300803701001bd080ca080c49d00057c803c080016f00e3c480deaaf9e8006c08009a30294908002080e45500012480062ea2c0001c08034ff0063a8802a0800d8101091480a802b77c002c2b283c006a0800b6503cfd880c00aa5c8000e3f9f140046080025f009f30803c,
  0x32e7400260801a0319dc308016080082100210c80801c723c004c08008330572648042080008902ce98800c0805471014610801e70afc400d20385b000f808000e30ba400809a477684009c1bf3b4018e35f4b800f008011d7096f9883e2081f6330001ec800c0259d40006080141b006630805c280828000a0804d9b007bb4802081fcec005e67f248001e08003b913e6fc802a2b0bd800260d156c00cc3b27ec006a10000590710a08002080bdbb00017c8054080675b000d4c80420804643013f1080543d71e8008a08135af003184804c080269f000714807e030f600038081acdd0019f083a0080aa83002e5080b42eaf8803ea0804c79000654802008002390800265029045000c0800b99477ac48090ae9a9400185217a40048c28a74006008000710413fc8012080e81b0042e8813003b6e8007a08195a300019480040288b4000c57c9840002,
  0x8006b907ad1080ba080b69b005dd480940536ac01640800445004b1c84ea34bd08008a0804297033504805408deac000e0ee6c000060893fa90000ac805a063e00004c0802c7700cdc880a40803fd301ec2080040800a1f37d0b880480811da10026e880020800943002414803c44cb1c000a080e2ff000228802a0e925c001a080097701c2508102080048b0113748072080445900e00881862be6c400dc08020770197f4801a0800443019f10800ad90914003c0800f7f029274804808009a300182482120801d2303d8b0837e0800fbb009a8480f0081a2c100012480541e997c000c080150b05495c80660824de5000088804c0238b00048080004708001394bfb41001e0800443212eec8008080a1050006d4800a66492000200209e000040e1768009608040910060e480ae0800aed001e90807807f860001e080f2ed00018c80b408872ab00006c803e080092b152980801c978018002a082bf15000c6c803c,
  0xcdca4013408034bb00f68c81d408094b5000ba48030082b3570007cc84bc02c7a400400805035000c0c8068088f3c00285c7f84000617e8c0000862e250001c164dd8002a08008bf18ad048024ce1d2c00020204b8005408009e30528708012792bd4002e5087700006080063d31d06480183a9a04007a0800cb909e200801c091c38005481342000742ac4880082085f9cf00015c803608002ab080065300acc9000608021a10b577c80740f58dc01480631a401f206b760038c081b557000088813c080f5830002708012080b1d3000174809e080060d093cb0801e08a6f7b00006480040803a5b002cdc80602a1c14002c0817eb500018480182d6d7c00340800f2902d654811a03a8780002083fa8b0000a4800a080033b006c30800e51c56c000c1e6c34003a080c6590085088066080281f0285b4804e085040500012080a42f8d080084,
  0x80e1f700010880800801ec1004fd880d0080ac3900496881aa095a84010a080f911000eb080dc07fc38002097c358014a08041e70495a480e80800511008f1c8248c205e400520483000050080089b167f608034080e08f00031880243f91b0000201d54c00180804855000cc48004020844004208000b508000c533a29100082dc86000240802c570140088034081f2af0000f0801433f33800dc080011508002330f69f105760815163002574807a10000b308e2b0802808126890001e080500801cc900e380801c9215b8006e8bf9f400b8080014b0143dc81863e4f30003c08002a500e14880aa362204004e032c08000408000890800407023b8100081364f00076021e1c006e08000ef0faac88012123154002208000b3080010703aa410014080016f00a0a8800c080232700070080181db1b0003c0800ad900933880340807a5f0028508008080033b2a76608072080e177003064807603e850019e,
  0x80006708003550aa82d003231efa000520853975000084800e080009d3af8a0800a080a0f300057c805a080354100f10880480f57a80050028258002a0a8e0c008e1875d8000e080dc310005448046080059325197080140800f31005f6882e008016d30025388054081ea1f000d80803c0800b5700fee8807808015430668888578041a88009c0807fcd000470801c0808e01001b48803e549d4c0010d645d4003e0825429000160801c080002b08002570d3ab900660dd94c00080843a5f00017c80940809d3100162c804802907c001408008ef163eec803608007e10082c080060802d8901e88480162d2c58001e31b59400020611c80042097a39d000014800a08057a1000c308030020190009808010bb00e920801c10bbb800183393a80102081c231000ce4806e1d51c8004008000470ad3888014204cb000183a2b80001884cef0000a08065ff00105c8062080552b0011f88070,
  0x27955c018a7f61580212158d140012080006112a280800c0ab17a1000008807c080071f0051f08032080248500155c85500800dc700393c801a0800737011f68801009eb380078474078001408020b9001400807008f1657000060801217c3ac000e04f460002e080440b015054808c0801b83005e9c8004080134501df94800608012cd1db0c8801e0868e6d00003c803c080178d0012fc806e0800209060ba88084b768c000be0800295038a9c816e0800a8b0017888048081fd8f00007880982da768000c0800b8d004210804208008ad02e25c800a0801c3302aeb8803c125e80001202a444001a10000599cd658804608000ad08001b701d55d006208074a70063e88052080044502535c8038080ce0b0001cc801e08029a100d2c8805ac1b9d4014a2a0940008e0238a4074a08008e100c9f0801ada9ffc002e20000173a8900801211e32c00203dbe54000a0806d0f00025880720292a40030,
  0x8013d91296b0802809b700001421a568002408008f9bb693083ae08401e300056c8042253c9000ac06385800c2080ad4500393480220802c41008e50800e0803367000db48016cf3fd8001e5b8264001801d07c001401d92c0010080322905a6e480083b709400847800f40040080904100039c8018080a0b700321c80a20800883003dc880a408006cd08e840800608002dddc0c0c8022080170f002c708068080016f00d2208232080534b01af9480e40800647074a6c800208093d70015b080247d64c80016080254b000ccc80d408470bf00005c820408314403fa031e78000632e14c00605f8c14003c0800c89031434807801b9cc0014020044004e0b67a0003601c654000a9709e0000683f90400148bf4ec004208171bb000508803a0800aa910c29c804e224d1800c02ca258003205b834004808023f90012dc8024,
  0x80017b08001c9043ec100e008140db001880800a080060702d414800204c91800103dcae8003c08067ab002850806c080acd9000498803c5d55800024d1755800ae080006b10b93c802409584c700000c808c61b734006008008050097cc823a0801fe1090c6880c00801e2f000e18809608ed05f000044804c084ec400a4080011509d234802e2da0e0000c039558002c080037104cb70802403a1d800c6080067f06b00c80ac080007f04a75480480da1fc000c027a2c005a034ab8003808001bb0084f88004180f90049808000c107b0c082280835aa10002108030081235b0004b08084080183509dae8800206f8540042080047fcd0780800408003290b0b388090093048002c080027703230080b40818a3f000178806cac5440000c14c3f8002808008230a2a6880080684980004080039703d5c08062543e74004217930801ae08025bd0320c482fa0800f47008598802c,
  0x80061100406c8042086a38010c058fb0016e0224f4001408180d70022348058080013d08001cd064f7500c00800ae501bb6480443256dc0006099028002e0800f7f2f4e1c801408073c1002944800601d948001e0800c5f44401c801863aff4001e03cf70006a080026b08352c80320800b150a04d8806608007090079948048080f9e90000ec800a4d6ce8011608000bf04abcc809c080229f02479480ea0d5f1001a2026304008408516cd000084802a080e90b001d70801a507724003c080115900c29c804e08000fb018fe8809a0d4f04003803e504005208004e11b3f0081200800509be6ec08056080d95700769c81140800463246b0c821c08003df00f9c4802a0800b99006e60803a42e85c00d20801945001e78802008066c50019488024087932b0000408022080118d003fb480260271f0009ad17f9c00a804bedc004404b33403e80800397026124c03c080ceed0022ec804e,
  0x106800002a0806439001c8c803807414c003c08003f100925c8112080050b1a29e082d00809635000300803e58be14006c081a3c0028080487901b5ac800c0800649028944807208029ed0509a0823a79ef84023008aa4ef00001c800a0806fcb0021d880021c7bf400b8080046900bc04802c0801c8d0010dc8016080926b00078080140801c27003908800c08002230d21c0803a08003cb593814801e080150b0087f0808c203bb8001802907800222d824400e02eab040066080118100107880300802923004148800c080772d00c40080180803085002a10809a01c0a4003e08031730890e0812a083ee9900048c80e408000594d987480664d96b8047408005510051f0800c0820335000318805a0853bc00080803079008614800a0801c730007e08026080195100170c804808030370004ac801e2de008001e01baac00fa05b96800060807a2300b244800e029210005a080103f047b9c8048,
  0x86538001e084e7c013434a7ac04d408007b5021484803c604cc40078080cce90080e480360b4e9110000088040019d880024133230001808001b70142e080600b80e0000606e55c00920800233bf1df0801608009a30700d4808c08006c5a4d034805208021a114e2a8801201a73c0026a5377800d008001510677b8805a087730b00002480240803299015984801a08030c7041a2880040800bb7100500806202bce4003408174bb00018c803c09c5bf900000c86b40801e4d00cef4800e0fe9f8003aabb06400120805e21003fc0800808151190000d0806404078800d20a8c0c00a20803761026e808050080085f0042e080362682f400220806a69000390801a080142f09d0248006080233500d9d0806c08001c100a1488084080157f0037f0806622ae64001e04ae280078080c15b004b98801219a794008a2d5c200004080032b01ad48801e19f98c004e,
  0x273b24001008017f300281480180800301080040f01deed00440809acf0025fc806608007d300899881da080065b03e2e48252080008b0f8ba080dc0802bfd005748802a080b72900174c808a0800ed5006480800609d797f00000c801e10ec480060080035f0041b8830808042d30041c8811a080bff300271c80e20805a1700e0708036087847f00006c8030080315d011274802a0801675008d308030080285d003ed0803e0804193001fdc807e080095f16fca8804213b2fc002e0800ae50115f8801e08195bb0000b480140820d5900033480180807091000c7480544feddc0196213210006008007ed3c64508068b643a00022757e9c003808004ff00a814806c66e9d401f008805c003e0804445000d488066080037702e22c802e0540f000540803611041f58801425324000a00801a1102268081a00801b5500f44081f0069de0001e9c54e4003208000e30556c0807c0800233080026901a959001e0800acf0027b480021144780028,
  0x81a1b90005b0800408015c5003c18801408004bd06aa608088081074700033080b008006551779108442734e5c0224081480f00112c809608192af000098800408020c30045908006022cbc001808002c5045f6c804408003c708dacc8012484da8008e541e9c000e07fa900118334da001b88c1070003a080096b029a6c80bc080716900d82c8012080b2b7001c60801013b84000b408145d90009a8802408006fd0f2a3080da178b7400be0801499001560805c14a1b8001e0801d531a2a84803408018710156cc8008080052700312480580291fc005608030cb05f5e8809c08013c315dba0813608f8a4000c08001c101563c8302080b855008ca8803c02abe000c608002a5116f8483d201add0000a080a6cd00063c80420804fbb0008b88024080013d5532f0800812d9400036080085f01fafc801c08250390000b480182bd544005403ebec005422965c010a0eee8800f6,
  0x86dffd000154830a1d83b0000c0ff708002a249c5400423a40a00038081c513000310804c0802d65000e8881080c8bc800ec080006508001fd10351100401e5670001818af80001403609800600802b97000a1880760479940038add59c00ba080903700095881e00af7a3f000008800604c2340034081f6ff000c0c80063de0d80050439288003c4ef85001ce080b3770008d4846e0247780036080a6f7005e3c800c0800f070185ec800a080259f011b208090080009502cf4080420819117000474800e08f19750000208012080f731001f9c803a08000c7076f98801e026fac006c021e640042d4b350007808098f5004680800e0806b110155ec80160800745101d7881520220940046080183b046818800c08117310000f0800c050958000601ccbc0048384f3c0048019ecc00a808051cb004ca48054080020b09954c8024080cc9b0001a4800e,
  0xc3988b0000048048802954013608000d3080015b01bb110044a8a2f8001c081675d00069082600a9310000a0800cfb002d6c800e0800f5b054d008012080110b2f470c80760806887017490807e0804d2f001e24802411f90400d2080cbd7002e68808408000470800617035a0104d64938ec000a080020b4ea5c0802a10de74003e0804937000dd08004080076d002898807e1286c40026025d200012080a6ff008e9480120800cbb2f7c988022080016752df348026239a88017e08005e77fb9b482c60268c0000c0802543000ab8800408025270033608018080033b009450802a0801de10088d48018082cf0900071480143d7524000a0800de701deb080020804771001784800a366528005008002f510d4e8805408007db0400d08058080c8270052e0803e74c2e400a608063d900034880b6260f7400c60808893002da080e80ea39000420800455057e1c8068094bd40010101ed4000e0800161074980822e,
  0x80430f003f90800e080b041000a248082081ab4b000090803802a6e0011e080232f00297c80a88aaa94006003603c00921bd0f000464f2d740276080078d002238800216caa4005a08046d5011000801e089f62500003480e808005fb006384819a0801ab904bbc08022a93914029a08003470800509009319005601a39c005202fce8005ca0fc40000abb1ab40050081a50f000fc48006080358101c480805e01fb3c002c0814e0900067480040801727000f24804408000c702347480180bff840012633998001602da440014080177b18467c80ba080026b020e40801208021e907b1ac808208004d51054f880aa03f634000408037a30006848170080015d6d72fc817e0532e00084080411501a178809e0634b4003a0830be900052880082608d8005a01e1e402be08123730007a88034080065501410080083e5c100072080ef4500020c80040a443c002c,
  0x85540f000180808a080595d000384804808005cf24303c812e08066e3000b808004080052f006a08800c0800a3d02b7a0806c0803bc304ced8804a08001e7072d6480e2080be21000210801e0804f0900339c82780803fd3000a3c801203f6e000ac1afb08001408046090339a0802894f110000e4e4eec00880594fc005a08000e901fef0804408003b90074f8818649e0140004ac6314004e080003d2314c8801e08006fb040344802a536748007e081053d0001bc834a932fd80028080011501114880120822bef0002dc8006080020908002a101a8c900080800373211108804c080264b0055b080480c0c60000208010510edf1480a6080328d01a7f08110050050000a080034701d84480660253b000bc58de2803900d9658007602df3c004e08002334ef3308006061284006808013430015bc803c0800641005554803c08ea2c005e080cd5b005a4880420803bb9000c548054081ae270007ec8066,
  0x801d6319a8f4808456a95c0042035278010c188ca000e6080024170462c808e081621700025880ae01b0b4055aa5d67800180800ffd01e1d880280800ddb0b746880ae057dec0066084a701000240803202386c000408dfc1f000024800e0808c3b001cd8804e080028327c7ac80ac020acc000c02600400140372dc003001ae94008e0915180006080085300666c8026080010d0b2a50800a080c8ef000da48060081a6ab00113480ae080042d766800801a0596bc003601f460001e08210050000c4800460f954000c0800259080035500764500241a7ad4000e0800281080029500616101360800ce50028a4812808076030010f480a07b0c3c00680acb14003608011d1002c08800408000d3080013901faa10170080283f01d38084080801db3067e10819808013f317d7c080121681940004247c2c002a01b84000a4080028300a80880185d5ac80028080002f08005110d5fa9003c,
  0xa6d10003674637c005402bfbc04140800a7f080acc8098080f06b002b9c803c08b814000a08698803c608105f5000b04802005afc400240f380c001e08054b300243880468deae4003801cb2c005e085ada9000030802408000b5027a6880ec08079070025d0802a0803029000cac803008127fd0001cc8012037a18001e080366b0073cc8004080121d13f83c804e0800089038658802c0808461012fe0817808004c70d4df080263188a400480802ccf0bec6c816ccfde8400b0080366101642c826e082966f0000c082ea084f7a700022c80360800043080004705588100641b57480024080004f0a78b0811ca80b98001e033524001e08004cf5ed14080100805c8700552080363a11cc003008000f1024b9480f00804efb00425480b608002d70068a8802401f3c0008408006f1c0bf4880041b7d100038080eb9d000dc0800427cc1800ba046e240018037a1c0008,
  0x800c95011b8080ea03e5740014218c24000c2965e40054089494002e08004810525a8801808008f5014a18801802db28001e080008b4981d4802c02bacc00580804067009984803e08018070968788024081cabd000100801ebd8534002808142b100018c808c030374008e08000bf024540804e7675a4002a080215f006f90802015ddb001d4cbc25803a20b665c037c0814a2b0021b4800c080169f011bec800608510b50000788020081a5e70000e8811e0805a290013d4802a080042d01597880300801f7501aaa880060802be700309c802c09f1c40036080cb650016e88006140774006a080012508001c10100c90008087a880060c1bc58005e08024d90eb074822e080a0d9000b4080b67f39f4001208e0d0001e0459d4007c421dac006827bd6400282208840014025a24008e0801345002c88815802c7380030030268001c,
  0x80006108001bb1517dd027608027af0539e880cc0800b11022410805a0807d59000d8c80140807d1b000e0c800a0803445031b60803c0800463b393888002080035b63b30c80120800e35002f0080dc06afc800ea080284904db148038081437b000ee480f60700e8013c051ea00230053fc0000ca5e5780046ad9ff40038082daa900007c801604bf000002027214008202464800f20b0fec01f25ae71001fe08035dd0038e4813c08000c5029fac802a0809bcf001068800c090af41000030809e080207d0081c48034179e74000c02ef7400a48961ac005e0800cb56004b0819846b720028a068b6400300801c1901252c8004023fc400260800065080008902f0f9003608025b1000f3480040313ec00147af0ec011a08519ef0000c8803c027970003c080004910b0f880b2b1e04c038a0870e4900006080320806b8900029c8006080022d1ba9908048080aca90097608070,
  0x8001c904d0588170cf2f68000c0800a630343a0801e080146b02641c800408038c501b87c80ae081a61d00180083125e41fc01ee0833f370002008034080412101b468808c08003df0057808022080796900b8a4806e162b60004c0803f6700b6588020080009d027868802a0815b41000fa4800a08008bd40a5e080120800e1d00aa4c8002084dcd700008880820800c5b153aa48036080e7f1000d0880022f2c7c00160a498800e63967e400e40800b1536365c804e85e8480124080008308000ad02c2e10050084311700014081f80805e070294b0839c0802cef00819880f0026288003401d3d0000203af7c00120802065141928801c08006a324f69080549b6f88003c0810c33000210800608008530057cc800e081c50b0007d880100801ae3003bb8817608050d500635c801c08965e300003c805405d63c00241b2b8c00180b47d40006080274d03b2688030bba17800140997d0000c0800d870ad4088202,
  0x80657d02032880e60806c5f01d68c800a15d5d8010808020690013088044080004323c14080b40a8f680064505a100134024ba80040080e4eb0005b881080208f8000e0d0f3c0084058ae40024090356d000014801e0db650005808033c1022bc081740802089094bd88048080293f001278804401aa40029402e4c80004080b2bd002d30802c01c2580016a5576c00120807c67000948804a0800acf6989ec801c082f9d50001a4802c08b5b0b00004c81121464600348b6eb9001dc081e535000088801e0f608c00125247080046080065500ff84802615e320001c4e4f98002a0803ff10025448048080671300285c803e08011e7013168806c083bb990003b0800a080de19001c4480120fb748005008335470002f88066080763300482c801659aa20006c10000a33b0928808408001e70a06808036080069d00af74801808007cf00230481e24d0f6000c4,
  0xe451c0036080c5ef00387084e8086f46700008080ac080bf5f0009d880020801c3d00138480120802ba9068b0080040826369000138801e0801bef00177c803207aa28003608022a3000fac80281c73f400021392c801680804c93027b78809009e4b800a0712c68002408248630005a080140804c150363f88070487458005a117084000c081205b0000fc80180801871001a1c803e095ce0003608040f70013cc824c0f433404eca8c10c0010b7bdfc000c02f10c00c2080006b08002b3168cc9003a080385f0006e480066f28c800985651f800700800425393228800c08a9e3b000060803226b52c005808d3cc00ce2fa9500174084735d0002f880160800e7100399c8030100000d08000493fda7d003214b97800040819259000b108018080033b021360803223fd7c01900199d4015008004d50066b480ba2eaec800260803ee10056848100080648d00033c8042,
  0x80025f007e54803e089dfcd000020802a755104001c08b4001000084800861addc001c0800fa701a99480d808013ed0207cc80ae04d2800048862590000c080184903c58880240895539000090807408091db0008a880101b370800c608003f500843c803808321910005cc801802c42c011808006f10b382c803c3558e402780d50d400c006c1e4022e019988005e466bcc0024ce22b4003c09a4ac000e4665700018082be590006208208086724f000090825408005650e4568800a04a7e4004208003d7009330803c08004a3b056f8802a08006bb00215480080801c730357dc800c08003df1660dc800c04f52c00be08173a70001088006087e82300003c80a409265c04de02500800081f5c58001803549800120800b8d0233d4801e0b2a480040080c937008478801208021b50016a480200c7724000a72ea600044102b08002e,
  0xa0e40001808124b500043080420801b230c2ef4803058bc4c00065445a00078080889100b5f080900801f0f000f708184080044300778880a209015e5000024860e02de48003c504710003c0801223000d7880300973e5100002880580800cf78696b8804207e1d4004a080cb03000dd0800c0802c9f02b3b880460b241c005c18e43400280add24000608f37210000188054080050300a7108026297e440016080028d5820488038052448000408016af0051c0803e0bb3255000004801808002836866ec802808000a307a6f480f60800f4f00a72880060444e4013433d0dc004608004ff075c4880180ea708005c080006d051d70801e082b555000374814a0b4d6000100b2980041008024df000e6082880805cdd013a50809a0b17bc000c389a6c0050080564b00055c80060c46a8001c080016108001cd045c61001a08028810010dc804c0a9d94001208003010e7150802a,
  0x8027b3071a30801a080bdc0028063954004abb4128029a080f1ed0001c483060800257181f88839c0804de1001dc0801001afa0000c01fc98008402ec800012080075703933c8054080a5dd003054805606a388001c0800089258d508002ac051c00040370740024cc3774002c0c398c00041f169400020463e800523fbe2c001a0803775007f4080700800869ac11608086087ae75000074801008001010194c480b408c5c5f00003c80027de55800281dd858000804fdf80016106e24007401dc2406060825feb000398801c31ac70014408732d90000488020080038f00d748800429e5c0005408000e9077e3880de0801a93082674800608001c99613b08030269cd0001e0800bcb00186c803667dc2800500824cc100006880340800107017c40803808007619460108046080037302268c80320217a00072080f2690016ac801e,
  0x80260f0050d480c408006ad1693ec80e008030df050abc818608062dd0002c880060cc574001c7c9efc000c080004717de6480320800551399928802a09896c00163f4ed80072080b7a9009a44803cd59d2c00ea08002a561ac5880ce2601d400a208acc4500002880be0dc2e4031e038dc0015e080a9b1000a24801e081576d0000b8806a0800a63012aec800e7a7d28005e080a83b0005f48024096a72f00000c800208042970019f080be080011568bcbc812c081c97500021c805403f1bc00380efa4c0054604e34003c2de00c000408013930047dc80020800b654e405880d2080022d1ec01c81ec1b7f9403160807c070048908260084f427000050801c0820b5b0011888002080d7b1000e748016a84338000608004450113348006091533300003080120802dd3001d348026081b257001220800a08001af1da63c8086080127d04edc0801e09aff400600830d5d00008c800a08000d307b9308030,
  0x4a48c00420802b2700590080122eb04c000a39a9c800148ac8600070bcba4000440baa58001e045b0c00102caec4000e5bf6c000100800259012ea08074084c417000058802408ac5000301e6df000d808e92f7000020804c04bf7800082d2398004011e368006208001a5080035502885d001208001e72626f08088080089f0384c0825e0809b17000bf48062088a899000040808229a714001a0800337832f18801208000ad025d5c806695b2c80054080283101e010800c01e4d80036080187d007334802808027a70c5d6c8056327c10001e3d4bcc002a087c76900002080de0800a7b01b07c803608179b90002d884f6830ebc0054101ff4002a08041f9023c1080500800cb5008210801801a800001e689d4c0010064e6c000e08000970229b88034080006bb31960801e0800955bbeedc803203b38000160800e6b0033fc805c,
  0x81e7b5000c18804e08009eb6c108c808404f6bc0078041f94010a08000670278308048205a20013e0805fc50006f4854020ca8c003a3dd3700038280b80009a080b49d007a64802a4c49580006080006508000a3032eed0050c5fd1400520a63c80006312f0c000e547e8000300803bff000820804882925000520800ec300195c802405d87c000c112794007e0800a9f0153308014080fc800340800d2d01ef0080fc080189d0df8a8805c08021f101213080040803e6302ce38805608020ef00ab4c802e0805deb0003c0801809ea90001883a960003641e49400a80800ce5096d5c806c338214001403d4bc0016080059900a488806208013ff00209c800a0a086000f209123eb00001485c20800bcb048258822202817c002010701400062787f80070050c5800080802ee70005a8800c080008908001d3053021002a2f81440024,
  0x275970024808a43ff00004080040817d0d000738805a16b90c00143572cc001608013ff189cf08008080040708005cf004de1001008000a74cbf00804e4c6e3c00f808023ad000ab482380805f5701356c81763e6c4801181af59800304ae548005c0804219007550804c072348002a08003f5013b3c80541ae5240024080899b000924802008e66ff00001c80340800a99005964809208001af4634a8803c1f9a50004e080223900755c800c08013d5005e2480042e3d040008d7b7a400888980bc00fc4aec1401701fedc400960800a211738f0806608c80f900001483100519e400da023a7000de02ec9c004e1316d800e8082161700031881940800581ccec20800c07a288007207936c0012080d7110034c080280696300006080179f03e8d4804808060ad008d548030080c3650003b480365ee288012008003b3026fe8800e7f86dc000a,
  0x704a08003c01b7a0001c10204800120811fd100090c8014080446500892c8010080380b000e648032192068009a0807a5f014a0c8036174d0800922a8bdc007c15290400ce1ae040004008005d1047940805603742c002a08001391462c080cc23a83800a00dba6800623474a40030080491f003df48078084b71300017c828c08d399d00005480c008bfca500006c800686f3d000a408065f30023d880604c3718009a024984000e08005e70f9878803c08038a7057560805208008f90bb6d48068080058107c37c801808015b50015c4801008016d30d85348060080026b0077c48072080424303a8a8816e0800e3b005ab480da08007eb00a4a8821609795a900001c808e08052c30134a0801e1d154c00684702540004043e6c00620800305288638808a14b8f401740800fef0072c4803c117efc001e0814e730003e88004317370002c01ddb80034,
  0x8002e7086eb0802a08037070224ac80127b6738004808180490007f880260802eb100088c80640800dbd0019ec807ad1876000fc49caa80012085392f0002bc85c8021d2c0078080af570065f4804403d8bc00164df85000120860ba50000fc804a0807edf000a1882bc0800167011820804e08011ef0f01a4800c0bea0400380800d3f09aaa480100800e2730696c803608006851ea1d0801e0822aed0002c4805649b058007c080002b1092908006215874000e08068570008d8807e03f7e4001e2483f00004090b4870000188086180854001e0800dd5425e608006080a5cb00228480a00816211001d7c806e0800c610020188048095d08002a24ebfc007ec4bfc803240f5dd000dc0800c0701a6288558080038b01fba880020800b1b49b3d4800a080017f0418b080020808ad1000c4c800a080038f044508802c03e6600052020f1c00020d6d3800700feaa80080,
  0x8011c30307d88246080036d01f27480360801181002d40811a0c0c74005e080c25d000e70800612f1ec0050080007f056144808a223730004285fb5c00460800241111300801e0891e400605c817c002a059d90001e0800aab00f6b4807e0800c8300c108800c08025cd01572080d23287dc0066080554f00c630812846a360037c08002a1011c8880723982a40030078e3400240800d0f00786c805002a76400540802443000ac48034080467f000b948006080253101b8a08020080094f0ac0a0803c01e7d8020a080052f049bac80ea6a7540006a08005a704931480120856fa7000198802a318dec003208d370004003c090000e05ed8404260832d550000688186080158f000c6480360806601001ff0806408006411f0e4880500671c8004c080747b006b70805a080348b00e67c8012080159100217880660804aed012c6c806e080020b00b35080100dd6d00030,
  0x8004cd003718813006d9f8001a052b14003c5d94840012083457f0003f88088059898000e080e8e1006b14808e01e5d0000e7565540054080569b0005fc808e05dc9000e608016ed2d7a5480760800053484f988024821d90009608185e1000354800672187800cca9a7c000864e99d4046601ad780246c0132c00200801afb001774805a02c1680024080c6b9000920806008010af0114208042080012544d644800c34f1e4002a0801faf001430802250865c000c83796c00125cbd10005c0800ac1089d2880160a75a400120d3608003208005770a6234808a06f790007c419e08008a08002dd046f8c800c08010c9069f2482462aa740001408014b110775880060802ce900e36c8012041d0800660f38540018080d4f90001e4806a0800841bd8e688054080003b09cc308062082265d0000c4819802dfdc00a2,
  0x80b8f90013448006082fdf7000270801e062574000cd8b2ec002608000c70188b0840c20d468010808006550116b8800e08001b1080055d01352d001e089bd00030b828b00034d26318000615a2b4003e08014bd000be080040f1ed80012080082300ab248008082accd00008c807c08026cb00123c8474080121d0a998c8008a651ac0016065088004a0885bcb0000348006080029500fb98801c0801f0d0021f080440813405000118801808746b3000088802e549354003e8f8a200030118a000030118a2001120801a21000b1c810e7c896000500546400010378ba0002c0b7c08000c0800527024f108058080032900cd80812255d164000a067de8007a4deab4005401e3940028080c3cb0091748014080aea7000344810008001eb019494821808007bb01a7ac8084088a59900002c81ea04933800f208d5dcf00001c80106f8de4000e,
  0x801ddb091d8080a601c5540002080041928393080660c975400a201a92000220801e8f0c43a483f8069074004c0d6c2c03b40800985005b5c803209e93800780803c1700081880360ab2bc0070080c7d50046a48012080012508001a3037ae9000c058590004208000b303276c806c036174000e08059bd002128804608019330019d4810410cc84000a08004c70055b080260800191024f048028308f7c008a08040eb0042c080541645c8004208039b3019e0c801408052a502c0bc80423d30e80088080636700bdd8802c125000009c080051b0a7d28802abf4b3c00582ff2ec002a9dad3000320aef7c0024084a2ff000034802abf987000f408019a902eb1880c808001b100887881440801bd7001fd0800c071cc800581ab8d8005414a900011408003f125b55880e08b3748001205cc9c001c187944001808148df00351c8078,
  0x804f1903895080121ec1240034080008b0a43948030021024000c54f27c0066080016f032c408024081b6a90004c8802a15e7e400440801db3001724806a0800bb70014888072080059519e0cc81046d7014046e08001cd01730081fc0801fbb14818881520800a6f1e563c80220d9860006205f26c003c026d7c002a7d4d90001c1a722800a2a5c18c006c02f5bc00505233ac000a969ee8001e06bf94000c0801525000aa48008aed45400542cdc14000425e42c00180800bcb00471c80a2209100021207803400ee0800599973500803e0a2c2c004208000073e80008036080637102682482d608fe38900002881726e823c004e9e2818007208002f90127ec8084080050b31b39c809c0801b4104f164804a080044f004df0801210ef4c0012080332f00098880480809f37007208802e0804f8502c82c8066080010f0f4dd08098,
  0x3342c00380801fd3175214807c3c543c00240885b1100003c803e0417b8002408054e9008bf0806408038e3002478800c080005306ddd08018064bc0001e08004fd080089f0032c50212080253d0b956081b408006f7005d48809e270854014208029690080e88014080195102deb080760610a400021eef60001c09e91d30000188054088bf9f0000c0805002a2e00010083857b0001808036033d14009808070a50084ac808a0842a850000d081f2080217d088c3480340995a0100000c8008155eb4000a085c72b0001e0801408001af08001cd01a109002208020b1024684808c5b4944009408039cd00252c800808040bd00b374800a0827d00036da162400060773580084248c1000ecd3bed8022808386db0000c882ca7c500403e2080113902979080362fb5cc00120801e010078008026080215f0e7bec801808022e108eb9480dc0801d750007a4802606338000480800ef9098a508030,
  0x802f51029a7480360800b1b0453508022a561d400062b10a0006e0c30d400060ec938000a6061bc0008828374000608003fd0fe708802e0929f4000e1de6300016677ab4002608043250054c8802a21cdfc00120c7d6000220806a3d002e8c800208035bf0008d88046080009706fdbc80860a4140001e1fd8b40034a6b42c0624020a0c000c080012508002f50369b5005a0800a67007c98801a0570940048322a9c003a69a9b0000e47a1fc0036080628d0004b8804009070803d20807d39000744802610053800240800a3d0019d0800a080b23f000fe4802408000670288fc8032080015d25a7b08048031fc000060a8f4c0016080166f138558800202869c00240f96740078ab310400700802903002bd4800208101ed001358800c054b90036626918c006a08085a300483080261073e40010,
  0xc39bc40014080055700a8a48070081685b00033c805a0801a23001128801e0808fef00075c803808006793094548016b1e0100026080796900706c8052031620001a17c85400241823b4004e080205f0c86a88028080094f00ec28801a05e51c005408000b5080024b094e5d005808000491169948002080529d0008d8806608ae0850000348004074154009056355c001a080545f00164081780801e17059310823408054710033d883984d300800ac08001d34f84e0811063db40000a08002a108006bb00c415004408005b375574c80340282b40062080184901146880484eb43800ee100824002c03c9d400120800d87004b70802808008590399c0801e071ff4005cd3a3fc002e5d59d00018039fc0001408050d500125880648c25f0003601b14400540805c75003fcc82f6080065b005c30841e0401c4000e24014800341d14b0009008000490800065040711028a,
  0x434b8004809bd8af000018800853a908003c080052f3890008004080009512b898801a080281301fff4800c0804c93011d2c80640800d7901cf2c805a0800641002f708006795a1400840802c59088734801e1dc220008a0558540072784578001408005ad08005cf002ec100160800281028e54806008007eb0371f4800e087d06500005880b2080029502dd1480a82c469c005a0800167080018d00fc31004e084ed4b0000cc829008006d3003334852803e4140012080085f0161608006081930f000094800a08006230ab600807a112204000a0800a85008778800c08031c3000720805c0d2c6800280801c2b014fb8806c08005935c7900806202038c008408003550802948030080204d0021d48012080251905fc90800a080fe4b000edc802a08005811bdb1880141b3aa0004005af60001208001cf3697d480e4c0240c02a85cfd1404ae040398008c031e5000dc6ca60800de080013310c8cc800c,
  0x77d74c001c08007612ddc7480f00806b270005ac803c4b02c4001808000b520fb74800c0e46b400a4080014b1ca464801e08000fb20dce0803c137db80004080265300cae0803252393c000c08023590050848042080ae2b0028a080300c0dc005f218d8b400a808001250151a481800d2eac01d408006b907bd2c800c08d40d1000024802a080ce510073388032080016704556c806c190c54000c0800b150018bc802402f0bc00ae0801ef70d9900802408000df2083e88036052c3c0046080158304f5c08030080009d0800529016921000208001cf04e22c80407fd9dc00200c58dc0034042654003208001bb026bf0803ca01668000c0efcc00028080152501bf908042080684d00459c800e08001a30535308030037f30009c0450c800fa080d48d00744c80e008000b308000c11ece3d026208003b32103c0806207fea40072024358040e25d18c00a808068ff00373c800a,
  0x1db9c00166430200054084912f000138802c477ce0001008010fd02ba40806218d1ec00ac1aaef40014096b8c07b02d37fc02800803a87002afc800608005ad030e7080183679200020d137e00028080025f00d050800603bde40008080151706121480181590ec000c352fcc003c026eb4001c17ea64002a081234d0048188012080065b08dc3c801401cd84001e0206e0002e08008511c431c800208097a500b6808022080125f0028bc8024080a3e5000a14803208003cb62db30801c08000b30238f8800cc105c0000e18326c00221b3a20002a01aa54009672e520004a019b4c002804226400ba01b0a800140b9960005875fe70000c043788031a022a3c03d00800e5d1c094480440b7cac00420801da700122881001e46c800b60801e2f0018448052080109302fb088056,
  0x806b95000b78804e08006fb043fb480e2081a1070002e8816208001a508003a903090d00780ba24c0014083c9b3000094806c08038a7002774802a080349d001660801c080227f012318801406ab8000400800c91024600805a0ac254000e082249b0000b0803c087f3801c21e3934000c080035b08005fb00c1ad02dc861764007603022800140e62d000be0a7c4c0036036468001e82f83c005a0801ce11c8bb8805a08026c900705c80420800a1f01824080080a60100010261db00008080149f00da0084480800cb5004050802c08019a9007258800a02b104001a0803a79001c90802e84216c006c59373c00ba0823e8b0000a8807a61a83c000a080015b3ba7e080265f6a5c000a09d740005c071278000c03c65000160800377032ff4803c7e03cc00120800b6f04fc08803008148a3000258803208e8dc00280364d4002c0800a61a204b48018,
  0x800a7f006f90807208004d5003d8c80240800679006edc800e0abc80b00000880120803103017194807e080daf50001888048087688500002880280ec0b8000e09814400725204f80060089cc8010e135b6c0256a95540001e1c4b2c00962ee6a8000606c36c0002080017b029018801608234d10000fc803e0816cc700056080ea08009f7003644805e080155f002bb0804810000df1593008042080470f000dd4819a04fe98019204975c00f08538f400e40321a40264be2934001242b9900058a243e0000c080ba2500016880b6080703300ab1c800608049e5013df0805e0288e4003c0803ed7003f24800808000b301507c800a080118d0744788072c2a0e400248eac4c00482e4694000c037464004a022f9001960c67ec009c01bc24004e0800d79032e5083903525f0009e0803a6302dbec807e0801855003cf88078,
  0xa48810007e0800c610569bc8004080005908004c102b79500120ffbb8001808028610015d880386c5228002a01d294006608009ef12c548807c0802f2901c350800c08014b7000ac880c64f90a4000c20d8ac00180a293c0060080008905ae4c800c17f49c012e04573003a20802ff9004634808804ab14008c0b26c4008e0864d0f0001f8802013f70800ee094044001e090f9000a808000e908001c10459c100260bc7c4002a080020b013420800408005cb03c67880240800293060630802c0a8cf800a60821ca700120c802a0800ed50132788030092ec8000c08002ab080074f007ce100f8a095b0003608004ff0c77b481b4080191b09b58c808a0839eb100040881580800af104eb1881200807c4900d778803a082d98b00006c8002080050307b020800a08016092a059480147d295400160b5fc8015c080217300d980803012d26001e2d1824c00ee08008cb1ae0808138,
  0x89c4cc001e0801cf300c8e880140289d000521a382c004e0800dfd0f6990803201ae6c040808038410600d4817a2b1608000608028bb03b23c804c06716400240801b3b00486c8018175b54001808295c10001ec805a04ce48024608039dd00378c80c20800eed6598d880225c9a9c002419fd94001e08047dd005250801e08272650000fc801a08b6a00048080692f00b2f0808808065ad0114c0828a071d8c000c08025f706f52c8036080082101faa881fc080023b008af0800c080009d08000ad2ed659000e080085f02180c80221408f8000cd68960002c08eb080004080015d00f840806c08001c9080028702e339000e038b34001208008050a100880160800c890bbd34806c08241310004448062023d20015c081ca21000da881960803dc900996c81820800a81047f18808a347e54005a0823f1b0004708046080011506e1e4801808016f90a110c800c5293bc017630df300180,
  0x106a9800f604dfb400220804ecd0276d8801e16fb3c00660800e8f00ee20807a08019ab000d4c8094080075121b484803235eb2001260801993001ebc804c0255e4003c17d66c001e0804c7f009df8812c53d45001ce085aad900018c8152080035b00b1d08012080990d002344800a08c4e95000018805c080010f039f80802208017cb0065c480260ec8700016080465d006a44803c137bd4002c0471ec043e07b698004208025bd000d84802a080269b0430a0808208002092f51948014080062f00fc14801c080013d00d41c80c6279bd00038080e8190007c0804ea45c1c003a082b8490006908012041d3c00060800013080003b38fa0100720801b7f00180c803c08001b1080025902a45d001e0d93f8009208003fd02c08c804e042d2800d842458800c0080028d00a3488210588a88007c080013d08001a30e92210012080064903a41c803003f60c003c0803d19000c2480061a88480012,
  0x86bc0f000028800c01ff00003c0735e8004e084c8df000154800408028ed0011c48036081544f001458845204fb3400124568f000e22cd5c400420800241014e98801a7ba8f400280801567317acc8014cb267c001e586d8000220800779060ce48008d47af4006a0803ee7001998802a04464c000c0801945019374803008023d5003714804e04b3300032082707d00031c80340518c400440d872400c408004a3019dc4832008019fd000c2c8090043a5c007e056d6803c40817aef000330800608055c9005d54800e07ee080022020b2c00240801d87000e948006080d033000390806c0800e09021f78801408e12d1000010801e0da3ec00a2485a70009a0801357016b3c807a0b8c18000ad3d40c0012181830001e08a9e47000024804a0803feb01d8c0823aa7933c01020544e8007202ad9c014e2093e801b8,
  0x82eb1100005c800403b67c00fc73496400ce043418014e0800c5b00a14c806c080030508135480780320f4001208077b900da70802c08174f7000c688024080013d0f6c708076080229d00168c82ee087648039c0835cfb0001508020080385300863080060804f6d0020bc80040828aa1000ccc802c080077300b8ac806008005d1022804803a0860341000090804208001e70d383c80564000002a34960c01209571c00b2080854f002aa880720846e8f0000cc800ec77128000cad7aa0002a0b3c7400ba0800b150301e88042080317f0014e480540396dc004c0af95c002608018ad000b7880120800c73290eb4805408046a900052c80280800449025764800e16cdf000340800c8903bad8800e080370700b5e480580d9dc4000c08027d1005394801a08310b1000230802808033ad007080801225f434001803e03404b2d36bf8006a1738ec00481a637c000609d6fbd0000188020,
  0x8008530028b88064086c39100003080360b964c000208003a1b4aa008030084629b00026080340807bc7017958806c080046396a9e0847001ad8004026c8eb40054080046301f21c801c0537fc00080826f21000cbc803a08011fb09a3c88024080023b74c1f080080e5cc0000686104400181de75400241c03240040082f1df00033c80d20805e390074e8800c63a500002c0804f49004ca8804c08291550001b0804e039c84006c0801edd002904801e05bc200036080033b06087c80ae089955f000018845289a37403b4080cad9004d848046091e00001a08001df009b6c80060fe5c0003c0a64605000008802402cb000034363858001e76d2ec0044082f2df00008c809a08002b3920160809008002590800313021a8100060802285118bfc8042080014b86c6d0808c0800161296af880284f3f080014db326000040800fa7007818803c3c8820007802d510000e,
  0x8008dd0cc81c805c082b22500005c800c08005fb5a38e4801c4f03a4002408086e90037d4808c0800de50014fc80043ae1740060199464002a08001af7f8f008140080031d32e88080d0021d200284035c98007e963cac0162283d98020a08029d700ce6c807c1196c400180800481018a4480380818a75000094802830e604002417c34c008675e938000c08003c704a6f080761a5c44000c080b8d50001a4803c08000ad0345e480080811d3500022c804c08017b3006da4802c080ce9900281c80ea21e0e0000c080139f001a788010019848000c080025f6b8ef0818c0801a4d001e1881320dd094003884673c016201bfa00556080103f027e34802a08000b5031b60819a153ecc00ee08039cd0078f0801e11fea400320800fb50ee9308012080132d0022948022304f98005008026ad048928800a08009d9004dac800c05eaf400e0028b8c0042,
  0x806d3900029080cc0800c8904e8d881d80a57f8008408208e50000c08006094c1b500000c8006080393d000b88801a1a48d4000a156c600020080570b0075a08100080065b00d92080b698ef7c00ea019ea00154080063d32d258803c0809e81000840810a04e91c00d608000e558d70082900821fbf0000a080360384a4005e0eec9800740605f000ba08003df3b36d480ee3d1280003e08004690e8c4c80180800a39018a3c8024058f0c0004491f34009ccb59bc000808039250018a48022ba8d78001208001070800191019795000c08019fd0216b4802a023dd8008608000490800653055535004008034a5009a14802017441c005404582400ca08102830001e081d6112de400a00b01e4021e2e134800de080023914531c806c914884021416f6bc006e09dae0004c09e688009008ec68000e08002a5115c3c801e0511100106,
  0xb47cac00887a262c009c01e8f4038aa05bb800680381b8000608010f300170c802aa89428001006cbb800200802527014e888022080009703b64c8026083da0300009880780800295a714d8806c063d30007643bdec000e080023300f33882820802ba9027964801832e58c008e0800c07007b4880020810a03001084807e08e1d7b000038800a08090c50012248002081fda50000a0802201b894001a080008b08000df0ab42900043475e0006c0a639800f20821fc1000f4c847a080033d128090819e080c70d002674805808000a30d689c800c0b3a0c000611d5a00050084dd17000280801c080006b080013d15c1f9000c080011500f2d08036080062320a66c801a11cdd00034080241900ce58804e0800e5702dd5c804808030cb0029c4812015f414013a8a5018002e0801a35001fa48014080c2ff00661c80700b9e8c00080803037036c04802208008cb157fb0806e08021dd01f72480d2,
  0x835d7900007080420800827082fb4800408104ed00039c80b40255b4001205af1800600875e150000a8804a1cd134002a02f090015aa61b5c002a0802f0500c438805a08053ef00cbdc816a089022f00010080a6080161301c2b4800e06f398001c0fb0a00114046c3800d4080ac27004c908066080017503df2481ba562bf000fe3d130c02160b0d6800460e376c0044080020900a49c8022028ad0007408008cb003bd88016066ec4002608002dd0bda10800408000950188e88030092699b00001882300802db500203881140800161079e80803c08016b50028d8800a080003d080068505dfb5002005ce0400040800805d4cc4c80066239a000500800133667600802801ec3001ce080063d0930fc808a8421000080b6fc0000662e0504003608004bd168ef88058cbc71800da1fac8400dc0802b4b023c1c8054080b9a1000144807e080733d004a88807a,
  0xa65484001818feec000c0800347065e3c807c021474006e076568009a0802beb0a7a84808608153e30000b88030af3c78000a080ba410034bc80200801e170010fc805808001a5091b54805a08007d3099ed0808411b2a803f229009c022e080366b00093881fe63d5bc005e080036d75da708038063880000a0800f0b00693c80180b481c001408005db059834803a08003130095a080300809df1006cc0804e0805ca700207c802a080033b03f930800c0801607015ac8800c080163d0098a0800606831c00260807a23018418805a0a7284002208039a7004e30807a7f0b2c004e0803661037ac080c408009710301c88228080b3802600801cf901f41882700800427003fc8802e08658db000174801e34557000240801709012a38804a1bef3c0096066f980190629d48000206e99c004008053b902a96c80060802fd107e79880540801d87037770803808002a10105e08108,
  0x800611080074b002a6d0014080116f002b84819008005b34be84482f60247d8000a08076b500054c8042080f2ed00378080321c54c40004128f340014080548f00078485b03aa52c0014d3f60c002456732c00640800233d2e9ac802003e80c003a1793a0002a0802047013e24801422d9bc000a08010a5026130802a08011ef03288c8008023e54001208000a708001a5041bb9009a080249b00275480c208271090004f0802e080c1c3005c048024080012508004c7022f75001205620800e00803f7d0009f8809cba90b0002a57cb3c00760803d0018802abc0000402ce38002c080092300cf20800c081ad710000c8801808004cd0102288136128c4c035c0871fc00420808f4500f9b0803a080223901da54800c0860c5900003c803c0a82dc0054081110b000f848036080010f08002930955f90006081e83500033c8062303f3800885fba280024080c9170042f080c80800ceb07ff60801e,
  0x801bef043e4c8100bdc72c0020ce782c00220d3188002c21416000a603453c0006074ce800548087a0000e080e545002f14804008018f500da1c80241c7004002488d46c00240801145020904800848c38c005208000110800083109de9003c271500008a08029ed06cf54819a08425230004b8807e7183e4034e08005bf02d0a083660800b8900ef74802204c5300038080103f27092080309c64c0004c0fdcf80054a6bc00009008050b7005760800c08000b502152880180800d3f001ae880480806d2b003a9880260806817007b2c800c08073f30008fc806608000ef138cc880420cb1399000004802e0801e8f09a18880620812407000b44801c0801d230263f4803c080008b104154804e2670a8003608006837114a4804208027af0af99880240802f510028b0804208002ab011364802c0801307026e6480280801d4101017c800e08043930009e880340800fa7059100800c0800161573858804e,
  0x80003b076f208002060cec006abbc578001402c960002e0800dc900480c8024762b7c00ae6acce0003008047a5008400804427f4e8000408002ef0067b08018080a21300024080960831cc30000cc80183fa8b4003c7cb2dc002a15e29800322e177c00b408008e12bf63c82d608014590037a0819e054d9c00be080138b004578801e026e74004408a0b0b00007c80580801d3f014ba480260de158002808b1e030000188002080101f00bc8480120800a8501303080400d3350009608029c300489c801202076000720800c91005a24804e055560009613e834001a30000020800043bbcf49405e0429e4003020edc400c60801f990043c880ea08075b9004dc48014082a0f700070c80420800a311378b880664d98c4003c08018070374ec828e0a166803522135dc004a0910c000ae1e0404005819e45c002608002b31adf288036,
  0x801d7d004b0c801802739c004216fea8008a02c4cc00141183b4029408197690003f481860290480330023c48021c080033d065bf0800c083d7050000c88004033390007e110f1c0032084fe230000508004154f68001a07844c001c0802be7000534801e08000d30b1060801e08005c973a5d4800c4cc50c003608005570a8f60801a08645c000a080011908001b10417a90014080f58d000370808e08024af001e84800c08004a301644c8030406f4400f02bcb84004e08009f7002760808c080346d000c08805a06f7ac0022021ab0001a08046e500134c800a08021970107e8800808010a50031a8802e080017b01722c8006749eb0003c0bd49800841d4450013e0385a400f808016e101aad481740a2cf21000014800c0800305009c8c802869ff0c00660800db700c8b88092080006147282c817a083b33300011082ee0e572400a2026b100118,
  0xa091c00dc08000b3a78b0c804a0827d250000e08066081b9650011e4801c0306cc000e421100004c080118d286e188024ac932000a408bdf6b000038807c038b20001a1fe614002e020130000e91c324000c0800dc72ed09c80d2062d6800480e352802260802db3000b1c8032086914b00005880300800517004bc8800a080003d0866dc806208004431435008010081363f00072081d60ecf84001c080127301767c852477818c00165b5108001e0802e390012fc800c0658d4003008002690800295019dad004a080085905144080722c7a94003c080f551001bf48004083c8d5000684806c6d8e04004e372b2800aa035be40028083d3af00024c800c01cb2400143f9c740028080015d080038b02ac9d008a08000294e88e08006124c44004e06c3d8003808009ad7dc0c88006080082906de1c804c08024790008ac80120800397007ec080380800e6b20da908082,
  0x2d21c000c0803b2101aa24802414e9ec0014080154301aa148010036834009e2f2360000a0812667003b7c80a837b8c4003c14544c000e2e10380126d87394000c0800d2b003b9c809a080005302d090801408005990028588012089d4f500002c805a080a42700b990801601ead40008080166922d54c80a63c1308002008025310025a8800c080178d286a30808808033830095a0810ab881b402ce0213f00230166e5000c6080384b006fa481a82009c40062080015d0181908010079cb0007257990c018816ef5c001216e2f8000a35d2f4001a08040b10003b08010918f30003008001a501a25080060518ac007e09d3fd10000188006080028711e0a4800808b1ad30000948054080067901100c80480843a0f0000c4807208017e10d2d10800c08051f5016a0880b4083c923000050808e6135fc01560802c0f001488828808020b90612788296,
  0x366b1000540800455013ed88062080496d00463c80280801247005514803e3105c80016080332500f2ac800e0cc55000fa080047f018d14800237863800760823603000a4482fa08008ef048eb8801e0446c4000e08002dd0056c080360800f9551f15480100efbec00420534300026082be7300007c80240cac1c016804baac01960804db30027608372078084007a080d65d0003f88006992794001c38f0ac00240800985017dfc800e7794a0003c1bb7980060081dce10000f88090080101f003328801e053f4400100800d8d0433bc804e9668d00014b93218004e081f34b0003d480360800397004ae080300a2ac0003408002230e9aa88014252250004e080b5df000e5480c60809739000488803c080006d05a230803608063eb02534c802204b12000420818e7d0005f48054083600d00006c8042aee7300314082ae05000068846008005e71ffe188102,
  0x867b8b0000fc80060801cb702abe8802a08046b102150480121330800018237750005a080268f0715a4807409a7cef00001480120804be50404f08040083655d0003f0808460076800300292f8008402c9a0001ea6af6401340800b4706abf481c01e21fc004a08011630017f881c623d03c009c61af34013e081f2c10000a880027b829c001c080028700f8f480f608007d304f980800289bd2c00827a9bf800480800a9f002fb880d40807b3b00094080365815b4007e1a8bf8001007d3e8004a08018df001cb48012097600006605753c00242942bc009008017f30061848004092e4403360800a57001e78803c08001512ab1608062a715bc005e7177e00026080236b007634801e08022ed0014c880840196d001cc080004f06016882300329f80006d596f4003c575aec000c2b116400586c3e1c010e,
  0xd1ac48003611379c0020052594001608043c7011f708014055658000c0800a390073d0800aa3c4340060084b58d0002948032080092b0085e8803608004a9c9d3f4802208092570001c8802008015250aa488800a048c9c000e08056ff00171880060801da5028c1c8052080017502ff28801a0c2c9c010828efbc001208012410652c08076080009702190c8024080037100d98c801e322230008a110d0c001a2674e8005a4ef9c40048052e04000a0b883000509cf6d000120c154c007e080c09b0002b080469cb25c00440d6f84013e0d76e0010e080a8c1003dcc839c2d76b401da2f01f800160800b1503375c805a08053ff02203880360d98e4007408000bf080058103a46d00480808c9900225480a80f8534005808012d109318c80ec0809c010030dc804c1594740026179a6800160801ea105ccc480362436c0001e,
  0x22bdf8012e098344002208d678000c080245f02481080262e19d400060801471002df8808a08006bb01849c805242b46000f00800eb106e940800e080258d001c1c800c0f373c00280802803001fa4801e180000b254b808002021e2c003008017c90054748004097f16b00000c80120800db7002610806208006170f4e5c823208091850047e8831408000e903f16083f408de7c70000188002029ef4003c08009fd5edaf4801e0807c07003a00804007e480000c13ed680008304a98003408003472afd50802a0804bdd018d5c8038080d493007d74800408011ef28e78c80300801e3d01200c80a2a5858000380fe9b000dca9f60800200952ed3000028803087c8f80024178cd000360800a2100169c8010080005308001070c1e0d006866863c001608001b738d948802c6d28300012080044500a7fc8118083356b00026480b60fb41007420800649037d4c801a7a05d80268,
  0x8001e700ade8801810c038005408006d3293460804a080023311c99c8042080a0f30008a880223ed0cc003c0cb6f400240ba6540048031ac4002c0800ce500173c82b601f230000c08000ad080013301f6f90030c3dfc8002c0800cc7412420803008215210002808172080277f0c932483fe9c8b600060961d20002202d7ec0096025050002a04b714007408059e90008d480041fda6c001408aca77000034802458afd4002a0807f1900c368803408051a7002700809e180b24003a08003cb007ad0808a08009eb0c2f3480ba080023b01cd5881ee0800989001dfc805a1cce280016080032b3b667c805008016ed03805480b20a92d80006040134029a080149f001338801e080044f0ecb448002177b08001e66305c0024080085f005b24802a0313300030080316d01bd308018080812f001ee080460a2dc9f00000c801403dcb403b208039410014888090,
  0x5a14c000b20800065060b94803008029d5000cb4800c15f1bc000e547bc8006a4b198c003208043b5032a508046080040901aff4800c0c8bec0012058cc800120802fcf001efc8002086044f0000a0800a08001250338c4800c0803a6d01f26c802608063e90006b8800a0444e40036c31b180014080016f0b2d80804c080120d00160880780a01b8001e2323140008080082100ecd4809a0800097080017b06802900240803c5b002b508018083590f0003008042080072700776480060812323000c90803850d20000520955a4006208003970b0158804808006b9002a98806a0804e9102abf480540806b5900393c810e057810002a14a0fc02cc08019db000b54810818a6240330581434011a160ba0001201f0cc00225b117800620432ac009404d10c00b6d144600024080088301a278801814fcd800161376c40036080002f0800137052291000c,
  0x2cc88007e02265c001e08001853182d08042d8561c002a080258d0016c8800645ba24008c0ac03c03c00c0f34036c27f874007c081665500014480020801433000e60809601f34c000a08004cf0032a0802a632064001ed85df000061507a4002a08000ad1281308048b557e0000c0800dd54f52288036080094f0037a4800208019810384c8801e08008e901156c80d008039af0284f480862983f00016dc0c5c00128e1a600084cce898006e080033b2bb3dc80760804d2f0009f080422024f4000c0787bc000c0457440060080749b00090c80020800047080013906ebb9002808000b508000c501ace900d408017cb194660804e054e840016ade0c800de080b87500afd480122aa728004e17dedc0026212ab0007c5aa24800501c8c38004c0800a13003ea086442401e802820800fd1001094807e054308000c,
  0x8002dd01473c8056080624b000760801c73270800560806ceb00601c80040808e7f0002c48032099fc390000108454081040b0007f8802a08005110867b4800808013570099ac800c0820c21000124800c083c8e100004c805803ee5c00840800449009144801a08001610f4c18801c0877f6b00009080020800eef00cf1c80d00800709003054800c0830b9f00029480a4b2aa14008231525804a60800b3f0031648012080d98b0065a8801202263c003c08004636dbd848004081dca50005ac80180815f9100024c80180800125017364804e8d628800300802077016d58805a021bdc002abd24f000020be93c0006041c20001e45f46c0054080132d0071b4810e08740a10000208120080065b0e9f2080400800d87023b208152853ccc01f60805b2500153080ec08000ad08002f501a069003c08215f30001408094080003d0519488002080de3b00024481da0637a000180800c25007130800601e20c0040080a0fd0005ac801e,
  0x8371f5000060802608019ed07e89c80040800b6546fd7c806003f0fc006e0234b00022048da4000e03d3700034180000708000892e21390018081bb83001e1880ea03dc74006008006475ba4cc806e064a48008a0700fc0064080974300090c800c0869c6100005480386ef654000c01faec003a1849f800480801eef019a888008081a465000cf8805e0800f25000f9c804e0908a000268058f400040879b1d000054800608002516156c080080802e570005b08172024c3c00e001d47c001608000a30bb320800e0800e35017a1c80100488f400561f970800401993980060080007f02b8188014080244d03679080167b92ac0042080164f004020807a080161903dbbc804608005cb0122a0825a1686ec0354c315640060080006d20f83c8016057df8001208019312374a480482a1884003c2c994c004208051cb0004c8802c0c0f7000e2,
  0x1551e000064fc75c00cc0803a63010bf4802ec8262000144d609800400ed4f80014021590005808000e5ca362080320809fc10015c485a64374100034d8c7c800140800257015220801808006d9079330800a0808d9b00027c8006080044f013830800ccbab280060081ecb30005e8806612087c007a0808e63000268802e0802221004aac800c01bd8c0018080620900261c807e028578002a08002dd004eb48008080048b00689c8078080008b02371c80d208000950717a080460f21840036080102500ff18810472aa2000780805a8500077080541dc18800040806a070222c08140080023bb864c080c60800bcf06d2f4807c08062830172a4804e0838e1b000120800201e0f400400811d53003e7c80422803c80060084facf00034880bc2e68e005fa0809bc500e75c806a080a12f0088f8804208030bf080124800c08005cf4afacc8038080210d0be7ec805a065c08007c,
  0x351ec0012bc4ed800360829acd0007cc803005a2bc0022080134500c4f88050505628003008036af012d4880060acdcc002e080005316998080e00821ad5000c40811e38754c01aa0824b870000f081a4563cb801800e848801f246a9040084081cbfd000324801a1daf3800a808009070038c8813c01da0000300418e0006017d1e000060801f7b0013d480140807973000be480600800a7b016e0480129ccaa8001e4cd8dc0018080072700649c804e0802cb70853408012082033b0005fc8090073774001208057a10002a880a00498180156080013d080038b042ef503360a6500000e11c6bc0084080092300b02c803a1427b8000c08000ef051450800e08029c30008b480303cfbec001208002653f04d080480804f2501c5a0809c4c578801da08073e500df24802e09c839d00001880a2080215b000b7c806c080738500071480aa08016970044d88024,
  0x80028113efa8800e1337cc0004080cedd00048c80440a8a34000c080188f00739c801e0481d8001e080031d006164806aa53078002a08120f50005dc80120800a630baba0804801bb7000080801b65019400800c02640800c6081d55d00011c801e0801d710033a08028080059900a59080480800047080004f0bcac1011c080667d000238812c093be5d0000108018080041b04ca8081800ee58000300802a5f01b3a0800a080007f0800083173b45004adac1c8005e0800ab5c3a40480060e409000b0034a30037008000d301167082dc080a757000198801e080793900c8c48026b524d0000c16fbc8005a080275f0b383480480c1e8c00fa080008b02af6080a87badd000380800cb3003ce080284b5d90009c081428b002b388026c116d40052084528d000048803608011270011dc80064437900008080551b020960801008010a515c900802c0800af30d0978805a02111c005a0800827001fc08012,
  0x177bc8007e564adc001c08353dd00036c80425937c0001aa5292c002a06b818000a08ab0400202572c4002e08001cd080067f013e49003e0421ac004c1461cc000cb09ba400a8080259f0058148002080443f00aac8807608014e3009bf480fc08009050057e480ae0430c8001408001eb1422e0801e032a1c00fa0801e9500123080c60e05d402f41d71d4020c1757fc005a0800449005e30809c08105e300033880e8080c5db00016880680d2d7800062ff60c001e080009508000bfcf8d71003c48f9b8001605151c0026080064d006860802a080187d02971c80120c8708003a08199450020348060728964009e9d0ee800420801acf088bc48006272be8006008038e30114b8805e028ddc0018080033d26d9fc806654cbd0000e247ec4000a08003974ee88081a4080ad450006a881080800e755ae65881a00227780460,
  0x4217b4009608597af000070801e080611b00692c802ec1483800780800d87002178809c08308c30007b080c808000e5080018d04780102a60804a5d00770c809cc4510c05dc15568c004023073c005a5724300002080051b00764c8010a2f24c004adb26c800400812e39000cd880020801a69016db480404842b40036080267b053898800e0808c8100cb9c80520800287013458805a08049d3000c0c80740457f40034080061f002a9c80260655b8004608005090034bc80300800cfb00552c803e0800bdd0106d0812a669cb4001808004c701b72c802008002cf037aa48082025cf8006022765800aa08285c01ba0ead20021822013002be07e0a4001c0801091243e7c803e08004bd038cc080182a917000960808d2300421c804e08006d30321e8804607602c005c08008dd011d7c803a0800b5d00279080c0080025900963080122efaac005a080052f0056e88020,
  0x8001990800223099c49002008005cf5cfd28800a080f21b002c4c800c14fcac00200800bcf00194c80820899905000018804e08007cf089034807e080001308000e9266401042e083024005e0800eb7002f28804276143c00cc0801d87000cfc80120831013000078800e080006b914bac802e0802b55054e70802c2e2008006a080041900b70c803e08003370283a8806033aa480072082b1230006ec808208012411fe7e0803c0805c090003188032081403300195480300801feb000d8480340c879c00bc0807a5700efec80820ee5c000c20800e2700223c8010080a31f009114804a0807771019d18821c047650041e08016250481bc8140081fdf30000ec802e0814ad9000138809205779c00300cb2e4020208001d3017df080127c5894001e08002ef00da70801808000531e55e08026681c04000c08008f90128d4801c080d9570007ec801408008a50020a4801202735800540800da3006010801c08021e900571880661a808c0008,
  0x80001f098be080a40803095001ef8801608025cd052314801e043170001208079d901128c80381f0abc003a01c0f8005c729b500054080167515eee8807e08622400880800151013d1c809e084e67700008080360801565001654800603401800546543e0006c0801e3d0ac918800495ec80005008154ab00106080040800aed614a48811010ce08002808001675cc8f88062080303b00c614808e2d7f0800500304a8007c08046a900ab308056080460100ef9c81801e6a6400600800b5104b94c84d20803c01011be0800e0328c400340800e7105c2ec802a01c578003808016f90018b8800408001a5080026901131100480800371020a00800e5532a4007e59dfc8006001d3f8004e08053db00070c8016080047f0800503006721010e24d1dc000208016930110c080242e2c88006a0757d4004202efe0001208fbc7b00005481227c2c6802f4080083f062b708004,
  0x6f85a4006262b6f00004443058001e080169304adcc801a08210b30011a88090080b81900033880306f4ef800300802d71001a188070057c18000615b754003c08000530405fc801a08a3d5300002080940801b4f000af880249d9b9004200800c9508c9d081e60800e0901451482424b45e0003c08010730011c88066351e0c001e071a20000c08090df009b1880820800a210531b480aa08053230042b0801611cea400300498b400121be040002c98c368002408267c50000a080660de22c00a20802cdb001210809408214b50000d8806208002d70d45e4810c080061f07cbfc811c65a994002808018e503e43c80f2237e60002208007c3a48104802a08000e9542388800c0802f830008d080d40800509023518807c086265d00021084921bd6ec006808027a7000e2c80302bc9c40028080006109d314805a124f08002608055b10013ac801812518c008e,
  0x3e4c0c005401fca4004208183a90010688068080017500fc688054655a80065808001af080032902a51101040800edb05d9c8800a79c2fc0048080abc10001ec80083b92fc000a080025103000080560804b0d003d1c802808011e70091a4800c78e9ac009808007c98731fc800c081b2170000ac803a080201d0f1290800c05560801440802eb7049ef080321764dc002808005f3005004805c06412c005420bba40030080b2c7000c64801c0eb26c005cb2b78400289cb07c0008146d4c0096080096b1a9320801e3b76940040080636d00b7b4803224d480002831a610005608016bd11b19c80221481400206082499500048482a01e1d540042089a63d00005080401f0350002c028448003c0800851008c608066069f8c0016cba4c800260806e930045748052451728002a384ad4001265ed4000242716080072,
  0x80013d0caa6c80ee0514b001920800761007ecc82480dc84400760ee59004ac080e1250017a8805210e474001208004cd006b10802006f770001608008f54df8ec802a0803a79000510806808005ab6a2e6080820800a3904e324807a08001c108001cd0d4dc9001e0826cbd000eec804006e19c003202d448001e0800d690a0e44803612f22000220a23ad100000c806608009ad1b2490803c13fa28003026e90800080813333000118803602479c002441b25c004e01e5d80046080134f00786c80020803aeb002e18805e4ae53c00c608006d31149c0829403f8e80146080159700397c824608002953fd900821608c0dd900002c812008079b70004ac801208002e706b53080822e9b5400183fbab4005a08002a5024ac88006080003b0a6eb4800208016db165a48802e0295740050096be2d00001c802808015d700d74c80320804d8302ffc88042080019901bdfc800408000fb05bbcc800c,
  0x808f6500934c818c0b04a4006a08000df038ec881b839dc58002208020c30385ec80188b29cc003c5cb74c00420800bcf2f1a0880440800371004dc0801207a65c00180800e8f00ea8c805a0803a13003bc880041733d000420800b030291b4802417af0c00120f51c0004204fa0400180821bc500110480680808a770101ec83d208003d70915c8834204a594008a5d2f80029208008590105cc80120cc918003e0f742c001e080075702cd8080044b5748003037acb80008080ca07000898800a20cb14001408001fd0161fc8016080040f02dc608012020a6c000c055b9c0026089f45d00002880360800e5d2a64dc800a03d3f80014084e929000250804e0800ffd0189ec806a0800dcd0ba60080180c86d0016e080317f0330fc800e083ed5b0005d8803a0e31fc001e0800bc3046938801807561800380885087000028801c08723b90000908002,
  0x8003ad06defc80325459c0002208018ad15fe1c803608000ef024a5080202eccf00046089814004a086a28f000110804208000a703b18c8030029d140016080003d08006c5045ba100a42906c8001c3413a00038d145b00034080f47500025880da08057e500119c816002f544020a09804002b40f068801b6024cbc00a2086a5610001e880d60812fa3002124806008020ff0009fc80082ac73c00340810c8d00050480380801d090032b4805212df500020038d500054020e48009c62cc9000240804be901b00880460800011263d9c800c080094d10740c804e03af98001811a1680132080011910d93480c808059f300cc74804008004c70133d480084b1a840082080125f01a73080240364f801500804e4f0007688300671208007e0515c400020e6668005a02803c009a030780001808069df0038d0810403a568005a,
  0x1a1164014808009a951912c818e030e6002340aca6d300000883cc08004fd0800503003a61000608ecc5d0000648028263784001203bbe00078035670000c01d358001e05e3bc003c3e295c000c0801391052be480080800ae510534c8016080188f02007080061a3f1c002a08023e30c8cd080628278e4004c08072c70007a48054080027700a92c8020080127d01cc64811830f00c00a2169cc8002a029d0c001e0377b80038031178007208004e1255f8c803002771c000a39afe000242185c8007208002a10215c48060207864003c105384007a08026d502e4788018080329f000f68800a0817ea90000e480cc0800287759f0c81640800fef0d7e04812608003ad582458859216b6e400c6080089b004ea8803c167d9000021337a40022b55b88001408da4bb00004080220800e9b001c74801a0596d800363e893c001c,
  0x5a7744011e080187f23647880800b32480072cd672c021c080092b0024ec8058082a4550001a4800e059b70001c1fe9a80020165fb80030080067989cb48800a080010f01104c80060e506800140805b0f01da70804601976400723c5c40002434b528005a03d7dc01680801e89062ae4815803191c00883784d403b629c9c8002a080010f0800175062aad0028507864003608014e720fd48801408005d10070f080cc0805a0d0078f880a6095f340236029a40004008018e5002640803008120e9000de08030080001d08000c70e2e010008051610001808003e50e2840800c0af8c80024072a6000960800e35070abc80340800175024384802a6ec5c8005608c925f00008c80b8028a340018061aac00060800095283920805408fa115000018804808008dd008a48800c080035b02e89080b00804783000790800608031c300176c8076080045500376881d6,
  0x82c85c0004040194002a0807aa500ace080c2080648d0017bc80062ac8900094080201b000888801e026d9c001a59d72800ca8aa23c0014080762d00c04481620ddb8804e00b68abf00000880161e555c004e08001191501b0805c01a198004c08004c70929a0801203468c000211a9680046080008909cd748014c380d4022e0448480154065880002406211800420a46dc00180e988c001a08005091147708028b9820000087d0ad0002a0d465c001c08012370266f4802a0800f67017f70804e01e804005c5bdb6405701160bc00a215c2d8003a4df19c0066080181d03655880060855df500012c803001ca04007a332a9800460815c40002036c8800280922e8700004880d80806f9b00be68802a08820c003208000a301da108022080089b034c2c80d2098282d00001880aa,
  0xe1a90000c14cee8000a080042d00decc80a808006f105bd04804208074b1013770802a04842c002c2d7b6400040803bc300a23c800c17f9940048086e7f50000248008080a7c900169480c608001e708005e7012b490010463de800440800f5b003970805808008210cf1208120080041b03b460816208040430195e4809802d72400a008e112d000024844608025e1032f2080e83fce1000448fd548002408046330011008006080041b3c4bdc80c60dd7f8000c080358f0010908022d21bb4003208098510008d880540800943584e0080100800fb506f12080380819345000f50800c86a328002a0568b4003a0835a8b0003f08002080249b0066a4801c060384008025af440102019db00112080033b00b1b4800206f6e800f60801d8700517c8022034308004e816a74003e08012001c60873ba10000248024080052f08e2548024a21854002a0ab330001a,
  0x812ac1003288802608001756008ec8084283f24003c080286103202c80340822e3700105c80cc0800463012f2481e20800305050ac8843204607c01c208059ff0072a0804cb77578002a01ddcc0006080e7610003a8802c933950001c08000e303bad8810e0804e0b000384801e080013d0666c0803208000ef03091c800c1d15fc001e425e88001008004818cbf988020093d780066024e440064080017b5ed91c8048080570700078c81760304b800d8080179f002ae8801c55aa30000c1a55a8003c080020b57d5608006084387100030c8050019e4c010685684802f60805cf901e79480ca0803a1500f2e8835008004250046788028081b00b0001688020229c180012075f94001c0813f1900086480660800373297390800238cf6c00120803c0102e65880281976e8001e0808c99000384801208001251e0b58802c08054c5008060801c2efba8002008015bb047de8803c,
  0x4138800c2080ba6100027480120803b1b004d808066087cdf500014c802ac07ea0001008016cf22efc08008484cd0000408028df000a388014080050b01cf00804608304c70004bc806ed3fe58006009fd4800642406f0001a196eec007623ed100048080e2d9003360812c0801ad700103881980aca2800200801a110104d8805a13d17c005864a16c00200dd12c0088082aa570004ec807a29cb900034080028303e65881500801e4f000d988528802758004a0800095d6655c801208002b308003350144e1001e0801d69004084800c19b1340006118280000a204d74000e291790004208008ef00295480660803ec5008b00802e080050302777480540414840038080156500551c8010cbfc4c00060ec5e00014087d2ab0000c8808208005f304dd3c804a0c84a0006c080127d1618a880880330d800562fd8e4001e0800b5708c930801c,
  0x4cd24800c07c5268003c080443b00299080285c0940004a4ea8bc00123c1c58000606b5b4006009a30c00f0080017fabe08480d60440d003b615613c026412f55c007210c898000408006c500d410801a080013d080035f04f5bd001e081bc9b001660806408036370822d8805a0fd98c00920cd7800028b65710006808018b90009e0801208ec1c00101b369c008410e384008a0801f910baf0080361a8fbc002a080004308003c70732c1001a0c351400643d460400180819edf00123c804204e930004e1f0f7400980800f4f00ea7480d028812c0032080457d0458c080a23429d400fa0803341022e48803c080f19300069085a8080d1690004c0802201a0dc00240803e770090cc803e0952b800360a4b4c007608262d3000720802053c12000060217dc001c28c77c000c08003f1c14a6c804e,
  0xaa4c7400060800bc328b220801603558c00420800047b375708060080038f008fd080120a6344001e4ffad0006e043cdc0012080015d08001cf0183d1001c1bea48000608008f9005214805408038b7003fb4804a080163900c59080e23ba8f40092080094f06021880300800f3100338880460801a3f1e9abc8008081aaf700026c800a08000710494588012060fe4000208082c700b1d0803a01bb4c000c080015b00acbc801262f580000c07f5a8002a1018ec0012093f300300061d7003d8080e34d0009c0813e01b42c0138080035fb7f30c80060a6848003e080008308001c9076305000c08055630064348042081d49b000d10801e0805a29012c04801e01e3f8000c08000c108001af02a621003c0802c6906b19880160802ecd00249c802008007f7002e84807c18000073ddebc80422e47c0001408c469f000058801c08005990788a08078022e90003208015111a5fc4802a080156b04fec88018,
  0xc9202000ae019d74008a26959000485728600006080b01b00051480360801181003cb8805403974005b80803f6700a450827629c08c003a086ae950000f0803c08000610556688054045090004e08024d700903c80061fe2b8001eb0ed04002a6bcad8001eb51904006e0800b510020808078890170007807526000580837e41000090802015a4f0003607960c001c085f2c001e08066eb018db0800c0802b31006948801208005ab08dad4801a0806e89009760800a166e3c001808042cb00876c8008080337f000dac80467ef18001340842e1500003884b691db0400d208098870012b8807c01a5500066080150501ec6c8002040540002e080d415001254800608a44130000188024080005302da50809005637000c66e1d2c000c1e879c006c06405c00aa2fa1a002761536340030093e4ed0000148054,
  0x99942100001081367bd83c012e183ea8003a08000a710034480f0080b61b0005c480242d26f4006839c83c001008001f701d76c80140807901004c94803c0800e9b0d0d14801e080325901fa60800c0800a2104d0a880341259a0001e03657c001208000c101e3c080120804d0f001bfc81b0081f66d0000b480802225e400a008000611c964480f0080592100270c80c008008c3127b54814a080199900b1a880085b71b803160801ce1054fe4801a080368b00546880e40997941000010801294eb5c00b8db1a1c0032022978010e0823d9b0004ac802429da9c009a081ab4f0000c0804208003ad02d38480029177f8000c080243d042e20802804afd0000805dc4000d208028030058648024080060d0216f4802a721780000a0800fad2a095480a40a631c0024832cdc003a080ed1f00022880c8a59d18002e28211400180806ac90012e480667fb4800050,
  0x80101f01fd18802a049d3c0090a26a5403d808100a5000754803a08001c96342f0801208d8fd90000248018080ac57008904808a080e375006c48800211ccb400462fd8b8006c08005e7004380806e024d4c002a53353000f008000e30800101041031001c0803d75000618800c18e7600030080055d01c5c0802a03f45c0020080064904363c804c08000df72593480e6080082109deb8817a54394400a00205d401684b4dc4008c5d7bbc00520802f0b00124880b40800fe9035ca0842608022310b8a1c80060800e59002358801a0f5494001c08017e906f1d480848a4b6c000e7f2818008205a174003808012df009eb48036080040901d008800c0801ad70229c0804808008cb0203b0800c09f958007808008c30036688094080071f219c00804805f3d0003c07d268006e234464023a0691a800a00875c6d00004881640d5ca001740801e1700f78880b4,
  0x80275508c6ac801ac7a5880012bc28640016075af80014080134501a900809002dee000240576e800040f12f0004208000c78ca38480020a004800340801543050ee0800e0800dc900655c811a080010d049250800a0800c8921ca8c80129a6e7800060c4aac0030025d1c003e33917000220f3fcc002a0800d5506da88805c3fc2e000a87f9db00244080c94100142880da0800095292b8c805208032b300a050807a1304e400240802afb00bb6480a208437f300023080221089b400a86e1714034e08004070f5d00805608bb14500001c801c082177500063c806e028fc0006601bfa400400854cc1000234803c0fcccc00ec0800761003904802e0839329000078807a13030c00c6080c757004da8802a050cb40058080040f08004b10040ed027e09c386b00000880a2080058f0143fc801603eb6800f808006530036888040081a53d0001988080,
  0x8005d10bfcb080060800c0b219de480340800e351326e4800832c5cc00a008176ad0025ec80a405893c000a0d66b0001e080a8c7001944805608058df0118e880541ae540002e072e04003803835c002408001d303b0748012080166f0695d8801e51752c00040805b01000bc4806208007db0172008046080cf070007bc804a0800b990077e08058023e5001f208006df004fec81520807c310003b8848c080dcbd000350806608000ef063a5480060203c8005a0523dc00360977d8005e1f527c003c01b83400660810f07000ac88026837514001008098150078e4804e094bfd90000308006c36a14000208037f301a6808058080003d213e10804208003cb3963e480244748ac0080c9ad3c002808002232ccafc801a08088fd00328080100806283000d20800c08000351d5638802a080064d0058a480e4082a71b00006c8168070d7c062c18bb8400100410f4009c,
  0x366a0008e1aed0400120c5ee0003008372a90000c0805a08001d302da2c80920802f11049c18804008a7573000018805608005ad21d4e4802208029a100c4988024035c1000ae082bcd3000174816205f010004802fa00002c380288000c0800bf500127080181587a000e2080011501fcd48012080006d17bd2880a2081da170001a4807a0915400382081a2c9001cd4831808000ef1b41ac80080b6e5400040a4e1400420802773002df080e049be9000423127340012395578001e081d02300019c800a123828000c080008b094f2080266b7e44005401bba4004e0807a59003f70801822ac60001821283000340d1178000805e9d800b815a2d800060802b4b00651c805647ef7000d6b71eb4004a306910044802c34001ec08015d700acf880e40805f3b00e82080660800b511541f480a4cb689c004e,
  0xa5ae24002a543ab0048e4c7cd400829c25b0004808010850f9d80801408028610024b8801801e17800d20802851001084800a0607b0000e080051b0041d4800608039290012f880121a0294000c14129c002803c93c0042020f58000c0806d2501b960809c076968008612d72c03a00800cb957696c80087933dc0034049b9c007a058bd001c20802f8300160c806008006f720bfdc8072786c6800241006c0002a080332f02033c81080835b7300064c806408000bf0159e480240802d710256d48036087b8e30000608060080002b08000fba71a21003c0facf80156094b0c007806fe9400148f73040030080094f41af64801c080058101ef0c8002182b58006c874250059a0b8f64013e3b9fc00040400a40003008003e52bf0e0801e5c5a64001e03f258001a08002a5080038b00f5fd000a0802911092fa08020,
  0x80811d0006f0807808bdc9d000060806e048944004e08056b1006ba880cc080139f0079f08028080419300e28080060eea34000885265c000608020e30013b8803608000c102f76480880eddbc003c09ff0c004a080385f000a708336080a7950002bc849008002d7d8d824801a0806053000fd0808a023f5c001e06584000100800b51154260800c0800107080015118751900541a24a000240403f8002a08045ad000714800c0808a4100c8f4800e0800ae708e2d0801ea5e5dc011208013f3352cb08020060cb0018001f2d000d2ca08bc01bc2cd8e400580813cb50023dc8036080006d08000e50438d9001208018eb00096c80420618900020080637d000550803a08011c500b1cc80242c73b4001808003130e949c801e1a39580060276af8000e04351400ae0810a330001d0824a080071f4d238c80e6080116904ced080061b5dec004c0800eb1020c4c808c08074dd0004c48028,
  0x5967cc00422bae98001e0615fc01100828ecb00088482ce0800067080010f925561006e020a04044408002cf080042d0172dd000c020fd400160564d8000608000df0800107024b1d004a080069d20a248801e0d3bd400dc7aae340012080191b00a68080441b456800b8068898002408004b103d2c0802008001bb056300800c02e35800401c927800a20d8dec006208012b30f7060808808004c795ba70801e0fb19c0030126b34000c1b474c004424b59c002e1df898014408032630592508042110934002a03d7e8002c080b91d001a00804c9abca8000e080f9fd00351480060801c4f00424080900805921000ce080882cbd7000620800905819e0c810008029a70037bc83d40825f6d00009480d60800e3506ade881ce0b106c00900fabfc001ead7600001a2b0e4400300806dcd005c9c8016080003d0da34080f0082b6f90001e08048,
  0x81b11f000fb48032080204715ffb8805201d10c001e080033534405880420effdc04b61000c8017c0803a6d0054e080e249c3d400023b4c080006ad7874004046050c004e080528100d110803208005cb053e1c805e76adf000e0044350004208043a500034c80f0103054002e085cddf0000f080020823d830003f480280e997c0014092e69b00003480c608104bd002dc8800c0ad150001208001df07ee8c805208848800302b9b48002c08001cd0273b08004c412c8005cbd3c10012c1e2a58009408a82e700003080b61b49dc01ba080031321c1b0818608064c10002dc82c61b85580006080a3210001c4801e0801b6b002ed08084080026908002bd016af9000c635f30014208592af0001d4801808011a100449480200f15f4001e0800c9100e4208066020f2c001c0f67d40014080035b00a85c80280805fbd0128f4802a087d44d000150805a,
  0x352e48002a0803aa5001c5c803650aaf8004e080002f053d24805a09032010000488006080a04f0008f4809c0be4f400080a9e94002a04cb4000360800a7507ce7c80420803a67003d70801c220068002015f898008808016c30091c880080801bd700a6788046084b4270000548050bb1c54001011c24400e608009fd001ca080fac510240212080015d03bbb880ee08037df02e5e4805008021d7000c4c80487e8edc00042f97e4001a08013df001340803a2c65a40066080028d15ee808042070cec0350080127d3faa6c81c2561ea8011a080033b00a1548030041e540004081984f0020ac80622564a800540807ebb014e70803a081f03d00180c801e033060002a08038650006e480060843eaf0003c0802a0805ea500bf348098c8cc4400a80f307c00e808006a300672c8062080a03f0001d8802408025d900f2b0800a0429fc0066271f5000d2,
  0x699180012080040900c7148026080aa81000488802244a81c002c9639340034031704000e0800b65075f8880040800af363fe4080660801d7d14e86c801806333c00f60801c730065b8807a0db304017e0802eb10498a88012081682b001efc8008081397b0003ac802808001af646a7c801208004a97938c0800c0800a39060f18800e09377d700002c806a18a998025a0ff8a4033a0f1a10016408032b3004dd8807608002a1010e54806e0afb80001202326c001642d7100012080ff6500074480020800955009d18800a0805afb0279e480621cb9700004080793900847880065aa1f400362aa3b00008118de0000605bdbc00c07b97c4004608011a50327a8801408002d707d3208030080006d080020906e901000c3e26780492075a1c007008127610000e48020080316d002744803c080160f15a474824c24094401e60800fb3075cf8800a0d03bc001e,
  0x8566940004080c6a10024e4801a08ed5590000108018083966d0000e08006053a2c0066118a780034080072717dba080740800e71181858812c03e1a002f2046134019a080025160d348801ecf46c4006a1ce9d8000e97e55400300801d5d07777c8004081e6d9000264803c08007db002124804438dcec0010b1f1ec02b4097e8c001293e5580046081d8730014c4807808000fb08001af00fbdd007a0b4898003408089230045f080242607a8001e08052db000354803e08014cb00bbd080040849b4d00004880f0099ef5300001880300844df10000d880f8586e98000c0c61a00070080024b08004ff0159c10014080341301d46880300809725000b48802eca89b4005c080151700931c805e6184c801220801127003644807e02ab4801023c5e3c00caaffd7002f6080427d0011cc829a0efb90013e08006d94f042c801013376400360400c80048,
  0x2c2b4001e5091f80016bff25c0036571ad0001e0806cfd0002f4804a5c2fc0000c059858002a082aaab000124806c08133e700292c8058085d18700006c8254763bec00120800b3f034480815c1578b802ac022550001008206030000f0803609ad44b00000c802607d908004208014450c8a2c80600800223122b64800401e024006e091bd0003408014e7000e88805a080375d0058d4801e08006f700ecb882600b5f8800160804555004d948018080de3d005d5480622e6a980012241a6c00162958a8001202c0c400c008001bb0800373012655003e01b2980090064f58016c084e73d000030834e08001b104b17481460826f41000478803c08f051d00001080221db9a4000c08030ef000834800e0b53180012081e3ef0005d4802808001a308002c5073cd5000c080586f00078c809c0834c9900021c80cc0800b2d00561c80260301f0002a8a6a0c0018,
  0x7c963c008a0476f801c608003ad11c604803008047b1010f44802008055ed0024bc8010080161914e59c802a08ef2fd000048806c0800607006270840a028abc010805e474026408bc617000014800a08001154ec4b0806e0800a8b0026d480289e1ccc001e3f20280026080006103211c80241ec3ec004c0cf33c003c582a14001e08003374df6e880265c2f7c000c08022ed01615c80400538d4002408005270151bc810808002e301dae48030080661d00a2cc800c080ceed000a2c803c0801c81001d7c80725589d8005c081956b00230080040dde98001e080c1cd0063b481d60800c6d0576b0829e08007cd1ab26c8030080005908000e5148dc500420851425000150800e08011450bc10480700800e3b01914c806e01ea480004030690003c132bb800680806e7b0027c8806445cf000038024f10002a08058b501a37480d00e418c01862f59b001bc03ee98001a,
  0x1fb7400107dcd84000e080214102291880064a576c002e080010f23f730808c080160904887882160800a751bbbfc805e78741001d60800bdd0014ec80ac080038f1a27dc804e0806a7b009690806808026ef0060a0801605577c000608091c90019c8802a08dcd4b00006c842008043f10017948060080f0170000fc801408005ab01e554805e08000470800259236df1001e16a784000c080705101575c8008337abc0040080078d173b8c8050080d8e90051ec80b408022db00734c801008000951771bc800201c52000120835a49000044800608295990000d0804c28dc28002c0803d21042e80819021b9a0029408000430f55f880b00800e8f5e97788012080103900a1fc8006563d88004603a8fc00080809bcf00282480660803ba5059fc0800a08041f9008a24813a0bdfc8006603299c0048081bcad0006348006a520f000caab3e340084c9269400423f399000381fdd400012,
  0x80013700c694817408008cb084ae4801c0803607000a5c801a0800257007360804c08005e70027d8800c080336701a5508002080a0b700362c801e08005bf01eb30806095281000280806737000d20803608004c111f4fc80120814c75002a90805c6c2db8002208001af269d54800c02538c003e01ab40000a080394100096c803c080055d00cfcc80a208089090094508006080a24700201c8102082b2250001208330080809500de00816e08006c5003c3c805c0cda0c7000004801073a7b4007415880400420800e1d0438a0805494f1a8001092dd08006234d4d4002a18290000040802f410154688024080002f3158d08386080080f002f9c80120831a750002808018035470004c0800287080036d00a489002a73b1ec001a080bc5d000130804204618400120808ac700d898803c080a7ab009530802e080008904e8ac801808038e1000d7480424bd800005c08723f100002880360800f2932a9bc804e3a69400006,
  0x9075c0003c08005ab007c0880421585ec00c053354400262fef1802c4082315f000170804c0208980078082665f000a9880cc08449750001b080b602a184001807d9540054ae0a3c0010080098500b58c803276497800106c6768000c2ed43000020adb64001c100002fd5603c803eaf30180076082a6ef00006c8020080903b00040c8268080080f0204cc8356d5ce50021608012af04578480ea08018eb0010708006062dd4000a0800c25007a10800208002950bd7cc8016080999b0004e0804806cff0001a0474dc00b87108d400380801273038cfc8036076870005819dee00020d3aaa0002408022f701bc38803a080321d02eb24804277c520003c222738000608006a1249b7c803c08017ff0275c4804804e15c00742b982c01861a94e0017208060d90006fc805c0801a17001e1480ca037ad001be,
  0x1099d4004a0801b2301bc20849c1e2e08013a7177ac000c0809c5f002294803a1103b800140cbd80001c8003b8006e08000bf0800359020b0d001629bd40009616dd6c00060636a8001806ffd8000c080015d992c40805a0504fc00740800a8108094480660803e0505e98881fe0800ffb010a6c81149e31ac007e0805d6d000368801016ea6800362b8c3c008608064f10015208010080570b005b80801e1561740036080908b0023e88002080276d0020448022080425302af908054080003b152658805cd92b5000dc0801e010c2e98803212c80c005a8c05a000040800dc9006ee8801a17ae440004055aac004e0801607006a808014080f42b0011d8801623af84009c72cb94003608000bf04b738801e536a5400ae08073c10009f0802408472af0001c880380801567307ca8800405a750004211a3b4003008037450061a48006,
  0x8016cf095f708018080003bc8772080540910d8b00001880f002ea28004802be48003608206f30006e480ba47c748007201fecc00186f5bec00da08040870019a0819e080aaab000fd4825c080096b004a04800e08001b70e569080340801f7b0c22388062080ab5b0012f480a202b060009c01a33803404b6a980014080020901afc0804208e093300002c801608003f503aa7080026b472400b299b538003002b24800240800af102730082f60804c99009d64801c874b3c002a080071f106de8800601e57c003617a6f0006008005931e3ff0803802ffe0016c26c0e800c203ddbc002e08003d702527880240800773249f6080380800b570ae5b0803008020691464708022080543b0088ec803208011ab0111688046080961f0002ac8048554cac00ba0615a8009e080013307b3ec8070021534026c13bd34007208000b308003df014801001205c2f40034,
  0x49427c00460b3d180014080035900b33080040811ce30000d88056058a8c007802767c00100800d4f5ddaf48656081319900098080300d6f6001422800003d497e481aa728a78002008212cf000578800a08105cd000924802c12e9d400f4d05d7400180450cc00121ce8a0002c08082930045e8802404114000181593b00006080013904d2c4800a0805a1f000870800808010c10353208078ad5f10004608001010206c4800c08d2ac00547fb63c00740807621000d0c801e167600001e0802f27000e9c802a08002cf0688f0803008013f302413081a4d76a680186ba6f44014403ebcc022e080100f1df1f881920282ac00a808932400f608000d302d9f8802a082487d000604803451d9ec00142a0994000a0800061080580801e08826c00480808fb3001074803c0815e5100015c8042c99528000c080038b5dff608048,
  0x4208400aa080010d10e0d08024d4d598011e0800265335e74806ed213f001aa912f94035ad6998800340d65600012080005917ad74801a6f57b8003a022794000c080048102a99c804e1369e0002a03651c00320809af3007f88800408002b30060608096384c3c00b41ed914023008220af000e0c800608005170066e0804cd49bf80012d066d4002a4c5db0002a080082105a75c8012022c68005a08005d598aabc8002080bcf3000160801219891c000406108c00682694d4011202c1c0015e08a80cd000074819c0801e0b002f6482c003f614000c14eb8c00520801a6b007e308014080179504e9c8800a4f85dc005608009d9132698800a08013911e543c8054080f2b300690c80600d4784014a08000fb02f80880180800cb3003d0880260802ce100c63480780800a979a1d5c80160806c55000900804e0800d8700e84480e0,
  0x2e9d70023008000c5045b5080ea0835d7100012480040df7040020080043f0a55b4801e0802197000758806608d0b7300005c80600811f0b00091480a034cc1400a213ee5800180802c39000558801208002ef3b2a94805a75d4a0006e01b2d4004c09066c00b00801763005134803a1fb6a8006008040b10013c880420801357014094806e08705c70000b880040801ad5001ad0810808000950d6c20805003cf4000121a46040012203188001008005290583c880300800097056bc8803066ded8000c903000012e1f213400880909fc031a11dc2001f80285d00028080158f059be08050081f0e7000f80826446c468000c08029e9095260803a138e04007a0c65f80078020d58002e090f41100005480062b31a0012c095598001e0404040012039b28000c054b100078019920000629f43c0048,
  0x845b170000f080020800985061874801c575184005a08004690fea6080a2035cac0026238610003424a81800080802f45005cf8803c038fe0004e87c19c01c8082a7c30004348022081c7fb000570802a0802ea5022ac48054076824001a061300000a080023b0925a48008059f0c000a085d86b000138800604683c018608573ef00015080441998e80010152178009002e3c8005a0812077000114804208009ef1e141083fe2b613c01ba058ec0003e081b5bd0002d4800608058c1003548801208000e301012c802e080637d0003d880080800373125e78804616934400120819c1f000168808008001330a4198802a08001df6ba3dc80280808f450004748002565cd0008815d44000de57e52c015c08010510b4e3480204f32c4005e01d250006e08027c50007ac805a148f40006c080eb3100015880068edc14001808072070037e483be,
  0x79950001e080448f003ffc80022b1a50001008003ad0066f080481955a0000c0a61b800140800c9d00e3e080340800515012768812608007c30097bc843e60573000aa0397640036238d5000ac01bcd8007808000df038b088126080055d02858481800584ac0084081967500021c804a025f40001c084bae50000a8803e080f2ef0010248012bbcd38000608018d7000c648024519d6400460837d1d0002b880240800b110fd5c0801408029650065188078080a105002b48800c0809f610004f0804e080091d07a864803c0801d63004114801c0802615006d44804207e0c000da04efc400880800557014a6c802a02c80800125d20f4008608013c3001048801c0800d3f5a29408032080002b29020c8252d1ed780006080332b0008fc853401c12c00422726c0004003fb4000d20806673002a3c80060480900048080003b10b300805c1e4888001c,
  0x9b4b5b000014826208115e7003a98802a08034c90010ec80120805107010a40803e02413c0016080f121003798802c080024108002e3008541009a0800d8b001884800808020ab0dcdfc8016d26cf0001209126c00360531c002c0bc9a4000ae8548cc049e01ce680018080703900be888022080c51d0012cc807808cca1b0000548042080014b00f540802a08001cd2e2b4c803c08000f102da14802a07992000e6989944003438b2fc00360801ea10d7e8080060213b400ba081e67d000f00801e08002f9080031300d675001e0802b3306b418800e0802a89000de4803a0800595005ef8804454c1d0003a0800a57011e1480020634e8005a080107b00a3fc8070080017501478480080409ac0018080eedf001c54800a08003b38b5210806c089b68000c083044f000120801809783000061126d4003208009a996c980801c172bd8007e08000ad08000c1a827b500180804b310163d480427b11580084,
  0x4209c002a100608005a0cfd140002080205f0297d080340800b2d81ab188030080116908b368801a080899b0002ec80100801a2d04c62c812c08045530012e482a6068550004808001bb008d008008673a50006607bcf40096080017b019558801e6ed244000a0808e63007f688080080b28b0006c8808a8875ac02be123788001008abb800fe095078b0000348016080021d05c370800601c05c000eafe2a800540800f17014c0080063a742c001008001df007f44804e01f398019a08096cb0008448010080003508001eb09fcfd4012080f1d5000240805c080018d047f38805a37ca24014e0845ff70000a8802aa2536400de0f90a800aa08002f91bb20482260f4ba801f285f9bc017a0804c0f000ab0803206ce8c007e02047000428f8c8400180b37ac0006080075700e0b080280805f9500ce4080500adf2000a20287cc0030,
  0x80025902fe1480560801ee30007a080240f7448007608039b30183cc83860800c73016de08076040bcc0026080003b0a6ce88048080025f5ee6988006d3e04c00a2080bf5d003598803004c058000408077e900c6608006c0b94c004a0805c330007c0802e080552b01b1bc80200822d5100008c801c080051b045f3c801a0825d11000ef8800408004d51336b0800c08004fd1ce738800e08392cf0000c480542e4fec006616b3b8016808019330f2788830c080007f083fe08046080b8a50048e4802c0c256a7000004801208476e1000068800c0800977001880805e08a494500006c8006080048100b2688042080085d33831c801e08000970f29b8801e0806ae100f924802601a5f0003c0801981176708800408a4863000090803e0800240150af542402a608016bd028fe8817208006a10170f4802c08291f10001b4802e080125f1bc81080180800ac1005f40801e0812e2f001fd4800614f478002a167b14007a0800fd101c370806a,
  0x1ccb8c00960801ab10059e080300698800052080774100078c8006b46db0002608009854b937c80dc39c9b400060800329091ec0803204334c002e080001d448e00805408e318300001882cc080056500c1c081ae080146f000b7c8014080014b32c3b48018080d9790048ec80040807d8f00d8fc806e5af9080034080017505d840800e20bc3400600800aed001c8480482972cc0066080264b001ef880c60407ec0034081982b001f8c8018080161301fd34805c0800c250ab98c802a0814f570017f88268034578001408053f3000e208004481f38002008001a502f25880040800017080004311e8f1003c086bc4d0000a8801808000df01732880c8080045d011528800632ab6c004213254800a608191ff0004ec803008024cd0b2a048018080871700c78c801e0801349225810803282e0ac011e7fdbb000f640bd1402e85e5c3c00380839e7b00032c803c091ea400721dd158005e,
  0x803d91000a9883fc080a4ad0072308062080009708001fd08acdd00480823207000094802808003fd1554fc810a08005957b8f08800c08054e900ed8083b808212f90001b08002,
]

theorem S0 : RSFrame.seg 52065470000000 52065470998312 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400510400114510504114000114114500414454154555104155444054555145015555145541505514055115555441551404155511104505555110551505104555155155505155555155551144554554154555145555554145551545555155145545545555441155555504515555155545145155455115555545155454155515505545551155555145555545145555505555154045555544151555154455545555555155505545555555155511545555545155555505515555151555545555515155554544555555155555145555555155155545555555145555555555555555555555545555155555555555555555555545155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065469991808 0x0 D0 7653 = true := by decide +kernel

theorem F : RSFrame.finOK 52065470000000 52065471000000 52065470998312 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400510400114510504114000114114500414454154555104155444054555145015555145541505514055115555441551404155511104505555110551505104555155155505155555155551144554554154555145555554145551545555155145545545555441155555504515555155545145155455115555545155454155515505545551155555145555545145555505555154045555544151555154455545555555155505545555555155511545555545155555505515555151555545555515155554544555555155555145555555155155545555555145555555555555555555555545555155555555555555555555545155555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065470 * 1000000 ≤ n → n < 52065471 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065470000000 52065469991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065470 <= b) (hhi : b < 52065471) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065470 52065471 RSData.cov b hb hlo hhi
