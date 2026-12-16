-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065007
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:03.137575+00:00
-- url     : https://prove2.me/submissions/33995d60-6f1c-4237-9ce7-e52c9418e703

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065007. Every even n in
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
  0x800fbb0129f08018102780001e8597ac003808f3751000034803608002bd08003f100b439001008000972c4be8800603942c0014059f74003a06a0200074140288005e08004d50ceb1480067be190000e06d7fc001833b2b400a008135370026dc804e080097704ef48800e809254025c082cc2f00069c82161ebef80084080009502a9c08012318f9c0014be6ce4000c62caec005ed6122000744060b804e002637800160805921024f9c801434facc0030272f2400940803b9b000bf4800e08030d1003d00801c0800185080035900b5990038b26138000c0800a810017c08078b60170004608000e303ab9c8054080cdd300401480a855236c001e0815b33000150805603aaec0034506f0400f20736d800240907c9f000010803408006490cf738803e075884002806cbf400020387c8004c080fd6d0007809604,
  0xf095c00400800959030e348006082225f000090807e0805a9d0007bc80303be4dc002a4d3be0008a0800c6d0d62fc80420a7e98001410000175e4ea0800a06df1400060800b473f7c80802006ddc000e808000df0122d0815008028db000ff080d4081505f0000b880060801345002104805208001fd0278588200250fb8008a0801b31000bcc801c585e34001e080101f0cc630801a08017bf0186c480420803419001a6883108414e80140079708001e0ba032b00000480b808001994b822cc0500801cf3000994800a0802c8100793880602ea778003008002231a63e880380caac800a2110bfc003092676400880809a25000b4c8012080312d00e130816808001a5008a00806e1f49440238080095f009e3480a80800b7b00cf9c802a083d5430000f0802008001df02f590805802e860020674687c02f408005030030a4800a0800d8d00dcf880084e5468004c0801e7102a1b08060,
  0x81fc190000e8815a08180ef000a748018080023300aaac802001ef64000a0800137366a5080260803b210028c4801e08100ab0002688052089f31f00003c802c0319f4004c1be43c007808002cf00954c80c022233c00080803a67001f54800c454d5c002808bcd1100005480125b91b800780837b07000618804804ff08003c2004f0004408447b3000488816003bc8800380805c29000e1882fe0815d93001014817c080ca4b005f2c803c04c894004c083962b00012c812e15f1e802ee061f3c00060716300016d4745c000e080001d0800167339cb9001811e028005a080049d1de48c8004062274004e080026b304bc080120801021024384801805781c000c080020b08ab3480320801b4f1d0d70800a203bec005028c44400220811081002ad88056b01914015c02134400460801c8b026928805a0805f3b00905481d608035d50150c8808e0a4713500000c81b8,
  0x514e6000b40801655022d5880329bb57c00220a85d00042295914003c080156715147c802a01c50001220877dc00a2080ae4d001c2881a80801b31000ee880ba08009238b49ac85d0a7b8e400300e6fdc003c08001150a4934801e080010fbc34008032080293f00107c803c0464ec001e080115f0039588070080336b020958801a08001a5008a94802e08041cb00505880060800269a68f9c802c01b14c001e08002bd006938805408004a3256330800c0a8098001e20a29c002208094a500109880a808001b1080026b00d5a9001a16b16c0024081b1c30016f48010080bc0300747c803e0848b7d0000d080be046c5c003815f74c000c080f9fd0001548022082f93300019880860811db50003f480060937cab000010803608041bf00f6ac80a204556003cc08000a74518688132080026902084c82823a44e00012d4c684000a04d5680006d15a3400b40800bc37ee1848086,
  0x1d30a0009808005bf01b1908072080572300037c80161087e0009608027b30006cc803c0801a9308b86c80662ec0b000022ecc94001c0c8904002608d1ef30000288040080013708001b70799f9003694feb4000605f250003207a264001c03435c00c002f25c007e0801d6309e868809e080064d002804837267856804320800cb301f3f4801c08cb5c3000054808a08004a30800509006f19000c08b64fd000030800813c2200046080004308000d32b947d0014080385f00fc44802a159e6800166a650c0030080003b08002cf03cb65001408002091a76f48024080043f0053b4800a0916c8002a0800d8d001644801208011150068d080543b533800020c613c002804c9bc004e7807c8001408f8f33000010801c462918004e02f244002a08218b700016880b408000c743a1c0801240542c004a83769800100805d5500e4a8800608002e30084b4801a086299b0000288064,
  0x89003100003480340802ccb000f3c807808001cd05247c80bc0818bf30001948016080023b01f770801402e88800300612980130145c9806061345bc03620bb5f800220a6d89300000c8030033f3c00200800b03212b3c800a7e7c20000608006fb00792c805a5209e000145840f8001608087c70004a4801457de04000c2fe0ac0006080f8ff000140800403d2d800080318c80016019b9c001a4c4bb8001206c2a4001e304268000a04ded4005608000830d1318801208047350019c4800c0b975670000048010083bd2f0000b480320822aed000758808a104e6c00fc06276402dc080624b0163cc81b002dd64002e08012d1036df88018508cf80012080082303aaf4802408efeff0000248018060e94002a03286800f8119738017a12abec006401971c005a08007090039a880300258d80054,
  0x80009501d9d0800e08004692cecac802a26ae60006408001cf024258810e0562a4000808002dd2f0f8c80b2414fd800fe023af4000676dcc0005a08000b508001910cb49501908a0444006220baf8022c080009d08000a71db891001408065fb00915880ae08001f30131d4800c03dcfc001e0805b190061a8801e0392ec005208e5927000048801408003ad255bf080f60801a350020a48022085e0f30000c0800c9b7d38002c0800329004db0801608008e901c854801208000ef7ef780800c0800907103d58800c08d8751000030804808005a700f6c08092080012508001850276dd019e02ede005b01be40001b060546000080811213000d7080220a3f44000e08143210000b0800401b1080012080007f0912e4802a08199e50001b0803208206170012ec80660b2880000a080013d080045503b9dd00a4080125f028fac805e1741680050080055708006df004229002e08005c9083034800e08004fd0047b08006083bfff00011c803c,
  0x870c801802c322800064c65bc00280a4b8c001204015800a20801e490263f481c4080349d04a24c800aaaee18002a080065b012b94805608013373ce948801e08b2f400220800fe9002dd88012080457700246c801e080080545eb6880260805fc500454c805808f904003c734b5c00320802f570027d080060807f61004f94804008000ef6900fc80fc5c0c4c02e8080008b080014b07a99501e80678440028081c4a500027c80744f6ebc008808002330306848006029478006860e228009c0801633006c7080b4080329f0027388256591534006e080568300eda0804008066d101c9e08020080050354032080104932c0006c557fe8000c0801b23018e70802c08002590124e880600827fc50001b8801c081ace100018080fc08aef5900007880ae0312e4000808004a300ee64804c6239040042080005903c6008054080023b070ab8804208000890bab4c805a03df200108,
  0x813feb0027fc803014781c00381b5d04000c4f504c000a0800a81297c788048080009508004a304a5c900666f18fc0024261eac0032080006708001a514f9610028080010f19ce9080f808006850201a085fa088003b0000f480deaf7d5000de026cec002a080e60000a454524005a080448300d48880420800167096b04803608099290010088024080010d08001c900e6a1002c0800c2508d0c8806a08002e303da0480120801475096f30805489f7a8005a080051700a77c80060816ba9000fd8810413576000240dbbd8001c69daa00026080198115cdf4801c08058a9020cac8038080100f0952e4807c0801ad7007f8c809c080a07500270c818e652820000c05978800d008045f5005da88114080030123130081be08030a3001d84821c08002cf00784481720801669001cc8804e080108747ca6c80082766f4001e0800949556180801e08092a10010cc801801bf7c00100802ea302dd5c800c08010730099cc80da,
  0xb4b8000c408009550424c880140867639000050804e04a0b40088080029502b08c86c6080003d1e17b8800206343400160800833b82288802408018fd00b8e0803e0800bdd0017d4803c080016702b19c80121b228800720802e0d000664803c088e9210000ec801c080959f00e394805a08002ab0981c080e46bfbc8006608006f1018f9c80c60801645002d608066080011b070ddc800208008bf1bac90804808006650023c0801811b510000c0803d9d020be8803c5c73800018ca9930001e01fec400601a4a64005a1d786007c00809d01000f60803202466400062633b00094080983b00046880380d62e8000a081982b000edc802402ea7c0002052f780010019c6800020802f0b00436c80181ff74400a6080526d0244c88044080220f091b5080a277f344001808017b9000f2c8064051c2400320803bcb0004f080100800233055b90800e033eec0028,
  0x8013eb000e5c80040801c8d086b748014bb8bfc002e0800d8103868880480808b570071e88014100005922b5f083909a22b0025e0801ae300199c8034022e0c0066080038b0141c080240800fd916c8d8812c0800b5d005a60823408000fb31e738801a150ae4005408020b10024d480100541a400540800a7b02799c8012084256b0004b08008080144d002fe0800408004c70281e88048080273507ed08801a08057a9002abc80540800af10dc214801c048f9c008c382db4009c78f92c00cc0805b490085b4811a0801aad1cdee8804c083675500078080ae046c14018e0800a7505b358814204d4fc01d008002930385e4800c67e2ec017240d50802160804c2d000774813a080127902ed08800a3c384c002a08009ef1d952080140808c8900b06880185a2c18003a1bae3c00260863559000118800c019f100010080026900651080b40801d3f003f78804802e8d801e2a8c1ac002a,
  0x1c5a980002080061f02dbe48094080025778eb14809e08091f10002b0803c080084100305880a609d4cdf00000c8006022b000096080b40b000ec4802c03d02400609289fc0018055c34002e070cb0000e32317c00308b498c006a08001190807608018087e43f000030801493acb8001c4c9b9000e00800ad9002330817a08029a70007f4833c08011470020bc8028048864000205ae900016080019108001bb0a157500301fddb4007e080046900f1f88048080008b026fe880620809f91000f048270080da1d00047c802e08009a9333b58800c062160000c108d68003e1893dc000408020a1001e6c8042080cd97003180804208026810655a480b6237fb0006a08010af00420c8032080281b00140880540809df1003b90803011f7b0000a496bb4007808050ed002c4c803025e2f400060800a99061aa0808c08001df08004cd017d89005a080169f00a13c810c2d7c8c0074,
  0x80015d039e38801c08093b5000960800e0800d2100245c80121d3b60003408116770000d8809e02c0cc000c080013d080a8c8204095dcdf000014869402073c006e08002411fee088012080163305ef04801c08006fd01827c801e08000f108002390124810032080ddfb000fdc80180801ad7002f0c805a080c8a10003088004057630003c03ebf8002c08007570021e0800c08037a90325488054a945600022080084100282c80a208000dfbaead88032abdba4001c47b17c008a09733800c8080143b005b1880b42000005ab2ed0800a87b784003c0486840062adf7200022057144002a080007f08000971168f90128080083f00a438801c080023b226b0080240800ab5083778802608226df00068c801e080daf5000670802a08ab779000044801c080010701c17c803806c8bc00100801e4f00f39c8032080044501267080dc08127790009a8862a080103900696c812e03e318003cc7e4f00024080371b00ec688028,
  0x3d603c002808053ff000594801a088cb87000050800c081ce890007d8806447ac30003001f3b000c6a327ec00ba02c310001208002a10092ac803006c354001403675400046d1de4026608001b1042f7080ba08004bd010ec4800a08026690074288026080016714c3ec801e2376e0002e2375ac000e08268ed000f6880ac5963d000301899900038087252f000040800c077c1800480a92385000008800c080017f0123808004081066d00352880d81a5b780014442420004c081bf3d001c988086032ecc002241602800860804a81001ab480b40884a430000ec817e07a1a801400b293f9000008812a0803d7b001704806e0800035047a0881360826581000d14804e08000c502049082108d6ed0000602004c0078bbe27c002408b8e40044080052701141c80241c642c0060180ac4002208aa9cb00001880420800191080028300a17d003e,
  0x4f26c0007808024d905adb0807e080023b008904817c080e93b00371c808406250c0046080033b219648800211951c01960823d9b000b2880020809acf0003ac80720bd2b0001008116ad0000f0803c0800e5d19e3a880f008011271e3b8881ce0a34ac007834b6b400143f97fc004c08132a10003cc82b40800e21001144804e175448000c080531d0014f0803a2863d400362b58d0007e0d8444000c18000112d2cc4814c093c64006607eea8001e080146f0049cc8072080751f0063588142083ae8b00003c800c0801a2d00482480563f5510007008000e9080018501329100c60804c0d03e1cc80b00800175baf8cc80420802921021ac0821401ff0800120802d49000ec4800e080250100dee88028986ce800740669e0001808209dd0000b080d02abb500084cd6cc8009e2320640102034aa803e836247800620801f010278fc801e08001c90a2d588042,
  0x8016bd03ef308054089da3b0000988028059ce8015c1358a00012037f8c00440828de100030480d2080602f028e50809a0800ef900ab84823a0800c41028ba8801e0877e8d00015c82063c776000180b33b0001c11c7480008080085d0277b8801c0d6cb0001a08019fd01ad448018080229f02a08c800a0821b7b000be880720800139080082100e7e5001e03046801aa0a37ac0038030014004c08013190010a480fc0aa41cf00000c81e2082e80700010080363d5cbc00c4056544000eba8e300018080085131744081fc09616800f80801f390019588054a26050001608346c30000848068083861100011c800c080042700968c80ae082a839000340807e08000c10900ec800a03b970006201f6540156080011b080025f0bc0c1014a08020b911033c806672e4a000880803b7b0007508006b661fc00300918171000024800629b938001a190bac00100802ddf00236480a2,
  0x817cb7000868812c082250016008030590169b080e40800e350024a8806c080049356d150806e080ff0d00170c81900806221000384809e0cd7d800b80801e170162a881d408001078cd2a08026080877100ce2480240224140058135d2c00240801d71017f7c801e08000351365d880f008002090195d8806e91114c00540806427009cbc80481160b4022e16d228006c40b23002aa019ca400da080035500750880d6080618b02049c80060800ffb0105908026cf24ec004208312000b2080017b859a7c804e08006cd003de0803c08000e9013308801e10ae14000e5b7170001e186df400e2080028d86db70812e11bd3c0064080dc9900042c80ba0814f8026c0800223080082900a8a10066080fc9700010480223e54d000ce323e1c0040080cfcd0011348186a15de80206927814003408004c1015f6c802c088df110000748042080258d0037d8801c0d6e600008,
  0x2ecfbc00a8080819b0071c480380800d0168f7d480043734dc00f208072d90054708090082aca30001f08130081640f00015082c608004a308008230033450006125c18004805bc48007c08035410229508284080227303db2880e82a2088002c0ea040000608797290000dc8034054ad40006062dc000360800095026ed48026043be8001c0a93b00038080385f0062e0802e080006d0303cc800e1f205801500800593004f88806408031030609008014acdb180016a4ac9c00de080b91b00aa708432080022d080025f01ad850006080001f08003c70dc3810044371968003a0800943a1e884812eb6aec800fa03888c00aa0801eef1326a08012080186700df0c8216a77d9000040800a8b2e471880181582f80030d35c48004aa3fd440004080f50300050480180806d4f0015248044080073737ad34805e0800b930bed28800e08007c90c58f48016091aa0000e080977f003a24804e,
  0x80d6a50003b4805486e71c00800800eb95d34b4806408046270024cc810853511c003802de7401d8744a5c00a2462ea002d80800b8d00199080b20800fe906534c80620710680060080cb870079a880061a9dd40276080004f260e3080a0080092b001950800217504c004806b93c000a08336650006d88006077c0400a21ae81800380833f89000368804c080760f01aeb08018d095600002081b1010006048052080b5a3000918800c210f600068080045521f41080046bdc4800d80267a802465e7f7c03d80806fa300069c8026080031d247e50806c0802f050761d8801c084d9a10000c080180800f7f028d1080200b7a10001208ddbc90000348034c813cc0044051d1c000c0804c4b00617c801008006a31e792c80a808003550e094c80140800b3f035e7c80be0800409005a90800e043c040006095e180046080017f3b8a348084085eb4700012c80cc,
  0x2eada4001009225c003e5cadd0004e05cfe4004808f954d00001c8006080336b0006e880ca0801e95002ea480021cfea0002a2c2fac00121494080010080119b1f55888060af6de800065f42f40086572b3000540800cfb135c58805e08017d500ed3c8020080efc5000df4808a081eb1500015880100a24f8001808006a1cbad08801ab9e3fc0010300dbc001a084b64d00032081ce40e4c40426c10cb8001803fda800e80778f8017008017a504ea2880ae84abbc0088089ba49000024800637ed20001e08002654678a480d8023334013808022bd01e72c80300800dbd04a66480200808b130006bc8024080019908001b703f4b500100ab610b00000c801e566040001a080013d0b5b44808208006410066a8803c080007127f8d0800208002f90088dc802e0800463065010801e08006f1002484801a8f51c0001c08166c1001278800c0802f4100c6308036,
  0x8031a9000e20801008076c30075c0800e3ce144004c0806c97000aa4800e08020c5006bb080060801a87215ccc809a12f270001424d9b8001e0800727015014800c26fa340048562e4c00a2080be79001ca0807825f550000608115450030d4801c4f08fc007a08000c50963e881c20803059037d5c80cc03c0ac00308aec6c04de08000950f58808072aece4c004e0800925006900802c0ae4f1b00000880dc01dbb0000e0bdc7e700000481000377ac0024080b50f00288c803c0800f070a1b44800cb3b19400c808039a1009494802a0fc2a800b295af3c008a08000e32f742080f2081a543001bac800a080518f010008802a0a887bd00000c800808885cb000034804e0803f790377a880ee0802fed0019a4800c0896b7500003c8002833b700006080008b32d31c80540808f9900808c8030080018d0f3afc803c08069d3007f6c8076080521901270880540900e1300003085e80801613003b40819a,
  0x8046390086dc801ea67a78000801b9f8061808170e10008c8800a776f7c003c7aae94006e0800c611a105080105e12b0000c44473800d40823de90001308064100098004e080144d2cc874803005e5cc0006081612300036080780b043001fa0c380c0012037a6800060823e9100052c80609debbc000408724a900008480ec080120d00f974801608038d70012008002074b9c001c03c9b4001e047e68002647889400480801391009c8c801c080399b04590c804e2bd9b8003c08001af012d20810e0800af3005e2c81380802f45009f9c806c026d24064e08002a5a958a080080826251000410800408d820300001880080802ab900356880122727ac0084081acdd000af480a008e0ad700002481320802da9000d38802c080004f0641f0c0163b8164003c080232908dcb4802c756524000c18725c00040217d400120800a1300fb108038,
  0x4aa64000166aaacc0014080010d025184803408014751952c4803e7d97f8001c0801231000d5080082213c000343be398001e0934bbd00000c803c51c9b40032ac72c0003aa152fc017408180550000cc8032080058f0f29808028081cf000a23857dc00bc0800a750191b4802a22de60007c19ee58002a08000596320f481561aa2b8023a775adc00d20804193000570829008002dd103cf0804001a85000080636a00012080c76300815c800c080420500cae48082054060000802a6b00072233c0c002a080006d0800083729939003a082bdc9000aa4800809e61f100001480307adf2c006644b08800304baad8002e1571f400ba0803e810029b880980807e73002408801c0800a8b1335308008080033d692480807896295000060805d5b01d1f4801e080f4bd00360880ea081f22900023c8066080018d08001b7062189008e080d1d7000204800c,
  0x20eb6c00621547b0016006a95002301027f00034047d18000208002510290b48012465f8000060880fc000c09b767b000014808e08041ef002040813208045d901abd480b008008bf0031648118080027708003f1019e0d00080b199400120802a970011a8817a9ef924001065cba4002408000ad11745c809e080023904f480814a080554f01a35480dc081a93f0003b48054080e1ad000da48008080029308004cd00a6cd02e608020111720b080b641fa740060106a44001c0804e190082bc80320800067588b38800a08045ef01eaa4803208031f7000a9080b8080009d2250008008080079d02f5d0801c085a211000288806808005a700d058804c0802b69000cf0802a08001df118e248036080b2d300057080360800e213dd85c82f0080baf10001548156aaf7e8000c045c8000283f7350001e08000e31221fc80961e145800960801999008d8484b8036bec008427b52400103297540062,
  0x6c578001c080018d0d17608008080007108001611f3151002808001c101eb40800e038eac0004080774b000e1c80062380500068080050b0eb9c08022132d8c009608000a308000c1172dd10012080033700e5ec805a1db0c8007205d18c00060a67e800500800dbd0a1ab880180806e03006058805e0800fd1001494805ac47b6800660800e6b002364811608d248500007082760800095048afc80340807e55003f0c801ea2abc000720e33f4001e07ff20004e249204005a0801273157b3080f60805b790034a480cc5157b40326080044501828080a63a4ba4003076c164000208d2b0004c0829ffb00007880a402ef1000066be07c002a3d31b00058073320000e23f584006403720c000e091b200010566f400012310f8c005c0800a1f13f924809c0803edb05e45c80541bebcc00060800d2b01ce588054080ab4d000610802e,
  0x17fef00006b0020c0046100001fd1431880bc0800af3024d40809c149428004c08dbd000780800281009d8080feb521ac0090081cb250001248024084c1390000c481ae08000530849c0801208009fd01aa3c803e08ed86500002080060801a0500a2bc8012390a90001035a2d000604c8ab004be24667400220815e45000210804203d95c00e608012fd03a100804c0741a8002a5ae2bc000808001254d69bc801208004ff0111a080100822d410009c0803223f8e4003608010b10012b0800a08002b3009c848018080a32100e46c80140800a99168d6480d20800de7001f608016081cac300009c806808003371147dc80660564c8001c0404a0006e7b07e4029a08024dd021650805808001910800301008e2100127540a4000e631ae0007c0831f3900004880924c09e40022080013901ea80800e083902500030485289d47dc000a56490000b6045154001e,
  0x8016db0036d4802e080033b202758800c080023b2b6fb08036080011916596c8012604b6000200b92a000940d6de8004e08084830023dc803c847a4c000e27a5e8001e080118100109c807e08010bb060c70816010bab001ca080007fb501bc812a08012cd3c466880c00255a8006608020a100270c8390080010f019e84803c0803e8700eba4805408001397a4d14804ac62a68003c03487000060482fc004c08005a7092124800e082a0790001d0805a07c44401420800c5b2d04388002080076d1cccf480a8083dec01e408014cb2af7bc80e002657c00180cffac0010186a5c003203bf6800342b2960002601a8cc005a08142270007a0808804161001b6175adc001e080188f000a98802008166e10000b8801ebfcf6c003036a81404b608000b31b2c6080220b490c007e081f9ed000ba0803608013ff0aba5c808419c0d4006e,
  0x800b3f72f420800c2a68e8001e0bd3cc00089e20dc0112ac63f8001405c8d0002808051e30164a0809668834401b20809d5500bc50851402707800e63e801c00be080004f10bae0801808000f10800313024ff100200802e570018508010080007108000c50991b10066846564004217d300007a08008bd2be13480360800337014f208006080efe100670c804608001d300cdc8800e080b27b00478c801c028e6c0006080067f02455880242714a000060568ec0036a20858001e080f4ed00060c803008068ed000c9c804861dafc00240232bc008408004a900663c805008004e12bab64800a08002f900be68802a518544001a070fd002d00ade30036008008ef098a5081000800fef133cb0819272ba54015e74e13000ba08016930041ec807c080035f016f2c80140800e7d0506fc800a02d4980008080042d0051688004080b80f00093080180807d8f00b700800e,
  0x7d7b4800280800c950191b880120800679004d64802408001515991b4802601dcc0004c080f1b70006a8807a08587bf00006480a2080042d490730801c08000ef08001372f9bf9006e080019108002bd01543d001874835400ee080083300261080960552cc01040800ae76f57a4822e08021c100794080463d791c00f00cda6400da08038530006a081b4029f58002c03f82000425bc1a4008a082fd7f0000f881903156a801400803095012118801208000e306055480165999e8000c07d7c0007e125e44008a080733d000b1080380800d21017ec0801c08000e9020388802603eabc000403dd1c004a080115f445b208022083e7401aa0801cb7012ca884a008039cd003248806c0800f7f0041f080406719d0000808080ad00f9e080060c33f40034080a4d100459c802604afe000520809f730056f4800e08287b9000b60801c08000952afb58803804aa9800880800511269c288024,
  0x39d88002a32c594001209973000060a627c002e08008412afa088062080026501532c802a080e189000230846c06a81801b8082d4cf0000f880420818e03001da4805e0812c470014e880060800e9b0866c4800e080041b06b00080580800de7000ff0804e16100400600813e6d00096c81c2b476b0008a08045c70011f480740801e9504b2a480526da3d00026110b9400180803d8500638c804e3b2928003c08001991c69c0803a080d8670003cc802087094c001208d01a700003880061e62b400540802f05047bf4803c034d0c000a080f47f0014b880660800377026994817408061cd00045c802627afd803a00f808800322d77a400900ba2b4002a0a1014300001081140800371011d28803608028070075ac80c608001f305849080580802735000b40800208001c1080033d02bcf5004c34556400020800059080009731a7e1001e0804d810240f48028091761d00003c80de08068990063788008,
  0x800ef9013e5080120bbdd4002a06f638001c080103900420080127d2ddc0036b55390027c0811c03000ca8865c081a1470001c0804608a811b000054803e0833b1d000208800a0fbe1400500808003001d248016be47a80014081db7f00071080160822a5d0000cc804e3701280006080004708000c115027d00420867f33000108802c48e00000060801583118ebc802e1ff428000eb21fa4002e031ce000480800509080067f004351002a94a0dc004e0803a03032b2080020c24f670000048054080210d000e2c80ea09abc430000208048128530029e08000ad016d7c83000408cc01ca0801a8900f140804602916c00507b4cc400b23d1d3000560803139001b04809a02b650000e0a79fc00822f72d000060233c40084080076100288c812e08007c9006440800662536c000a0800257021d20810e08020c3000bac80029c0b800016d36bb40056,
  0x800043080009508d17900101e5aa8003c080089f00351081324e305400a408006650060bc8054080683b00115c8052082b439000078806849c5e805ce05e4340026080275501ef40801e1406e4002808008e901c3d4801ea0bfd8002c118360003408004eb0ae5b88006084f23700003c803001be3400060801855097d4080260804969000b4480520800397019b3080c20bfa88300000480844520a4000c05a724002808004075310e4805a0803ffd0043388008081304b0002a88016540cfc006639606000260488e401780800c6d071f1c81040f6c2c05e2080afd5002cc880240545b0000a08178af00021c801e08000c53ac500805a03233400141cf3040046634098007208000e575c62480720801741017b50802c080071305f968801c0800a9911814080806bfec0004c08b23a500001880060974dc0066342c3000660803b59002f348042039a800068,
  0x5c64c00f60756c0002604156c004c08001072f0f64803808001390168dc807008004d500540c80248999c4003e257c18001e0800067024e14801c3d8b94001e0800095049248800c080001f168f0081861085c404f41f5f1c00240810a4b001474801c1bb31c00560801dc5004820802e08004630092dc804e0800065bca768806236734c002a0810d93002a7081f006bf10003808324d100008080360803b03000ca48046023c28005a1008e4000e08003ad00bed8803a0804fd90044ac80364e09d800140f4d50000a08c56fb00002480aa0812be90006588072088d43100002c801608000f1126df8808c08354a7000820813001f44002900d066001360802fe7000564810e080051b010ba8802610b94c0004080f15500017480623f89000046196cd4011c08023c500484c807608002ab0bebf0805030a150004ea3f37c00b8044334000e,
  0x7e01000041e1e48000606b96400240800d8b1ddbac80307aeb0c00060662e8006e080406100344c843808f56401de080142104b2408102080f769001b6c8008081e22f0018d4800c393794004016aeec00ce01c778006608024dd0f7144802e031e900018080041908007cd0055210060080009d1c49a0800e0803c1f0003dc808820544c002008007c305f3d4801608000fb015ee880566badac000c05968c003601a16800d8042a1800640df7a00014095776b00002880b8080250701090880560812eb30003d480480cfd94000c080224b00e6e4810e080c1ff0005d880c6048f3400760824a1900096080c8080036d042e50801e0812b570005b481c008594790002dc8230080410b0072ac81da0673c00258147ef0000c08611ef00005880100800c8300ade88044080285d0012508070080377f0103b0800202e8bc0082080181d1ee7488096080025f02d0e48048,
  0x8001b100d50c80c60802c5900975080b0082d22f00007080903c5bf001863dc75c00160214080032080a0b50014b4807c72a314010a08004930edc38802a01e8ec0010081fd4b00008480ae4256b800120800ab500bff4802001bc7c001c08000bf1184c480d2258618005a82097403a208084e3000f00803c100002b94987880c0104b9800020646e4004e7aa7580024077720004605e35c000c0800833012a5c8072080011b256d58805062c4c8000a087e79f00006c803c03aefc00c691eae003f00800119998400802698cb0400060495c8003c029290004e0bfc54500000480340800053553a04802688636000120741bc0036050350002e08000970aa064807a080120d002000817e0801669003aa4804a0807027000d30803c0800373021568804c08005d1003ea08080081039900362080c00cffa000e2026e440086,
  0x80144d0ebc208074082d7070002f8800a048e7c0014080007f026674805208018c10909a8856a0800f170011f48108080337301a8a4804408380ad0002bc800402a1ec00180800a750369cc8074020b54001008012fd00a97480320800175386698800c49d0b0002a0b84385000004804008193a50022d480320800043080006b064e9900c008002a1011dc88018cc5108002e488dfc0080638a2c00400800f6b005274807408038c502cee4800a0589b00024080007f0800445028279000608001cd0152ac800e081e58d000200803008b354f000020805808000ad163f50808008002ef01a0b0800a1418ac004a020b180006635f0c001e0806fcb000d0080100cc960002609744401980804b31004ed4807808009556d685c805408024fb000cd48078048eb400c4080ab0b00120c802c08b774045c01cc64017e1561f8003c601ef000081b0940005e119a9c000e08001f708005d100ee190016,
  0x862e090000308006080002b080003b15956500142a1e94000a0800e710316c880122b338c0014d140c400060800509012a308010032370001408001850800269010c490084080007108003550d7a8100120a1d5c1000014801608008bf658230803008000891b58508050020d5000fc0abaad100000880d008004cd29cc28800e080a05700151c803008031ed0190c480060800a6f02a61080840cd7a800c62ecc24020208018d700c9d880120800e21336bac803c08017410fc4a4802008003b302e264852605ae10002a7808c4004e0dd9a0002a03e6dc0008391f84004810424c00460388e0002608002a502060c8004273d2c001208004810069d88038082f8800340803ec9002670806ca41648004a0802f45000bbc80a00277bc019a0362f00012093e31f00001481f2080ba4100161880280365b8002a080101f50535c80360800a99002ec8800e62a97c002a0802ce90016a88004,
  0x80003552a468801c0801a3f00b280801804d79000066c2e8c00182b18ec001e0800d0f00b32880660801c450078e4801808003592ff22c801e08004450163e080601378e0009642caa40042080001d0e23b08012083317300033c805a1aa408004208002f500894c800802dcac0052080183b0046208060080e1f7001c20802a0801b05000b4c800c0802b7b05d7448018068ae40078086c6e300002480a4080509f00ddec808401f47400ba08005bf04a650809480989800f6080004710e05480c203ec18006a08026b300abe480e02ad04c000a2e2db0005408033c10005e8801e08066e30011c4803208002bd008cf88010080281f0050e88020080464300039880040f19e000080803d7b00b750801e08008e9449f2c803c08007e1038c74808439c61c00f4080f07100042c800e31d87000a8080017b0b9000801c0e479801a0080026b00ba2881180800053360e5883600546d80114,
  0xa1fce0005a2040940094168c0c0038157604009a0557a0011606adec0048080045d0325c48030646504002a173210000a0370d400122a082800200804ed7016a38805808005fb227dd88054080009707d2e08044327b7800789d79c802d00802abb0014488276080a6ab00018480fa67d89800020800d8b004e948010aca18400489aa91c007e08003771aaf48801807f4e800120800bfb082e24800e0824143000328809c0800511bba210808a0800c0701e9d48214024c84007208006552920b0806e5e1f84002808011a122dcac801808783eb00018c805a08003a91dc1608066080276b04c7ac816208009ef279150804a5768b4005a08069f70077c882520803e65000e3c80fc01a77c0132169ec800040801c2d03090080120832e030000cc8006080035546ecf080540a76880050080854f00c958808a03fb9c02ac95dfec0132,
  0x800377005ee0806e08696bf00002c80a867da9400a2080036d08004b100575101a4056cf8004016da480048026c2800140b0f9001f84b0400011e080013908005810168b500f00c9e64000e0801d090458c8809a080030516b36c803c1373ac0024030a14002c0801bd9000d3c802e080741b015ba08026ad27d4006c1464dc00e80800fd12807c48206084fbd30000a082bc08018e5003b88803e4f5304001001e4bc001a31fb08000a10000118d4224c04a0303d0006a080003508001eb08930500f00801ff3007b6c800865b96c005a11112800940813c87003b108002040d240046676e0000205b4a40002408002d7050de8805208003d1007a0480c808001a308005ab00fa7d00661762a800a0309d0803420800c5f05421c807a080102504894081080362b000fa066b4c018603375000141e45580042d5d96400640804b0d001f2c800e,
  0x6530001ae069594001a3a52b0006a0800557463e6c80141b371c005a0804e9500e9c0801c033948000c27e61000cc0992e8023a08030cb00249c83060800a9f00b3588048080132d033888801e18e5d400c20802b6d008d9880360803b2d000ae4803c1ac474006608085a3002be88084a4de3000660802485091684801c020ff400e608da5450000808030080018db5f2208078080b33f0082f08030080388f001070808e0804f490004ec811a08324b9000180805c0801c3304541880060801b7300454c80186231a4004664a10000620800bfb00e974802413447400fc080250100062c802808112550007bc80140801aff006c5c8022080bb090002408032240d1c0006113a5000186ac1200064083d0370001f8809208000e525a4a48154080020b010a7c80b6094120001608540e500008480c20a28300004080014b032358800609fad0d00000c803c04da240042,
  0x825ca3000080800a681dbc0006131e2000560a6fb400305d6ecc0034b35d4c000e1d61b0001808083d5001060804e08013570021d480de74e31801683a0da8000a02c154021e023f98004c0800e6b036e70808c08047bf01326880900800083080011b181e5900360810a710009bc817883bee4009cb816f400500802681003f34806408003c702333480fe080043f08004930093e10046c8c13c00421a86500156c5e2cc000c0801fe100525c801e5717d0004a08c7a3b00007c803c081895f0001c480400c1b8400020b8e40005a080044900b23c804635a180009e1b082c004209dac00066895274003c0801f1b0f3b9c8040d08f8401942871ec02e608022f70156a880c808b9a71000028817e080977f002424804203ee3800184c8a6800020eb8bc00600832ef700062c800c080434f00050c80d808083e7000cec801e,
  0x80052f02a794804008008a500a9bc805008017e1029f84801c01e8ac00440800cc70aab0c80160471a800362bf10400426fdf3800a201aae4001a01b37000de08005cf002b0c81600e3fac00320800f4f001cd081d4080007f0800665034f59007608003a9080085d005665000e08007eb001fa080b2080010f08002230b3f4d0320080035b00678480342850cc002a082dc01000600800eba30ac00220a662000149aef6800300802a6b00eb788118080005302bf98803c08003d71b8550807a08003d1005cfc8024086bd8900003480224953f0004e080010702a51c83360802e1f022e18805c16efb000fa08016e5046464819ea04400002008011150e2cc0802a04c864001e08003cb02261080948951e8004426018000240803cd100078880360809e53000934802408046d300e14c80220ad7c00024021a38005608012b30b11fc801c0800427011e5c803208001c10399d080060801aad002ccc8012,
  0xf5070005608022f70015d48060093f34007c080008b08001390759850002038f18002a029e24000608002339c1ef8804c08002b302acf0805698e0040304080017f05901c81fa1adde8006408235750000c08090080011b080013307812100380801565003b50805e087f00100006c806e02e448001c080b8a5002ee0805c1f6ce8000c1b943000e4080152b0cf638819223c89c001008003f5004074805c08042d3001904804c02d114001e0800fd13f14588048135c1800180801f5100b238808608c234006608152e1000be0818a080099b065de4800e0865aa10001f080220804159015eac808051f5a400287b1074003e0ef6200058080003b219b7080fc08000f11147c8804233078c0176080082900353880dc9fe19000a208047830018b4804e080671300063081dc0812247002de8804808007c308007f7002a5900788a338800b8122ce80152c3faac003a0800293048b708026,
  0x267b000280818c7f0000c08048466110000608057af001644802c08003473f92e48028083afc1000084809c21c7bc000c195cfc000c080753b00f2f48096bb9008008c0802f75008950805408029830129e8800a093c5e900000c802c019fe40094080992900b3c480140802ea3015964809a08001750a6c38801a0802c770090c4800a080fb8f000e108078080004f045600802a0800f5b10c44c808c080474b0066ac817208004c71ce1b080120805c3300dc8c80362a56a0006008002590b14e0800e01b1cc00461cc72800380800443169fb8804008011590f5568804231194c00200803f5900db9480dc080123104c77c80c6080051bc95f408032082074100134c8048080b413002f5c81b009559e700002c83e83a5d8c009243ece800121a176c004208125030001d0801c0801a87003d38805a084b3a900027c806c04bb0400360800107080040704d0a1001e0800cb9326994810408024b50148b4813c3ded5c002a,
  0x642cc007a6b0558006c0809299002cc0802420e358005a08002c504924c800a08034c9008af0800808032ed002ae080640802b330280f8800c03eac00128080015b080052901cb11000a0800dd3278bd4802a081cf01000af880020800a130786dc803a01d070003808747550001608060259120005a0bf36cd000004823808b6bfd0000548026080001d09bc30809a0f1cbc012c0e86bc03b6ab9e68000408007cf06f3f0801808005d12597408002080179f00368c808a17804800b4397e40013c08000b51095a88020082410f0000c8801c0802a6d0012f0800e0c8588b000004801c02c6dc0030b298e4001a0818d69001a7880b81fe828002c0800e57006320803a06eb2c009802a2d40006081e38b0002b0809a04bdec0012080002b080044905c7d9008c01b58000d00804c33036d20801a08004257cee54802419d00c002801bf6c000e08005d503d5c88360051c880414,
  0x800df30123ec805a46b55000420809113008fec80040ac28d900000c80140414d40010080085f0aef3c802c4cf274001c080037108730c811a089a7ab00004880bc080033d00500081c21cc94c01e0535f84004603e0d000120800ed500eeec800c08007090c975c802a0803c650424e08030604140002606d7ec005a0800b5d71f54080064266dc0054055fcc00ae0805c29005090812c080521302b43880a6080127915786c8018c6d83c00aa0800de50026a8800c1486300022087ef4004208018a70025c881080807fc901375880ba080078d007a6480a80801471001b3c813e08000e508002cf0897d903c06178f8003e01decc002e08021b3000a80800e080130d00cc34801c08003a9258c6c802668fc200016084bdfd00030c8026080008308004250a3bf9000c3ba3d0005408038c9036a28803624376c000a0801bd10443e8807ac708bc002a6db5e002f40801d5d0754788136,
  0x8005ad18194880160800f25006dd480140cc5bc00f47e21fc002008000bf07c9ac815c0802dd3040684831808036af077434801601e4080096035d6c014c54404c00640a733402ba1d970800480800b3f0f0aa880100801afb1024f8803c08033670004b0803e08048ef002a74801c704a54003c08087bb00db24808c4c02ac002824fc0c000e08012cd01d6c080a85b8490004c04087800740804d81010d50801c080045d2ba14880500818d6d00033880c00800949143bb880c60800fad1a88348076082011d0001e0803e0da5b4005823139c004a020ce0018a0ff1ec00600800e710285cc81020a0128007a086f06b00013c825e0890a8001e0828c250001f48274c681fc002a0801ff3005fa0803c09b02800c00cf0d8000c08000e9010a7080684733000004081e74300013880fc0803923007b008090082c200006082b1bd00006c8008,
  0xc7d8bc003209b9497000010807607722c01688d183c000c0f50f400382857340060080150b02d84481e60803e410033e0814408004190204e880a008017bf005d188008081d4d1000818801006895800320801475001bdc802230a380007e210ef4000e03c878012444a12000e008029750beea080040c0f78003003bf88002001d378005a08006a1011dd4812c7b1bd4006008022b700b18c81960805efd0009c0827c8b3968011a080b735001d94800c080427d0003e480c60fd7d00002677e7c00040a6104003e0557080168080513500755880160b927400320800d8d0279b88012581d440022251a60010e080a8d7000ccc8162080008309f3c0809c080148d0019f880080832fa7000188800c081c8fd0002e080224abe3c00423bab8800140800511018bb0801208010af000ebc801201e6b800721b9c1c004e,
  0x8070630132a8801e0ad514001a098381500002880dc024ea000bc0360c8003c08050ef01ecb080044d9e98005a01af4c0044055c6c003408012af00270c800608005ad11eae880249caf50008c08004a3003c98800471c7f003ec6cc9b8022e0198d4021c1513b40078027344003008113ad0004fc8046080a105003648803c0800823af12b0800208000891917d4803a0800107080020b0526690042080022d0c1a4c805039d2dc0022ad1e10000c8ede380012080035f0127a480420b3c10000686a36c006c0800373017dfc809c08004b101929c8006080033d45ce28804a8aa18c008205cf1000121211c4008407e21c000603c528000c080024b08006f70085e100a8080172302f2b080c808024850bb1c0801615a494003890d9ac00040fc92400482602d403421400e801324a679c000e080510d000b08809a,
  0x800209022f2c801e08010852702d080300800fd10040b0807a035b3400580800abd00b70c801402074c003c1c997c001e05f2d001060801f510250ec801208009c718eca080846c5a18010a1664cc006611555802fa14807c01200801b250275748096a8c7a8007808014a1018538800a05fab40012080024100ba30805616f4b4000a08026c9006570803c042ca8004e080006109b394806c1c2384005a08000c1080023301329100020804d9b025f7c806404a6940098080107b00115480060800511302438805808540bb0000a8803cb534a000ae1fd37c005c0807ef70068548414056bc4046c0800ec300279c801808454d3000084800e16fd80002408001a5013eb8800a54bb8c000e0817c1500009880c40802a130d5a8080082c2f3000c601f5a40016080857b0098e880200916e8005e08017950021cc803e08003b9008fc0805e08cd3c3000024801e,
  0x872fdf0001ac806403af740026080986b008750801603a134000808003550f05b4801c16f80c008c08017c902dcf480240801f850b09d4804c08002093961ec80180801cf30095f4806e0edb3800e408f762b0000108396482ccc042c51ec8c0034080128f00d2b4804ac57df0000a1377cc005a03f618004e409cd400020801c8100533880100801eef06fc488002ab90340082080b5690003608008b40cd0007c0800a973f8f88802ccac640007049fb60000c0803925000978803c2dc8d000740eb388005206b4540014081125d00017c824c0800f0d1249c4824023240c00a8080f6dd00022481f02b1d54002408001cd03cad48072100003532a04880600678a8000e080672700052c8046663e40001e08010f103ba8480140800977001db4807c27924c000808008db14ddcc808205145000780801979008ca0810e08001cf08181c800c,
  0x800a1302f770803a08005811a4fb4804e08004a926fd6080140dc8b80028025cf800022ee4c4001c0801ebb049824805024f0ac005e0845059000270808c081267d003b6880e80cc4f8008a080187f09384c8012d2cf30004408003a90b0738802404d660003cc27038003c080017b0264708030080121d00ad9080124019ec012408016d927b5a48012080040903bc4080180c7e900062047164002a206038004608031ed0851348014082e4ad0002cc80be030c4800601ef9d800680801093000f3880cc02cfe002500802bbd0b2980805c0800e9500f338801c080004304a97080cc080033d080049d00dd59012c0806947002d60848e08007cf3c521c801e08029e901646880280802abb005208802a0801511003b6480500c7f6c00640800469068c94806208011051129e88090086a6a900009880880331f80090082cd8300010880560800fbb00bf54801eb9f140003633fcbc00a8,
  0x73d1400300801dc50039bc800408002690093fc802c08006fb3741d4800a5815e000140267b8002206428400740ddce40216080047f5dea2086402ab6a000060349440066145ed8000801a1e800100800e1d3c622880360803cf70020f48002078898004e585bd4000408698c30001148024085d32b00023480180802755005c3480140c52d07000004803002e8c4003c0800df3015374802a0e50e8008e02c964006c36057c001e080233500c6a880123df644002aa7a750006c613c08002a16a24400f825ebe4008a0414a00006318e44007c4672bc006608000ef08e170801808003d711df60806e080003d080004909ba1d40780809f73000274800604a1c80004080b5bb001380807e0801df500792c800801c2ac002213daf0005c72beb801d2080033d7dd264803e081755d00141884ba0800191009cfc819a,
  0x800b6f0b2720801e0807897000f448046080030101486886bc5f0fe0004008001c107b5a080380812b350002b080640800943001ae880200ac828007608009ef18bf7c803e14294000120804fb70009a480962f4f10002830c720000c258708001e0818f250004ec8050cfe8c400762800003773f40801812045000623067cc007808013810076848078080006b1794f4801e08008230ea650801608009f7002cdc801408099850089148094080083f001eb480aaa93c60002208002930079d48014080e42b006b0c803a08005093e8b00805c08016d9000c6880fa080032b00a89c824e0a5b4806523a1994001e1f4ce8001e055af40014089be6700002c801208016a9009290800a2bbaec002021103400421e93c800100b6dd800320801b9d001a448088080009708000fb953095002a08eb76f00003080382a69a0000a01adfc004a080c37f002018808e01977c0134,
  0x8062950006a4824c33889c002408063b3000284803a08b8c67000030807a08002390b0f5c816202a488001e08007eb003a7c801008d030f0000848036081ab9d000330802c08bf95700009880165e86e400a40855a2f000164802a263ef000040801dd7036978805401f560001808067370006f0809e08009ad26b81c8046080010d02d528802a02fa3c000c08064c90011c4804e082df9d0000608042080325d065fdc802408033350656c4807e08007f700787882782a1178038e080010130200481b0080756b000b6480ae0df3b0000e08005bf03ad14800a46e1200066154ecc001e0800af3038bc8806017a6d800080218d8002e041124009c0800a639a20cc80203408a4000ca7d0f40018080052f6708c480427471e8000681be2400a853d524003c0c72bc003464305c00fe05c2f0006a08023bf001374800c08035bd00603c8096672558005c,
  0x8147bf00198c801204618800060800fd3012aa4803208002ab01f288804c0800d0300780080860626e4001e08000e507f52881321002d4011a0801145007ea080f08bbec002142c7078001808017a50d6cc8803808005ab005a588004100000d32f97080241d25d800440298a00034862c080018087f60f000048813808003fd3c25f880540802ce3014010804288a61c00fe0800bb7005350804c196d88003e0800e5d002704811a722b28003a1fe39c01340287e400d0080027704ff8c815605fa0000140a9858008a2ae1dc0006080034703219880c4080008b01f1d082d2b55bd40010bd3e4c000204521800cc0800e9b12e9b0816608560a5000084806c0803e870010a480180800c9d0135e480680812b6900307c8006080a0fd001760800a046f5c006cbef8cc00080800f67094124801608808f7000048805009fa5800c0db3c58038a,
  0x801c2d0052bc80a2080e749002550835a5d5afc013812dc44002418ca74002c6aa0d40012082337d0003988030080022d024a48806608011a102eb9480ae9f4220004008091ed0002a0812608463c10000fc801a08007cf1ac720801008000e5028080805a02586c00240800f6b1276a4806208136e500364080ba7e09ac0018175dd4000c06be04006603e5d80048080078b219628805a42b20c001eb130080006083a13b0001048084091c50d00004480e808001255066dc83f8080dac300049c808a7c6bd000060806e45002074813e081b08001c08001b100da70804e0815ce5000534803c0a50d9900000c800e08011fb0032e0803a0810f3f00030c8002ac19c8001e0800a2116f4bc800c05065c001e0f77a800100809271001158802a0802f6f00051c80c01d508c008a08022630efcd0800c080254b0044b8803211fb24011e080020b00a668817c08033cb001d6080fa,
  0x81fb7d000288807425e920001608023f90031748032080040900e65080300b8ff003244350680082083ab5f0006e4816e08013f90158e8809c0801e710007508038080205f00afa0800c09d228001e085375b0000bc800608001af39d70080be1568f4005a080976f00e37080b6041bf401e00b3aec016208000d302f5a08088080006d08000a30a965100683d9700002208d3399000024802a6585d800840800425c77ca080ec0806f8501c17881301c2c4800de080164f0089ac815e083bb8b000110800408024790d6e18803c080006108001370508b1001a08030d1007dfc801009269400d4084edc10000a4808a02cba000be080071f3de5dc80fc08004a30228fc8056330d00004603db54002a0f5460006c08a218100001880ce080127900ce1480187b3094002a08063f50238e88036285c8c001c080028300b4248002074c80005408000e32191b88024080fa9d0003d0803c080051b06b3a880e2,
  0x8008210020b880080cbc380006063ecc001859e9b4003a086bc8008a0800a390617dc802c0804bf101cc94800c03cfc40022db91e0000608003cb00dfbc803c08017f3000a2c808a080080f0027a88056080010d073e04800a75ef28001e066a14001402e10c00706e4a740002081aa37000d4080760801c190034bc80aa0800e3500c080803a080b56f0001748048081624900012c804e0800dfd02a660800e080103f05fbac805a080325d004c708088080438d001500806e08032b70009ac8060081c7330002a480060800ce50930f880520801c9905333480f8032dd4025008009ef04a6c480d82dd1dc00ec0851d4001c0800c070077f480140de514003a080670300115880d21acf3400ae08001390365288240080309508a4f88068040e5800060800097142b5c80b4351b3c0034b238b4001a52d308004208030d70029bc804603dde800780803761000f188030,
  0x801aad081b988024080008906f910802e08004c10abbc4805008026ef00856480d010767c000804d29c0040080275f0c1e3c801408003d704f294803a22c7b8000c604fb0001a6efcbc0028081f4210004ec81b00938419000024825a08495cd000088808adaa0bc0250080029308002dd01b415000e08007b5017a38802a08008510a72c480040803d030016748038080588d00f71c80b42b2dac005e2671f801fa080219702141c800a68d990002c0807ead007e58804027b2c80020081861f000c5880724cb2b4002208000d3019770809c0826c530003188026080221b09db948184080066500e22c80a208019c701b1e080c008cd41d000060804ec795cc001408ab42700004480485ca6a40006080143b04858080161a4bc4000808045ad0084bc802a1f471001980805cf900c94081aed7b46402de9f1c28005e023afc002c0800b8d426d848010094086d000024815e08054190039c88268,
  0x834c4000e210b15c0002048ba8001c16fbc0006c08000f100ee38803c225270028a101174002e0804ad5001f8080141ebe18003002fcc800d205d35c04a411f15c000402d0e4005008012af001ce48058080203301db7480140805053000fd4802e080119b02295080781c82400054055968002a0b724c006c0326dc0014081a7050001c4806a7485300006ad790c0032080b69f0007008058050970003008000df0121b080260801c4f1059348040056664001a54ccb0001008004cf00c0f0801a11623c005a08006f10cf1e8805e033e7c0134080296500f164801c07461c00a43dfe1c004c08001cd2048c4833808020fb02bcc48022080016f080024b0387d904ca09948ff00001c803608178af0002788004044b50009608041330096e4806008036f700d92c8020080100311d4c48022080003b080004f03e28100386b9630000c,
  0x800ae500544c80720800ad9107e00805e0803ed7000444806808076330005e4804c0800d6900321c8054087f9c005608016b5016b5880b47a8ba0000c080a207002558800a0805897010d4c800c0a649c500000c802a08b1a8b000048807e08003d100972c80deae68d0015c3234a802b210ea8c000cd453d4010e02b38000142283b8000c080198102e240800608bfd59000014800a08015910023a08036027414024c93074400f083ca6c01980800035080012573e025006816525400240800e3b115814805a0ce54000307267a0001e0817a8b000c5c8036080bc6f0004b8801e08001c100816480700856de30000fc816e071ac003e613d3cc000a504120005c024ab8001e02281c000c030a7c001042eafc0056082ea7b0006c880060800089080025903cd0d00180807aa100faf4803a133b78000c32cf40006008003a100690080c64182fc001a,
  0x335a0c008008003a91d76348006080fc79001af880460820ba50000cc802a0a39f8002a0c6a44004e080023b00e448801e20655c00e4080ddf50012e48114231084015c080068301e5ac810e92c80803fc08000e50f2e50800c08006f12d211880320b3ad40040019c74001a908ba0003c0827a870000b88040086128b0001088020082f447000578804808002e70098188024080013d08004eb0141d10084035098001208008712102e480244d66b400220c7338011c0800c5b0080608058080009d37c17080c683d8ac002c0599bc00340800335005454801e0800593014b088044080201d12bda080060800fa103d0b480180eb9dc000c0800f670684bc80c63899c000dc080cf8900139880b6047b8400ba03581803ca080154100a01480e6080011508006230179f941980800125022078804c080015d080018d1a9b810036037fd4005602de68002273803c000602fe98001a,
  0x14f9e800300800a310060a8800208017b900ca048006082a7e10001b8803c10ff90004608008db01179c80c609577ef000018803cbafe4000020919d17000014800a080015d013e4880309b833800d808002810800709006a09003008001b700fd3881dc071c800040054c000240061c8002a20e023400a8057a1c0054087e2710000bc8078450bbc00040804ce1023bec80020816ec5000b188046108984002608025cf0044f080360800517003efc80760242e8000c0807897009300804208000b50a04dc80320800eb90036f88048080005908001cf0801390078080bb6d0021e8819208000ef0140ec81ae08023e30ecbc88012081b20500030c801863b73c00bc08ea7a300004482c4080050b008ffc8028061ddc0036a96e180012082a79d000414800808028d900071c803a08003350e7960804a0c3125d00000481f21276180084650ce0000a0806d0f0012cc80264deb8001262ca6bc0028,
  0x111dfc024a0b379000c601bad40020080bb6900170c811a080011908001f30245b100c43618a80060a920d80026080af9f000934800608006230091908024080085f022028807e15d5c400cc080048149086480460800f250018a8803808022bd0010b88004346a10009c08ec38008608253b50005d4832a08005170fc21880ee06bd5400260816ba9000230808ebed85c00380800f31013aa4808208000714892a0802a0801039002d3c814a080006d08002b302a73900c0080413f01a5c880d801fea800a2080062333a98c8018082db53000144801406e584000408002810255b4800e080955d0010288016080ea89003834802caef304004808017e10010f4801e0742e800167a10cc00265af140001808006fb118b108042273b0c009008fdfd300002c826a148258031e08001bb00a47482a608007eb0038308040025d70003008002390b739080020811fd1001594800c0801ead0484c481ae,
  0xa6864033a886c38008a0802ecd01c95c803608001c100b9b8807a08114bb000764802e08004ff3a68a880120803275001adc801803d224009c3b322c006e08dcde7000070807e08014e700406c801e3bb10803640802a830108f0800843f1c0003c1ecf08001808028610a3c588088080f46300052880960810b5500021c806e08009e3008c00800c0807b5f0041f8802e0806db10074ac801a080076d00a5988036c4d054001608018770021c0801201acc4003c06179400d20800eb7001f80800c0800cf700f528814008085a500b5188030083cd5d0002988090080002b08007370841b9006643d57c052e080008908000bf05ce4100409fe640001232bdf4001a080fa3f0009e880fa080048b0167f4809c19a5a40090164c1c0054068f1c0042080022d0068d080ea01b00c005601a710000a080160f000c9c81c208007550a9a28803e021fd4002a0806c590005488046063ce4005c,
  0x2a75c00126cf7800008042ef0000cd85a980046030aec0026080016f2db68080044a50c8001e08066070002ac80620ed8480084223bd000540800d1f001ac880060800bb9afd73480a8083deef00031480241f3b94008408f1d41000014800411859c02720801297001270801808111df000d008064324af8009e08045d9000454836c355d8401b014fe9c001c04461c00420800e9b1be1d88024053ac0001408000c108001c10177c900302e1bd8002442bd10001208007cd05f0748012080d6e1005668802821be980012080154900575480deb58ee8003c080049d003c00804e0800f9500504c800c08001df013d94809008046b1033f2480922ab5480016d36be40006081ed8d00045080200868ca700019081980816811002720824614b34c00d60801aa70ba078810a082d59900017c8016432408001e05525400620800c9138e5288036,
  0x6de23400b0080fa5b003b84806a0e3c8800080850a01000038802a66560c0066cc57e8004e049b7400f41fff8c001808002d70498fc8002080011908aac0801208008f5001bd48034083db5900030c8032bfd4700046080045d01eb7c8002080199304ad40802e0a8003d00000c80e008030710373b4817404bff40654073cfc001209ed04b000010801c081db3d000bb880081f760800a6080049d007d4c8032080793f001628800a065514000e08103910005488040021ac800120800b5109d92c801808006fd1c90ec804236de90002689644c00b403826c00160800359050af080020800ec309df5480880822645000504809c08149d50001bc8180080095916f41c808603542800100801b73201f78800c0800049075300813808024050032108098080025708002dd0105a1012a08010250190ec83a80872b7700006c80b403c1bc000e0800d1301f918802e08072cb000714800c05c10c0090,
  0x80023b017448801a08016db0053bc806a2abd90004a0800b9b00cc3480101e1a7c00024a144800e876a41800a8080577700136880f24c1d5c065484c5d4004060936c001808002f50b0e44804809329400960800d2102e1a0801207044c001a02bfd8002857cbe8001a0c48895000004807e080bb09000b188004080ce93003180800e6d8c440028080040f0041f4801a14fea0007c1913e8000e2c935c002e0800a6f0457b0802a080705700189c801808003a100438c80724649580054081b4a3000420801e0801741072fcc806208000671158a08004081bb83000d68802c080210d002c00806a08007e10047dc802c08000ad08005d103205500e2084c249000090804e093ae4900000c80b00df3b400e8cc8bd4002a083cb21000150801e0800dd539d4dc801e0800bb786d888801a1a126c023e0ad7a801e00804aed001218814c070b50010c080065b011b38807e,
  0x80013706c60c802a0803b7b0088e08008276770005a0807a7d0003c4802e0801229002dc0808001a8c000580808143000ff0811a54420c036e4b320001b608003370075ac800a0803e87008880803caa4108008608003a1023a4c802404f60c019601e2e8001827e9b8000c080011b00ec408018052a10001e08005510359ac8074080dee3000f8c80c002ee2c003c0827e9f0000948012080083f8435f0800a06f39c00200800b5d00ac3480760593d00066080556703270c808a3f651000120801d8900e58c803e080164f191810801e04228406a2080c02f00017080ac08004b11106e8802a080092548462c803295db800042c2bedc004608021950021f0802c080109100e60880100800c8901d3e8803c08001f300c1808072043614002a1e94380008080166d018b4880520aa74b700000c805416d40c000c0800c5b00b78480260847fcb000418800a556bfc001e,
  0xbc2de8005c08036530013c0806a0819f6d00045c80060806109000de080ae5c445c011401acdc0410081de81001a1480420801843002648801e53b63c00126b7c38000c0800fb3056a40801c0802d4d001f08804208004d5010e0c801a0800a1301f310805a0800fb502731c80284f1ab4006605040000260800cf700a85c80c008567d100014c8016080009d08004ff051bb900120808c9f000714800208003f50b606080040800b65004698802015a798017e03ce1c008429031c01dc08a19c002a084804d0001e880ee080013908005c901278d00a203a998013408001910cbc0080c008004250080808024397b88000408001a51395f080260800a63032474804608000538c07a8802c08013af01f70080407f728000e60804283000a94807c080019101b804828a0800d032fd458812a08164c300029480202547f400c40cc1d4000c08001b118d7c48062bd965000109718b0009e076a140010,
  0x83d0570001d880702343a8004408001390e18f0803c29f8e8006a08026cb06696c807e0800059080009507e2e9008c080055d0041508238bf85000122080c21100115c80600816699002c1481a80803fcd000bc480381b9eec01ea08002410ff648813404ae00007e0800b93002324801608003c70407b8803637b7140054086835900006c80d208001cd08006ad00c1e100500d2680000c08077d5000d48805a080472f0041b480167fff9800788b8bb8000c0800829008580802c1aeaa800720803d9100055c800602f3f80004082a10009c08007b5027c48801a058a54001c0ccaa402780800a8100acdc8166095e4df00003081160222f4011802ca9c02280cb874014c0713bc013c080003d080013303fad500209b25ec000a080003b603e40800c08016130022988014082418d00008080180829f0004808e6c0001e028ec4002a0486d00006056b640016,
  0x80006b080018d1ff135006604f06800960803e630006e48036080326b000900837a0809d310002a4819e080387101e61080dcba082800da0395e4004e268178002208088510004a4800808002693c2c24803a07380000e65b98a4012c080636700085480220f757800260800b6f555dac801208010c100a23880060813019001174800408018370038c4804a04468000460435b4004e28000038b1208802c0ca900007c208ea80038080a3b70006e8802e0810ff7001734800e1782a000100800c77816f00801808002d75568f085f445eda8014a0442d400fc080018504601480141d8594000c08007d3006614806a01c6680032034ce400247cab6c02681c45bc003c07f92c000808016eb000a04800c0801741017cb4801208004810800805003719003605392c000a080044f01f0c8802a08210eb000ccc801a08006d3008200807208003fd3bed0c80420813b8b0001b88030,
  0xc74ea80052b6e0740014061f54005803f53400a208000df015498803c08c5a3700006080247decc800140f5270001808016691a0d40801c5f737800200801dc5021a88803003e738017208033eb0004748036080676f011ad8800609322a500003c80182573ac004208001750440e8801e080026504d6ac802c085596300013c80280800b03024da480720800de500dfb0800c1eccd8001413d3f000161135bc00b6083ca7f00018880220803e1101166481aa0803d0d0647a081b6080226701388483c68bb018009808001c908b1c8801e08001eb080025700ce55002a586c5800120802231014cbc800c0a94a4007e55d050001008019b50309f080080800059080006d0ad781006019f0c0008208035d5052cd480020800fa10766d8801c0801c0900eb8080180804625001b908020042110001839ee600036080e2570008bc806a0800061033d20801a6835f4006c08017c90db62c8118,
  0x40f70400c609f348000c08088ed000690806208001b717b32481f6080061fcc0f608008443c900202443e440080080fd9700376480b22f9c88003612b85c00120800f6b3fb9e8806201fc54002808022b704074c800208001150800265012e8100780800ae50f3070810e0801337105824802a43b860003408000c108002b302f809001e0801b9d06600c804e0809e3b000720820408001bb1088e8800608d744018008042c5049d648144080017f01e1ec800277044000600ed080001eb4a0b40078088622d00008c800cb2975c00120a8598003634403c009a080112d0ac24880180d756800320800277007f248016081198d000468809c01d880009808097f700049080600800a8bd62670807808005d500482081501f4c0003c604c7d4015c080d0bd000b6c8010080595d00906c8030080026b128424805601c1900054081832f0000b8804c0800d3d0012f0802a080013301368c8032,
  0x8006fb01c7b4803c3bab14003408093dd00fb1c80480803ca7002a8481aca40f0c014a08009fd002a1083000829a290005f0807802b2a0003c0800d4f223558801c29f8500018c66cc00002112ef4002e08006d901bc60806e08bee2500001480180804ce103bc148024080215900314c80220800a3904822880780803745000a688012096eb930000248012080000d08004bd21ea3100180824a9900066080720c5424002a080078b00afc8803608001a50293f480180800097626d3c804a0802867001498806408010c1431fd0812c0807ced001ff880260807c3100166c800a0705a8004808008696b3838801e08099170006e4803008004090040748018086caff000024802408003290079a481620b2410001e0866a010000e4800e08002e3278c1880480801db3003bd880a00d65d8001ecb52b4008a4dc868000208c803f00001480760803517054ac880ec08030370245f082b00800ac1004a7080980801591000a40805801d0d0004e,
  0x80230300310080185a9b90002a0830cc005e08049d30006c0800e080375d004f348108080179b000ae483b802732400381318ac001c080183b196104809c08017cb007614802408003fb03fe1c806875d39c004008013ed051c3c803801ca2c001e01b400007e084273f000064801c3095f4007a081ab130003e88166177fcc002408020b10043ec80063985c8004a0804f8700368c8072080ab0d00044080a05f0400004208068d101d0f481d008156bf0005a48096027490007c8ad5a8018c0802983002ca08126702c84001a08002ef06e120800c07fcd8000a080aa3b000dd48008a201cc00b402cb9c00520245b801d403da70000e08003e5080052f00a3cd006c0b4e2400ca47cc58006c080004308bdd080660800b9900261c803e10e6980022d0b8ac003208257b90003e080f608019790012dc81860816d3500062880120695ec006c,
  0x80202d025620800e0807489000a94800a080094d0032708018080775900774080740800ce3002bb8803c0824b8d0003e0801208727b100002c80bad8a3e80034080018500f1e0806c08006f72ee138820008003c70ca46880ee04cc2c019ace4008008808000d3278d48801a5f0dd400280875fd100003c8096080011b9be6c8800e12652c002e0801a7b1872c08062080edf10001b480880807d4d00d88480620b0f4af00000881c8104a08003694dc24002408ca340028024c6c0188d869f40112398b20003c0804a03024b2880960317dc001e080017b37a880801408007790137c8808808002b30075a880da0a291c00900817ac001c0800c250efa24803629c010033c08016f7034c988006080568f00384c805008001070800685011c8500040800b8d02d144807a08fffbb000010802e08002c553ee5481566e0e080002100006b0c03bc801e08007130800943001fe9006c0f11f0001e08002efd6a3ec802a,
  0xb4b1c002a0978d8008c10000434d80a0805217a6fc018c08000fb04730481c821a6d407ac22332400280800a8b4e9bc4801e0800eb113167080140ce638000c080076103d9f0800a3067a400020462c8005808257530002588014080410b000500801621c6b400060800851021858802c080013303fa10802a0274cc002219f158003808001e708001eb00a74900183e44d80004080a40f001c5080d80848cbb000180800e08002bd03b94480060c6d7800160b34fc0032080f067000208800c080199705fbf080160497940078032dcc0042043350003c0810279000168810409c8b000f40800dd5062628805a31e12c0170081157f0019fc812a0cf6c000680255b0003a0802a6b004bcc807e0ab48000ae159b4c000c08058d50026dc80300452dc00ce09b26630000108004621a6802cc034730009004eef00058,
  0x19df4000549fb7d80008038e78007819dea8000c6a23800166080214100182481f4025ef40118080036d0e8b0c80fe195da002760800b23001d44800667004800180a1ff8500000880420802225003cdc80b40817275001cfc803008001af07b5ec800408053ab001fbc803e2fe4f80028926b0800540800043200c70805a0802b270a368c80180800ab501c8e4801e0827cf7000d508008b13280001601b98401aa08000115a7e0080fc0f061801c212bed402b408520070000448244080e7050007148008091191d00001480540806fd300295c80181ba28c0028da89a4003e080a9eb0078a0807c05092800180800f43091908802a0800b930c1e6c801208647c50000c08024034ab8001a96517c005408143d7000184804c0806d930024cc8002133480002401fc7800840800101c5675080222e4e8c00560802a8b00104080360b5d3c0004,
  0x8340c001231cb7800f20800a75003e3c8118632b5c00a82fa9fc0030080097102a42c80a408003290800449007125003c080015b427e64825608038c900808882e408000c501c00081e608012310ef5ac800a0822d77000720800e0801ddb00472480c082118c003619d2d8000a050ae400020806521019a00801c06d458000c08016e101167080681074e0002e080a3e100c06c80120344a0001e080191501ea5c80241e1e0c003608046c700171080240802e9d0076f8808603c27400ea35be3800940800a39167e2083aa080d5490006d4805e31c0b0003c0eb7b8001e08047bf030504803008100a300099c800e080850d0032e0803a049ddc003e40c970007c0800751014178817c080032900a30081f00d49a000360806791000684802008014b700a3ac80180802f5101987c802e034878003e080fa7b0012c480ee08009494490d0806608090af000aa480240947c4001e,
  0x143864003404994400267a9b18000c08885f7000050805a080327b008534801c6bf0f4004a080006102f4708030065770001c082b3190001c8836c0803e0900f420801408011fb2c4b68807601df7c001a08234d1000e6880340800377005190805c2835b800120a35d4005a080006b04af60c048719ef0002e0800955002d54800c1fb0e40002735ad8001c067020003c0d75c800961497cc0008084554002a08016d3011968804e05d6a4002a087e841000028802a0877f401ba07f0e0002408008c3002e68805008000b319098880be0800aed233994800206794802ec5e4ca0015e5f24a401269636c8013e280000726522c806001b26c0144519d94001c08006498d4104803c0800dc70214bc80020801931128320804c2cef08004a08006790032fc803a080055104bf0080140800119067778800403afb0005a,
  0x80f2ed0007ec808406113400d40800841225db4840e0803b23025648817a0801af302030c8022080028700a5c0805a0220bc00060273000006080a7d100cffc8068864e0c000a08002332d47d08038561aa00010080009d08000f113e481000e6ace8c00b8082b0af0003e4800c0800fef00b61c803631ce3000240801b6501cbd8801408001390800185027b01003684cd0400cc080ce7d006c7483a20807897003178811e08f71bf000024803c06210c0018083ff8b000504803c080023b57df5c80780802a8b00059480020807efb0005c8805208fd675000054802601b7d8001c043a40004a080051b00d67c80c43cac74000c080430f027d44805a08000c70726788018080bae30001f88012abbe8c009c1405d4004a0a732e3000008803a26190c001e16c6c8005408024dd008b20800e08006b905597c800c0801349004b8c804008651400e40cb90400d40831a40094080e1350004a4859c,
  0x2958a8001808018b90aa92880022409dc00580808be100051c801a08006cd58f5a0802808010a5004a70801a5bf00400ae080099b01c880806c14e5e8010e08021dd0288dc804608038e3072000820a8c295c014a3d6db80290080a4b90020f880720803ae50101cc801e1661a8001e2d0844000608006490034d08046080056502efa4805a080e32300195080260802fcf0011fc80285a2064003c0863f8b00005480660801c45003ed0800202da9c004c249324000ea35a58005806ee38008a0804f850010bc81dc080c6350001dc823e0800119210f008006080f5d1002604806217531000160800065025eb480689d1c54004c4f431c003c4feeac005008007090032bc801e08007cd002b188076080ae8f0007a4801a0803e7702d788801e21ae74000a080018d017e38805c080065500b4a0805408012c11d367880e208002830e784c816a0aa02001fc0ffbb80012,
  0x121e2001ec080efc3000148804c080285b0cf6f080660800107016cec80f80c8144020e0800175031b18800e080098900f11c80844f1a64001605743803da08095e300019c80bac95aa0001c08011a5049878806e144eec002808012c100438c8006080a3e5005f70806003a410004204ef0c00081799ec005439d48c000a080007109bca08066044484010a027880008a0447bc006a0801d090248e8800e0809841001abc804c0803661065afc8006080076d082cf8802a0800fb303adc48002094b80012a1de35c003ca71ec4013e08007dbdb0c18806e1dd97c001208068ed0014f882081e10c8021c028470000206bfe4003608000290800095d24281001e08005f31091448096a2cb48004009cc180302085d3a30002a4802e2692c8000608002bd0176c4801808007ed051f248056080a5c1006b308096080041b6cb52480cc081424b000d54800a,
  0x2096a00024080329f0072d880bc0801df90162e080cc08004931a5618804c4ec9f002b81000017080004917e141002c0802d71029458801808019450008f880580800e2143dd488014080024b00c76080300800c5b01d200800ca7c218003ca0cfd000ca293064007e0737a0001808cd8c1000090808c081c0370004e8804e0ad0d400ee080002f06d6e0823008020630016c080460803d7900786c801a0800c9500f2008004574e18001a7b29a4001e08003d119cd38801e151dec0064080175d0174548060381fe400085328ec00100800b6f009e7c80149b009c004208223a50001b8801804d978007c080259f08f04080a20aa76c000c2d306c004426080401800767e40376080153d0138308090106950003008013f3012ff080500800fa319dc3080120fca6c007c0801e07000e34805a080007f022e00805602e144000448f9e4000e6865700048,
  0x8097d3000174806802c53400300800425080059900a5dd0142048a9802b808799250000a88156813f6c01e208006bb0085588006081ed0f000814802a0808f23008048800c086feed0000208042080395b0086b48040a05a5c008408160c9000a44805a0a8ae000ae2dbea40006080a3a900418880081ab9a800240327e0000ca6533800640800a13043bc0828408001990527a8801808b708002a080040fd6c0cc803c09a64bf00001480ae034ea0010c080059f028c38818208009d90130ac825850683c00a20800b6f1da970806615de8c001c081f42f0000b4802a6c5f88001e080fe410021548042080002b0627a8807a09ccac014499e824004c087f69f00003c8014082f22100049c801c6ae48c003e070828002842de4800e6080f3c10001f480e8080067917e53c802a08033eb021978827603243c00920800f170209188070080003db3a0788074c86dd00088,
  0xcac46c002e0800655057fa880140800611002e4080a0b9730001e2080230b0257fc80ee0800c730032a08216974afc001803aa640056080eadf000448800a0800a97003eac801e611418022a080011501a3d481f80e4a6c0118021e7c0020094495b00001c801e01e2680004080aed1006ed08024057bb8002c04c1f0003427715800362e605c003801a89c004e0902b71000010808e05fa3c013a080036d0d6700801c08002695f8b48807e9d959c0002055618045045c088014808001df136818807e080006b08001d3062635003208239390000e8800c08003d14dd320802202ab64002408001bb0151bc8012080122902b3b080480806c67009420801208007730286ec8032020f6800040813ed300027080d20b814c00080800ed100314c80469b91f0006e0801da500ef2480661b330800c0080052f21d4988024080011b01aea0803401e6480006,
  0x80006108003550709690084080038f01a64080203980800006080010d26942c800c0b1eec00060803a1f000710800a1000035c761ac800c0b877c006208103ed004fa0808e080157d0161ac812e396838002e08002c500ec94805408011d7013a04806607b528001e08213fd000084803c08090230039b4800870bb44008a08030fb017d4080a20800185080020b02072d0030080009708000ad37c01d02b2a02418026489f6b00120082d40f000190815608019b10062b480b4080036d080052f00eb0d0076080049d0928b0805008008c3005d708058da78a000745f02e80010222c48003008027b3001968805a080085100b9948054080011b0677ac803c0810327000594800c019a040038243a4c000c08040f9000404803405e6bc0090086fcb90000248002180000d6aefc8801c080091d3273c0800633716400180c408c0006080062b014e988018667bd800365dc9e40030aef09c003618099000e6,
  0x8e74e700001c81b00804a450009948172167bb001d4914598002003e9a800040829f7100018080480800565424f50800c0801a03006738800261bd3c00580800f430342e4804e0b10a8000880e2e800281b685800f075da58003e080074b1b9af4822804067c001e02d4c0003abfc124006c0800a810018b4807a037f000004047b98013a140a1c028e0800053043588806008b1e3f000088806aac3ddc007203a7100098069dc000c001c1c0000608047e1000a0c808208027a70120f080388a2ec000049a77a800485335680086068404000a08052bb00f3a88042080006708001af02c0c5005008001f335690c8022040f20009209cb96500001480820a57f802120903dbf00001480ac04355400e4080027701cc14850c2592dc00480803dbb000fbc80060d4f800052080a00d000abc801a080b08d00aa688070,
  0x80006521933c8084148f14006c0801bef197bd4801e08074b9007b4880020f8b0c00420802417000a90803c0803259000f38806623f744006c0894c7f00002c805a3a6040000603751c001c554bd400fc27858c02c60c7fa8001c6105c0000601dfdc006808017090fff4c800c0801645001abc800408000a70800107089425000e41ce280034086f4000cc08112b7001e1883a81b53880276021dd40038150e3c001e05a64000a008003710af500800e088f4430000f480e210a220001416df7800300355880018081201d004508801c08040df003cf0819a02db54003a0805f330076388002082637b00008c802a08004eb28c9d080a8080076d5b46e080466ca8cc000c0806bef004ee48024080694f00138c805058728400160801ca303112880c008002a10184c880320800dd5478dcc803cd2f13c001e0803d7500c650804e080855d00457482a0,
  0x80024b00a53c80120806139002f40801879f5f000122fddd4005408d12c008c080055702879c80280800e87001104801e080022d068820801209ddac00240800c6100fb64806608229c10006188012080477d00090c8020025184004009ed90f00000c80d20beb6000323ef57c03a80800f4d090f7483c008002a502f0e4804805b91c00308dff2c00300810a3300041c8088d1ee9c0012080166920db8880380cfed8007c8d30c0003c08006df01af58800608052430056c4802c32de8400643f70a4008a0803307002aa8800c137670001a080221b04055c8016034350002608003ad03216480460800c2f058398802ad3cd040084081d27b000a74808403e1cc002c2eb4fc00ba041638013201ca84001c3b59a40504080c03b00087c800c042804003206d4d80088081f11d00106880203803a800300803001002eb88082,
  0x358ef0000822ee0000840868a800124a803c00828388f00020081e3b5000230801808045f70005e080420805ebb00049c8030080032b01798c8024019e9400184bb8840072080adcb000160804c080123701486880240801a2303d140800644811c006608040db0007388006080036d4795bc803c0800101023184807208003fb81d200802408002090291188036cdcdc40014080062f01e004800a08042cb000cf0802408000490364388092058784002208009553deea0801e01d43c000e08000650800151030cb90012082e5fd000104804e080279d0c6608809c080008b0249d080040801a51004bd8805408016450242a080b078c50005220805fe700366484ba01d86800021892bc001809015f900001c802808030ef09d1648002080004f048bc080040812c49000138800801fa0800a80800e3551eb18803c085a8d10000a08046089e2c00360801591002808800e080118147e15c800a080025f08002c5045409002a,
  0x8b6f1c00225ab3d000367702ec00246f9b940084045eac007208055d9000c9080b0080310300997080cc08652800580800c9d0be42880207fb388002e0804b31003534803e08059f50168d08058080008b08006d302ec21001e0800fa3035cdc80203045ec000a080119b1e0d5080420ab3ba700000c800e080029301e3508028072de00020038620004c080194504f21880de04010404e8080215f00fe8480d80800cb300117480e408007c905497c80ca08012792516d080f032ef5000180800059057720806608016f701485c8008080a55b0016c48072080040f00922080883cf15000ba0800cf700377480680800347004cfc80040801c090342cc80080a1b429000014800a0815b69000d20800e080023b00f39480360800e17001f88801e080006708001fd3805250028956e2c004abbc0a80096776a04001208006bb0089a88028037fc8005408013eb031230809c080002fd4230887ee08001b1278d148046,
  0x800d8100df188040080022d19c7b8808029010801860800f293836b480ac080016f08001a3012e35007e7d1d9801f403a90000c0025580001c1781e8003803642800247ea0900028080013d035340800c9c18d800c60800115011b5c804a771bd801c80801d7503d88880906100b80004080fd19000570802a080008904fc2c801e04d94000540804c570003788012080503f000ef4803c041904001a0801c2d033b38807008cd48013a18777401aa031e2001fe95dddc01a80812805002b8c805442b4840006080366d0006608086082ba03000a4c80c0080090707b7b48028074ff4001e0800aed011c88805c55fb70002e0809b59001e848036664398004e08001cd19bedc812609d3e000e008023b10048e08004624c18005601a0fc000c0801d3f04813480129f725000600b9a700004a3f2d8033e028cc4027c,
  0xda77400340801393033504805408008c3001c14801808004cd02a50480180866df100002480240e9f4c005a080047f077d48802a01a1e4000e080bd6b0001488300ba73580010082a025000108801e783dbc000e0383f0000a0800e8f507bc480660fa710000649e33c0036132528000624570c00da0802195101ca8802a08000df080020901aa7d000a16fe90008c0618c8001c080211300e700819a08014e70913b4811837acac01b0158574010e0803daf001860802a080179b000b64806c081c1cf00021c802608037070082188048089be800581c79b801fe0801b370092dc80660800a936c6f6081bc08111fb0047e880140197000072ac9e34006a083714b000318802c3d7410002e08016e5014d6c80080c1d84000c080d9d300325c80120802e37001148801e677a040012a3d338008408007510027e081360800b8934ded48038080041912fa54801e,
  0x60d4c002208004cd2e2d80803675281400e6663e980016080016f08001910250bd00183b514c003603168001fa03331c00fa05cb6802309a1d0800b80801021008148810e0800d2b007344805008022210008a480360806e7b00022081b03353c00046c7d42401f4034894001208012413a21e8801099fd38003e08003975db45c805208d39510000188026d2c54400040872301000024808a080060d016500801e080011911b4dc80780a10ac008008028f7011e548036c923f800040d4ca0000208006d303b90c80d001e15c003828fa0c00a01dccc401a00800c25001964838828491c02246aceec0066bcf8d8001c08000b313e9f080aa0800511008d5c80460800685ada0f0808c0802735060d18804205a05c002e075d980024080619300e1f0800ed88ef40006080009554b57880340800db70024c080020816efd000ed480cc,
  0x28aa000185f487000080800d13174e60802408316670004b880488d632800a80803037067078806008043e700068884fc08009fd00294080c04e3e40001a082b793000c5c804c0a3e8400380969957000014809611eb08000c0801b73005cc080d8048f10002eccbd6c0038080176304c57c80d21a0c2000400aba2000b4024f780032081ae9d000964808808001850a026c8014023a14008a05df3800160802c390030fc8050081607300238c801c02562c001e045e88000e0e6a740010080144d00324c800608013870e5800803808034630068b0803c0a81880066074c8c03b807f41c012038a00c03b616ba30001e0818d730005d4800c080775d0003a4803c1c580c006c197054000a0800115011628800c085a97f000060800608045610012fc803003cffc0020080624b012a84805808018fd001aac80180805a1f0008f48008,
  0x81c529000948803c08000ef08d5a0802008024431251e0805484f518001eadc02c000c084bdcd00006480180805aa90003448184080064905b14c81c208000650294a8800c0299d0004a41591c0088080078d6ae05481320843673000348842602ce1400781aa594003012d7ac0002080151f000ab8802a080064100bce4800a08587bd000180800808011a5094790805a37de9c001205fa28000408060bb00ac50801a08058b500035c80720896bc300008880c61a2d6c000c3bacac006c080790700052480420aff4fb000008805a44f384016008015c100b4b48210080089f00473482760f8d78001408021411529f08024d5a3a80006074414000a080483d0261d88026080030551167c80660232d000400808bf70016b080060808af1000384800e3482c8004e235afc00100356dc00d40800b0301d27c80040bc9f400aa460478003c08008db184e108088,
  0xc5a78003049b61800140800829003c10804e876e8c00120854f0000a0801b7f0018cc803e080124709c5e0801e0803b71000c94807008009f5063cfc81e61d51e8000e04837c00240887b330000d4805e08001cd007ab880500800b8d0028a880ca0382ec000e0802c1700da08800c080008b037a508028080023b0dbba08062080146b03e2b481f608001fd00dc5080860800071080059304faa5015008000c1080026b0a155500360802bbd005338801e0c8c6c1000004815a080142118ac6880503c16a8003a0801c73050724800278a0f0001c01f368007a0fbd74012c02dcbc02b00807faf002a8480180650ac002068e39c003a26305800b0080004f08000b30984390004022e60004e71bfec0036402ca800540800503004e9080aa08093c700a10c826e08018df0201c08008b49cb0006008057610261d0807e08001d31c64d48180021c74006423025c000608001cf28afa08084,
  0x8005770050c082a00800bdd00c68080360e63bc007e033578001c08009716412e080240803c29004cf880b40c975000420517bc013a0a0a68009c0801051002200802808007370192908068b0b2200018093de870000108016080006108002bd0a617d003808003d105a9c4808ed13268000811fd28003408012bf075d80802408000ad0800449079729002a08000d313248c8036080048b020118802408011590e14b0810e0800a6f0d956c8110080169300313c810644344801c807d2f801b80882e800ee3b9a3c01e2466f18005e51cc9c0050093d6c000608007133bc0e08040084f7dd00006080143e4bd8002e080274d00783c803008470dd00042c801a08008710070788054116560000605411c001c3a7a5400ce0577c00066080a8d70002e4800a080d715001860800c0801a2f000d388008080033b0b123880ea0804609019e348130abd5b4019e08009a3bfbde88408,
  0x4f1914019e05f06000160800bdd0029048026080de19003b9880220801cb7070194802007e494004218c8600004080008307498880620df90c00a20bc5100058d435e0003008000534c60808012080247f0088d4811c85dc14001014459400240f5bec001e08003b3015d80800884e99000460806a9101cc7481aa05973000901305f0049e080003b080030515483d007e080546d00dcc880120804e5f0033e480420545d0008008006a317ee50801e080857b0109fc8012115c100078080015d010f40815c036f0800908c7b780016080246b0008c4801e080c99d000300801208007738b2abc804408006f1069dac803c02f1ac000a080876b0044e880120584dc000e08009ef01917880060828def00041c804887dcdc003a03421800061f7784006829923c000408054910007d4800812cbcc001804427c005a080166f001be083f0,
  0x5d0de000726602ac00da081a771000838801e053d8c014a08001d301679880a0087a6170001988230027d48000c0800a7b0068c08010043da0004a36599c004e37b2300012082b0e500008c8028080004923e704803e08092b9001f00801e08012b30527fc80240811e99000914805e080490d002640809608001eb080020900be5d007a12de200054053c6800280efd180006a54f2c002408000bf080025f044cdd00e6087aab3000028809008026ad00795880182404d802aa0800d810d401c815e087672f0001b8803c080032b09425080400bc6d00080080035b0053b080640f289800c617bca4008a080021d2da9988156096b04000e0e4100004c08003d1025008800222bfbc007e3070e8004208000dfd302048030080028d56f42c800a080047f0609308012abf5f4000c499d1c00060800ab512e388804210c8b401b20814e670010c08174080002515b788837e,
  0xa39e0c00c20221e0000615c8740018080240b01765c802202c0a00026080025122d6fc805a0803c17006220808402c068004e09ccffd000014808257e1a8000e737d94009c1690540064080058101edd4808c08006adb99c5482640ae2240402080552b00ccf8807c080009d1da3c0800c0874267000048801e06bb44005a08b72e7000018817602fe9c009c0a3244003601e9c80034081fd77000b408002080e3c5000164802805163c00300bd5c400260840e13000040802808005f3009930805608046330149e48022080010116770080060272940072069f30000e08008dd05f14480160804d0f003ee8800e0800397004bc4802e08267790001b080063e2fec009802c8cc00761f5e28000c0d67d00042086415f00024c800620fe8000060800fa710a34c804a1a6f60000a0fd38c0012037e1803480804a87003828815c,
  0x8000b539743480120802f270468d88048080025108003d7027c190054080071322d4c080b408017cb0070c88008d328c8001e253f34003408007db004aac803008011a70564e480320494200046144564002a08611b7000180801806ac50001808292c300006080aa08010510b878c81562155a000120802e2d00086c802e0805fc5012ae080b421e0b801e05b1478006e3bed6c001e080121f0026608054d8239800462dd3bc004e01f950006c08001671dd7f8805408035b702619081100801813000c708054080577d0003f880160800c41395ae4847c081f0d500009480040805b87001b3c801a080246b006898802208008c306fec48008081f2b50017d480162d18a8006c0800287077f108050080112d3386f0803c65e2f8001e080958f006b6c808a0803b8900080880880395b800ba08029d7020cc481ec0770f40092050728002a097784002208016ed003450801208070190005c48084,
  0x813bc100028880aa08018d1006d0c8216d02ad8006c0802a25009bf0800c9fa688001c01af4000482335b000665885dc0012100002b93fb40800c080bab50045a8801404138000040800971026058802008039ef002c38804637878c004408192b5001264802a08004bd007c10801808000a32d8aa0809c080486d03bf388070056418003c0d63b0003e019754002421a714026a0e5d48054c8144600024cf875800640fc3f0000c21811800320818fb90006dc801c27a4340036080142f0145b08024080032b00967880360801a3f00c30c80783587f400080248a4001c08095b7000294800e080644f00c718801c0e217000060c8874000c07e57c0026080281b0c25008016194754000c08006a1078f2480482ded8400d8080cd810009248030052bcc001808015b50df64480020341d800640800061080033d0744610042,
  0x80d4150004d08010082f28100045080080804c79000a4080640806fe3002898803c08007cd056100808c081b4750000f8800c559670000408046250015d88006027a14009e0801337009680801c15c04800e6080208909257c800c19b1dc07e00808acb000fec801602ed88001248f174004808008dd01836c801874d6e4001201cfb0002a1342d400080801f7b00162480a8c1307c00a214457800de0b66ec009608002a5491230800a1ebed4000608002390121b0801e0aa24400260802a89000ce88028044928001e0f7eb40006082e30004245531c003c0c2cf40012184cb000240806b930059288032087e985000034806408072550015fc804a56bf88011408000673dd3008042080247d03de8c80040800e753bf7fc80a8d13ebc0098191e6c001008001a301b2c480120802c810bb5f082160801db3006c2481b00cef94019e,
  0x801e2f0008e8804e168e7c00020800277054e9880400816ed9000108802408000d308002810ebd71008ca217c8010208017b3023f7480040803be100b46c801e08865001201d01f002cad5039c01202a189c0006080178d036270805c0800dc90042b8800c0441400102c86f2c0018080010d017e7c805e04431000200809a8b00f730801c081230d001848800e52280c000a26bc0800b08bc6b80042092dff300001c802263e400010e0802f75003e3481ce0800a813adbf881d00a2aa37000008801008001f300c198804a0800cf100111480185cb094001808088eb0002ec803c083b003000214806c047414001e096ed800280800067080006b388f39001401bfd000d60a2d68300000c84dc0809c01001cb4801018b0c400180800fb3001d1c800e08000257f44408052080293f039da48054080095f0ec304821e0800bdd007288807208018eb0b2c9480120800dd501c030803a08005e7015f548026,
  0x83ea950004a4808a08043370072d8802a08001b122710c8020077314007c717f9c000c08002096bc664807a080fd6f0019908006043d74000c08016d30dc49c8058b81a54002402b17c008a22f08005e818bc700092081a863000bcc808e032a3000fc26c65800140cbd1000040800f290021788006424bb4000603d3b00030cc9e10007a0805c8900143c801c081aa4100039c82305d7a4400420387400012080772d003934800c08170e1001b3480060800115014488800c40c120009408011e7029dd8801408c85b1000050800404255802600320a80016087aa4004a080098f208298800605d97c00b80813f990000e48122024ae800b40812547000a608090080f2230002c08016080191b173cc480f80381ac017e0803cc703ceb880300800b03632e08801e5e39d40026080051b4c1e4080180217900042081a16d0000dc800a,
  0x8001517a97fc807879b8dc0672040380000253bb2c002411debc000c429dfc00042901b4001206cd50000c0800cc75970d8806208001fd190094800a18000171182008008838150000c0748a80042080127306bac4804208010730013908006080178d01318c802808113170004ec8026092998004215f4f4001806b17400400833d030000e4802408078590011f48018c9ec7c0014b2b3a400240861d4002a087cd81000118804807e8980048080b58006c095140006408af36f000048809e08003011715ec8082080001308000b50decd9010208041e70004bc805c0801c8d0d0c3c819259cd0804d4080079d0fa8508174080b6ef001b08805e08008271cbb9480600d05fc000208012cd0e1068806c081e5830005f0801818c5c0000a0820a25000e94800e080514700ac90802e08601c700006c801a0800851086b00801608002bd00d56c802a3a57800012,
  0x1d39400960800581975888800808174c50000e8805203c0b40066a1005800920b8bab1000004802218ad700006028a94001e970a8800060841c0f00015c8030184fec0012080d7110009d8802c0801d63000d4080b208030b901035c80120d3428006c080008b2b9aa080200832f3b00082080b408005d505ddb8810e0d8af40372080be790001488034142a10001208c8e37000024804835f334001420e88c00a601ba0800320ac8dc0028080298700272480365cc7a8005408000830fe7608072081f9b100009c800c08001c900fef4803c0807321005ff4805640ed4000ae0899bdb00004c82700801bbf001f6c80540801d9f004474804e080009d04e340803407894800020416140022080065304707080240cbf280012080103f001aac8032080268f014d40805808011a50013b081980803d75000ba0800c0d0f980080081b4d9000d288018083279d00030881a2,
  0x850701000070809008eff0002808007e1014c4080420c2634002408006a30028148126144bb8000e0814a4700077c808408003a9d6225c80540ec50c0040608ebc00b4080cf890002dc800207625005c80800a6701d2e080e4080109101e19880ec0800eef022b40801e0800f17014224805a086140b000250804e0801583000f7c800a0800095a883a080326355f4004e03ade0004031e8a0009e080b6a5001424804e081e1f30004d880042b5540000e07cc340082080127901ea2080420800fd901fee48018080b3a50007d4807e15d95000121cf20c006c08016af115a94805c0c6f14000c399a3c004e08027c1002d98804608087350001bc80968eeb70002009b3b8f00001080e41b495800b40800f0d005ba081ce067774009c0821cd100008c84388d890c003408013bb0374dc805c08da81f000034809608310b10004308010080253103efd080500800e9b0b22508046,
  0x2da9a801a2080008b08000a301ca3502a240d2a00076274dc400140846ca500004c800a038f280012080243d000fb4804a03a580002e086286100021c80e6080403f016be8805e45d41c00923556d8002a080017b062ce48024a2052c004008009710062dc807a085bf1b00027880d006b028000608010f3355b6c8014170cd4013c2214fc006e02adc002100801faf04f5a08160c86fa000080793d00084080036d0356f8801c08777bf000030802a2e419c0036100000d080007f6c6391003e08141b900049c82020800fad0158d0838a0ad7b40012611358003c083972d0004e080060800aa90ef55c8032d82f30000608085a901219c80480fcf340052144b70006208bbc4005211ad6800060800f435ef3bc80120800463006228802001b508001c080109300a92080b608104c00a80800cb300b3548042185b60004008010a309efa08038,
  0x100003d136008c02c08007f70034a0834808056e70196308052080204700d14c83f604e9000080646600000a0801fa5000984800608000c50266a0803e08048cd010e8c801e0800dd5141e78802208001333fdf14818e5fe2e8002402bd800028c19290002a070ecc001886292c00426013c800120856b63000054803808009a36dbd4c80962465c8000615061c00340801e0b00258c8008817d9c002a35215002760800bcf00745c81240800e3b1cd81480140803cd1002a348012080003d0fcf508160080008905a9f080ce0800623342f4c801616cd280012080c97d00012c80140802239030e448018110c3c0006080018d08003fb039d0100300800137080026b017561032208054c5000834808c3f71a4000c4302ac001020409c002c080080f00289c801c08000c708004630170ad003220f37801605d322800620800dfd00148c8076353898008c080a72d001d308048236e00000c,
  0x80120d0dd4ec833408f2ec032c05debc0016080025701ffc8807857355800080800347068ee8802a07bcac001c02c664000208001150fce48801e0c47d3d000004804220c15800a0082c98006e0804b070004e48010080783d019704803c08013d502067c8090080195104f4dc800e285ae8000a02274c003c40ad84003e080090508b960802208000c7080010148153d00900801c4b00e9dc802608006a323f8708160082303500015085de182cec0136988ba8000e03079c00ac080005908001b70e8225004a101240005471c968002808004bd4b8988800208000ef08001f7032015003c0800a210c1cb4801608019cf01a52080560f0b6c000c0800137108ac48064080296900083480140800e215626c480040aa634000e178808003c0800425b9d2b08018024b6000c4080103f0024d8803e0800397008f84800a0a9038000808010e74e143880460801ddb00162c806608036b9045f608054,
  0x801475000dfc802a08009a3007cb8806c08002bd0b2de0804e080685900032c80220800cc7088c80803201bc2c000608072c70003b08042d5f344003a196c38002408006491206f0800e083ca5700004c800c0819b8f00009480120800b7b02b148800c08044bd0234a0802e0801ee31356b480660ffb8800f20801f67000d2480f6081342d0005c88034080009d14d60080600f48c0005409f817f000018811010f1c8031e3303bc02d61a035000604ee1b000040833de500004880061b8ea4001210660800d8080075105b458800cb759d0009607c6140012080078b00c480803208084cd000c04808208a0c7500001880240800ceb06ff30807203fef40032080010708002b305667900040800065080009705e68100020803ec3001d3c807e08005810048808066080fd190008bc806084cc4400889953dc01022f766001220802c410654bc805808af85900003c80120800c2501d898806668211c0134,
  0x33290000408011a100d39880020800dd508ca4c80040800d8b00159c8042064ae8003202d73c001c08c2621000054804408004e1080051700440d0016085068000c0801f510029d081200f3ff0008a99620400320801bbf0395f883cc0800955293da0826a053b2402c8bc5fa40056080391d0709f0801608030a9001c5c804408008f94827148040424ac4001a024398005e2d76740006c38b2000060a928400441ab6c4003ca25c84008818f30c001a0800a390058d0803a080b8bd00015c80240801d9500f50480323bb03000108e59f0004e32ff1c008a08005990488a0807815315000a2080518f00323480604348a4012c54c4440546080090500a0088384100001f080008b197881000c0800107080010f46534900020ae874001e08007450034d8800a0800d81009ad480088872b4001808001370352e480127b18500006197fb4000c,
  0x800c73001e788054080003d041d6080621713140006090bf47000010802e08000dfa2d92c80061cf188005408001331b48c080626d239400100800b9383145c82900800e753cfdb4831008946c00c2080a0c90001d8805a06956c0166c31518007210533c009e080016108003c7023af9000a08007e1340fec80128415c000540834c99000678806e08001eb0142548018080163d0023bc804008002570f0ef4803e080103900287080ba080e0b90002bc803c08146b90001cc80a00312cc004808137050002ac801e020088000608016390079ec808cae0ea400340800925539e2c802a08006170081a88032083657b00005c80940800053080013946debd015214dab803c6080071f0226f480420800d130a4308800c08013f30019608064081b14f000eb8805698c1f40196699cc000440dacf8004608201350008f4800c08161690000fc8012084ab5b000090805608a20b90000d4800c0800b2300eac481360800ed10e2a408008,
  0xda8cbc000e45c7f0005208000f10ffabc837808024bb058134801a080036d022598807008004095c57888062080098519c46c80720987e000e41d3fa8034808005db27cc98803a0800f67001df48072080dc0d005010802a080143b0bbfec8042080065509c9788102165f5400420802c59032d308030b72df00026dbc19400369fd0e8003008010a50c9b18801ed9fa84002a0d1558004008002512bd688806647f9640036189b70000804fdc0001ebd4c7c00c6080016f2612688082022b3c00b6080c211000c6880a603b064003c7e825c00de01e9d8029c082112d00007080660804c550086ec838208003d71f0b00800e080139312ea6480163c7848001e1bc75c000e080b1b3000260803c0806a75001648802808001fdc732488050d2a6e80084643750002208075d90031d4806208f267b00006880780803b530016e88046082d25100015c8012,
  0x8005f308ead8804204ad1c003a080f551000330802c080651101bc58800a080022304b144802a08003b3794f1080600883f2d0000f0800c080015d02db8880021c3a24001c0360e4000813ae34002808088f300a9ec807808043ed0119f4806208003715ebcc8806a103bfc0068094f6c001e05ed78007c18285000301f2cf00030226a700042178d7c00a808a7f2d000024800c08004250236c4804208001155ecc20803e0bbb7c02d008004550204d482d0176174001664f1880036db2ea4008632d44000100397e0002a080062b01638c804e02a150006611c0c402c64e6bc8003c1df920002222cfbc002404e62400860803085010358801c4bfe70003c080033d16edc8803805546801a8080017b00e2c881165a1054008a12f0c800100821005000858802496b6d00008037ae0000a,
  0x90ba000ae08069df0046748008021a7c00241b62e4000608164e9000ca08054080094d003b1880160800517044fac805c026e3c000a0800a63018b4080502f16a000ee2adc44005c0800cc77fee44801c08010b100af8c80e02f14cc00ba08712570000a08198453b50001608036e902504481400800053042a7c81362528580066080130d008ba48098479bdc000408057a9001cec822a051d00009c08053fb007798806aa85b2c003c0809a130009848006099b10003c0b00b801c2080006108001a5031435000e10e628001c0800515020be08014526448000608018d700500c800a08038a7014bc8800e0be84c00ac3b1b4c005608002a50d919880707a85180066080790100042c804475401c002805da44005c08151e500028c802e0808c89001c20818853a05000a234a8f4052205f6d8019e0805c2f004d0c803c551abc0066,
  0x4a6758007c0806a8d001560804e08004ff022e9c80c0d73a6c02ca3c5970000206deac000408072cb001c448030031c44009c057ffc000e43eb90007e573f5c007c080024b073f44804e0d8720030605db0400862ad7d8011e31956c001402b4a4009008c7ec000a06729000320839ab100064c800a080113901df288098083d9210002f8800a376a7c00028642b0001e08068c0048c6b8cc01660822a050000a8818c0901800128080229f00ee10801c08953800081817a8001817cee800420801fe700355c80d0431cc4014004ae94013c0800c070193a48090080150b0295d4815e621dc00010520f200038847ab0000a081452b00056480aa5b5dd8003a645f9c006608017b318f1c8805c08009eb2b30f08172081000f00032480de08001d35ffa9081ac0527c8001c,
  0x7ddb00028080006d08001eb0510c100063955bc003202dcd00012083776900007c804208006c50403e8803008d0e8005a08021a10082e4801c080057700f744800201cf18002a080dbb9006ecc800a58c2f0001408003b344ff78801222fd14002e08002590121c88002080fb3f00026c800c181724001e08022030b3e90804628023c001a6b32700010080fe2f00291080d2080096b0031448006080370104e660803208fdec7000014805a08001850782a8802a0800dcd001c4c8120080792b00530c80ac08010f107512c81ca08000f10160a8801215d43c0124080004f23094c801e08002b304f1a0803c026b3800680730d803a8020dc8013e0823b7b00010c817e080083f00b6d0800208008e107fdcc804608000591320008006021a14000635ed5800140800df3002a408004030be8002a08003ad04e264800e02d518002440f100002208005930038ac804e080014b08003b903dda10044,
  0x80089b0879e4805a4be370010e0804d33015e3480c8ad58d400103dccd4002027f86c000c080071f16f1bc820e991a70001408010790044c8804208117d100016c8046050ad80026080138b01ede480ac0800329033a8c800608001af0142f880e61bf814014401e584006008008f5022f9c801c155274002a081a93f000528803c100000d5ef4708062080040f04355c84b4108b040062667c40004e18aae4000408004a30bfafc800215e558008247a3fc003c0800e4b04788c80146c02a401001b81540054080016103885c803202ae380046c2424c001802df9c00780800aed001e54800e080214f000b2080060cc16c006407f17c001a0801a0303488880300809a91000688806c0800a7b09be60805808015910c88b08162080077967239c81e60857efb000120802c080049d39ff88864c080a11b0045308024080065b18f498802608006d3004ec48006,
  0x800061101da0803a080824f00023480aa08028d5000868800c0800fe9002f80801608003fd0081cc80123000003c8ad70c06ea1bbd40108080211300fe8c83420800139bf08c084b00801ec5004de080a60802f7d018d8c8014080036d080080f004bad002801f92c0018bcf2bc00200808f8300795480160800a21013800805a0808e6900f4bc802a0812ab7002dd880080f7538000a5ad704002a080b381001080803635d1d4002a08000290800329285b41003208005293407ec801c080020901eedc80540802bfd0117cc806002313c005002b54c0004082a4c006c0c61ec00904174ec000808001e7311cec8010089e4f500006c802009c4640022485088001a0800d2d8843848066049b08007008008f51364e880e604770401ae08009c73b2aa081ee138fa400a21a2ac0009a08014cb00c69c826608023d5020cc080240a814c100000880040821073000bd0803e1367e400a20809acf0003108046,
  0xac65c10000088096a4c2b4018c08001bb05792c835e01b618001a060b0c043282d36000f0080094300b980801c01d53800300800ad90d93f8801402af4000061f6a24002203db900014080132700d7a8801608204e90003fc8072080010dc2ad38801e0802309012aec805a08020fb05ab28802680e3ac00460801c4f0377708012080cc1d0047f4803c08080e1009e34801208022bd115d70800c0801a2f007008800e11392c002813f224004a332d280054030c100012283e4401baa67748011a1faba400aa0800f071639d085da0301bc003c0801f9100d464809237f880000c2f0c3800120364c4000608a298005808041e702ce38803808010a30387088034809a30009090e010007808010af047520801405e64800b808531b9000198804a35c0d4003a02d000001e080071f0021848014046424001e,
  0x8000ef080015b0155dd06920802ce3010060800a7b0dd400300807f3d00aac480088850f400a008039bb005eec808a0801ae3210528800e08002831040bc8010080044f0542dc80180806d6100087c802a0804e370004c88054bd2b20002a175674002a084f9d5000108807e08019c7001bcc80024265f8000c0e8ba0006a080179f003b7c80a4080017b0d2f4c800a0800ed51062f0800208000430c7a148072080690b00d19880543328a001e64872ac02040800ad9012e2480720711f80522085237900005c806408046c90007ec808a08002ef00f3488012080095502f304801462968c002405081c001c05a36c002a08000650a67b8806808029f3009d28802e02f484000608341d50000f0802a0807bd30048b4803c080296f0201e48030080064902ff1c800201bac0002808027370006f08038080163900650080288f445000ba0800047080010f0565150060080061f033144803008ddd4008608055b1000830800c,
  0x800185080039700ed190060082d4610000a8812206d85c001e0808495000ad8803c080215b065a80800a0800dd512b814803898fb8400ac08048a10004bc8002080103d00742080180bcdd000040823fdb000228802408246bf0011a08002080062309e14c800a1adb2800260805a13001afc801883348c001e0803d21000a70804209a2bc700001c801008008e10037a4802c04144400244a493400287b4fd405fa0800f5b006af883c80802c0f09767880161dceec0006080349d0078008032084b8b9000104803c030fac00220833f91000420801a263b1c000a080e629002aa88062080018502a3d4805a0807211003220802408077f30046a88030080008308003e5064b29001208017770017d480220800e8f6cd6b0800e0802fa5002a7480463854b8005408000c70f2dc08002042ddc001c21e7b4001e0801d5300169880440851997000140803a080ed07000114803e0800a4900c35080a20809ac300ceb48210080007f08004810441c50034,
  0xc4ae80001ac6443c0066029680002278243c005608002bd050e1080300803a2b006470800a080092b00a65c80c87cffe40042080906d0009688006080022d04342c80160d9f50003808656570000e0809c0abb5ad00000880880804333020e6880123e496c00a20800185080028701563100d49f8ac801740808353000920800a03e61c00120dfb18004403bba0001853bdf000040edb58005a52314c00180d77cc000608001af02ce68807e14289c000e0801d4b000ce080400801085093ba0803008008f90f8ac0802c0810be5000a48800a0800827008d3c80e408002330148748152ab95c800d00803745015dc8805a75d14c02dc0800e5900bd9c8062be39b8007e0800abd001d5c8580bf1f840050080e12900013480467ee5b00014020c0800060802a1d0892b4800c4fc25c001e08006a13b4548800c081b469001250801622641c0036,
  0x80413500561c80de045510002c0801181004a78c0b4080033b080065b007af100040b9298001aafc7fc0024080020b13865c80be0801139002670802624754c004208006650aa60080220802135005bd4802c08013370139f480160802b3d03b3e880ae08019fd005fac80064ac490001403c748009408000c509dc80803c248ec8000c0825bcd000090800808005fb0212e0803c080049300d2f8806615eefc0012cd5818009c080e2190029c08060152f80037008388af00006083803c4a60007c082e8c10001f881be08006d32e78cc801210cac800249e0540003a080df850004a480302876ac002a01cfc800084c6a08003602b4fc002285cc3800ec09bc0000040808957005508802c08020270086e0800a0e910c001a080051517ad58805a080244d0b95ac80a010000b504dcf4803c08088eb00894c8168080184d00efac812608000e9017af081461dfe5403e2,
  0xb6ec800900382c800746cd4300168053f6004c06ccd2000089739300022586a1c000c13aea4003c08000611e58a48146080758900d570803060d19000409af77000020452d40030083b4190001c480880801f850140948018080026905bac480080800139080028105bc0d00303eeb5c001e0b9e40000408469d9000108804808c68dd000018810a080220300df34801e080394100aac882520993c401d208001f3064b9083ce08034550015ec805836620400ec08006b900677c817802b374007869a86c0006080033508003b3005a010014080040f019bb8803c0579e000182ce8b00028bfad2000262e9cc4001008beda500006c80860d12e80028c399a8000c073b00007408006a31b681880220804243001314801a08010fd001ae08048085a47f00011080940828ea9000078817008068630167c880b8083c49d0000d883c8022cb801de,
  0x809c67003ba88100180000dc39f1882600803ffd05c9a880160ea774004a0800e2701a1688028b2eac8000ed217cc00a20810ab9000158811e082bb070000b480260b0fc000480800493011170806492c95800863079dc002e080112d00690080120800a57006b64800208000a708000c7068d590028059088002a351d8c00e60a66279000008806c08000350d0d90800a77ee6c000208470e1000148800a10125c00a808000c5022f74800e082c0390003b88010080037100ca0880200800557063f68804e298484008e08010a550502080320809c5f0040f481d40803eff000e248232080e2790002708098080623b00b5c0824a62f82c009e08ab90001008017f5076290800e0800095080009773348d002e324cd8005a58bf6c00246194640002068f4800100800bcb001c38800c6172e00030394140004808000b501f3b080c80800de5198f20803c5b96b8006c0800dd37ab3d0804c,
  0x2f5800104021bd8022099913800180800281008538802c2b82f0004e08003b90513c48168080005308001eb0371a5002803cbf400a8be63140068090adc003c0800d8720a76c801eb999e0003c080102b019c88802e3975b401260e7c00005a0804f3f00bb748002084fcf7000148803a0a9d7c018208000a71452508082081507f0033e48056082e2c70004a080040d22e8000213d6fc00820800727880950812e0801c130018a481c208000e39422b08294031ce800d0081663f000e8880300801bc50175c8801e080555100591c8006080141b11064080380800c0b0886d0805a03a8f4002808032d103dfa48078080422900821480500801a690075bc807c0810b2f0002dc80240800eb718d6d48036020d9000aa076454001e65678000040801e01004b488056143aec00d602c0a002cc087f22b00006880242b87c00046080089b005514805408001af00fbc4804a,
  0x80100f00912c804a24ee18004008013bb001bd880440800883008200819845d4f0051408ea57700001880660811bdf000dd48014081833b0003ac80e42e27cc0016083040005408128e30010988026080281b070c04801208027c5002af880722ea4d400be080083f0113e880120800fd9001b24807808110930012cc8008967a4400220800f4f0aaee080301da4800014082e62d00008880880843ed90001988194081cb250016a08150021280001608030e5065964803208000950800617019e1102c40810051001cb880d8080035f08004c7004e2901fe080d0c10016fc80a808199f30002ec803a0b0748004e0803091011c7c80021aab08000c124cc0004628000076e0e44801e07af28000c256fe0003066420001e80801f85004010808e9583a400061e964800f0c99d68003e0804e950046b4800408027c100222c80067d1a680086022f6400ee080094902c670803289b7440166,
  0x46f040002492687800040da850002c0802345003848800606cb8400125cc42800ee106cec02d808277250006748108084f32700010c821c07c3f40034080002b0a7acc804208055d9002e688036080035b275ba480128c8ed80044080004f04ae7080400e0730004411cfa801a2080013d0330cc800c080078b10ec3c801a08004b1018b1880462557bc00660801b2309bbe08054d448e8002c0804c2101d4a0802a5771b4000a023118000e0805cc9001c1c803c502e64002208000f1080026903ea6100aa081715f00157481326514d8015a08003b32673fc8468080183b03a38c80c80ebd740018730bbc0096080025f08005c900e82900c05a7ec8009408006d90ff330805ac74814006608005770043b080420805617018984805408001a50800355026a9d005a1af9d0001a0802665045ac480220895779000018802c08001b70110e0802472f2d8009c0811aef001ea08022,
  0x255914000603b308003008021f50b1f6880240870363000040801c098645d0000188056092b79b00002c8034080030588ea14801e08024d90054d8801409af10016693648c000c08004436cb13c80126471a800c80804db100fe78843c046b000044080321500a9888030736508001841c3d803280800ad973e498806e0800a7500466480040800fef0977dc800608000bf080010f1eca0900444cfde0001e0818d3100066480165546280054080016f4b183080548a0528019408072cd00694080a8080059306d970803a4ac7240018019bfc00960800d79011be0838a95e86c000e0800269114230800a08024190255b480560a6550002e04a64c0018d83e4c000208026c9001220801208052bb0066648034b2d7fc004805cb2c00560e9c380036080652f00068c807008001b100c1a481b808146a100225482926c7788002479e030002a077e5c000e,
  0x676b00072081125d0007a4800640d760003028e00000020ee08400161815900030081919b001d10803e164f44007804a33c001e08064c101a93880a86cf54800a80800f5b018f988088980c5802c411f8b000309203100044053158005a08018f50021dc8172080032b00711081940801583001f788030080de5b0002a880820800101080015d1d2f2d005a09dcb0003ca67688000c66f84000c00803a51002ac0811408097870029b880540c0450001a027a4c003609436d100001080ba094cfe10000148012080772d002f98800663e68c002e0800ec302f0d08014971288001610955400440802881011fe480ae6925b80072048fa402a402997c00c808009f5136214801c0800269044e14832c04cae4000648f440003c4830c8001e0d0e940046082e37f0007808018081201d002610805acf71940014,
  0x84b2b30001948030080043f013f24803c0856495000244802a42e2e80082081324100123c800c080531d002f7c806c080033d04647c80a811fd3c002c1913cc00821ecc78000e7b407c002e8e89900042d95d8c00da080012505091880700807597001068869c2e896000fc080686b000a38800eabc98c0022246c1800260800dbd04b80c801e180000bbde0c0805404e6c800280800cb58d2088801804ba9800140802f81000a30801008040210055b08044081215d0001788042021f6400240800445043324805e1000029842dc0800c080463901ef78801808001cd8f6fb8808c0800e090011208058080298f0ad2b08006080051762f45481dc33fdfc0004080034701bffc80a408254990002cc806c032744000a08000bf0b3f108002038e1c007e3e33b0011a0333ec02ac7ac53c034e09909800040c2d00003008010030118208062080475100a2448046,
  0x1985001b408003df1f74a8824c0800cf1042f308096081594d00152481380ea2f400262fc758000c080a8a9000230800a08008f90775ec802c024efc00040881dc00502587f400361a6e700012080006708000e3051965002a59e288002a84696400060800cbb01c9a8810e08001af0450c48018096d6c004c0932c4004a080a4210001a0801208072a3000e8480660fcc50000a080a7e3000a5c807408d61c00220800623097b90803608005110f8934803e038018005208020b10214a480b0175b5c002e4ccc380152080a58500754c80a2080179b036280809040c1e00042080115f00278c837e0b302002500800047cc90c0808409fc4f500001880380b3b36500000880820800ad9202cbc803879079c00220801a89001bf0802a0801af3000a8c801e0801f0f000780800e0672ec013694e5b8003c0800dfd00c1808012080008302aa2c801208006a108ed288002,
  0x15eec0008a0a29c6f00001480721a0308001c528d50001a080292106c62c803c093af400340e63ac00260800ffd00fe9080280800641037260804a29e79c00ac3974f4003008004c701158c84b80458e4000a0805d6700ba90803201d89400720809257000e98801822aeb800285372e8001408005cf007fa08034b223480048080286701cb48800608447110000cc807a8c81380018080013d080090700cdb9003602adac00340836fef000474829c2ee484009a056268001a080472f00900480c0080013919ace4802207eb40008661d7dc0004085109100009c800c0801b7f008eec801a0bcf200012027d4c000c09edb2f000014800a578cd0005a0813c7f0023dc80720800b0301996880f6080553d0149c480125dca9800140bb0400078082eb130005908048a706c00018081af8f001750800a0bf82c00780223ec006e,
  0x59bf800500801931007388806a08010030192cc803e0801fa503f09880c6080d96f00016c801808001eb06aa9c800608000830800595035a81004284cb740022c0ac08005408004d5018ed080060800d850060b4802a0805d0b00e1f08012080048b1e25d4801e10f2f007d60800b5726dd54809410f80c011602bb1000120809041006e9c802e080009508000b5025b91002408007eb095808804408001df053e00805404a368009c0831b950000e0800408004079c2058800c08001334e7800800808001677f009080700d9d10005606fc5c0072079d8000120800b990feaa4800a2b37b8003008002231f5978806e08021130175ac800c03a0dc001008265b50006fc8042080a32100093080b470462801261076dc03b609595000b80803bcb005ac080e4080438b000bb882fc01b5000064164a7800380801acf06b3c8802801cae8001408b211d0000508004084ef55000048801a0800c31009394802a,
  0x8004fd1153008078b46c70000c08008690137f8801c080013d080074500ce410030080017b010b60814adaa9840138080574d000ec4808c5bbb5c00fa985ad002582ddb600200096a5af00002080300846c3700014080120800b2d001a5c80041871dc0050080a9df00a62480300575e4000408006170560c480560800ffb21c820802a1adae400160800419021ae0803801b0d000460df5fc00080801021013294801e0810e650005688018392738019608057230022bc8162080c5090002b8804827ff4801b8081d6f90007e8801e2a341c000611387000342be798000201c454002408128050002448022d444980018ccefb8000c02cd300002080003508000e92fd95d03ae40faf003425ef54400a20908a8003408122d50002a080260cde4c008e0518e800c60801529001554800c0e81dc00a81a39ac001e03ef580048,
  0x800065065cd080480800e5d01e6c0801208041cb001d04804238c9280032080077902e75480040789b40012b76498004e080abd7001d7c8002064d48002209924c007e0801241209bf881ee0def04043601b7e00038260ff000c4080269f092058801808fcb80042cceb2c001e080bf6b000e2880440345500046080116305b17c804e080026908f4a880302136d8007a082a72500026c80540800f595a01dc8040a02e340042067578001a080041b0127dc805accbd2000700807489001080806c08042dd0075a880440811d830009a081369039b4026c08c8cc01f64ec870000e084a16700004480b4080026b3074d4805408005fb00308c805206ebe000840d16e800260800ce300d0ac804608410290003c0808a08001f78e9794810e08000710231f0807a08092c50024a480280804c1b006b9480988dab74002e0b0340000e080dd87002b6c8012,
  0x2be124003442a734001e0943e0005c0800257c6fa88801c05e650010451c54801cc0800f2518a470820a41f66403b4cb424c00305b54ec003808001cf007f0c807833b2f4001208051df0030d0806a7e47040084029ff400b4080094f0428c48026080564b018160800a08020ff004a1c803208020290152d8800a89f0ac00020801ad5006a9080664ead44001e03fd4800300801ae3005f7880220655bc003202444000062adab4001608094a500247880081092580034080396b06efd08014cb99a8002a080018d30f364808a1e008000c027d70000a88c8c7002e6084683700005480260810f030003288016088550500009c80382a32bc004e08001850200e08144080326f000ab88282775c24025e61ccb8001e0800f0d0011bc8022667518004e0800593030bdc80600800445db07bc801a0801537001768801c,
  0x1245600054080018d009d38800c3322e0001804afd00014268168007008000c7068088806608007bb0024fc801408004090068cc803001ca0c01d804df34029c945cdc019e0809a9d009e908208080061f06f96080a80800aa9021c3080320e29e400100811f630002ac801a08006652e78488006080006b03ab74800a081443b000ac880cc0800e171a2ce0801206e84400309abb0400120800313994938802c080204d03b8a0810c0824971000348800c1b6630005ca67558007808002ab0a99288036084d0fb000094804610d9d000200848877000050801e3742540040080eea3004d3480800802225008d3482f807f32c00a208d2a001340800b2d0573988204b65270009a08059b10038dc80a208000d308001fd0636a900380802027064168802a0387bc000c0301dc004208001f7080089f008729008227eafc000e079e08014e080047f019c7480540c96840038,
  0x325c0009a080202901b5c480f20557c800040430e0005c080217302771880640835e00018080015d080044500ab310006c632340008080020b0071b4807c080430f00e19c815e084c2004e40806241019368801824c67800660237e40020080acaf00031c8034115014001a08006a31eb180800a06e1540012080038b188e3880b60bacac004803241400280aa27400f80f841c003a93d33800020b8f24001e080d12f000ed881260cba291000004800a0800ceb00c5b8800e2f761c0156102d90016616e96c007204cc80002a0870edd0000548006114ea0002a0800fad07697481160830e000f031cf400214080092500bd18801a0352fc002252f3e0002a0805419003b7c800608001671b3b408026aaed2c003cbe3f540312120698001c04eae000241f5198002c08000ad08000fb01d5010010,
  0x8773290000cc80481000013b61bc480080811183000b9c80400262a40006082da430000d880b40808d5b00120080b62b30cc00161d6478003008010c10082c880360894df500006c8072083b89f0003d8800c08031450005a0805008003fd0dde00802a0800083236a94803a05935800d40937eb5000010803c08000171056688076840594010408006cdd594f4853a0800acf0a487080340808c53004128802c0828cc3000110814a73413400060850255000050805805e3e0001e08000a708000ad073eb500f0212a5400de080006108000a34d3e39001808065f3008bc88014081d891000d1080120801e17072b5c800a09eee4f000018802a0802fc305c1e480060800c113bf178800e0818fad00181c80309e2b8c00d005f06401d608005fb0237d0803406c108028a080233303508c834e284918008808000fb3eee488092080a69300b234800c0528d4001c0802db50070bc8008b25fa40028065a0c004a94b5800060,
  0x8000e95327b8803098ed88003c0800ddb248f108090066ab00014061958020e0800133080015b052a9502fc086cd4003013d21c00101012d400d275e670000c182388000208003fb95f1c4802e0806ffd0029e880a4085fd0003a179db4012c08057d1001fa480262f5c58002e0580bc012c08007c937a55c801a027dd000460b4ce400bc1081e400360803d1f0016c08030021b6000520800679025aac80021e9e68002408000530c2470809629917c0034150a8c002a0804a81034ae8801808044f902ad9880380828c80064080017b1009208038080123700799080b408002dd03018880ea315fac01440800125080059500c17d05a608d4455000020801c080312101def8800c0826ee10002108042080007f0800685040efd001e08001070800373034e910036a2788400300800e7500b604803242b860003a082922b0008348020080028102f1a480060800ae5480ce08046,
  0x8023d501ed4c8028033d44000e08007cf004798815a080008b02dda48014080067f0065ec80c60800f950011e0805a03fd3400660210a0003a60fd2c02b40bcce4000608b64fb000028800c3109a0000a03881400ce0427f00004080849100a3c8804864c18800060f86c400300800277080032903630d00543e0d9c00120800059105ae0818008003f1005a6081460805b670008d480ca03b7c000600b088001b8605ed000ca05a654004a3be2f80060080004f02fa58805e0d068c00300819955001b9c809e0800761009970819203a01c00962c228000cada0f7c0042bf94d8000c08007b5143eb080621227bc005a08000531a3e48806c0d7b00000408000e305a28880241832d000fe080629500315482da0804db1010b00802008005a738084080a003708000aa081ee4006091819c003c03c0140016,
  0xc6504002008008ad0dc384801c082aa6f0002f48096707eb000180800035080009d154a410150029760005008013d9062500804008029d500a08080260a76840018061f3400100479dc008a39375000d416cad8022e0857caf0002cc80d2785af801627cd5040016080cde500535880120db8c400020800a850017b0801208002bd0b8c64802a0328d800100802da9000ca8804e080038b0065dc80c801c41400660800061080010f174f810214081ca210000a8814c12af4000460800313005484804208014331eb31080362d678c0054081975f00009c81ec2c6d8400181796dc010805fb5c00f00800ef901f59c80b479092c002a083140300034880e00801445009bf880900800a8b01fda88018216098003008e3ccb00002880049d7310008008003731347d0802408d908002a052d8c0034084ef310003b481ca90acb801ea080004f08000657775050068,
  0x80326f003d5081ec0800dc9016b48808691960c00240eb03c003401d724008c081387300022c810c166674012241b29800fa080059306d2cc8036020f28001e05a84c001a0801f1b0d3ce880540800923013bd08024081bb1d000ed8801e0803833000f8c80540417140040248e7400366304c8003e05eb7c0022221718001808038cf000d0880261cf0ac0036087bf8500007080286b25c00038080047f00b950803a08005cb0a0b84802008008bd0318bc804608000290c23d08014068f38009a04530c01ac08005fb0365d482da03790803e004082800400800971005d78800e4aa76400100261fc003c08003fb00ce34805c080139106f554802a308c180060662ff800a001b138001e10b5f4001808078fb000a2c802a05c3e800545b1340003e080085f05b52c8022080a03f001080803008a02a70000608006,
  0x84bb41000034800608000b508b6a08034082accd0001988014080008908000a723a1f100461a6dfc0020523acc042463648c028408034ff04ad7c809a0804e19006a80801a08003e503e3d4802a3f2ac800660823437000134803a6b6e080002080ba79003f7c80940800b237ebf94801e080016708001d312d771001208023330009fc800e080193306d85080d208052db0007f48030039184001c425dcc005008000fb07471c803485401c013822659c00780800eb100599481b6080021d0800293015901006e0b5324000408007d3407cc480ce01a180007c08000e9055458806808005172d6f388040100003ba97e9880c60801e710f26ac815c209dcc00aa08b6e8d000020807c08065930050b8807408028070041c080c4080260505fd78815808002f915ea98800c08002a508002f5005ff1002a0ad26c001208012bf010108802a0804ac502ef8480300800287d07d34801246e0a00004d7e9f800480217f8006e620c5c032e,
  0xc50e440054085ecb500005480b60805fbd00cb3881da8d65240078359aec05c808054c5000d14800e0458d80034087c54f000030803004f71000440429c80058084d6a10000d8800e0b515c00520814c39000138801e0699e40032462fe8004608003731811dc8018080006108003010dfc75006802e354008a0800101080010703b8a90018082dd330000f8801c4a6df0001e080122313e8ac804e0800e210061f8806e08049d30024f4805e0800e1d523f208038080050b01879081fe080023900ec54827008002e769fc8c80a802aefc01b608b3a801ec08001330d4e0080e408084a900584880162972c4002408000a3080010f06914500722f2860004202e83c0014080161500bc54802e0801b4f058ab8804208000ad08002a50376a500961eafc8000c08011d7006c908012080011b017124800c0802f75012a7480240805bd500dfec805008000c7174e0c805247263800360804fbb002484801e080303b001ce0819a,
  0x284d007166737440028086ee550001bc805408007cf0af824800c08021dd0ba654801a080004377e8e0803c0866f43000028801cc33870002c0800377007e28801047aee800380bb678004e0d64cc00ac0802a73000cb480500d025c003a0244800002046c7c003a0254280006080149f026f7c8056080044f00e930808a03685c0010,
]

theorem S0 : RSFrame.seg 52065007000000 52065007999180 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504104110410154554455004555144510515514415114555455515515545545415555555515555505555515155555554555555555555155555555555555555555555544555545555155555555554555555555555554555515555555555155555555555555555555555515555555555555555555555555555515555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065006991808 0x0 D0 7567 = true := by decide +kernel

theorem F : RSFrame.finOK 52065007000000 52065008000000 52065007999180 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504104110410154554455004555144510515514415114555455515515545545415555555515555505555515155555554555555555555155555555555555555555555544555545555155555555554555555555555554555515555555555155555555555555555555555515555555555555555555555555555515555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065007 * 1000000 ≤ n → n < 52065008 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065007000000 52065006991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065007 <= b) (hhi : b < 52065008) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065007 52065008 RSData.cov b hb hlo hhi
