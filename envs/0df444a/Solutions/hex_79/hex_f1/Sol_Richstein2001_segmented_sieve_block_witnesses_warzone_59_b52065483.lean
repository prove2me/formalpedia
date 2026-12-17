-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065483
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:11.119786+00:00
-- url     : https://prove2.me/submissions/a85d6dca-3580-4c06-97d5-2278bf3dc8ef

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065483. Every even n in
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
  0x80f6050002e88062084d609000034801201cde0009a0802e0d021f6c802c080ede30005d480400810ba9000edc803008245c50000b48012080024100fed0801e155a9c006e02616800100800551022d88808008207fd0003c8800a561ce4000c0801525000ad4804a0803347066608802808016af00cf18802c3416f005f85b8d8002ca1bdf5c006005409c0008080a52b00022c80460bea700024089b49d0000d88008080003516916880c00810a41000238801008001a329cef8800e08002b308005f300ce5d005808000a702b5cc800205d8c8006c081410002e02468400063e31a8001e08005bf00441c803608001cd0238e0804a08001c104ba04801e1edc100012080074b04072c80280800ad9007d64800e077780004608005d106d2fc801a4dfbc00058080bd9b008fd080744fce580090160178002a0820dc00ae111ba8002208014590067bc812803013c15a6,
  0xd8e840064080051707c2fc8006080092f07f098802c08002a10062508010083cfe900015080060800329024f6c8024041ba40048d0ca1c00ce6e89900072610064046208006550044c8821c36c9b0013e31a354007608008bd37ea38801424ab8000be080e07b0034448048da3ed400380800b5d00182c80220801f7503ef40806c080014b080015d020d7900120807b5f002a84800e647f18002e08003c77b75e4803c0ae75c0006080521f017b0880240800b8d0dbd80800e080232f06175c800a0801f51003d50803008042f1001530801a08004bd0072bc807c08002dd1008b4805a08001cf080030500a711002403a4e8000208a169300008c8064080187f17a8f480180819c3700014480061a8740000808f21000ac08010c100b928851ea66c9c04060c1c50002c0804cf3000c3880280801f01130278803231546400040363840024080058fb1357c800e3003e8001ea6984c006a,
  0x21276c00020800db72ba51080300803b89000eb0803c2703080012785a7c007e0b4eea100000880060807771013b64801c0ff93c0068053b6c00ba0800e353af31080900804b3b02bdf080880812d510000c0802a73a3ac003c080137b06b814803e0208e8003a08606e50000b4800804b044005208003293e9130800203215c029e08346e700027082e202844c003208005db00b248800a0fa53c000e08003a100fb98810e29191c013267478801200b00743000008800405c4f0003c080004308001b7674a4900960805071000abc8012080a7150016f880e62361940028252a74003e76afb0004c8392c800540800035069510802a03bd3c0018114dbc000208007731c7c08811808025d90009d8809e584bcc001e080421900502081aa080c02f0097dc8100080039700722480327ab408005e01e51c001808005db9b5aac805c02867c0084,
  0x800481236824802a08006230031f0801c0840af5000078806e08013670017d4803a08024a10060a880560801565000df480220fa5a800360789e4001e08039fb042e7080200800e6b0048b0805e080003b21ffb480720800529c38c1080140801d7b0771e8800c0485500024080399b03941880120f9fac02fe0800d851427e880cc0801ce100d410813808009850030c0804808007cf3fe9108366080079d4d6db4801e43a388007e08025bd00351c80600800dd340e894810e08068b100dd70801808011a703c8a0800e080a63d00613c808442cacc006c3be88c0012080098f02558080547a33180006080b96300042481020244b800349403e0014c0806aa3002b58802a039d4c00780813129000c04805e4573c800420fdb84004a080004f28c2d080360807ef1017704807608a07e700007880fcaaf9a00438083569f00039080060801025002de480660801c450af758800808c1a29000058805a0803f0b004fb48070,
  0x8009f700518480062a0030029c06eb8800841a5090002201d6c400080800e9b016dd4803c031c84006c0807cd5000e9c80d60800fad029fa0805008152d7003040803a807c3c004408004e108006b900323d023464dd8c0294080ee73003bb4803a0805873002040800c025c98006825caf80016073794005011a6d4010286b978002e08020b10e3de48014080473500202480049d6be40024080011b0439d480e40802c5701bb7c805608009eba2ac4080e808004432b1790808a0b646c00020800c2544c1b8801855b2d80004af84200042037c1400260c377000348a034800500657880004100006b26bbc080f008006bb01a2e0800c04b52800180804ac50032b880722a01a4000220891004f008005b30027f0803808000b308005cb02dfa1002a0866ac70000d4800a0800c77001cf880481a2068000816f888002e0841e43000144841c,
  0x8030d104aad88048080109d0014e880780933d800122aa7c400900815cad00039c802c032ccc0016a20f300002080137b031e648016d339e0000e174afc00520823a2f0001e0800c080032b080040f00ac39003c05f0d00006080161b01e42c802a080017b3376b0805a1343f40152080d481000128803c08010510456208072080a1290004cc80120803c530016a8800405bdd00018080296f00072080366cc1bc008467b51c001a0808ecf0001b88124200970006008005170d4370804808058bd0193208090080580015c08339f10000d882d214eb7c00245498a400360802b9701891080a808005bf0098e0808ec134f4001408001c10341cc8022082177f00019881583df11800840801ad7194f2080060801d870053fc8012080696b00a25080221e72b40020085bf3900022481b40800773030084826a10ec90004a080207d000e84801603ef100038080015b080024b0b20c10022,
  0x20e1b800180809bb1006d688192093a9a500000c85760801eef101b68803808011270086088024c4346000540801d6900429880228b93ec0014d069c400120801777093b9880640800e71115da0804e08005ab002acc801e08d668d0000188066080253d0369fc805c07d68c0048080061f0378dc80d22f8d90007608096ef00d5248032400dc00010080024b022f20803603c7ec00b00343ac00420f2ed00060080e807000230802224e1e4007e08000e3011490806e01d70401980800e1d010e5c8174080006d0226b4854008004810800ec801038cdcc001e069f000018080e663003870805436568800c8156fe8006408008f50347d0801a04db9c004c081d08f000474802c7af5540094baea8400247a2ddc0042c74298003cafb0c0002608016b500209c80420800fd1001930800459827800300800551055b18806c08009e30216f0800c,
  0x27fff400403312e400740801343001a5c802a2eb3c8009608021b510177480220999d800f6a0448400865bcd50000616b854001661ace8004233c54c000c0808f8d000654802c080481900caac802e08000d308002770e6e3902641cfa40003808001af01b6d08048053d400078081b6c7000410805e02589c0054080025f00a05c80de1f1490024c0809fc10047e88342080179f003f2480200811a3d000314803689e22800660802b6f018254801e0802b8d04b460803c08016f7195c58801809fd8a90000088036aff894005208005935336588020080480b000868806c08b010001c0727f8000c0800161bd98408002080153d004b0480480924ac00720ba0c800900800be102abd881c80bba480078d3f768001647331c005008358fd0003ac803a0802fed002da8800e02d41c00284ecaec00fc09ebba900000c8024080090500a71c8012,
  0x71af400820884527000048802c08010af00851080300368300034031f0800265f9254001808004430329148028038994007e88d4c001260809f8f0097bc8074081068b0048bc802a0810f0700081880420800c91005944805e080022d02188881025d68940068084139f0001648028810a140042080235301d97086929dc99c0042655688000a08007f700ba3c802008115190016e480183376e4009608010f30022a8801208009890182e4802a0812acd000f80804c0c4248000c08022ed02ac908038098457d00002080160259a40026545048008808001a5009558804e0201cc001a080145908369880180813ab70004b88012060bbc007008009e31cb834810e0800c9d00d42881e208022b700718c80100800a7500a26c8044ad4afc009a0809af70041b8800808005bf2dde58809037b3c801c0091324f000018810404a02001ba030d5c01040bc57b30000048018,
  0xd712400080869cf70001cc815c06e43400a28ae3c8001e08000b3080020b01e4c5005e08000830ac290801e0800dfd006384801810a364000c09b1cc002c08005fb00716c8004080038b033b7c80360801241019680800c080092b031578801204eeac003010539c00d42f8d24028820d6a4000a413e08003c08142810001e0804e48df5c00181fe7ec008a0800f7f0981c0818008022030185408030080040700dce0803808005cb00301080b408016d30181a88180080b201001e0881f00813faf0002e88056082b94001008004c10258b4806e0802f050a8700800a081281500297c808c1e3944013e080da51003308804c11bbc0000e02ae74007e08015c5000f9880060819f6d000244826e0ac5c000840800133080057701129900121fd6940060124b3c0018081341d00357c801a0800ceb040cd080d8cd4bc00558adbd90003a8aecc400900d31f40068,
  0x99b40900001480ee080033d1abed8805015e2e8048a1e1b6c00440971140004080228500216c80020815c0012008038c5013e80803aa53b4c002a081efdf0001c88390080007f080018d140f590032594dc40010080ca090050648062080021d01a390803408004ff6f4ed8802a0802b8d00213c8008037c1c0078040b64003c0800d030136dc803423979c001a08008710051808016088667700003c82e203bf7000600807d530002708032cdcc64004e03361000120800bf517c4c4807c04da0c00a4081034500020c800c0970cc002a080022d03bc00804608016130010ec802a080a83b0073e0803207c05400544ba90c011a081b98f0000a08030038980025e08b570500002c822e0bae18003a080008b10e8ac800808024d900621480160800061080006d05ee4900c608001612226fc802a02c538004e1536cc004a09f212d00000881b02152b8000a1bf4ec0030,
  0x8016a905a08080521d69ac001e080789700732080241984f800a4019cf000060b785400040a6794009e4eb1400016026424001e083a93d0006d8807e1c256401040800445ad89648282085f1bf00025080de08008e9a7bb14803008fbbe100003481a208002d7239b508036c04524007801d7240042080026b019f5081b00370b001fa080e2cd00270480340801253014d84802a08000c1170100801a0800355084a0c8048c7de0400043dc8b4002cd6ddec0010080e3230010d4803605f790008c0d6508005407f610003a080008b08001af054e35008404125c009c08045f700039c80ae024d8001045acde8005a0801d09000a8480160802cb3005b388018128bc8007a080937300b57c803c0802fa5046384812a08164930000a8801e7252d400020801ba7002b48808a826a14003408002f50479648044064a9c002a08147dd0007308096,
  0x4d3414005e040098045608005d5003cfc803824c164001e01f57000760803c3500582c82100800f0701a43c812c0639fc00c2080d1c300579880d806f74800360800223031bec801e0802d4d08573080720803f6502f3248034080ecb9003cb48030084079b0000cc800c0800565090ccc80020eacc8002408013f334e740805e1218b4001208005bf014820800e080de59000754801e080d873006d18801233ecfc006032c3bc001008009a342dfd4800893ed0400840800335a5aebc802206eaa8011008031c300327881da080ee0900356c82a424255c0158021a0400b80800755017484805c0812973000d8480040804eb3014874809c3b17bc015c08006236e738480423323e8008c08004190059e0802e6ec63400120289e000187cf590003810aa80009603895c00061ddce8004004e108001e3adfdc0072080300d0021788014,
  0x8051f701ee0880340801733009060805a088153b00003c8054085c2c01bc0856c2100009c86fe080080f01bdd080d20800287077a2c8042384c6800040801d35005160802c0b6d38006413ae80001e0a29c9d00000c800808103370003d480341cef9c00240428940072080487900dfe08024080041b013518801eb2c2fc004a4b46480006368b6c00602868bc005a08ae680010030b88000c1bb9100012046b54008604eb20018c08012bf003db8868e04d52c018808000df3de44c80182c8124004e0801a8912893080060d9fcc0016434838003c1b0c60005a0800013320e748008080021d0eddf480341f9f8c0030081a97b00165c805a0803611044460802c0a32f800244a8a0000287042500056344abc002e0800a130b1198800275c764003406fbc400420803ae10008e880120806e930002048038,
  0x198524004693bdf00018080332f008460801e080028100d2848038081e83500063480180800d01008164805208000670c53a0804a488d8c00600cac9c02880802d4305e33c80220801e7101528882ae0801ca30054d4801e0808ca7000ca0804c080092503d36880b4038a6000320980cc0024302f8c000a080006b08002b30ca9e1001e080743f00198c80180808d370003248038080098f198a8480360839db5000538804208000bf01c28c807608a10870000d8800208001012566248004080155f04272c80366fe3d0002008002e30288708058080eaad002640812816a23001c01d6430021c037f680120080047f011058803c0808fef00ff00812c0833b2300007880080801297002128800c0801a69001b80801809679b700001080100800ffd0096f08014052f58008a3e96b400b812228c008a080092b00537080020534ac004e0808477000230801e0809caf0028b4803a0236a00086080a37b00bf8c8006,
  0x8015410e633c80767062f000020800e2100129480240baea7f000004800c22aeac006c19bafc037e088ab7d0000588042081738700086c802808005db002e8c8002080611b0087a080046967c8009c080016f080019901f4a10012080017500f2dc80140e5acc0010080043f080062f00548501d4080144d00273c807839b3c4009cc2bfd4007408025cf10b1e481c0080622100ab3c804e6cd4a0000c0806d4f0002e8802407c8c0002008037df02bc0080040805ae50033a880c6081fba100062480660800089080014b04f321000e080f4df004a5480720801c73035420801e0801a2f0037ac8052080004f049bc0801e0802ba904686c80bc069c8c004e080008b08003c702c291017a0801b550664248138080a74500139c840009807c001403c944004c080018509f02480080bc8e19000004801608003b900b8b08066164b8c00e4092f04014c08002595cd6d480dc03972c006660b8200006080397d00aa648050080109d46d9e480cc,
  0x38c880012080c317006d74805c08005b300cb5480060800b65001a60802a080ded700017c803603e1a0019801ae30031664c4ac003008055c00440800a67018794800a080008b08001b7104e09018c080017508008ad00987100180803ee7009c0083a808003cb080045d008131000808008bd002c20800a082bd4d000054803e0203b00076080722f014f94800808055b100fb2c800ac70b00004a0802501000694801c080007f08000e30394bd003802859400a20800347007a808058255570001484cf58000608004a957fcbc80240802383001c3480782addd4016c080008324846c838a940db8001833f2580038080006508001b70538b9003a080007108000a366d195003c08018f5003f9c805408007790059f480082b28fc0066142f88005ad378b400a608009490031688290083117100006881a2026fc4001e0807211006cd880320831a9900004c804e1232980022082e42100014480ce0c33e800185e31f8004e,
  0x285f640066022b98007603069c02be0800eb1001620836847b730007c08003ad1caad8802c0800119080023309b901001c080563300e448802a080c3490014f4801215da10004e080b0e1002eec803e08017f30108388018080903b0067a880120993ec005803ff0c0018080467b047f34808c139cf4002e49b1500018205fe000ce05b32400040849a090000cc804408004c1019624800605d3080024107c600028080b8270001b0801a0824e0900008c800a0800a310306d8814c080004708001f325c851031c30733802ee095d45900000c800e0fb980000c59ab3800540ffac000648545980084080187d0e0b508014402928004e08005f3178dd48042080011900d4d88030166f580082691ca400b608044db000ad88006080aa6b0052e4801c0a50b2300000c801a08007cd02b0a0802e08010730c81cc800c08002c59bbf8c804e059970005c0804e4f0005688028,
  0x819ab70009dc800c080cac900052c804e0800199017978803a06903c01940829567000e0c80b80808ce900093c816a0801795178c488256b5d1840048087462900003c80a40803b7b064dcc809c08003fda0d14c80a8092104000a08075a10004f880141cf4600004080187f11a22880140800e09008c908058080013d080018d182401002621e00c02fa080022d075440801c08064270263888024084a0350000c08012080010f1946c48062080149f01281884325bf844010208019990013908016080330700081c803608040f7003e88807a087405300017c80be215d1800180802221002dd8801203ef04001e04bf18001208079ab0003fc803624145800320800bc300ca54808a33c17000100800047062c10800c08006650118c88048080403f043d88800c08026ad0008d08042080040f20fea4805a08001333136988002c905b40012032a5000700fb25000bc04fad8004e05d65c01ea08010bb0010c8807a,
  0x19b60008a337d7c014c17849c00280800515122de48042048660007a08ed9c500006480780804327007184804602b2f0002008458a100007080840a9838004c080085d03cff0803c06763800200206780006138fc4004008001754dea1c80fc0800727004b84811c08000e321704c82140829f33000c6c8122176e70006c4d3d58005e3d3bfc001a0e1ef8002e01be94000e0802e03007150810e22c8d403c00812a0100023c8048680dbc001848fe0c002408006fb002f44803a03b748000c08006a3339780802610000b356d8fc800a0800191028c208068315c100046080145900255c804206444000720811d35000984809669b2b0003e0846a400d20d33d001da01e46c001816e28c0010023394007e080032b32a27081aa08018d100297c807208e92d30000188162081a16b0009b4802a080366d014dc08002,
  0x8009550e77bc809c081e5b700093c804e9cb5500246080002f080006d0fea0d00860815f23002f78818a1187ac020a08714af00003080540807fb500c7f8802008009a3063448801238e4b4008408000e9080089b01381d0040080006b080064d0399b500142805bc002e0800cc7185538800e049ef40006083998f000190800c080008b0620a8802e58fe54001e08000fb03af80806e019984000c7552240078080028d00b914810c6b4d1405b80800b9901140c807e9adf880024d9707000380800125c932e0803c0803d730034a8800c0840f27000350801e0fec5c0028080dbcb0003cc801a0323b00034070a58000295dd040030088d74001608003b96267a8803e1fa404000a0849f9f0000a880360805261002d0c80d408008212abe6c821aa94dc00266122a7c004c02598c00560807b770024b080060801e9500c4cc800a080062f01c4d0807a0aa254004208002d70c0fe8807c,
  0x665190019208010bb0c70ec800ed0e3b000ba08029c30027ec800413dff400680b801c002415562c001e0801cf900376080ba0800e7d17aebc8040044ff4001a02b3b80016506de40026080849500028080dc08001b108003a103e059042608795f100005480020800d4f05685880dc2bb840001263830400260801319000d708066489bfc000c0801d1b004964801251b5b80028080017510fdb880603dc848003e080033b0565cc803046714c0390100000d9db85480528ae748005a0c8ae40002080024106eb6080120c8b7f7000004800622bfd0000a03a28400720800d3f00184880060679140078b976b4004802de4c007a0a713800100c63a8014027ed0800902ec7f8008e0800107012684806e0809c9d00598080d2080238f0063f48054081fb7d00029c80b8080037120262c800c175314001a0800a57002cd8803a,
  0x13f35c001a0800b15002a388036af7a5c00a04cce84005c10738c00060801a17000b1880d2040a9c0046080022387c19880680872c730000f8800609ea34000a0803923001ab8804834e31801ca0800eb93470ec80d6265398000608020ed0313bc803e1a5760001001f800007e02b01400f8080c277002bb48010c74754002a0583e0002c0800679006cb880b40acbe000240801813004a38800a0801e2f11eeb4804807fa4c005009ea44003c084c66d0001e480fc139f1c020e128a1801e0082aa3900007880444f2580000408b428100001880b4080016712483081e0080035b060ab080a208008830350dc802c168994000c526124002a08018d700987880100817c2f000108809cc904b00014112558001208029830196c480b494cb1c009408025e10089948158080050b00851c803c083dd9f0002a4805a08013eb0025488004,
  0x301038004408007f70077f080364467ac003c086b1cd00004c80780800acf004184801c10dc7c00363b7d68001a08000c5053f5c80720803865000980801208eebc00120873f250000c8802a080100f00745c800a3beb90000c0800d034590a8807e080011904464c82f00574b4003c4b718c00b408068ed001c6c802e08013d90338a08020080038f019be08012181894006a01bc7800b0094fe8011808000a70228a880c812383801980802ea3001348819208372610002bc805808001bb0a5bc4805008016f7001f9c808892ad8c001e098cb8700001880320884f6500003480400800053525a5c80062bb648005a0cb10c000601f7e8000e046e94004c01c05c02c40800511023b148056c88240002808094130066f0800811d3a000480828ca90005b0800a0802fd10120b4802608011ab004c1082e60a5ccc01da07935001bc080179b043a28801e,
  0x834e470000e880be083a3c00500820dc100057480dc0804c5500045c81220808f3f00cd70818402bcc8013408003df01a8a080063258bc004613bd3800443e0c80007e0800dd5142574802e9791580006447924008443d31c0032045530024615c974002215c8a0000c0804c2d0029b880b60b0a3402500806d31002d9c800e048ca0003c1dd44801e4025fe0003c083565f0000488026080040f08005cb009615002208001f320b3f8809208000c795ba1480163e4708006c082050000c08000430c8c2880202bf178009c08002a5195be0801c0815ba10000d8807a0800449006f0480d20522b0005808bb0d300006080860800abd0503e4807008d99c0384080193307368c80c60822031000120800203b1f4003616e5b00034079338044a1be51400ea08001e70073e080081edcf0001e046a1400540a1174006a,
  0x6ce28005428b7b0000e0802d61006de480520ab030000e08021c701d4bc80c00801541001e1480488bda74003a0d15b0002a27f714000202bf1800604a7838004e0800eb100452c80163471f0007808071e100276080180800d55270bd0803c0803f5f00f378801aca9d24005a0800d0300dbb080845a645800d20800e712acfbc8046080316100dde880300804d8d014118800e2099fc000a7de0c8010e03ede4009e085038f0001308178085c3510000c08108087d7c7000030800cbd7818001e038cf4008a39a128013408029470524e080520876a5900002482b4080c145000b6c801001f194002008062d5001274802a0a3960003c08000e3020fd8805e0800bf50033e4802488d1e400449dec4c00a60b94f0003e0817f0900010480dc080022307380c80a40800b2901207c81780de864019a0800aed0a8d90804626370c003e,
  0x8195bb000f74800a213930004e08095890062ac80080804f9101a884800a0809c35003db08060080de7d0015f080808cd350004207bc7c01a40c541110000048510080386f00041c804008018b9001e2482a80881f5300013c80a008d744003e08017cb0655b8803a08004b10e3f64802402bbe4000667fa70000c080cf5f002a78805008017e12422b8800a089d6af00006c803208001f3230680801ebf7dac003c26539c00460444c0006c1d0cb8002a08d3b4001408013f3023b648070080438b0032ac80681ab20400100809c110004148012324f48003c592080008c0326f8006c05c990002a630424003c080ef63004ce480060b5168000a08006231c14cc8114081596b000fe4814a073458004a735aac0018055c3c001c080387d001284816808007130302dc802a144a08073a080028308002e300674d005a3737200030d8e8c00004,
  0x8031db0268f080580804b13004140805c0801aad024d18809002a54800f402160000b6b5613c01540a656c00500803b2d00136486c005aca4004e0800d2100587080120811aa10001348036090dd9d000020801208058f100493480340800251006114801e034c98001a080006b022dfc806618fe480040081cce5000228801498ca500012086a57900013c801608048a10007e080060710340050080004708004e1056e65001c0807ced007c8c804a08038c900d8e880460a063f500000c803c12fbac005a670d70002a7f728c00369954f000604a07f003f60492e40036080d7a10002e88354116d300180080094d030030803e0479140012080244d011f9080180802a6d002ea0803008098a70064008018080683b00b2f0807e080002f080006d0ff7e500720802e9d0259f08040083bc6500009080920803e65001204801015bbd4000843a2840036103490003c080738500e1f8805a,
  0x20194001c048264000c08029ab0018b4808011d7dc010208006d90ed26083960b015c03ba0807f150098c08034080b8f70003a880502e193800120339a4000c0250b4004608007f70a0b30801808000b505bec0807e12144c000801d77400100632c4002a29f7c0001208025d901704c8006080018d283fb0804a080076dd5629c8016080014b1446f080de080307900690c80120800805c8f9108018080015b080033500e041002c0e9b1800342d6180005c0834ed3000388804c08012970053d080b608016f900193c80b208015bb000ea080c2080467b0033ec802a080049d00dad881720801d4101b09c827002a6b404584db624000422d22c0012571c38004e0b41a4004e080008b0f2790800e083269900059c80a803a17400160800209012e888080064ca80004745b9000149aa5a8002408000e9014d20800c200fd800066780ec0006,
  0x80a28300057080fe0811291003e3c84f80804b0d019c34806a080009dd50ed0800808001b1028cc080100800c5f00ab60807e0f486c00440800f0b3691b480040800071023274800808c884001603be3800260801645000f8c80520294d8005a02e0d40042081490500021080c8060460001608006df015a2c8002019e7000a8080188f001220802808014e30020d0803ccdb1f8003208014cb0175fc80be06ac980012022be400aa08004431b9b00850a08002f918920c81a808019db000cfc80243eb56c0054160f8c002a080e3ff0001988024b4a230004e29c9340122d319300024080019100b13880240802a01014960801e09c82400040819b91000264801808061c900024c80500887b5100002c802e02e2f00074080667300066880940803afd0015608048080a2bb0013b080fe30004c00100801c9900adac802608000df011678802e1104e400060802c81000b408086,
  0x802b990009c0800c85c668003008051df000918803808013930095f8800401c830000e05e9f400dc08000670471cc80069aa7f0002401ada8001208005c9009a5c802402dcfc003e080115902ecc0804e08097250022f480280d07940020411284000a07da00001e1038e4000808985e100009480b4083e9e30000bc801e09d289d00001080364fd25401140804f6700421480ca0800bb91aa888815208052db0025f4830c01a9440252080177b00a0a8804808089ef0001d8800a08042e30034d4807e5a1158001208007610045b4805c0800335021e6c805a0800359004808807c0ddbe0003c080276b003018800e01d1c400a6116280003005df60002a01f23c0006d46ac00050081d8430000a0803a0800c7701e354802c08005b300fdc4802ed2eb38026605271400101d8f2c00060802da1003900802c08002f50868b8809c080227f0008f08130,
  0x7f6be404a604f8e8000416e6c000240de5b8004a1c9acc000407a754000802029c00300832cb900013c80420804bf7019b5880281c4b08003c08020ab04f0e080140805deb002758802e080008b2b337480300880d400360800a9f0803d0806008004ff00aef0809008002dd005070801a08ebd7b00003480520849f790001688018021f78003cc405f0004208043f901b42c8036080035b0e8c8080240640c8003214a4c400529a125000960813c1b00080480502aa9b4009c080013301a2b4801e0800611006290802a081a7e500026c80907ef42400120804bbf02ec58801e4c9e7c000c0735440072080175d01f2a080700800167173f40813e25c674000c0633e40012080017fbb5228801e080064706414c8032c1c498006a0803a1f00213c8168181c5c008a08367005c05bb830004c06e98800501d4188001c,
  0x138e94004e01b46800121338cc004208001374c1820801a0772cc00cc080325d00172480584d550c00303537fc00b4080083f128a5480e0080c36700182c801c080385301689c80060800b7b00e0b880380800dab0e0e18800a082a419000c9c80180800067045294802a44a390002ca6d9c805e6319f8c011c084c69300040480521d9bb0005a08021e50142bc800e1971400060080263f003e80805408467950003f880420800a63038914802a080176308ff008028080b32d009090805c8a5798004c080003d0e51a0803c88948800080556e8002e8f8d040096080048b08007610038d10090080002508002cf0a32910060080122b004cb0803602211c000208004c7010900800402cdd800124b771c0038080582b0077b4800401ebc40020a82bdc0042039ff8004662244c000e0804ee9002ff0829a084814001e08058ff03098082580812515000cd0805e,
  0x67a1402640800653004eac81a41a8ed401ec08005d505d62c811a0811c9b003ee0801e08118c9001f4c806cc2f26401e60dfcc00010144c6000125baba4001203d158001828c03800360beddc0036567f90004e08001330453e4804e081187f0001f88018080a229006e58805c08024850040d080246f5f180082080c18d00099c807a0e7df0004c082ca13000858800c080017f00c6c0803c036768003c08000b50800233017bb1001e1b572400aa0238c0064e0801c190051bc805403211c001608003ad012b1080123b68a4001a96ed2800100b2ae8002a03207c007e0813feb0009a8802001b5f8002208000a704d124c0120800e590baf608038437cb00052080a0750060cc8012080026b01d89880d803457800e41b79b001b80800b6f00fbc083180803d33007150802808002ab03aa408044080074b2f144880060804c21000ed48004,
  0x80dfb50026d0802614206c001602af780050080098f0172e880880869e410002288020781568003c08004550afa50800a08013f90c4d4c803201a2e800302bb72800180fe4280010082f441000978800c0803f7902eb30803206deac001608067810042c08078080018d009870804808002c51df64080b49f58c8027c080300d002ee084b0080001f0800083093a8100148e8b180094080029501cf5080060807e710019a4806208f4d1100002080e8080004f04995080361d4e7c000e080c7070001d8802416f0c0003c607e88002202da44001a0842d210000708034b9ae88004e1d403c0002cf2588000c22115000300cf710001e04649c008a080018d08004cf023201005a2a63740034080088328a604800c08002a5120bf4801431c03c000ca48054005a08007eb001e08803c0d7720007808016f900215080885e7d60006e450e0c00e4,
  0x7912d4003c08013ff0134c4802a08007c909fb7080600801b4101c2f081b60814c1d000aa4800e2ad7c8004202996c00600806b2700083c802454cf04005e4719c000d80426300228080933d001ec0833c080010d10d448804431dec0007208022db06898c802a034448005a08164ed0002ec8024469bdc001eb7c9100072080872f001bd480967285c00042030b740058080013301f5b4800e080013d04b1d0801001b570001e080040f49b06c805a080089f01e720803e0da78c00d008023330006e4802a080062b2a945080441f8518007208004eb2af394803015e44c000c06cbe40016080002b0844208030092a00000c0800cb9004ed8803c05de10009e08080f50010e4801208000ad05e330878c1cceb800280800f6700eb68803e5a013c00760852c000300800287039c6080540800b6f07120880429b79cc005a0357000048,
  0x8016550011dc80140800281006df48042051c20005e0615fc003c0800071aa36ac80180bf4540090080061107a2a480aa0800455010498800c01ac5000720802c3501a44c805268fcb8003088c3c8032c20a49001f201bbbc011a0807bc700c0f880520879d59000054803c046a4c004e0637e000120a1f940018026094006608006550141c0803c08101ab0003788018082c405000918807a08001af036a4c811a0800329007e708066080055700f41c813c02eaf400361209c0006204b3bc000608027530019908018cb294000a23fdde40012907f58010e08011ef0e1b7485700801d7100227c8004080002f0e523c807801ae44002a040830004e158334004a0801915006e208024085ea4b000098801608033cb039abc804e080013910abb0801484c458003602284c00520800827030708801808002e70100c88018190e48010e,
  0x8039eb00049880621b1c640048176824003a080150500f78080685d175000ba060374021633cf10007e08007271a0374821001f0c4000c03b27c001c089b215000084804a0305f000fc08480a9000428801c25ede0000608013c30562ec8054080021d11085c808a01ab08000c156600003c080006b0258d8835a5cae0400da67a8a0001008016e5063f0080260a7f840028ac931400301163f40032080016186c0e0801ca025e80072924f9c001208007c3bb24208018740d3000b408003010d60f880060803e2f004614803e1b9340008208004fd008c4c801208004e1010518803608020fb00dbe480320800241080035500b9d90090080223111b71880041198200386051ecc002408c495d000014805a080013d08004190171390070b41c3801e20802e0d000eb482a6070e58001ece0df400160800de50fcb40805408000fb068fb88006,
  0x80033d9900a0805e08012230409448002080094f01a6e0804601f4ac00ce0800e7d026b888108045208021008001b108002d701f95904681e1dd8000408005cb08e230807208004bd05e32c80060801b7f01f50080122255ac000208044590050f8800a0801a7d001404801808004cd009f84804203fc900068177d40002a081c4930002448016084a0710000c08014097f480010080032b00d158805401d9d0006c089fbd5000078803c0811e99003480803e689b8401320d706001c81951f0002833d5c0001828e2700036080020b00ef7c805006017c00286143dc0044089f5cb000064806444442c00f28ee100002a2fbd6c00f008001df01a5fc8148080045d17955c80924d2118031c1800007080008b5f7de10036026cac0002082bc09000af08064080033b0080e88048049968003008006df00b8388090080006b179a18806008010790018d8800e0805c47001c04803a,
  0x80051100684c83aa0298c000240800c5f006f0880b40bf6b000820ed8040044080285b034b44802874604c015024897c000e09d95c70000088010080242900082880020801fb5025b34802a038a80003403fbe8001e023d5400120838fcb000048801202349c0008080a85f000bb4801e483c8800660800a6f001f7c802a2b71c8005a0801d5d00190480160800b990015788014080b1d30093a080e4080bc830001488168076d480148080001d0d3ab8844608274c9000784816c05c484010e0f78180006b044a4002c081db070002cc805a08066eb01ad20800a100016702c004805ab60178002408000c101fd7080500801afb006df08024aa1428000a0e99940018080513500033c8056bd0178000a080031300cd1480d4080926b000a54801e385d800016080121d002dfc8006080a603001f688008083191f000518802a0803a15000a3c80ae080d2e3000bf88054,
  0x80036d04e030805a0d097400420252780036c2853c00846b7b6401880c9ecc022608160570002e88114246060018c33afc8004e06920403480820cdb0002c4803ea5e66000e4048958001c080051502346080140958747000028800403f8d0000e098c5c004208023bf000ad08022a90b84002c080521500119c80280800209052884800840522c00180f7c54001208001010d6cc080302c312000b408093e50002a8805e07025400140806011023e8480046d33a40020a6fcfc004608032ad006cc080860d7e64006c08179830002d4801e0803c1f017ce0809c080b8c70005088060026788004e9331b400120915c8004801b1880012020bac000c042dcc006625d450008a0857b7b0002548066d0b7d000062aa97c001e080138b0042b88052131c3400da08007510758f0829e,
  0x314fa00062091e64011808000250a728c832c13f034001e08002d74662f88060bc8a180034080d4590012908014080398006a24f17400020800ed5007df080220801af300cd748056a064000004080022d2a43f88038080a1e3002af88004080215f08298080180803ec5037e90802008039a100c2b0807c080bf33001728801e05b9bc006c0915303000024801e080078d02f1d880080801b4f008908801208016ed0020748072218bf00078ce51c001d461889803cc080055d01078082be082534900013c805a1d8ff000040802b4f000588805601a404001c080019902a144803202b400001c08066b5000438808a2bfb84000601eb5800240800101018f6080500801e6d051a408040080033706d440803008009550283e0800802cfb00046080009d06f0cc8036080103f00163880740816403000b90800a08014e701269c804e2d00c0002a0b75ac000c8a3a140042,
  0x8005990092588012080028d02277c8014092ae4100001480220811f890002b8800e11db8400360803f7d000e00801008000b3979c208188080195b001db0853e0800f7f00377480120800655020a30800e022a3c00a808006fb00386c800c336734001001d57400986f0b2c01e008058030003c480061101b0006a0800b0300228c8030123eac007e088784100006080320800f59001e44805e0814d730000c0804208014d507811480060800aab5c307080240acd28002a03afa400621cf39000460800fb300d67480080816a750004e480d21c85500046082574100018c800e1bbbe800a808001d344cd9881180800199080031d02eba940da080d6ed0028cc820208005db372ff0820608046d50006a4805a0801345001e50800a080366b010c5c804a0846d09000248800408001af1bad40847a0802bcd058554802408003d7796a1c80080801a21005674802e023d180014080f06b000d1080180800de700b14080049cc438000c,
  0x2e1e5801fc326e50011c0a556801f21b2b7c005808013bb0569dc8284b4511400fa0928f8024817b4d800102adbd8003c080319101674080146cbd38000a0801345004d7c8038046334001c35d024002a06e4d8002a08069df00036c800c0944593000024800e6a7f00001836ac1000a808458000280801a17018e70803008001b10800241044b5100720801aab004b54808410a4cc007202ca00002a0802f09000834802608022910171e081a4080035901869883720e4f5c005808009ad0b862c80ae377a7802003f0d58009a08c0c401a0088a2590000ac801008002931783ec805a0466e0008a0801c9902b02c802c46390c006006578c00160827a99000078801e0804de1000bf480140800301c5aa94800a35b4700054432e580036337a4c000208003734e5ea8803608024af02ec5480225dcdc80018,
  0x2785c00781b7f3c002e025a88006615e244000e08ea197000020801802fed000de1c262c000408002f50114e4800e070f1000e808000d342b1c080545bd988001e0800b9b291dec80540806f85000444805a1f3e000014762da8004808000a3080033705f16900540800c2549402080120800509020714804e525620000477a8e8001808010a304a6b8807453a4c000e20805c050003fc809608019cf015bd080300800d2101323080900e1f90013456141805f83e3d78006802bec800240805ad30003a08004080137b064188803c08017f300ada080200800071046ca0803c08004a91fadb8802227f0840024080006726b50c80508b1da400787cc7e40010186ec400320800aab076e088004080010d010b00801808006c515bbb0803e080031305a604804008138950000fc800e027e1800180802e5b00a958803465dea00050080544900b380806c,
  0x2b65a8005a33d2240024025974031e0805387000e7080dea00a4c002c35f7ec001e08a9a5700002080240801eef000e4880e408ab1810000708052075e34001a73f4d8001c080045d04d340800e208c64005a17425000245c084800160ef484000201a94800060883fab00003480240803413027224807c16babc0086080446f0014608292471954003c08297d10008ac836e08038e3003b08802861a9e800025d820c0012080358f0008f0804808056830024e080c00800269835420804608026dd000f6c803805a05c000a080fd99001170805c048698001c066ae000840eb4880012089c4990000fc803e6857680022160dc4000e03d6b80064080b82b000e70801a0802029000874802408006554b620c803408020a101e7d480020806947012b98809c0c84100070059af0021867b820016002a1200386,
  0x800c897bc1348474181d240024043abc00a0019794004808314c300039c801e08000b508001f3026329008c080397d001700802e028e6c005c08003c7312eb480520806c5f0084788006084ab5b0000848050080008308003fb03cb5d000411127c0030080007f03366c80b605c138006c0802f6f081b50801c71f208012645be1400ce0982461000010803604123c0030081d4d1000d0c80be1a9898002a0bda2c00560ae328001008004c100ac388050080667d0006588064062d00049a083156700007c8120db671c001c05e7340006050da800a40817317000e0080340840465000078803c080038f3073208026081437d0010c48016080224f0245b88026083f7cf0000c480220876b950001388014080193302c2d080060574e40040036c0c00c6080009d48e47880c608021950157ec802c079d3c007014e89c0050a07294012ac151e004340800dab0026188028,
  0x41b8400ea080094d01d8a0807e08011fb00847c800a1c5a50002ccbcbd8015c087c0ff000140803a04b4d4007a0418e8000408bf57f000030808a0800923002154807e080c7cf0060c080b02962a00010100000da72ec08002080327b0011d480300430e4004e08057a90119c080540800a816058b88010a36ae800240800df30c9c9080181069800018080009708000fb073a11008010f4f00096593c9c008e0800b6500373880c60904d405ac080077375018c81400803d3f021724801c2437a40062080008908001335a29a90010080018d215fb880142c27e00018042650007226437400460802861018cc0802608018c700d174803c086a0eb00006480180819fb1000134800a08003b332c4a880e4080015d038850800283204c00b808013d900176480e608011270673d0803c08006f1011a6880fa0800b1b00d7f4804a080064100281081ba0aeef40030159d74013e0815dfd0001e08086,
  0x803ee10010cc8016035268001e080514700530480200813643003904808a0b3d9eb000008800a0804be90007ec80bc36de2c002a08003df06cb18801008002411c90c8802402b5000036143e74002008e301500006480180801b23024e0c801c08002dd01b1bc80a213717800429c6ef400482f061c00420800557010fb0805a080025109876c8042086483b00010880420f092400300800b890b028c803e08002e3006fb8810c0801271005e2081be0800527528c7c8040080229d000b4c80f00803517001c4481380806f1f00c954800e182cd801ae08000fb01511482de0800a610122208004023748005cb9dee0007608000ef14fb5c80440508fc002a08010af0163e8803401ffb00006080384b0643d480260ae5f8000c08028d9004880803a0801d350b1a74800e169d300052a6430400bc080122b06508c84a2080082900f8d0800c08026830892388012080002b0e2e0c800c080089b0946748044,
  0x81ae510001c0801c080098f50c5c880060d44e4002a08076630056b8803e0d2bd401a20800a610df9f880ae08044f90018e4801a08006470174f8803a080742d002c64805c1d531c003a395b380032080235102a00480780804963004ff4807c2b667400120800e7501a388807abdca6c002a209b0000400803d43003180808408009f728de088098041d280046023a5400320800eef02432880e8080ce4d000cd8818e0801ad70123ac839a081402f0004f881f4080a60d0001d0803a08003130589d4806c0800101050eec8002080015d434000803a081f313000ec480125afdf8001a2af494005e0ffc480068980ba8000c1a18b0003a0804513000864800801dac4006409a86c00120801877001620804268f28c00a4080013d022d2c81d8080057700558c81d613d648000c08035a102e960801013224000d4032cf80070482dd80008035f980492,
  0xa11144000e08002c50febd88024084722d0000408034080002912fe5880367cf29c015008003d76e7e048044080657100aa5c802e02cb68000808028c10013488030154f78005e058bb4006e5192e000300ffb00002a082647f0002b48046080059905346080266fb3e4008e03f34800380800959001b58807604fc8c03d40800eb9001f9480de080386500b4c8800c04a0e000340800b8d004428805a0800c0b127a1c82b80804801000b7c81ca12ddc0000408085cd0001f88014080403100e2d0806a42b9dc0018080374f0037ec8020405c5c00225316a80020080008901f5b88004080009508002511a06410012d7fb1400d208daf8001a08006a301970c800c0801183057544801c08002ef0c28ec802c5725dc007008001a36c045c80aa177188003608022bd000dcc8586080074f02d1b0804e0800e3b1929cc800e0800259008dc88010080062b0117d8800208013bb0934b4802a,
  0x15c92c003008101bf0002d48058026a8400a408010b101afe4801c21fc9c004802291401ee08325db000098823e08091bb00987c806c167a9c018008018f500615c801e0a87f8000808003f5024ed8800c0865e8b00017080240800f2500d6d8802809733801a4080003d050af080980800b93271520800c0800bcf07c2088006080078d00fdac800c080025700c6ec81920815faf00070080600800b510a8ac0801605013c0032080028d033df080700803b2d000bd0805408012310161b8802a6ea56400c8080015b080026908d8750070071a3c000608016c3003798803e0810421000794801801de64006016a3b400661d91a00096ad9c3c0088112c74021203a04002d408067ab0005e880f0080146f025e48815c08004bd416b80806e080ddc50043e4800408036d100258c803808024f50321f480160800281ca230080080810a6f00073080400807079011eb08044a4acf80030080241703207880b2,
  0xfd60000be2c9a24008a08022bd001ad083a4080035903c9e8809602497c033c080006108002b3047d95003a0804483001b3080620aac5c0028080134500426c80660800b297a4f90803608000d30630fc804e08000e90ef1a8801e37c0740014257174002e095bc5d00001880203cda4800660313c4001e425a20004c0859f6b000048803c01c59000020827bdb000154800c086d35b00002c803a38bf80000c025bd8002408004497558e080060800ec3006f24801a07666000c0080ae05000160801608149e100341480683eafec0022481aa001465e2f7401260845f1d000088822618fe7c001e0809041000240802a08026350024e4804ec784500134080025940968881845b872000f208005c927b8348040087d6710000548038080041b02964480acbbee7c000c8968d400ec0814bd3001784803608072110042888022080020b215184801a08049ab001e20801e,
  0x9391f0005a080003d5bc6cc80d05aadac032a08001e70fcdc8802c82cbd0003c12c96800420800095d8e1a4805208010f318bf7080204567f0000608009f748f5bc805e0984a21000018804444d980006a0a53540020160b5c004e1029b0000a080047f0166ec8068b61b6c00060803571000560807c080df8500409880480800cf10379f88056b3098400760800c5f00144081e21f273c002808025430007bc803c08006fd0033cc8020081e29f000b8c800676520800be080016f01899c802a12a188003c0800419a85160802c081d5a9000088808264f6d401b80801b9100554c80cc08188ef000124834032175c00780804df9000d5c802608109b7000980801ea562a40018082f7130000c4801008027c5007b54801e081d96500058880502fb50800425e90dc00120810c9f000a10805ab96b3c002808027af04404c80300800265192fe4808457dd1c0002,
  0x89af3900007480840805e85000b8c8042083797b000118801802963800060e7f7c0004100001d33d2b480240806e950004ec803c08000f101be0480368a3b8800a8080875b000be8809885161800880800bb7078438828a0800175080043f00a60501c2034ee0002ac66064001c0235140078080c7d50010a4800c08b862700002480420804d27001f9880141c5560000c080009708001af2a5009003402dde0000c740f88008c08001b70861d0807c052db8002c0800e5d09dea080b20803e4100189c817c080add5001dec800c0806c1901b59c80640801e070007d480320217c0001c544368000e09de4c0054033b54009a4e11d0015008853000420800c9103ffe480500801931001b14810c08380210005f484a404fa4c00c6781320003e0c4cac003a080a0b700acb08014465f68000c08007b5018fb0800c0800577012c588006080187d028cf4802e08028810c1dd08080,
  0x2a19400d802419403060824acd000580803c0808f450011d880180800ce507d91880040808563000210803008332330000f08018080035504fd40801a0805395000d3480820802027002aa8803608005c91692e480d80802e8507dab4802c01bc34000608035bf0051b88028080019120b458801e53963400121bdf0800384f5788007207de7c024a0800511413550806eaa383401aa083d3e50001408012080452b023fec801008003f1029f1c8006022fb0008408001d312d1b8829a034bb402d00837751000354800e080af2b0001e8809c0801567025ac080160f40740014024c34002a360098003a0835f8d0001a480720a9bc001162a22ac0196021978002c08008ad246310808a0807a1b00071c8064080187705733c808608002d700e728801e0800653011944803a0205c80050080c0d70020d8803c0b7b200030129f8001240800e21002988837837c5a80002,
  0x80276d00488480c60800fad29302880120393b4003c09feac0014022ed4003604acc8004608135890000fc801e046710001808008dbbd60c0804808ff700002081e67f0008e480160802d070127808042080010f018d44800c2c0ebc000609a5a8008414163000c62da05c04380801d41002004800e08025430079e880580802089056388801e19d124001408029a10005b4804008d4825000084800e08018df000bd880166f92940044080007f2de94480b48ddb44008e080110b045150802c066ad80028263328030c080008b185130804a0abe2c005a0484e80070027df8000208004c7016f0c802a19db30004e08132af000124800c04ed1c0030080061101b07c804e0801b7f0afbe0800a33c354003608068570201608056167f2400820800b8d18975080020800a4900271c8024080254b0013cc806008002690800581008fed00220227a00092,
  0x8000ef01a8b0803245130c004004edec00562085a000040810271003ca880bc08053f30135a081c2041764007008b2baf00002482cc81f1dc002a020d70000a0e7a5c003008005ab008afc8026080aa6b000a7080720842deb00016c807008000675b6f74806208001df6a0e98806c1742b0003a0aee6400d4081c66900060482aa080163302100080a2af674c0032080061700a3b88006080296500e114802808011d12e28f480020803fdd0060588084080074b1748b0812ad6fcbc001208001af6d0a8880800803fd300312884981dda48004e0800f59467dac801002d7d4001ac557a8001c080042700cf60803c08028210007c8802a08006ad00acd48018080673f00078c803e08044230156f8801c0817cb300021080200800517011990802a0806bdb000b9c806c0805cdd0027c480580e27640176080260b0006e880e4026de0003a08000fb02b8848036080229d0408c0802408000d308001010402490042,
  0x80004317cd70801c96c1c80032080426100b1f48004080475d008fc48062080403f00390880360879597000164801c0ceab4037a01b790030c080139d0181888060227848000a080391d0019ec80061240980012a7d534004807e03c000e3fda78005208001c90677dc800808083e700712c802a0805cd1007d0080160804751007f8c80ec0805345006bec80ac74b56c00620f3860001e0802027001094802808002770239f4802a0801c3d0aaa008018603ed000060802a6509ef348036080e5a50001f8807e0800d8b132144806e0812f05003980808401ccd8004208034ff0659a480280ce10c00d8989e74000808a0acb00004c81de08000f103c7f8839808007d30e2f188030083e0a700015880400414a8005c080044900d6a080f008543d700008080d2080139f13767482105d3b540010121224007e3cc5a000180801c190028b08018080044f0054c0802408016b503eb088084,
  0x80158f1bf2d88016b26b54000c6e264401ac1fe8cc001c080063d02a60c801808124750021b4801a0800b153e2e708018256f60001205be1c000a10df28048e0800c9500c5a480e20802f1100691880aa0800283019144807c086a4ed00009c80540802b33000abc801e08002f511e2788014026050005a063f9400240802507000ed4802a080092514d020801e080179f0c38d480ae06c5a8005a082380900124c80e48cb99c000a218d18003c08010a5005940800645143400780800b4700174c801e08014b7178db8807e08006070b76fc818c080d19500486c82000801fd3001474802e02a4f8005a080e2790028a480020cc2e002760245a400ae08033eb001d9880220801c3300ed9c80480800061100006d07b3cd002c08c5cc005a080c25d0003288022080398306843c80680865a4d00002c8016080009d08000c18035990012080007f01eedc801e080913d0003d8800608d7099000024801e0459f00200,
  0xa3b6b801b44ab7a001d608001df074c3c81a208057b500f5d0800209bda400220802f8100094880184ebe380026d8d09c002a08001c101ad2880061a8abc005203cac80186cd74cc00540800ce3039e4c800e0808699000818803c1ed0a00006080156700bb3c804c0816a5f0021fc804808049df00546c8008080397d001fcc8004080e70d002994802601bf9800a2133b94020223c7c0054c0800a7f1e2cb8806c081807d000570807808000475ddce080440807039002e188072080392502368480603294ac001e04e818000c6bb8a0001c8b04e80012080011b080012501182d001a01b2f0001e0801aad00434c802e08000653033d8800208003f1544e2c809c093d6a100001c805408003fb014dec806008043c700e8fc8040081a465000c0c80260823e43000668801e01cffc005208019a90142c8801e0807b5f0047c48056047000006608016150038cc803c0804b650027ec805a,
  0x800139095a3080360850ca50000e480240940ce700000c801e019800004e6c6624002402d624001a01d2a8001e0b6ccc0036162f400072080230b00801480120829b550003988040053c88003649f8e4001839cabc003008001eb00c3b4802a0804d6500a3f88012080039700bbbc802c080a10b002e24803a08018d70109f8803cc82e0001700843ced000460822e05c2f400ba0a5530006408000531b625880a8450d38006e0800d7900110c81ba080401b001de8818e0802329003bcc80a62000007664c80801a75988c00a6d51b0000120807c73001b3c800608045d90041108024082f9e7000348800c0878d0000c0800a8173d6b8802608365f30000bc80060b8c0000cc024938000c92057000be08012fd0064448030c1ac34004208013430163b081b0080109d371c70800808003f1010480800604e94c0060080010f013f24804610dcb80350,
  0x8092c30092f481bc08041bf0019ec859a31bed0003c1b7698000e65911c004e6816e0009608008e900701c80181c0db4007e08007ed032578801e080763f00fa3c801e080085f001c70800a0802cff0014dc806608009253f42f0809c06cf18009009c5ac900001880ba06e07c003e69ffc800123c4f840036080243d00dfa88030080063dabcea88016643bcc0042080013909055880660417e400620831b7900009880be08001cd08006d300c69d001a080040f05201880100801ca514c7d8808a08742d30000848002084ccd50001908028080017f2e5180803e0507f4006c052184004809cf27100001c82642b02ec001005420405a208003a913ad5080160deb7c0078132684000e0800fad001bc8807c0234c00006bdeff4007807fadc00380f0cec00be08ee4f50000188042080f265002e2c80080800b0313b5bc80340800cfb0255e480320800f4d01fa688004,
  0x8006a30bb4d080140801e2b001d488034081d8a50001e0800808041ef022f90801e081bec3000a24800a088c800006080ab9d00015c806e11bfd800940827d370009908026080094d001f04800a08001cd1475d081862c6b2c00263c8c48005e08002695ba79c80740b9838d0000048034080015b04239c80360808231016140801a08001f702ad6481266b2cc0008a080cbb900032c86ca080001f080012540d0590002080033b004724800a464d000012029a54003e0812e390002e0801008000bf7fa4c080060e72c4001e080156500e02880320803bf50009bc80060800053043aa88096260764003a080150b0023588006080048100ec1c8014259bec000a54936000080803ebf057fb080a60c7eb4000e087a18008e3c27fc01b808069e30002a480a008183250007d4801401e464003c2a613c003a1059d800601452180020cb1a88000a09cfcc002c0fd7540010,
  0x7079fc03f411e05c0002282890006c2f9a88003008001510715e880480800449b535e8801608000e5197b7480260802cdb0014b0801e183fc4000c08019330040b48040029904001808677fb000054802a080ba0d0057488074080269f000cd0801e08000c50281a4801208000c1059d508010157bf0002c080163d0cb578800450abd0001a3a96c4000c6fbd6400181ced9c000607cad8001e08cccc5000014801e03a93000340800329059b68801a080386500040c80061beb48001c08055b1006b10803e029c2400720885535000070802e149004005009d207900001c802816ec3c00140802ed3006844803a0800761120af8801a080e0b900220c806a01c1a003740800a9f0afa48826802269801da080109300192c803637b9d80006080025f05d51c80560cde500096047084012c08046030382b480b2080468100148880620811fa5000154803a,
  0x9291c100000c815c1c760400842a65dc00ec0aa8f40024080df3700146c80ba080044f016b9880540bfe4000b8080051100a59080b0081cb730001108064080085103eb6880f0285c480044080172708f2c08046100004942e5d4806608016f7001578800e080224f001924814a7e728800f60b4d64004c02cc0400860800b2908c60880783e30d801a8083ce35000048805c4c1b700064083f03b00034880482d6dc801ca080065b0053fc80660866080010276198000617de4c00380800c8900751c81560294700046081bb81000d1480de08006b90094f880180801697001a5881a00b38e801cc0861e23000060800808000e305a470801e021844001c087a8c00129ceb3800380819ec50022b8801c0800905009030801a08013eb162af4801008024a100327c8044019d14007e051e08007c0231c0013e0800d8700288c83961d9f88003e,
  0x8299cf0000ec802e0503e8004a17c504005a07bb90001208048cd007e94802a31b298002208023ad00ea8481dc080c88d004c4c808a1fbae803640c4680021c08005b3143958801e6facd4002001f7bc0012139d680054080006164ca0080047c92a800840800f071e1590807208005f3002d8480d2080003b071a188072c0297c0090069b1c000608000e50ad718801408003a100a07080460805c6f00084c805608000b51f7c98805a0812713003ff480460806d99002b388120080a7b100b808804401d1500052080500300bdfc801a0800a97030ec8805aa4c05c022c01aae4003808081af0003d4801205a658000c0813801002120801608037f100042c80380800f0b12a14480840804d59003bec80362dce50010808003d10fd24080286504900074037af80036080800300f82480401206fc01a03aed4c01d207a9e800ba08003a9003d2c8084,
  0x800a752932bc806e05b348008808233a1000108862408014b102c4c0800e3d914400060790180036087b64100007c8018108994001e0ae14000c05332c00048080110b0041308010bb365000421236cc001a080132d000de880180800107080037100e06900ae150ddc007c0a1979100000c8024080016f016fec80420800419004248800e8c1b3c002a0cec98003a01a3dc00b408002c5008a24800c5d44f401d60addb8004608016bd0067d48020080e717000b7480580800a9301188c80660801fbb1181d080080801e2504592080400804be900282080604a6be0000e086f2210000bc807c08058f900051c80980804e950179e481c27c87d8000a08016930757ec81c2196e000018055ad000c8080007f08000fb5336c1012a08134ef00042c810a0800e7d601df880ea08005bf009a1c800a08026b30aa79080060e8bb400021e83e00016176d54000608001bb00eec8801a,
  0x8b0bbd00009480040220d4002404e5040014080018502f0fc801e0800557031478802e712e9c000c08029c300858c80420245a0004a080681100890c801202bd68064808006410c8588814408064ab00a450801c08167930001688036094594f000024801808002dd01311c801a345a780004872ac0001808007bb022770806269044c005e08001a300e4f080181d17e0007e0800cfb0204fc801219cec0004e080003b4cefb4801808001bb05d8ac804e08003f179db08807a080ae9b0004b4801c0800b57002124801e080130d0542d08024080abb9007d88805a14e554002a0800fef34fda08020080002b67d2a0802808be1b9000030803e080e3770032ec80c4081f7e90000b4803e1c87f00016066dec0062080872f000e208078091ee97000010805a5a1f9400e8083829f0005ac8054066564003e063da8001c0800095017fd08006050e14003808000b501d3e4801695a708005a,
  0x8002e70332b880720a3c7401280812c49000c2c8012236ad00006d10abc00726d4ce00010080844f002c40800e1b9dfc007032853c001208019cf0055e08008b99c90001e01c87c0036080013d01cec8838e0800a9900b10c815c080663b000ffc8098080774b000c5c8400081883b000fcc800c08006d3019f14800e0803a6d0290b0801008007ed0186f0801e2e77b40084829b24000808d7cdd0000148016297e7000140801639071128802a080660100064480068ebf9800486cc2d80076080025100729c8050080032b11de9c8012021b18007008000c701ba08805a0800d3d3be2b480080803a5b0007ac80340800bdd0053ac8002080156b057b78801208e4bed000064803c08000d30e941c83420aa5527000008804c028c80001408004e114a48880720802e370008e4816e3907d8000a0801de100387c801233d3e0007e0800b1b00147c804208006cd41da20800c084b4870000a8803e,
  0x625c70002a0805d3d00063480240801cf9001c34803408030fd00840c807a9221a800223dbb1c000c080289706c87c800c7e636c0042081a5510001808042080022d1a577c80ae9f9d200182c8f0e4025e077560012a6ece140060080328d066ffc800e08005cf2ee4708046080568d01f764802c09fe2c00b208052a5002328803cb701b0006c0a50480020080788300264881b008015970406e8801c3b13c002600828ac900088080100819637000f6080300800083026d0080140801f01009a288016080187d000edc80380274fc0004080e45300054c80240e4174005a372eb8000e023be40004080099b00a16480cc08092c500b22c802a0801669005358800e080161913dc14801e0802a01003470800c04ddc800d60805b4b0003e483ce9cad3001742262080034080090700252080020800a75d7992c809a04e648001e080050b004eb4803c87fe940006,
  0x800c7302b1b0807008047c3004e90808ac1e33c00180800d871e26f480180b68ec0098202c7c006408003d10142bc800c03ec64020a08452800140801181006910800408007e100bef8800e08001f7080085900a81d000608003731271c080a20836f2500008c803a0801e0b100758801a08b48b700001c80a0658e3c006e0819e0d0000e8810213b254010e0808c7b0002d88034080007f0800313027c310054080534101ea688042080202900090c800e08008713cc2c880249927e0000a080097121d08c80120800b5d96c2b88030071598005a08016ed005ba4801e080010d08001b709094900e408002e73e47b083d409e29c3000008829477d50000160271140014074284000c2978fc00a8447d84005e04f488006c080084100a2f080249864480002579ff400520800aed2fa540802a563eec0024148df40014080928300049c801e4847c000460246e400980c83331000004814a,
  0x4f9f580030453a18000a8bf35c0012080137b004dd0800c1dfb98001a01ac4400043dc5e40066085972f000210801208009a30029ac801e048630002408009f5095d1881a461e420013a0805917011f9c8136080062302dd808060080bac10009c084bc52a5f8009e0ee3640060080025100956c8054089c41b000074802829190c001842ba240032064f40004608bb705000054803808528c7000134802e0bda0800140801bbf07fb40801008009e30079e080146ac318002201c55403024a3bf000580c0f00000254c14c00100801f9d001734802608000ad085150800c0815493002ff8803c080004f2cb000801208012d12dbb0c80ca0800b033115c880c808003ad014f788234080b6330017f0801c080049d1f8bb880fc08000e301f7a08036342f0c001e08053f300337880ba080041b025704804e084b1190001388140987d880060080005308004c703a799000c,
  0x3addec00a00808fe100b70c801202bfe0001aaaade408500e65d4017a080309508ad688026080028328b014805aac6588001008015372c3358804e18acec00780817ab900015c8026019be000121fe64c00420ab148003a082c8f7000624800208006cd01078080220802b8d000d8c800208010f3015ab8801c080011503f00080185fec500024080014b01e558803204c0ac001e0800a3d096d788028088fc800200800737002c388028080008ba46208800206a1cc001c1a052c00320555c8005808013eb03c94880a4cd1ab0015a52107c038007ce1402fe0486c00062819af4000a08018d107cc08804a0809355002c0c803a08018070d30e0805a01eec4002608cecc3000020804c080635f0002e8800e1a1efc004c64395c001e094c6800740805921027650800a08034c9005d0c807a05d448009c0a693f30000108114,
  0x83fa3f00018480be08001fd00bd0080380804d650401f0800c1693a8002a147eec001e08013c3018d78803c080e3d10007f0805e04ad54007a080003b062d408084080fff1000ec880420800167092d04801005a60c0014080146b15392c8028542454002424dd94003c0657fc000c1e62dc0056b7c5a8007208070190003948030190fb400660802f270006588034abcd2000302604c0000c0800aa90783788068080ba7d00017880966776e400fc080561702af1c854a08018d707b06081521d99d400c4081afa70000fc80020800ab5202e70809009060c700001080407fc77000363bf46c000c1bd37400180800a31005544808408009c7004ca480080801f5106c1b4801608011450ab3d88062a9f03c00100561fc006e08007f775f1d8803a0801ab9011f34801e2395f8007e08074b70062dc80420869fa70000a880140800a990070c080420801091164284803c,
  0x80bf87008110802204fb8400680801003001f4c80220335e8002a0800097077e148018036d14001e0816c8700298880180826e9d0000d8808418b340000e080085908f84c80d20802f83094600804253ee64002e03ab60015e137cfc02165a39e804d408018eb058f70803a7590240006040d70005a18ab840026af1ad0000a01a2a4001e3084c0006002520000360800065061a348012327b70004e0801a03001e0c801e0d8318000c08021b500ac80802a0800209085c7480305a2bd400726a93c8000608001fd0247d48002c632d800420801b59004864803c08019c7015e54808208020b10bcc8880060804531003dbc800e1a60b00016063ccc00c2080254302a10080240800b5d04e278802a08004ffc31de48058080065300f12c81220809271003c5080a20800e9b42e40481f619b0c00120080077300480083c00801b05004f808002,
  0x6c6c801440800061031490811e08009f70028bc812c080f2ff0001ec83380800a4900b8f48018279044002a7084180006128414011a08007c3002668801608009070078cc801208000d3043de8801e8711f4001e02988000b608044090005548076660fd8004e08045c7004e84805c0cf37c01ce034678015a01e65400620ad8c00064c3a3c8006e02ef0c009a0801bd7001638802a18a22400302e3a04003820b88c000408009055a8244806e092084b000020803a08028d50c6e9482b408397b10001648142458e80002c081dacb000658808e08e147300003c800e01efd000600d039000044a34a8004408023e3001120802405bfd80040080c895008088801a024afc00dc080384b001764801a7eac58001c2cdd8001a608000e308451481d20800641147d5080440800de70c8d388004100007f3f9900800c38e3c800ec,
  0x13315c006608002571557888012080144d0cf9f480120804c0d0020208004795a38004208026290436748002218f900004080055701b108802ccfac700034043788000c080730d0012f081b014db7000300888c990000908044081d50f000118801c721710006e778a2c00060804c33005b288036080300d00f8e480428a2728004e0807115013d54800c080031d012a94801808002413f3154805a0805deb005800800a0801a7d00282c80540886dd100014480080597a4001608335d70002b8821c08000950283508182084426100018482aa0396480050080953500cd28805a0801c7300fb2c80d008080f5005874805c038cfc00120803afd02246880060802eb700371c801c08005990800649006835001a08001bb0902b080240800269031988838e08008f5002a9c800608000d305ba408002080009702732c802e0800bcf2d56a0800e081215700078480580e388c00840800a575fa144803029070c00140aa1f40036,
  0x1885c401b0085f39b00003480a808003d794d3448016080069d02b14080b008001cd49fa20800a0a7ea40026080009508002bd018401000619ad1400400800d8b00bf64800c62cc94001808045f700057c801808045d900d6a48056567c1000060800d5525f6ac801808007e1001cdc807608039bf0005b880060800e59001794803201ad5800e2080009708003fb039085018c080026b00adac81a40800ab553280c801e0803167004a888068080e3c9001078801008003014bbce885be080005912ae6c811c145454002208001a3010c508020495bb0003009ce90000c08026650bc818801e01a28400960804b6d0016d080040802a890cfbb88012080075737bb4c801e0808021000798803808008dd004e28801e03e4140022710928003201badc0048080b95100181480580f162c00320801529004670802807cfe000020800b1b6492c480546e75ec0004080112d25fe848080421e0403100263dc04ac,
  0xdc17d8001808068bd0040688002066a94001602f6b80030080022d00c918803e29906c004e9793c00048b33b90006a0806949000e1c80ce0985400166084357300006c844c08567730000ec801c0600cc001e1c15380068080ca800420755e400ac0364bc00a20805d41001458804a0800e5d004f94801e6dffb8000c141770002a068d8c0006031630002e080014b14e02c80147cec04006c03e35401180800107080013701388500aa08080db0009d08094080047f049188803e0805b0f01904c8016441000001407530800547c0630004c10000136ff55880066c7974011c01b584001208021e5025eb0803a504f24002a05e7e8004801a9e803300802c570025f8800813c5e8001e087b0470000c4804886045c008a78c7a8000cc8965000480815091000620802e1417140374,
  0x1d0580014021620001827b9f000ba080924002203a398000c0800511004c2080060812f9b000ce480320b9410000a08007d3374a9c804a967c48001c08018b9016b9083bc0a04133000008825807634801cc0a1850000e080008b27893c801220a530002a08184fd001124801001d1fc003801efbc007e08021850c3cd0805e080c941005124802608007370583a8801e0801f0f02f92480b208804e5000078800e080062f008054809abd271800849bbef000a20d24a40002080013304106881540801307071040801e0b2404007e914448006e080065300f9c4801e0843e2300005080d005dc90001e0861f0900006c801e0834de9000108801a23d97c0130080004f0c23ac812208300bf000080830c0801609004a68802e46de2c00ea100040f00c88880c803e52800040801c4f0128a0800c084a7fb000048801208000470d404c80025509a00064,
  0x80183700a38081be0802b3d00944c8010264e3401620800f0d033120804a095474002a080127108a028800408039af00243080660dbf24000204e320003408006ad01b1f8803c019f80008096698003c010f3000010080f4a30002a08002651cec00360b2cd0001c21e2f800de1e00fc009c080006b05f76c80e6080d2110005c8802802bcc8003008003b900f108807408026c90165e08130080002f1cb78082220802a8b004134802c08d05e900005c800c0807cdb0002e48046cd3d4000546248b800800800e950018c880a00802965006f7880321ada9400120877ad900005080040822cd9000cd880180d08a8000202074c00549cd5a400940809bf90048cc82760800305005598834a0407bc00a80cdc4c001208004e105be50801c0800a13005bc8801a08016190477a4801ca9883400b608015650a54c080420a81c400580be22401c2,
  0x80f277000ee08058085167f0002708032548c3c0058021174006c9e2f5c029402dffc010e0bf940029a0804a6b0003e480e40824235000084801a08005099d91f0803c1cac480036089bc6300003480660f3760001c0809401006528803008006f7003408800e0800c4105084c809c93ed74000a08259910010e080260802aeb09e314805283f8b0001408036f7003548807804ba280160080673f011f288344837f10000408cd58f00001880500850b5b0002c8806008016db007348800c0801a350021708004080368f000fd8802c080048b19f010800a080019922b69c8006457dd000ceaae1b40066085253d00009881f2080018502bebc81620814467001a80804204b3ac000408001d310c17c8042080003d055b90802a08170db0000fc806008139eb00050480660800269010590802c0827deb00027881aa08020ab04103c80163c11b8004e0800af3001af4802a081da0d000b8880b62e69e400ee,
  0x1a38c0000a06b0dc006809ab5c007c582e1c006c080c09100281480bc1a76ac006a067440003808ad8b500005080340838189000108801a0800af3001ef480100814a2b000d2c80080283b4004e08000e308001990a15b9003a01b1ec032c0cb1ec00700800241a86f6c803e06524000220805e73006da480a20807853000e88835c08002f5028280812c02505800640800757ac4220805c080f91d005cd880880800ddb09a3688018080011506253880141a6540001e0811e2b0003bc802427c83c005e080440b04bc008164054848007e0804639000c348028080121d005ed48038a2524c0064080008b08000a33cd2b50036083c47b0001f8801808011e700e2388066080004f08000ad1334f5000c1149840006083f11900004880d803b0b80008080085d025d18804e0804e370025e4807008876d300006c801431ef2c004208098b10040c0800abb67ac0002171808009a0806b5900026480aa,
  0x8029d5002f30805e125d2401041b2e1c005e08002e3021e708002054d1c001608018d101038080300816a2d0001e0802a0800abd0109d48014080479900e74c80c0636e14005e08006df2948588024088f7e9000060813e0800acf036fb4871a066b70004a08050b700d3fc80360803e0f036fd0800a0d8bac001405c17c0046080107301b3a8800e0817a1f0000ac80781ed79c003008004cf04273480460800071080017f0267f100f80800773111dc08048030430000c09d2189000008801e080394d02af34801c080631d000834802a068190004402c128007608155110008f4801e268260002acc969c0026645100007c0808a6d0061c8808a080087109f4d480aa681820041a0800be10854448102049fb800b408004259a160080fa080164f003aec80ba08107990004f88030080003b08000e9092c2900240800aab002250808c0802969019ee880061a12440010a88e14004802b524012e,
  0x801fe70009c8800a0b64fc007850cd6c002008017b3001da480220a7130003808077b900a580809008007bb0068e080900800053c91b408048607af0002420f828004e08028070019ac806a08030a3016ab88006b326bc0054080060d036d8c80fe07ab5800de082101900010481f60801345015960838c082e880108710668003c4e100000a60802b97003cb480620dba70010e0e22bc000a08152c9000540802c14621800160800cc7021474801207c518000c080025f02d900803808007f7126b508040023f10000e01b11c000a08024bb016b6080360e1f9c001208000ef055f508054229248005608a245d000064805e080030501494080720805d31002fac83ec080017b01b1048420035e3c004c0805a1f0008f4807ecf7290005c0c68d8003c08008213705808034082a4fd0003a88036080017b08001b70b850d001a0870b01000058801c080029305cac08008,
  0x800a31019ce480180800233034114807802a8ec007208010c144366880520803ea1000b04803e0815ccd001498801c080a5a3000f008032134714004002d44402e409b59c0090080619d025e44800a630de0002a0808af100eb14813a03cff800400800d796545b881040adab003180800125199060805a08007cd005b04804008035bf011b748012081b0b3000108801e0812f2b002244804208000c520b12880480800191019ed8800808002574ef8f88082089081d000054803808666e90000c480820801dc5007d708006080826100c24c803e08008dd010a98800c0c4690001e0870ac3000184801e080bd4100015880f4080003b06c9f0816e3672b40006054768002c0802ce3008c90801801d20000ba029bc403d034478402b2167538002619f64c007008001f7015504801e020ee0001418d058002201977c0008454114000a0807d75000d50806e03e90c001e,
  0xc2870001608009a9013b24800e08001cd080025f010c5903d801ffe8022204300c0082080480b0189308024025098001e08003b30271d4801a08001bbaee6d880703fa8a80012081b0b9000f3c80a208002812b57b0801a923fa400780810f33001114807808802d500014c80d6080159700453080b4080553d0078188006bf24c4005c032e4c000c03a3e400781612f4004608046cf01c470802608000899719548040080005916ded480ae08026c9001878804208010af0010ec8012284b8000121419b4002a0801949000a68800c0806719000b7080081909a000ee045f24002acbb230000808001991c5b6080163e2b0c00c00eafe400920800035080006db9767100e80801fe1020a00856408007bb019f98814a048ccc0020062cfc00b81c41e400020aaf500030080903b0031d0803c0f61d8000a04766400782ced3400180800d5500456c8044,
  0x255600008080993d000550800408033c10022c8802c3e05f0001616c7f4002c0bf624001c03e55c00020804e1d004f30801808000c703a2408054080161b1b5638802e082a6ad0000fc8018080b91500027c800646bd80003c0801aab0130088032ce8c9400820801cc90796e080180543f0001408001a3052e88801c0fb8b000540800139080022306631900120a69ec004e0250080026080078b07f8d4812c29ff0c0190080ee0900207c847408027a703ee14821231055800160804bdf005c1c800207bc58014208033b9012e348038031a9c0036080060d00f788803a03ee5c000208000bf0433108078d01b60001c4690c8004e0801ddb0ba75c805a0425b8009008234e30011b8801208008210229a4805a08012af017d6080200805e2d001420809008000b50b6c00802a0814d710002e48054cad5f40010080ebc100111c80fc09b1fc00141ef91c005a,
  0x80017549832880480801139005b1880280803a2b005b68805a08011ab01b4a4801208009892ded608048080336b024bd080180800ddb002a60801e3c8904000608210dd000078803208028610006048012029e9002f416f8e803968c734c02040801af306248c804c08000a3095cac80120800059080010d2dbd4900f2080018d03ba7c802e01e25800182c884800062445b4000c02562c00120873c0005406ec2800240800c9515c930806208832f3000074800c0204a4000a0800a1f005820800c080134304d17880440800e2f0097408016080636d014d9c801e080332b00cc788120080398b0190c8800e080adcb000c648024080625f00808480580800aed005b148006513918003c08002831b6600803608054b30002dc80f204a510000408008a523dbb880b0080149901358882160304ac063008012232756fc80100803bd1004854800e08044a10005808006080079f0189648064080004705439c801e08033ad00a77080a8,
  0x910ec00020800313114470806a080000d080076d182e15003c08ebfc001831529401e82abdbc00820801e8900972081fa08009d9078cdc80180376b4003a080032b0e062880b6080259f000df4810e08002a5a2e800835e0839b6f0000fc801208000fb04b720805c080247f0112788010297d68006c082a9350006308002d480dc001c0800f0b017814807456c4140036d2c32000821638e4008487f21c0084088fec0008083bb99000154801e084ad9d000280800c58dd68001208017bf060d4c801c080026502856c80de1675b002e44fdc3800f00802f1100ad98807c08007573d7eb08398083f93d00008081300f13e0002c0800d8702bcd880340800095080014b129721000e080050b00fe84801ec3168800fa08003f5030f3c802a5dd2c000b608004a302dc7c800a16ac400080045c4000b408019db1a1878805e063c840068170cd4003608000b31b83608024,
  0x8000b32efb18804805fb68002a08019db003dd4804408001c9028fb480ac0806f0d002ab4801476a7d400100807a5f002d54802464197c008aa0c5c0001e080085111861480240b8824003e0229c002620805aa1000834808008010bb05cb7c81a806e8140134084fbd90000dc80820515400054b7f4c8009c1310a0001e224afc00983d7504001212f43000160802d8909c30c808008006a11c84dc8030080623b005eac803408063f5001be48030080357700267c82e405d8bc021cb4985c00d6080006b5a6e708098097fa00030080091d00224080060800d55280f94804c0e1f54003603f870000cd48cf8006e08050830042f480d6080da1d00147081820a01a4002a01e44800667877b4002e08425030000f0801e0df9bc003211a53000220800b7b012bac806c030fb400120800a31005cd0805a2c2dc40084,
  0x8012d100720c800808001d31b493c80a8311324002e33bcb8000e9fa0ac00460802c390006308054a0fc38000608006bb08e254800e72e0e0005862421000180800469485e80810e0802fcf001c8c80442d877c0078376fc4000608005cb006620813c08051c103583880620804b3b012244800c080170f004c9c804208097cd000e3880e407d24004b60cdf34002205e7d000660a1874000e0800c89001e5880420806a4b0002e4810208012c1105820813008006f7002f4080300800abd0376e08008266e10002808000c1141000802a255684000e0d0a5000580800b9b0151e081161ecc4c000a08002a513cfe08030080103d0018c0802c01f588002408041b70587e0824a0801369005c6480aa125c1801fe0802149005edc83480d8ea400cc167cfc0016111138003258e2ec0052296ca0000608107a10009e4807a0800407018e20801c,
  0x8002410487148074049b640028080546b00033c80600f89ac0006065fb8001e02ae7c015206617800a208008bf053174808a06cdd0007c080c0bb0002e880121ff2840026080201d015238802a081f9b1000424800a08002830628e0801824d890004e060f6c00146cf3bc00e47acb3c01ae0533b8029cab6370002e03603c0024080048100387c80200807b2b00bd8c81502109a4011808000e3080025101e205035c312ebc0052081110b0021c0800e3922c400400c492c006e0800ffd013a48800407284000200832b2d000100801c10000650d15f880067084d400186eb1f40042080064900ea78800c0800329abba30800e080438d000bb48006a874d800225a114c0014080329f010654803699d370015486d3d800b001db58012c0819009000110811e08263d700012c823c0368cc0106144ff0031e,
  0x80152b0010d0801c04a53800320809bc500166c800c57fb2400480cc9ec005808022bd0ccad482a6080051106531083b0a8851000dc08002c5015eb8815cdc01a000200801021127ea080120911840078080eb310055ac801e161bf000580800071080028112066100020800f0d01d32c800c04d614007c08006f142d29c807a080092b005fc880301853680018081daf7000188802e08003b301c434801808018df053f048030803cac007a080ce7d000328800c0e5b70004203523c00220801741269ef880080f1f88003408005cb0029d0803216b83c0022021498006801f82800ee08002338bdf94820c080f5b1001124805e0543480236080047f057ab4844a6cbe28001e325754002e353f7000b63ee874006ca3e61c001e0815ef9002ef0801037a43000560929d6d0000148028080013700d6748068080002b144f1480100801e4f002a6c800c,
  0x80035b5261cc806402ec2c01b008007f702133c804a0875745000058805208000e5049764802c2e0f1c008852902c0002080013702d7b880940853eaf0001e0809e4c83340180082a121000274802a08003f50bd2b0806a080007f3bcff480501bc4fc00ae080007f294d00806008003710060408018610a5000760800a9f00de84804e08009e30227b8801251c56400b40abbc4003e0805705000c80801808071d100bad080460809e17007284801e0bfb9801260e2d3401620666d802c60804c33000b6c80b236184800440b51000010470e20004408005cf027b48804808001f702f8a8802208009eb013b0c80a408568430000c48060080232900433c802e1353600038080005308000a35b8a1101c01b5eb000f0084529900009080060800fd900b60480921974e0000a0802f81004ca4803e08178e70000d080165496540032030b00004205cf6c0012080068301e7188054,
  0xbe19400142185c4004008050b70073ec800c1bcec4001e3db0c0004e03e5d4001401f21400a210e8d801c60b08a40308080069d0046f48010080052f040164801e021840002603f04c001608036070334c880140325a0009008021fb001e808418a35450005008021d7013db080165973fc004203480000683ddd5000220802ac50351cc8014080644900179c8010798c3c0012083128f000480806607d7cc00560807d1b000a28801c08047e1004410800e08002f550f1ac801604b76800ce080467b00097481260800fa7017260815408001af080028d010e190234080033d11f31080388c80a0000608005b30d9184800a0800761316500802008017ff00484080b414fc6800d20565e401660afcf8006608001f30274bc806e08325df0001c081ea0812c7700174c803008002f501458c80140825961000cbc802808006df07be9480120818011000150800e,
  0x800c0b073e1080645480580018080006d02b3f8801a08004e101516c809608004eb05fed880580963d804da08008ad1e3714834a038660003c08032cf00fe98801c69e3d0001808000590a2900800e08259c9000b9c807817f02400162b4f58003008000c1013398800e08060cd00283480340884c31000024801a08009d9011e90800408004cd02d888801a080147100dcb4803c080363500394480c00800241163e3480461c86f000380800a3d0035808004080be79000d68800823d0e800360806869005894802e851a6000f2956114004e0777e0059408a4a9d00003882640800ffb049ed08018c8d80000040800de50b70a880060821b9f000b4c801e08002cf04a6d0805a3bf7e40018080109d00743480a408075f5010dbc8052cd3620008037ade0002a08007e1242e3c8058544b84001a0b6678000c078d700004028d280006080edfb001b6c811a08105f50004988006,
  0x8562ab000078819a05781403e8084d4e900021c809e02b438004608025f703ad94800e08042550013308064095388000c0800a8b004c5080120802f4d07b6b4800608000ad08000e301d5210014080293f000aa880180800277373ca880ca092cb0f00000c805042b524005841e0bc001a119cf000ca323c64004e08000e503b580805c08002a102bef8801604c26c000808002510febdc8028040d1c00c608299ad000bd0803608001cf08973c801a08007611fd2f08202341a6c007a080127904bb48803a02b2e4000605fcb8002416fe3000300b475004100f9bb0008203e57400f60801fb5038b20803e080166f00850c80fa0800425005cd0802c087414100005880245e7ef0015c9ff6f8000408032cb006a50801a0808ed300028c802eacfc80005602fd8c000a2af6c0002c08002390111b8802e2b5e94004408013ed007ff48024085698d00005c8006,
  0x12428c009a080650b00397880080800bc3031da8800408008331e3d5080420837919000654800e39e5700024087422d000118801c08004b100abf08006107acc000e2aa588007808003ad01fad880a008021af06c79880140802fdb0022d0804c0801073176b98801e0800b650ad814804e08013d902f6a0800c07ced8018c056a90008a13c5fc014c080095f17a82c80220abfc0052e037e9c00026efc20006409e2471000018807a06d7bc01ea0800641002cd0802c080368f0043288048080038b005168803409b7000014080c8270066c8802a080587b01565c80300800e270042ac801022fc7400140859f5700004c800a08045130042488054080002b080003d071b21002603fe4400045ee0cc008c0800f2500e9bc800413b7a4000e080059501861080e208539b300023480b608006a1313ee08016080051702321480420800fe90115b0801e08867af000084810a4b58a0012601ed24017e,
  0x9900c006c081ed3100087c80483abf9c000e89a83000125b7f14006c1640cc0018081c0c900064c8046092b459000018805a575c6400560929c8005408120b300259080b80813333000cc080500801fe7007ca081086127700274080064d4e829881b20818d750008e48154051b4c030648a5900006089eec001208002dd08002ef00d561007403b248009608062db00038c801685b060000e030ae4000408049d300039c802c0456d4001208092b9005000801c0813cc900022880b00b0768000408016d300a260802a4615a400020b1a1c5000008802a08064c90210748054042a24004208079cd0041a8807c0828300048539d00005c0801b55001e38803a03267c00c8a4c0cc0090294cac050e01bd3803560800a3d10548480300800fef1be5cc8016080082310c0b0802008001f705b610804603ec34008a08802e5000150801a,
  0x80001f506f4080020bd9e9d0000048046030db00098dc1800002e9804cc000e08018f5225d48807c0baab00054081231f0016c8801a0b80340040080202904122c801408028d500247480423f8b180010080003b080004f176d79001a080010f07e61c803a080e2cd0024c080060803ec3006894804e0724f800660847f7d000354804208000a3333498806804b1780012041be4004e3937a80078092c0dd000028805a03a4bc01ae08000c548b688806808026d5068c7880a0023ad801c8080051504c608803608286d30001d4804e080060704ec3080240811eff0019f880320800a7f0c5f2c800c122e240054093cb7900003480be0801a2d00b3b880b006911801fc1d517000c0080a49b00555080d4204938002a060a1c0082080132d007fb0807e0800fa32510ac8242035bd00154049b48001a4d953400a00a53e9d00000c801a0807295000a00802a08001cd04453c801c,
  0x8f4e04002ad627c800200800a13a78dd8800a0a4dcc005602d5c8001603012c001e04ee40001e08018c71998548006bdff18001808d98a7000018804e02637c00d20801bbf009858805a0814d550029f481ca163e40001e0a243c004208001d30175008040080002b323580804201ad840026097f7000a809e3e0023e71930401b60920e802120800cf1027bfc808206d890002414a3180006080260f001adc8012093528000808006074d9e28801e0800455072de4804607bc000152080022d2887fc801e081fd210002208042080109d00cac4801008006650d6c2c800c128d6c006e080050301c1f880303b2e28004e8d5e540010432fcc0024085a1b700003c806c080028729f2ec808608008db051ec080c00a24c0016e163c1c05c208003f507c620804e0b3364001e023bc8002002b01800c4,
  0x26d1fc0076367e0000cc0800dbd2f803881288feaf802800800cb327eef8802c01cdc0008208000ad035f04802c03f9a401f00800611081fb4800608059b301c27880720802db5019bb48014080044fbe928c810c093a58100000c80300816bdf001eb480140241e40066080a0db000700801ed1b7fc003408099310082bc815208032ed004a9880fc053740016c100b7802e82f72e8000222af8c00765da12800205c3e4800100801763003228800e02455c00240817d2b002224803c0801795005924805802d5f4001a080279d00ada880ba7f333400220801567009f3080cc08005d50083888020080035f01ac98835a43a7dc002e08069a30003d8805608023c50a6acc80340800355020e5c811608001af123b08801c0800b9b010fb085ba080062b0c74a48030080061f00a45c803c190a74002e23f4780014b18de000160802f05000c6c802accab600012,
  0x8023f3001818800e08070f900029c805808003714a6fdc80621288e8000c0801cf9028c30806603381400fa08009353ba99080300800071080011516323100e4080094902ea5881e024fbb8010a080071f00331480180809b5100173c803c051d1c001ec10db0000c0800043079108803608044a100445480305f01340024047b7c00ae0896aab000088808e08085d30024fc803007ece40092058cd8001008002bd0298f880e612b3540006086d177000050807008004193db4b080020833fc0012d078b801ae0801d23145bfc8066080010d59d240c090080fa250002a080d4047c4801300800f430767b8857606a68c004e088e5250000f080481f4400009605fdb4002a0801d21151c8080500800b65011320801e040634001008023f9000a8c8008081653d0001c4807808024f700308c800c354a6c000c080166d0018d48006080e1f7000328801646bb940002080029544ec188096,
  0xa12000042050944001808024d702237c802a10443800120c4634002a07d78000400801709000c0080300800c895c8860803808006a311d6108042084eb400a6081a9930001e0826c08000830546c880dc080f0f70002d0801e082543500012c828a080006704ee8080b2039cfc00180801ec1010ddc80bc08259d90000dc801c089b539000024803608013690ca890801a7c952c002801f8e400560a4960006a0800985006b1c8050080121d0f977c80b2084c6ab000198802c0800f0b038cb0812c755338002e080082300312c801e49c680001a080092502ff5c80881a75340020080049301371485440800f171af2d4800e0e2a38001e752f6c001e080c9df0071e0803a28c08c006c08000df2be8dc8012a64610000c0859e2b000078800855ae580046080443f000c3c8038080ae710023e48036089660011207cee401f20edeb8022808ffb1500001880d8,
  0x80a6df003a688042082b8e300006c8042527f4000120802cb3003294800602367000c8080149f18298080ba0801471002b6483a608000e304fd408018079170000c08015f7004248801801c218003c1c299000de080904f0005648252522930009c0800137930918801408008cb02e6308004ac92a8000e0800df317caf4804244e898010201bd9c0198bfcf84003c0800d6948f7c480300820365000c14800c08006df81194c801c0b8a1c00020803ae10266d88018234388002808a735900001880140803bff00b42081c0080394d000ba0804e0be26c002a52fef0004208000890830dc803608007452d6c00802403e1a804380c18d8002008001b702a4b880520800f0d29865c809c0809f7d007374802a080002908000df1a4d99006c02a000000ea1254c002a080477d007d9080fa080042d003e64834808001af04be04803210779800363c8dac000c058da40012,
  0x8016cf0b3a008036080025f080069d009fcd001e0801b65057228800c08032f900d7408056080606b005474805237437001b8041480021c0800cb307527880a8051b080144035f90000a080042706eb5c800e08062090011c08082450354000e080078d364be0802a035dac006002f68400280800e8700c5948014165a940018bc6edc00b8085fe7f0001ec80c00859a6700003c800c08027ef0018548006095250006608a53dd0000b480660800b51004ed8802a024f0c00740870d1d00008c8034080dfa300090c8120070ecc04a6080008b30e91880b430f3e0008e09680d100000c802608611bf000118805ed10f0400260800e170b7410800c0415e8008ab927fc000c08005090072f4801804396c000617597000104e0570000c866478008a0800851015054803e29474800305e8698000c0de9100066080a5fb00476c80d20809949001880801c,
  0x3bc700018080001d08000ef10cbc100140a997800060805e690003dc800608000535ff500801e128c5c00760661380002080023b04cdec80660dad3800640804625008f40800809457000340800e35013ed8804808090c50002e8801a2eb7c4005e320f88007808027d10011b880720802923000ef4829008009058c2dd480420803a150007d08064080025f02479880029525d40030ce3d44003c08f43c900001481c208157b70004d883d2019e44004c49e924002c04ed4c003403dd4c002aae3ca80060082a799000a388020080013d034738801609bb33500000c800204a078002808001075911c8801e08002f90fc3e4803008004cf00fb348014242b1c007808001bb01ed04803401d19c0042082d707000528801e080af4f0006cc815843768402881a63cc0024080160f006f4c8052080531d028f50801e6f73a400300800a7b003c6c80542aef640006,
  0xda8e00002a0800125080049d01a8d5001a6f1da8001808002511b89a8804817e6180036089ea9700001c80faaaa85800560806d9900151c806408010bb00447c8042a90560016a612f640160080f8650007d4801e080830b0042f0800e01dfd40090081e60d0001fc8052b81df0002c08013f938ad4880480802beb009628807808016c3001298805e6427a400ce0809de7000280835a0800a3d0b053c800601cb40005e08004ff032d9c809208038e10310a0807208039410023a48052080004708003df048fa9000e081181f00014c806a083c0790004388036886f74001808007eb004914803608001670b6fa08044080412100156880fc0807bef000860819208010f3001e5c802408001e708002690572250040080420700e16c803001c6bc0006080010f3507a8803c0801c55003630809650dce4006608009716761288116092783b00001c816c080f9a30000fc8138081763b000c0c8176080348b00081880ca080928d00fec481c404201c0016,
  0x8000a30281d881020803a7905143c80ca080103f00cf0080de0875ba500005480382432cc027608031c70284388066081412f0037548118080250101c9a480980802d9d0006ec807c080a3970010bc800c0803f7900684c801ed06fb000725d35dc001209a548002408003710239a08042081396900176480260808ee7000d308058036ba00080084560007e0801051003eb480102afbac003e08009ef007c588168027a4801e60e483c002a0801c73197a58802229aa4400320800aab00709080e25a5e74014c0802b3100627480c008005cb155d94801808019ab13f66c80040597b4001a10e6880034080006111f1c08096c4917c00120257d000d208001b10b5254803606d3e0000608079b70012e480480409d40044c7069c0064080acab001f5c810e0802c09061ae88446080940900803c80461212c0001409fb68008a29db8c001806761c006a,
  0x804261002c348042080009d1dc50880ce0801f9100e4d480400803bb9004e5480d2d158d800180801d95020da880020800be1060644802a01da50001208000c72984fc80ee080010f16df70801408639230000f8800c08012970ddd10800a1cfd7c00360801c19000cf0804eac2d74001208000d30130b0802c0a06dad000008801c15558000a8033bd0004808000df1d44e08138080006506501081ca0470fc00dc032f04000808001cf080035502914504ae080468b001f988014184690005483f87800420b3ee400340800b9b29cfac8062b31448000c0849a0900046080540d9268004c0800bdd008ca0803008003df004bc0801a0773140024080268f00d26480640e8ecc0018856a940078080059914bfec8068080089b00245c805e08012cd00a0b0804808003fb029ac08068af9ff000220d20240212d68388001c0803d330523508026086897b0000ec801608003b3053e088020,
  0x800a1f091fc880627dc9840016080033d05bba8832408008210060f0860032b1d00032a92f2c0058089023500009c801e5f4de0005cbdc8d8001802c8180024080003b08000b50434910018080103d001780800a03db3c002c0247940040758afc001a08011fb008ae08042080012515022480040a2ed2b00000c801413b95c0046080170f01c860805c03ca78004e080028108007d300674d003610df2000100800abd73644080840824073000bb8802009b76800300800cb9002eb8800402ecb0002cc94198007e08001cf0800305008f4500b8080b0cb00063c800e0802d7102f8d0804808005110053e082ee08a49c0018085e2c00044e4fd4002a0289680374080024b00cdd0838408078a100021880248b7f8000040885eef0000a880840800dd5006bd0800c08414d9000588802a01ba140018083ffbf0000fc8020080e419000adc800a05f280000e080033503d3ac8004,
  0x80e84b00039c80560f07300120080700f012010820e0a97d8d00000c82e208001330170d08020081ad11001870804e02549c003a08000e531ae20802616759400420800853002390813c578118002a99809400b4d3bb9400d266970800080804d51003fe8804604ca7c00860800cbb003a3080d608076690044c480c2b86d60003a08058ab009b64801802f3ac00380800649028a3c80820807fcd008a488044080011b22ab4080ea035e8404fe080132d1911d080720d374400641f55dc000e9eaa78006a08007eb3dfb24806c0801da7000804809cd87e54000208025b10008c0803a11bbcc0054080fe5f002064802a080006b080015b0fbd31001a080013301070c806603a5d00016083db40008080015d02194c8066084b781000068802208042f100152480486ab42c0072080470f005d908006080630d012ad480860802b5500d1f8805ea0731c001808003a9004b848012,
  0x82bc5700027c808c0557fc005e08f666b00003081520801fe104c32480b4080079d1b56fc80280802983000b7c803008056f3007bcc8032372f50004c536aa8006c081540001e0801edd067af4805c0800ce50014bc8010bb3e24001e0801003001b30802a027c0c006608003b907e2108054080121f022cf880ce040ec4000a0802329005868808c08c7cdf00002080460819e670018e4801201d25000d40a6b9150000088028080fd0f005538801e080d58b0022d4804e0800cb9001e60800c080022d00c10883b02f2b080034096780006e0833521000424801e095128000408002c511bda08042080067f004fec801e080124132802080a41033780216019d1400463d2d2000540be7b800aa027bcc001c0256d400020801b3700bc78803c0800b891be0b0808803a620001813f5300006080064d00237c800e478348004851f2d8005831c5780066,
  0xa54ac00b4080475d0126dc80d20801d3500227080b20817c95000a14805008194e9000adc80ee122c70001844c10000441b906800900801877011f38804608001cd0086dc802c02360c0048080949700940c800c025d7400a2080d66100045880b202ab94044c0801d750f284c80d00813fcd00030c80a80800209010b9c814a080151108bab880a208003d7125fac800e08000c7080010d34b8a90072048fec000c080048b02006c803059974400420400e800361993f400180802e85000c148010080033d0449f4807408004690045dc80100800a6308cd8480143a9f1c005e0800557012ae0804223c4cc002c23c1f4005e0aec4800207a3e8800220852d2700027c818008151c00b01449ec05a6080072709ab2880f04ccc78002a08036cd0034ac802e080017500a7e88032080392502c23c80100585cc003808005d1939d248028844194001e0688f80012,
  0x70ba20009602cb14002a080142f35f0a08230080031307298080280835d71000150800c08001f7007cf88012080101f00b1b4806208015670028f0809a42849c009606a29000380800a3d0046a080d008b31790000c0805601dbfc05500690fc00120b3c700002059fd4005408073bd000a8480542d077c00240811d8300354480280f741c003e0494a8011808000831d9688801e08a8ab50000b4804403877c00420241100004080102b000fa8801808017412c3658800c0800047080015d0494a10108a760d0001408010fd0044c880d2081e26b0002fc81420802cff0038408050080b8190006e0810210231c001808015c100541c802e080094d0036f080600805c4b0253b0801230011400960800ae7006d8080200872c005bc080139f00880880a20802f1100302480366dda18001805d018006634611c001208002d70069a8803808007610a8e3880180888b8001e,
  0x839e230006fc80d27e39d8002408177b50003c0816a08002bd1c952c844a08002d702a3c881bc091660f000020804608005810329dc8024080110b0f56f4802a08006a3016c68800c08035a1009a20801a0819dc9000f648064080242903da7c804808032cf0669848024080050b0145d480540800859093ad4800c0e268c00d208068090094c8802408003c7011ee0806c76f578002003fdb80040078a08003808000e9485878800a754af400120801a2f022f2080141c8f880060080018508001af01cb6900300800443006ad8803c080121f001960803c080007108001a5419e29002a080034700cd94806a080955700e10081b2161324010c08024a1000ad48386a81e88013e0808f71001354801e0800d0f00a4c080160807195009b948024caf224003008003cb31c1dc804a019808002878b8c8000c0800d030014108038080164f006b808058080002911aff080380800f250378e080108b3bc00014080097700273880700800805026148806c,
  0x8003d702daa4802008054fd00161c8036023188001c08002bd006a508012623874046205bb7800240800065051600803c080b98d0006d8803605b5e4002408004c701509c800e080028d0a90a8805808001b102dbb8808c0802ccf0956f080ae02b88c009a08c14e700006080b0080254b100d008036d9afcc01080d9ebc0016099288000808001bb00c2f8803c203710001c0fddb802ba0252ac000a46b51000969d872c002008000b5014384804808001cf0831d481de080013702e8d882e808028510097c8819408b8200022081434b002d24800c0814f8f00306c80c20a018000040728b8003c08003b91a7900802008070c7000c4080040415f8001a08148d3000704801e0a76bdd000008805a08063d90034dc802e08013c300fca8806204fc4c006001f444008a0986b1100002080100804193000480800e080060702261c8082088b80700012080200803631003c2080fa,
  0x71bf2001b808036e3018370800693064400220802335003960801e080179f009084803c080aeb9008de4802a0802f7501f5488056080c2e300017c80a0080010d080065300ea2500c2127af801f86e8bf8002821a158001e080385700b7b4801a08005db0062a8802815b20800380858e4700002880400a684800123973d4001e080c9190006d8807e19110c000601b87000a409f668000408011592fc640807a080001f54e284802e723030013a080064908006a1004a15019e02b3c0004c0800595004ae88092080727100053c83d80820a89000094802208118bb004770800641d2c4003208003cb0059e0805808000710f3990801e080440900fe7c804e0817ed900016880364314fc0012080042d0697388038080028704efb880105cb0c8000eae15ec002e08000b351a800801202e2cc007409c2e400520f00f0008ca6574800900d30e801ae082af6b0002648054,
  0x844d410004d0804602df54009608024fb05fd78802a0800a3d00b3c480120800295035d0080145dc658005e08001cd0328bc80440802eb10006048142291a50030c1c5be8003c08000a353628080e408001f72a451883900800259015ee88020080115f0075b8809c2c27200004081a53d001698802c0804d9b00664080480c5b70002808072ef0005a080144a77e8001808105d9000128800408018c702b380800e087397f000034801e08002d73f4568800c0800cc70128b0805808000255f0b20809e12992c001608fea8b000018800c907b60004e0804333006ec4821e08008e101cdc880824be334007208023bf00072080360847b550001bc800208079f7001b70800a7ef444005601a590002a08009590160dc802a9f7d4800060802e6f0174448096054dd0007c11eb78008c08009fd917e00805e0b6a9c01f4080667d004d848270080e2570004cc813606a050000c316638006c,
  0x8002810136e4803c4a36bc00a208000b5016a5080180878b690000208024601d3800060ce84c004608005a7003fc0803010000d309156080660808fb700029480fc0b253c000808013eb00a1cc804003c57c00ae080010f080034701cd7103f801a6c004060800b1b00833481642b708c00348ed73c00060800a8103bc888020638c38001215625400220804327021d50801208003a12ea004800208763e70000f8802875d0f8000202d7fc00760bb18800320d14dc003aa84ad00020022210000a7620fc001a0a5598002a080d2650073dc803a080059300ad4080ba05916c000808001a3048b2c806a08349a3000138810408000b508002c502fa2101b00808c0b00cf8082140eeb480212080033500700c81e0080059904417c803c0810763004454806008068590028ac8034023d84000c0800c890036b4804ed4bb60000e18233c00ae023918003c,
  0x208b9c011c23ad6c00f6246d300244383568007e083acbd0005dc80201206dc004808018d70009d4803a08001cd01c848802a081d0b700033c800608001bb0173b8801e02798400300800757007f5c801804d16c001a024e08003c23fbd0007808033470084a080420800fe9540554803c0808153004174819808167ef00014c8538145be4001e08000ad08001190552190050088dbd1000068801008027370063a88026070604007608003f1022fb080ea2a5c940074421094001267d2100066080025900b84c81c6080025108006f1006919001206a8540038080161903305c80ca08020ff003930805c073178008e080062b426ce480681f826c013008016c300f1d4800608c7429000060802409df38003645d86c003601a1000020080006504c3c0801808079b100af3080063930f40682082c61b000780800e14ea14000a1a6e50004e08044a50214a48014,
  0x80f209002e90801608006f100ad648002c552a00004cfe71800140801231003010800a08353dd0005c4802008005cf00484480180fb0b400120803857000728804e9f9ebc000c0906bc04ec080277301271c804608043a50025b0802408109330000d8802c080160f0d2e50808231b324000804926400302a41cc009a38839802121d07ec019803cadc00180800d81001dbc802892d6e40012080169f0052b0800c045e58001208d4fc900008480f214a790002808147310003008030080048b00d260807e08057b501b14480021956e0001e9d3dd40004058f8c00780b442c0006141ae00050110e40003602fb3c0024b49f4c004e080049d007af0807014aff0000e32516c0096080015108003a100f54900d6039a5c012201e218018a84dc8c01860800d03001db8817008006fd3a5db880122fe5bc0010,
  0x2390a401320800ae50039108058080800f0035a0801a5771cc00160800059034bc082a209b89c01c6082f7af0003308494079a18006c79901000520800cb50059c480021405d8004c30dbf0000c080229f002508802a08e41c000c08853fd000054802c0801f1b01aa94801e080417b0010a88040088a5a5000048805608027350006748004080050b00a4f4803e23289800240c67a0007008004070537c080981fea900024035b88002a03c364008e080293f023da8803242c83c000a0825ce1000060801e080048b008f1c805401dd240024080397d000f5480e03cd564002a0800ab57a94a080220479940008080115f001274801608005270cf960804a1edab400ba0802c7701e17884c0d56df801860d55ac008c2187ac013e108698002e080d04b001104812210cfb80166080006b07572c8006081ff2b000c0080425b824c0056,
  0x51494000a0eccb8001e08002a108004ff01641d008a223698006c10d490006026541000325c9224001c080033d02aa74805c0802f6f003cbc800409fee7b00000c80540800097052c44800208089b9005b7880460824c1700084c801e3655e000c608036e900866480aa1ac000004e080025106712480581ca4b4001a08023510f538080040800107ad5f38803208007c3001ed481a8080def50001ec82720950e00024cc8908000a803544006008016f7045d44800e0804ac3009728800a080110b007f74801e0807603001c68808cc47cc001e4093327100001880b6081b89f00042482e60800071474540805c79e718019801d638003a0800acf2bd694801e0c9798001215a22400661150f8007a01f6dc00640809f77000624801e8d7bc0002a0ea6cc001a09aee8001c04e000001a036eec000631e34000b20a69f6300000c8014,
  0x5b61b4003c080283d006b9c807e0924adb000010800408aef77000018803208216170013f4801876240c00301ace94009422e5dc009605f34000c00801183004740809615320400263addb8001e2996e400183dfb040012081810d000118803a035cf40086197608001c08004cd16b480805c15446801f0024e5802a2080279500ef54809c0800b1100ad24807007605c002c08033cb0009948004080048b03312c808c3c96c4018c48a4fc01b62d6c50003008090310039d0801801e400002e4ac784004a0803f8b0005908082080010f0239f4804208001e7020d78800802c848002a03e8b40052d723800066bc22fc0012052d1000d2ce1654003c1a280c00120803b2301e870801e0809cc1000474812e0800cc70e38a884b6080135702ee0480480802b13007b5c80840800ce3001b7c82b225163000d2,
  0x16fd7c000c920b8c002c081d747000304802808000bf01ee7c800e52c688001e9e525c0046080043f1029c0807a0803a27068054804e12d9d0002a02107c0012028538002403181000220236c4001208001b710c728801e05d78c000c080008b0800581055e85001a08006b914fc0080700cf4e0001408029e3000f2882800800065080013d07ba99036608004d590702c8198080541900d11c8056080042d0fbfb080360802fb302ae5c80220667e00078021330000808022e50006e08016083c640138080004f08000535aff0d003c03ee5c0030097dd4500000c804e0800035059010807a161344004c51d80c003208009f500a6a080060803acd007c1c80400800c5f047e44800e024218000618b68c00240c764a70000048012080044301a080803c0a96d800060802dd3009694801e08004c1005e40802a08000a308003e50268f5056e08002ab080052f013a11013808047a5000ba080a20851799000054802c,
  0x1bffc00b0345ff4018602630801aa020c9c000c09f91c001008d16fb00006c802409533ef000024800e080a10500671880d609e3dc00de080002b0800071297b710050080321d00a630800a053544001206a78800120805beb002274809005559c00c214fa70043008003d704a1f0808c44f048001c0801039025aa0806803c790003416a028005a5a0714002c3a583c0022080096b0475c882f60801327126754818408070ab00042c803208057010207408022033cb400120b4438000e03f284004208b2b8000a025bfc005408004930d94dc809208007e1008c78808e08000e3014a6c802608013af2ffcb08004034c9800e60805a290094c4803c082528b00082480780720d4003008011ab0996ac80f0080100301a884801006f60c0098080474d0011bc817e0801c4b0014b88074023ec000460801ca3002fdc80060800e1d009af886a2,
  0x257c2000069c296c000a08000a345b280807808003d1210cf080020810e1d00328480240800c61032f848042080204d157dc080109edae0000210eed4001c01a9640026380ed80018080013700c9f880581ea488000259a2bc0042080033b0305f0805e107d8400c608007c34919e8803e0800a61003e0c862e06ef7000e62ddc94004e0800133032588801c0200d0002a3639e400080800fb300670c8016080095f14a4e080260666ac00160805dc70002e8803202de5c00480805411001954801c13169400240800265149f348048080570501971c82ba080018500e93080a6080038b08003cb01871500300ac65b100000c806c0801247180024805408017c9008634801a08014bd0360b0803608679ed00005c803a08009a3289cb0800243c72402083dc71c00c608bf435000090806c4e4008004401f19000480801607007ee080360800f5b00a54c8006080a9fd0099e8803a,
  0x25e80c002408167f900026c801c08026b3000f24805a072ac800380800a3d73d8a8801c09a110001e61e4ec0002080295d013210805a1a365c005a033f38007c4286d0001808014450010808030172e6000a408018371e14a8819608000951a89d481a408010fd0384b480aa0225b004c608125650000e48006080006502b338805c9ba140002215b214003c01b7bc001a080274d0036b080120802b31001e5c8006ae4e20003a01cd64003895174c002208a2f5f0000d8809808000e508000f15bfb690018082c4800ae04bc14001604f1d00024c15408002003d7a800120d22bc008e08003550457f881b0080072719252884c8080103d00fa3881140800f530070b08026080016f0344848078262144004e080021d38597880040800b5d005f108014346bb800306a23c800de04c7cc00d032c33400606e4a8c0146,
  0x32a8e0005a446f0c00340841b850001a480c80802d9d00d46c803a157800002408007370033d8806808027c503a19880220800c9100d914806e01e0e806dc08039410048908018309660000801dbf0001208015670d7c8c807208008271bb4c8807029668800e61d129c000687faf00064080097701ace8805a0c55bc00084c3a54002e106ab8001adba984003a051780002a0802a6d00fdd4801e06b850000c1cb6d800e403e0d0000c080568d006ac880080802c35000668801c084b75b000030802a08027370327e4801455e704002822214400364ecb28003808017f3003c28805a080079f0020e480a208001c11e56f0800c089577f0000588072080043f00349c808e080147527b7a880320802b9900152c862a16234000880b5470000e080307d05d1b4813808006fd186e7481180800a39121bb4800e080047f0349d8806c08007c3518180802a,
  0x8006832268a4802ece98800012573f54008a5ad90803360800b9b759e1c806208ffda300002880543029f000ae08022bd0046cc8060bd82cc0004036564037e107190007e0801ab100d7f4814004713401060e9d18002c0bbe1000060edcec000408015f7008ff4804a08000b53ef2a880460807b35000f6c8006cafd70001a033ff40022054468004e08167b30002c4801a01d9a800480801d99048c8880184324b800540800565022580800408001b700b2f880140805c77009af0805a080164f0bd1cc8106087730f0001b083800800b030f3a7080e808001f711ab40806c1b424800120a41cc00f214aaa0006c02261800425074ac00a6100001d0800059a726c9003002d588000603afbc000802cc7401fe0b7140009420dd980036080bbb1000a44802c21f25400040fff9c004804c5b4000e,
  0x80011b09f0d88054175500009611db6400560823f93000118803c0801b0500cdf0801608005cb0b3724800608009a30d0ff8808c0803fe9003760804208028510052cc8012594b78007604437c007a0aade91000008804608007370070ec8014d1f9cc005a080091d1b2e3080060812f2b000b74802208005ad0541e0806c0801b65020508802c0805e3100b2f08010191310008c70e8d8005e0438cc0008138f04008a08052c7003778812c0805957011f808096081824700051481b00800b659226dc8048134d1400820733e00018022770000e080b6e3001ce480a206f89002020800b930023ac80e00816a3300089c822208014d500ad68800405e2c0008c080068501581880103a50d8008c233510002e04875c00320800e9b00b4b0800a1c02e400420243d8000c24c300001e4d09ac0006375b880014081b14f0000b080280808771000cc08032,
  0x9ef9e5000010800a0801bd70060e4801a0803383009038808e080092f959f648044080556f000e9c8018080038b003e5c805a080bd350075208012255cac0088080153d0128dc80200807f7900579480dc23cbd4015608003df00d338816a063b9c003c08005cf002eac8022064278001e0800095080020b14ffad005a02f0e8002053dfb8006c08001b100cf50803634915c00700b3d9c022a02aa9003540800f4d012bd8801619b6240006088a631000030804208016f9001c1480383707bc005e0819fd30000c0801a20ab5c0034088036f00006c802008000bf08001074672850042080db91000aa0804e0806377000ff4800a08022090274b0801e080006103255c8060081097900039c801a0c1c00008a0802e3700ec9c80f6100003b1dbd0080220290dc005a02092800a20804483000d5c8012080ea190017a0800e08150df0000c48006510b68000c0800d87001ae080280586b000f8080c12b000160873c,
  0x80023b008f648026080024b219580801c09aa580020080092f01f3d880306a541800223de7d4009c0800115011d24803c425cdc00382c206c00280803865028fbc806c080028308002c50067a500201d6cd4004245f9e8000c65e940003a085a7ff00003c8020568a5c0010080058f2cbf74800eb8a570006ca43f08008a04ce04006003e87c03a6080018508003d1014869006628e9fc0002080017b0268888082081fcd30014c4805c080f2b3000cc48096080044300502080300805455008540805a0c753c7000004800c0806c5500022c804e13e2a8001208000df1b6b24800c080035b0cbf448046051570005c0352d8001c0cc1e00062086344004e080002f0800089587a41005e02d06c0152080064d7bec6081de219dbc001808034d30079d4801e2b282800140805e730119f0806a08008410d425c806e080a421007220808204c44c004a3a6418000c,
  0x1827f00026036e9c008acfc5b0003c14b4c8006408015c5009ab0800283dbec002405057c000c7e6c7400842f7c14003a08001070c76508288080032b00648080388658b000940800223028638800c08013570921f0877a080010d08005a701f1dd002001f52c004e080060d00f100801603807c000e0804ea10009c8800a0a617c00148e1d8c000608021f5001450800408000a31aa408801a2f9374001e08001bb09a9e8807c0800dbd395700801e0811fed00015c80fe0ee988001e028bbc00fa0843d8f000228806e08235cf0010dc80164380f000200806ddb001f10806406235800200a1f86b00000880d00805e2100382881b00e7318007402cba0003608004ff1e0e5c8022080062300fbd0803e080028306726482aa3afaa003ae0808c17000d44802c23f8c4004231c198000608866830001548058080121f0016d4807208022bd0c1b18801e,
  0x81106b0002448040080035f008ea4800e02911000400800dd525f0b0803c1000067318b28804e03aa3400a20e1018007e1405740056080092500737081aa052e04024c0805873001114834c08002810b952c80020801bbf0076d8806a4ec8ac006e0811ea30001b8808208000658555348020082cc3500038c804c080204703669c80321be03800405e94b8007801b0d8006201bc7400180800f5907bde480040c5604000608600290000608012183174001e036900006008010bb0162c0802423f4a8008c08006cd08006df0027e100101064400102096335b00000c807e26fdc0006202d67400e81ef2c40030098e2df00000c818e037ff000dc13ea98043a23f2fc00123401200004080c82900175880267df41400340800d5500699c800874cf44000c082da0900007480040800ec30037ec80360824e950002b880b4080083f011be08048,
  0x803c5b000f40804608003a901032c805a08003c70aab808012419a2400080803ee100a5ec80c410000c7af35b4801e0804135013098801e08061c70269f4800608036e90648c080840802c2f044e68801e1817ac00a83607a4005003e2c40126080043f2404c080360819cd300095c80d20800049033170805208005ab0ee6ec806608acc0003ccc40c800140801f39060820803c1ae7c8008a080024b555104801e08088cf002cd880d602f4240120057d4400443006ec0004080480b00285c8528080025f54558c803808009e3008f848126303890002808000a708002dd015f01005009756390000208036a04c240042081bcad0003d0809a0801e130d8c5480500800aab03698c80340800107095a24800811ba6c000608002770800287012d49000408005cb2bdf70805658ecac001027153c00260803a5b0715288054167950000a29f4cc006e0c5c2000fc080065300e3c8805e326f940020,
  0x83ffef00016880de08003b900d10482180803ed70045dc802a08026cb0278f8802a08046e500320c80b2080006b0d8f9081380801127024a2080620800be10017d481f834c24c02701cdbfc00840806fe900042480b2080025709fa20802c0815d69000218800a08302290006fc800c080006d080016f25cadd0030080011ba9e2948008b99ca4005e08006170c8310800874c4a0000a06b6c40006080ff4d0009c080c09b3ac00054034818000e35702c006402d0e4002a080017b0196e083320800239007cdc817402c434016808001850093bc805a0803bcb026c508018080062b00676081da10196c000a0800c413e95f880060a53af900000c804e08245c50005d0803c32d258007e0ef7e4005a08006d9012a68804a08027ef07700c801610001190e623880120989a8b00000c802a0b18d000189ac320006808005c9009170806023f7b0006a1786d401b80822a870007ac8256080178d00ca208050,
  0x4894c000402facc00020816a9500039880760888efd00006c80e020c1bc004239bfc8002820d3d80098a58548028c0c9a80002a096965500000c8024080ee7b002a6c803e7151a8001e61affc00605f255c006408047b1006a14825a080009503f430820a208e64001005522400860801693006af0800c345b38003a081641100018c80240800137a24f74801a080546b010948802208004bd11edac80140859bb500012482f80920940042374f280006080305500056480020e8ec8003025b278000a0803853004ca4803e082ab3b000448801c080004704a5b0801e0215340036136008004408019990060a0803a080fc4300099c8068c5671c002802937c002c0805a170004fc804601e2e8003608006b90037d4800c08002cf089f4c803c08004cf93bbd48006033720000e36131c00240800493360394802a14f78800d0,
  0x26606400420804625004338808408024f7023cd080f2b82854005208141af00019880180800035087cd8803c08016f70c5b8080482bde500012080183502b25480a4838f3c01d808039e50007a4800e0e708800160cb91c02e879fb840012a018f8012e437a0400420ff028018009cf987000008803a6587c4001e08002a101f2d8804230c95402906983b40210082a9e90004fc80060801ec70083f8800408012bf008eb0801274d27c002605cfc000102404e0000e0827ccb000a84804c10ea2c002c244f340040080291101293c801a0803ec5034a208078204050009a080035f087da48032080014b03335882040bb61000180800bddab97a0804c966fd80024080006d18cb408012080e3110002648048080faab005904810a08038b7074428827a05b6ec0030080017f08004090188dd003c08007131ca334811408140db0000e481ce3faea8004a,
  0x800c61001b1880240800397004290801808050fb00cd80800e01f11400040804a7d006e04803008003ad13e53480262b4930004c08008bd42ed188086c62bfc001e08e8555000070801e0aac2c000497b27c003c08016eb000d148006080024b3e40d88138080a5850007f88044080068512d8d0805e1ba20c00a896990c0188026cec012c08002a108002ab032b1d017208010e706dea880080886fd10000288058080031305eab8803246addc001e17d0f800220805bf100048c809c01bd44004202c50801140801369034ad0804a2d7b8c0024661034010210c6d000d801dde0005e1b018c008c080560b003a7c820e08026c90064b08018080309508dd80800e14c264004e080141b00480880ca17097c00200801d4b00142c81620800cf18cc4d0815605ea74000c1c7ad4003c01b014001c100003b1338b48026080174128e170805e4681a4003c,
  0x80010f05ac9c807e0ed468003c0806dcf0002d0800c0933a8007a08159670010e480240800bdd013aec80161d9e5000b44d0d4800300800101073cf8806c27615000de0818f370006cc82b4062e3c004608057af001200817a080016f029b44802a0800a310350b880c69b9a9c01160800ae700bf00802209894c00e608012290198508028077ee0024008000b5080014b066d21008c060878001808002c5080044f019109001608727b100006c803213eb48000aa5addc00140804b070026cc805808184c300036c806e07448000060843a0f0001e480240807e7d00e2648046253860006e9a7e0c006408002f500e34c802613ff30004201e40c000408003c71504ec805a08004190488d08050082502d0000b088040833a7f000148802e08001d330852c802c57e114005e0800101015378803c0805ffb0004e08018080753b00bdf080ec08000fb308ac88072130904011a3ed7c00064,
  0x812e9f0007cc806c1153dc0078081fd9900008c855e080050300e43882b6080a349003d14808c01c31c0018080179b085454802a050ed0002e0800d031fbc2480660805f4701b31880300804627006d38803c36dad00048113100008c0da8e800600b0ff8006608006d301becc801c08000970800119027b95000c717c6c00540f5f04003c6f47ac008aba1c68000c242940004a04bfac0016080002b1bb7008014087aaeb0000288078080577d00fc58805408abfcd000040801002bf20000c283c08002608000a702509480ca08003b908ad08807408002a10cb9c0868287b73c01d02338e4001e08097b10005e08070080043f0115808014022268002a021dc4001c41166c00120cacf8000e059ad4003a4c38a8001862fbc800140f61c0005e0801c450095ac801e0801d1b07b078800e0806719003904801e255c500016,
  0x80099b073a548118081bd250017c480b60800aab2d750880720808609002e0c80461d02c8001209ee72b00000c80320800ae51dd91080280802e6f0062a080240266b8002c063ac0001613fdc400aec5aca8008c04676000280833fad000330803207cc64000603c3e0003a0801ab10386f480a8080062b01370480f2048928003c0800c89255f4081c0080158f004ec0800e08037a301e4dc801c08008dd00bea48062589d7802926320dc00d21bb76000f008038e1015c0082000802a550988008040080009d071280801e0bd57c003672022800aa461fec002a0800f29012890804008000590684308006033f54001808004a300e994801a019b40003c0ae7b800300802479008168801009b5aa1000018801407ab6000184e4190003487b38800123ec1540006033df8001842fd98004a08006d902a48480160806d2500f4c88026,
  0x16ce0001080816a5f002f10801a034e1c00d20593980012193814005a10ccc00006080164505ec6c8090c9d154004e08075e50062488022080015b02e2b4802c86c5fc005408040db04c98480061c346800180800d2134dfd8801208094b500058c8034a8f4ec003c0801f910060e4803008075b50140dc8002403690009408010a545ec2880121be484004818809404d0264f5c00c40a95e4003e080221b10a3b080c608001750183c4804808002cf025f9480280803be10038f4800e08183d900009880765dd1f4005008004e114b00c82e21d742800a80873f80004080011b0cfde0802a08000e3044064800608000618c2f808036086a3c004e061218002a0802cdb014fc4800624457800260d20c4008808015b504a1cc80500fdd14022c0ec61c0368869a2c00700991d3100000c80301549440002020c900036,
  0x77500004e080690b000484806437cfd4004e080003507cb008072080ed3d0002ac801e08ad299000060806c080245f00088881f433b560031820af50000608006c517c03c805a0896f0d000050816c0800d0323461882b8407298008a32db1c000e0816183000bc8801008035dd001098802c1fabc0006406b118000c080172305aba0803cbebf7800380803457025148800a32f154002c080f1fd00084480409152040056080215f027ee08004110ce800320536540010080295d007194803806f4b404c20800f070026608180089c9c7000020808e1b5e440050080047f033b2c8132083cc000340815295000df88012080394d00c33c802c0c96a4005e0803d7300b6a080de0a8d2c0014054fec001c2488ec00720800c9125e5a080260800abd5e171c8012080033d009e5080484a25e00036a9e35c004c08111ad0012fc80f8685dd40556,
  0x16b8d800b486cc800100080082919a28082be12d3bc00a80802e330029f4815c142914009c0813b2b0000cc823a08007d3002190802c15c5180108080033701dde880100800035043638802c0800da30c5590801c08015c1002148800208017f30016fc808409429d5000034801e08025b10013d080040b6e08000296404c00d20b6bc0001608010c1162dec8002080003b08002931c84910042080114700cd648046da6100008627e68400360b1554500000880be23631c005a0806703000a388108080146f01978880ec2d9d70006608d0e770000648028080045d08b59c80260261f80268352db80384610c50005408005cf018fa8802c0827b51000a9080a80802e8503f8e0800a26bb3c008048fb54001e0835635000610805202e0a400140b674c005480549c000617def000160800647017bd480140d1ffc001c084bac006808005a7082d9c805a,
  0x20e2c400520800d01060270800204fbd400c608001f720a800801c08df459000018802408017b9000a80801808001150a5e708018080008908002ab0478e1000c93d428000e08006410d298c80600b907b1000004806008000df08001eb080355000a0807225010428801e05f1cc004a0d45b8003a7764fc001a08000a34739e080880800aa90118b0803c086dd8002ca1260000ae08045f5000b8c82e209aba00036084abc9000124801e080954b0009b8863608173c00a02fd6b4008a08000bf4e4638801a0388540016080149f001ba8800e02b7440006041690000408000ad3c2358804e0a7334000c0cf96c00361873c8007a081207700076c80182cc1ac002407f4cc001603ea900096080008912032480600800c2f0083c4803c0800c7703a3bc801e0800067080009d0763b10174ccce28005c4a2cf0000617428c0036d4f0d8002e10000130800059268bb5001a,
  0x131b1c0004080067f0085148002080028300f93880a8097d680048080014b314a98803411b1d000c0080008308005cf04ec310018452dc0007e04872c00360809509000dc881620c07bc002608015cd00ed58800c0a4920b0000108024080355100080880247b41600006080501d0012ac809a08010f1006c60803c080dab3000378805a084fd27000084803608006ad19d7a88126bd86dc0584080051b0045f4802808007ebb7f6fc814a0804fa9010e908018200000798f0a08002086c2c001608003010205b080b008017f50013f080100a04d00038080025100e74080661088a400480eb3640022150de0000601ab74001e080baa100055880243fb010000e1fbe9c0006080236b0376b880d208000ad0a7a4480480940f0300001c804c042dbc00545d8f4c00504666ac022c08001b100bfac810e08019331b3060811c0286e80012080124141003c84600c015c0008,
  0x80014b0f2fd080440800593027f68803c9c02b00042837d24005e01e390009c080031d013ab8803008565790001c8801e0803d43047484804e312ae00090080078b004d408164080018510b5f8819226e3cc006a0801307002a0080140800529023af88004080003522f1708012080017b0f7044801e08030fd01f5908078427980003e0ddcec003c08775c1000194804c0808d0d000b4c80b00802383004084827408010852e75a4803e3b0ff0003005c45000fc2955580004080160f03f4b0807e02cf3401ee29022801140802813002bf0807608052450077048092084b649000040800a3fa5b400420801ac90739c8800608026c9087564803c085bd7700003c80140800ae7008584801c586404005607d008000a0813e91000114801419b7cc005824827400309a941c0078080006b08000f102f815009608006b90098d081ca0802ae3002b04809a08059890010f88146195364018c,
  0x48c4c00ae1dd1a0001c08003a133ecb8803235bcdc0012042860001887bff0000616d97401cc080004708001759ca6bd006c080148d1d0afc801e080dda10032b8801a097ce40030d0b83c01860da2e800fa0800fbb2fc034800c5a18e4000e08009ef004750803608eb1400a263a700002404f808005a080021d0894f4805e0d25b804921ed88400e40805f27000c24807a080047f9ecd38801e0802659000d9c80120804c67002fc880585fa708000e080020905d9d480280800ce3014a9c80a808006791efedc8030082d5f90000b4803015fc9c003803980c0054081088b00259c800402bbb4005c0800761c0ca0c801208027350b6720804208001f324857c804220715800b801f1b80182780a34008a0802405000b3085d4070fc800b4080050b079d408056b9cabc000c9f304c004608007cf00c2708008082cc65000be08028,
  0x801bef00152c80480803eef00040c822208006657805d885ec14bf50004e0800773001f1480600ca6a4000e06e2d800060806943005a7c802808ae64003603a170006608d69c006208046790003a0809c08001df0086c8800a2104d4002a0800d3f4ccd4080c0080f409000240802667f19c003c080426100076c804e08005090e88e0807201b49400160801d4b0e8e30801e080963b0111cc800876dabc000a08000a308005db02c55100661a0f34003c08016bd00e16c801208001a52469788008d610c8001c124ec00092080606b004ec4806a08004e11b352885f4080007f08001eb0237614498080010d05d5708002221f54000c0803c4f0011cc801c095d54002a08024d902c8c880060e013c000208092cb00380880060815b29001654800430477c001246d340001408010e70fc3c8800a019a640020080279b00677c8082080edfb0039c0804408001a50164188012062fb4000c,
  0x3ad5800d817a8b800de0800ae700897c80202f3f44003a1fae08012e0800d3d159124800a080232f00562880300800a75004ae880480800119080015b011719005608bb17d000014800424db6c010a0d72d0002a08000c501ac24804208b791d00005880180805f95000778801c080226302a5d0800e0828991000e44845a60c300004a08021dd0451ac807e080038b08003b90071510022493b0c00bc06da9c0004082ca250008c48008a7d64400420806e17000518801808053db006f38801c080a0db006bd08090082aa8100027080080804423000380809c1131f800780818ba70001a8803c08020650714208018080e33b006bf0802e080564b00414c801808107c30045fc815e08153490027e88010066b5800a253ab4c0014,
]

theorem S0 : RSFrame.seg 52065483000000 52065483997360 0x410400000110500114000114100000414410014410104104000000510404010114504114504114100004514410414414114114004100110414410504514404554144555414555550510515514515104541555410514554105504015151114555515514515154504514515504554551555514555554544555514515554555555515154554515154555555555555555555105555514515515555555551544554515554555555514555555555515555555555555554555555555555555555555555555555554555555555555555555555555555555555155555555555555555555515555555555555554555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555545555555555555455555555555555555555555155515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065482991808 0x0 D0 7585 = true := by decide +kernel

theorem F : RSFrame.finOK 52065483000000 52065484000000 52065483997360 0x410400000110500114000114100000414410014410104104000000510404010114504114504114100004514410414414114114004100110414410504514404554144555414555550510515514515104541555410514554105504015151114555515514515154504514515504554551555514555554544555514515554555555515154554515154555555555555555555105555514515515555555551544554515554555555514555555555515555555555555554555555555555555555555555555555554555555555555555555555555555555555155555555555555555555515555555555555554555555155555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555545555555555555455555555555555555555555155515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065483 * 1000000 ≤ n → n < 52065484 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065483000000 52065482991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065483 <= b) (hhi : b < 52065484) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065483 52065484 RSData.cov b hb hlo hhi
