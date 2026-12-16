-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065193
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:48.750613+00:00
-- url     : https://prove2.me/submissions/a6041458-7440-464b-8cfa-d82ad9ecdcac

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065193. Every even n in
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
  0x2b80c003808028d905920c803a08b4b8028a08042610013ac805a08026cb0ee600803c1407b8001c08006a30055508066090cfc00080803a1f0463ac805a080503500ab40800a0b6364001278e9b8007a8425240028b403fc001e28561800144ab1e0000c236eb8000a0807a27000594808402e8cc01dc026c1401d803d16401dc165d54001005031c007e080098f0098d0810808001c14154a0819a080015d05281c80040298440090080276b01230c8042080217d01ea80803e080025f0a283c8036080c28f00050880420820e4b000f14801c0805aa3000354803c08023ad0010bc80382b1384001008006171f6134806e08024d705a4d88082080159b03f4bc80080802d89002d048022080016706c960801a69455c0066080037300fe60801608027e3008cc4808c0fe00c000a08036ad011ef88030080033700aa2880780803379003a98802604b364161a,
  0x80335f0041a0803620658c001475fb14003a3a894800309953b8006603a26c0104080430f018304804c080029500906c80360801efd0007e0808001bee001bab8ec8400560800b5d048e0083901e92e0003430ded80014b776d0005208005db002afc801e383bb000421000139477264802c41b7bc0006868e680016080e9e70000fc80060cbfd000240803f3d000738807458aa20003a01ca4c0018080edf50006b4814c01dabc00f6033d88012a08128d5000144814a0b5650002413ba98008082aa98003a01c76400fe0c1648011408000e3097e50802849a520001e08000a30f3f0c801808340c00125f925000f00800409200eb081ce080028308003b9016765009e3d983800780807441015ea88030080122b0024b88054081c703000520801208020fb000a94804e082187d0006e080181d7b500202,
  0x80d211000c2480620800e95025f40804624ab540026082746d00075880820800029080003b14175d00e408001eb080067f0116c50018081c9c7000ccc800c0804ea100417c806e0c6c08002e08002a537ac1c809008000ef0356f4801e35d9c000360801b4f000bac80ec08080bd0015448046717c90005424631801280af76fb00000880641d847000a45fd2a8010e08110e300011c82d690bde000100800ae5737d008018080116f2d327080c8081b26b000440802204c8cc000613d73000b07b2ff0005a2bcab401ec080134f000ed48184080296505ed1c800c080130d0094a480e408023630006cc804801d0040008083d9b50003d48004035d84000605fa780008080671f0008a8802408002830d9c70802e08d21a300003c8012116df0001802f9a000d213c05c00500809d9f00a2d4800c5230e400788810ec001c0800b1b024ad4804e08004078b3440805a08013f9103ca48096,
  0xac0d2c006c08004490206d4c0521ddab0001e092fb9500000c80240800e75010a4c803c080698300246c803e08013f320e0b8801c0800dfd2027a0805cad93c8001ecd87b4031e080283d01dcb083c00804c730037308048080002912b7e08004080011508004ff00cb8900182baec800240800653046ce0803008004cf0036c080020c3b14004224713800040329d0001e0800509086db4802402bee4003c0bc28c00b40804031000a148194467c3c00dc0801b91043b6c80120805ad30019388020231ed800047de68000180862041000150801205ca6c0014133b34001883095c006a08000bfd12e0080020e58d40078194264003abbdc5804a00809b63005158800a081037f0028d480e008001fd06e59c818c0801db7002b3c807e0800989027650805a080ba790001548022b69d7801160801a8701bdcc802a08001df08003470080a9005808000a77763588060080103d0888488042,
  0x80df6700080080660efa94001c08007510ea0e4810e0803be1054120805c5b4c3800a0193c38060207f7fc000a0802bbd001350800608636a3000024803608011f5018978801a08e035900001c800c0cd30c00040800f532ef854801a2a689000fc080049d03e0788048082db05000aa880720800fe90067e48046080028d08a1c8800627df140006080a355003fc080fc20a7680020314978012008008e9057ec8805a0800827003ba4802802e23c0080d9b23c000a0766b0000c08000fb1a5308807e08128a100285c803ed29a6000ee08020ab006bc4804a081293100035080ee08011fb08b434817003a7ec014e06412802d049858801a00800f4701a6d880608d4a38009a08000b5080033b026ed500060a5858006e159a04004e134d80003408025f90355688024081286b0020d080e60f7d8c006c0801e7100142c80460ff360001e01e6fc002c,
  0x8039e5003930802ab37ad4001a080021d008fc8803c01d3b0005e080024100ce94806c084807f000384814c080644f00b72c80a630ce58037208045c700f474823c0802a1300160480d008001b1090b648062236e5800a0080015b00a81881260808293000bc480ce5d5b70004603669c000208000c702a1c08018805b700012084b2a10001dc80060445a00082080009508000a704bc0d003808017cb000e5c807808005d501001c80180f149c00460800da31770c0800c8f329800320803ec3037eec80460800517004038804a99df640004b700b4000624a170000e0c4ff21000004806ac550e000aa0801d8910bfa486be11f0d0003208006170030ac80280800727006fcc80a208020c3000e588024678f30003603aa640014080044f00aedc80422834d800041baef000300800b930fd6b0800808004553bc500805a273f340016080025f080040900c121008008496ff0002208090,
  0x4496d0006208001cf66b834810008005ab01cbcc802c08012bf00b1c48064080010d637614805a144c48000c0840057000120801208001e702f6f480f801f1bc0066080024bc0e3c0827c0802c69000bf883700803127009888802408089950004e0801e150444001208000fb08003cb0216c1002602c54c0018081497b0033d481aa08077ad000910804008001fd00f5d0802c0a31f7d000008803630ae2c002e0806ebd000bd080720800425003b1c8012080006dac1ef8801408277250000a080ca0806317003ef480420800047036ac8801e0800e5901743c806621cf00004a02c8ac003a67e10801c40801bd10adc9080fa0800f2905964c833c02067c01f4027bfc00b40759c4001241c990000c0800e170907d880120609140040080016f019d94801e080ba1700298880360ea324000e01a750013662f70c00aa08011ef08569080300db83000280800f431a09a080320738d40046,
  0x18816c00de080015d1be040807825cdd0015e048b5c037c080004f080035b02e7c5004408000b308002dd0da715037208017e1059c50801c08000670ae858804a08000ef0bb0f4800a08198170003f0807e0800e3b0ffa14801216a6d0000c08000950215e880620363a400f01a3fd4001e080187f006ae8800a08002efb52fcc80a2082303b0001e0806294385c00180a9654007608000e502a300806202861c006a0310c801201d02c8002a06c81c00141c82bc0040080e4c700024c802008195d10001f4803a08001df02fce8803e313b5c00306886cc0018047a94001e080078d31d6b0818c485bb801da02f4dc01560aa4aa70000088088080157f0026e88044087913b00002081c608299650003b481fa08002f90422e0802a0bfa2c001e02a850005e040fbc00c844026c00040800b7b163b848042346e4800362d77dc0006084ccdf0002408078,
  0x8030bf0789fc80082f312c004e14826800041c52d000b6080e12500014c805ead8b1800a21e0fb4004402f90c006a0800ed1257aa8801408020fb009340800a0905c13000054801e080006b08003fb0868b10026033d1c002408011d70fd4a4807011aabc000e09820f3000020803c05c8580004080035b439aa080720800185080055d018e1d008a08002bd2ed8f88002083295f00007c80960800305007e2880162550fc000608023ad11e680801e02edc40036094ff8007208046df001164818c7f4ea4017a0808fb30007c8830c080127300f810822208003550c41dc80020800373056ba8800c080067f007bd0801c52d028000c0801181001da0803e0223c400420452e000305dcac0007c080025702d798800208040a300122c806a08001f7017610801e091c2d500003c80320800fe9025210804808005275b6b40801203d2ac003a030df8001a08005f30ee0b4801e081b473000788805e,
  0x80a224009c7409fc00609bf1a400d008041330041ac802c0801c09001274800a08235c70003f0801e09039c002a080006d031800807202189400d208006cd04b0188014062d50014408014d5071e7880be0818d69001314828211dfd804400800b4700ec0880348bb7e0001208002650062c480200802065001c9c801e0715400054081baaf000178800c08005811f5e00808e0802405001bcc80e408064f9000924805407c38c00183b45dc0018470634004407b49400826882d800080800647006868802a0518ec003a084cf0001e08013c31212fc80860800a6704d7c880840804fdb002c20800403b658000c0801aad00e4c080020801c27003bfc805a8bd218003c3307d001b0080637f01f33085d6036f5c02460d9328000c08004ff026260801c0802a130340f8800c0800c25017b508066a946dc001808008ef001ddc800208004b10214d08016,
  0x804d0f0078448070080003b097644c00808044c9000464807808000ef08003ad069be500460b2fb0000e080013700d184801601ba68004408128ff0003e0802e0831801000054803c8e69ec005c53bc54027a028920002617c5cc003a080442900f960801e0801675001a0480c27ecda0000a01b08400680800679be4be4801608000c113fdd0805a080125f226f8c809e287a2004560803e1100621480840aac440108082a63d0000c4802808001b10235bc80060f5dc00030080067f93b220805403a428002a15b94c000e27b87800c40814e75001740807e080010702709c804e0a53780006afffec002c1016440054dadd7c00160800bcf5548b080180809f77000240814606c43401809b6abc0024080585b00616480220801541000c48802072d5f800160b5a1c016e08005c90800751002fa1002a1827fc004e08000a3080010713cf5100140a0863d000008805a,
  0x1d1894001464b994002808405e900005480360371a0006e0b17f4001c085008f00012c8012082f4170000a8800c0a9fb00008266180003408001e7059f88803604ba7403921e663800400802b130088c8807808009e3cba0188012080103f4572fc800e0800ec310b74880be0bbf2c0206080cf4d0001708208080230300aec0803013aa60001e0c3bf4000c08001df0089dc81be0800d0f0021508004080655f000c788012080010d0191048008080071f0bba5c8036019b98001208192b300008c8046430c3800201d2b280048080d943001238803c08016a9011ff080e23dfc5c008c672f64027a0800133080018501c921000e0848aeb0000f4808e08026810a5d98804e02981400020b2e5800fc41f1d0008208001cd07d78482f6080017b0348a0806c080018d9f78e8807c01ba50016e0800713012dec802a080160000e0c6fe17000004801008007cd0938648044,
  0x8fe86100003480940801369001cd480840822829000d8c84ec08010a5146e74816a080080500a0588010080065b0064c880029f107c006c414a24008408055fd00049480520800ae5552510802608015cd131c74802e01c878001e019e54010a0ab34890000088042041e9c007c08029870165548036080055d00a3b0800c0807c4900052880080801567004648800c0800cbb05357080400800025170fd0805608009e30028dc808e0813381002958809e08cbfa10000148316793ce0002638f9d400ae0814a350009b8801208025cf00bbe48468080393d0044ec809c05da640064080c091000984802c080017b080018501551500280cd6d400660832db50000f080680806a93000740802219e0e4001e0804e3701ecc0805a01abec00180809e87004974800608005a70090f080660800af3006c0c802a0446700002086df390000bc800a45b56800566647fc00363984800028036ed00012080927500cc848024,
  0x10000b3131fdc8050a0272400520800acf016d5881a00800e8f015c5880e80802ccf0093a8855805f538004a248af40064080015d0558e48020080a85f0014a4805809ed5d300000c800802ee8c00180802c2300595c80580803b45002b74801e0800709007d40803e211cb40036d722f80066081d20f00008c807c022f140024080016f175d0480540ef91c0050080323500eecc8024099764001e0838345000280801e08000bf033194800408148630000e481f408026150314b48018080a7fb00160480180801433265b348246080630d0078f881445c5ba002da080b3e10006248036042e4000125443a4004e885600003805c570008831308000320801da700826480280801f9d0a9a4c801e11e3b0001801f560000e08000ef011a4c804203cf40001c9d234800082ea428004806cce80102080003508001cf0ac77500160820ac700010880f21e82840030,
  0x8000e91e58dc800608001b100f418802808008835d23b88026a1304400fa081f33f0001388302080c325000be480280815dbd0000e4806208dc2e5000050801208086b700097c802a1374c80270080be93009958830c08006bb149480807808000976ea8f0804c08007ed002058801e405b64000e08028030225a080900802e5701cd80804684e7e400183e5e9c0084081b6dd0009b48036080b6570066f080180801c4b017ee0800842595000405fd3f00042080041b00891c80780801b9d04b6cc8002b27558017e0808f65000774813a191968000a080025901392c8024080042532f4cc805a54b65801160bd8a3f000004813608001a3036300829a1fbf9c015e08548e10000b0801808046f9000e20800c08041f902d8a8800608004810de7c48016080150b1cc470800c0811bfd0002b8802401dd30003e091bde900004480a22735f000dc0803dc100b95880180800e7d002b68802082da98001e080059526ac648028,
  0x1ff83c009c070734001a080cf7d00183880a234534c006408019a90043d4800827211c00180260ec0042c46dc800520928bc001e3406f800f8080045d0165f88166088683d00006c80860fade00060080134f0038208046d4201401280800a93247a4480be080222b000f48824e081ede100016c80640801a2f00185480428f5b600008593650002202388c006e0288b00006080184d0034f4804202cfe00012b80c6c02883032fc00040801ab1007d7c803008012310024b4802608000110e445880a00804ab100c0a8806e5daa5c013e13972002260809343000354803c6581c400b005c5fc00ea03d558026e32346c0026d629800010080019908002e704e42100600802f57001fe0808a0801f51001614803c4e5b4400063a0a8800380800101010018802a0767bc006a73d550003c0806ff70002e880aa,
  0xf6ca8007e08008331b68f4815e122aa0005e081c30d0000cc8072080e68f002c408014ae3e0800241de0f0001e08001b100c8ecc1aa082d175000140803c0248d8026e24764400660800337043ce080260803c5300179c801e25a0d80088080570b000dc8823c024a900064080011508002ef03d519003ec97b34000c08002779e006c800a08035990007e0804208118c90020948072089c28004e02f8d401020801e8f025ff880aa08003377237c48076b0eb480078086ea6b0000a88128080d1c30027b880b408018df15cef0804c08000b3080050905368900a2175e0c01a009e3e4020a0800af300f5008048080028308004a3008fb1001088e57000480801b650d0d40801208019b5002f6480840800065025cec806c0429e400669bd7500002be59a402320b0cb80024080465d0083408012c9b934003e080028d891b60803008000e905d7c080820d05540018080033700984c8024,
  0x80480100033c807e080207d160998800c025bc000a80800c3100f81080aa56801c0070080fa0d0006cc829664bdd00250080016f7013d080fe086d35700007480220807de9008b508014282b18012a289fec006608c8c4b000018800c021090003808012df2baf20800a080007102ecd48020053eb40012ae54e800a8026f080090141818002e08000a708001330226ed003608024af001fb0802a080092500447c8044058874001008010bb00129c81ee10e9e800ee080753d00030c806e08009f54c19e0803605c7440036a7b4980066071c8c002819fd3400080801db3001cf4804c0978c6f00002483b608095b7000db880ee1837bc00aa0805f570014d880ac080153d08bf508126080033d005d54805420e1ac002408016390aa2a4800e4e6368004e080010d019064800c08005db005c5c802e08035d5004fc8802a03b40c006c0802da100d074803c11f06400f6,
  0x85a28d0001708012080098f00e1dc801c080006508942480540801dd7014f048050080e76b00011c828804df6c007640fc50016a3b87ec00b8080475d03ed5481343504340030026e1c007608021b30647b8802ab483f4001408047b100602c8040b83df4006205d4280124807f9001f2864744005c077f8c001e080076d0142788022a120a400540805f7b0029c48012080060d0bdc18800e080fabd000124801e03de7000300800e2f1348f0813c080003b08001613e1349002ccdb4600028019cb0012e297dfc058601d8680002080094d0385cc800a0801a7d0307508048080025f060f0080080802d430415f0803608028ed00220c801c67e45c00ec08020c505d04c804008006bb007764806601cd5800500c6478001e1c57f400120800a93003c5880a8080004908000ad0cfc39401e0f701c003008043bd00482c80a2036f88003005a8a80022,
  0x8032e90188ac803608038a7001bc081921bffe4026a0800191011b3881bc0800655004350816a0857e7100018480b80245340020158d44000c12f974008a1671a0003a08002e70ce5ec821808116db000d54802401dc2c0028080030573968c80264fe3c8000c0800e87013100801e0802197021584800a080006b048b7080800ba2b0002808008e93dfaa08090080084100f840803e080477101aadc803a4858b0010e326de4000208006fb0148308076080048b0132fc8230081fa1100028c847208000470f8700801208022db071454803e08a3a7d0000a0804e8be88400348d318c004408008f90084ac804808027a70192bc8034bf253c001a0804897007c488010080051b026dd88024080045d04f740807a08e2f1900004c801602a42000560b6b34003a080026908003f100bd01001406f2c8003c08012fd0908208048080abc100a690803c1759a8006c07ca800054081cb0700009880b4,
  0x8378a1000084802a08191890002d0804408000e50935c8805e0e06040096080116901704080080800287068fb0808a669db4002e30e04000e045f400039c08057c500047881320814ce700056c8216080d0cd000418802e0800e21229e9c804a08252e500018880300ea62800cc08013df0ffbf0801c0818c23000f18800213ea9c008a08009fd49c6008058037f5000181889a0003608021f5009444801e0800e750333a8807e91359c00560800cb900203080280800f47037c80800c0800581b9332880300800083060798802a080036d0d1a0c801e080b23f00532880083e91f80412080d15d002c04806e08032ad0006e88088080328d007ab880422d741c00a40802d4d0022fc811408002f9080050b0120ed02023e6e2000860300bc0030082be5900017c8012024cb0003c364e98001608007f701b60c80840800ae50fa31480200823bf7000a348004083de430000548066080005308000e50a5c3100080801b7f079100806a,
  0x4ad46003ba080105100b90c810e080052900a430817e08023510253a48006080147121fd68801208035dd0018fc80601e5724004203a3e0006208005b302abec8048080079d002864828ed9d710001c080004708001990803290006022df4003609f9000024082e5110002e8802a29e884006606a4580026093ea40022080973900e8c88012080003d0702e4803208000a308000b5104181001005766000200804969000e60801608003ad189ef48026080007f052918804e3a0f6400fc080019900fc9482e803c40c04aa02741000342800003d1422880cc080b27b0038708018080009708000fb032041002408005d5003738801e067ddc00083fa694000c0341a4001c07a82c002a7d4ac8002c09fef00022080148d08d78c80c00a92e5900000c809c0265d4000c136b2400620d7ed800340801433000f30801408007270b1a28803a084603900003c8012175ef00096,
  0x2447dc00d208001190188b880de080469d0007748050021e74005404aabc000c093b16100001480ac5c0a5401ca080061f3cdc00805808001eb00ce10800c08000b30d6f388002080d489006a348070087fd8900005480d2059a90028804a3a0001a01c72c002a08002e7005c08801e08015cd0475f48028b4e48401160800871026c60807e1dc6740022080c88d0060608038d8b870005408aab8049808000b308005cb01a169000405b410002a0bca84001e08003e5804e408044080031d01d24880180806caf0027e8804601e954000602f370006608005d13f348c801808000c108001af16223500800900dc013e62e5f8016201b1e4001e58aa68004e08011d1001214800a08003290098b88006518c1c003c0800e710020048090080a11b00d3d480c81aeccc0016080a0d9000af88036080059304d8bc802a4b6018000c0800191032f10801a06b4ec001e,
  0x80440b00a4a48048080316101d2b480dc019fd400303ac7ac003c08002a1013c4480200c626c0006343000015c02a11800a00800edb0aea988188482c68001608040eb00fda4809c30d8cc01680c6ccc0056080136d243898804c15b580003211e8740012080db91000338805e0802db50006e480480800b2d1f838480c8082278f000b3c811208476590000a8806602754c004401e48400160801ab91554788026cf6c7c046c3b1654002a01c500000231967c000a080f341000288804468e4e0001c3a3ab800440815d850001a08022080c4d300045c803e08004c7008f6080060800dcd063e5c806608037f700690880e80801a6904b19882040802fed027e7080c2080f02f00174481ae0409b0004a08018070138c480040803383002a5480261e8728005e08000f100f81c80140bf9b87000004802e01b55800260800b11001f1c816208025730089788136,
  0x83e443000538801875ecc8001c080ae9b0002d08014962968001c19d910001e08000e502451c800e719018001c0800ffb045ba0806e080439300330480220800bfb001c80801a125c3c0070081bb590011c4812217037804b60819a890002148004c2b4940002bdc4d0005e0801537004794800e080235100c48880460833fb500015c803c0909b40020b1e25401aa088610100014081860800481006cd4803601e3f8002208000c1012f9c80ae0800c610d2198802408035c3003ea080060803eef026a9c80ba080026b1ab620801e0819def0007bc804a091b1d10000108028080496d002340802402983800720803ec5028d4c8012080130d010890803808003f5062180807e080165500eb24806a8c68b0001e080fd970001a4803e1cc678003408020a100423083b60896d910000c480280800f4708dccc80120804f750005d0800808160970000a0807637695c0060080017f080028d03a62d001208000c504afd08032,
  0x8008290153648034080535d00099c804a08056f3000b60801c08024cb0998588030080010108001af15f7990014081140100226080ae07ec74000a64f470003c6a2d08000e08cc8c002218c61800562b2a6c005208007450092b8801482852002a0033b2000ac11545802ae080f2b9000104814a171e48008e9847a4001e08000bf048c00800c136ae80026080119b00202c801c08576400b4080022308002cf01f555001e633e40001202e3bc001830444c00788e07ac007408088401622d3fb00028305280001a080215f05b51c802e08002950a329080ae14f0f40032080066500dc108084080031d08005c9008d6901d808b89df00004881d60801693055e44803005f4ec000a0801bef0234d880a2043854000c037bb4000608001e7008d9080300800e8f54675080aa08009a90077b482fe2205c00036080c3e90038ac802a0bec800044,
  0x802a890026cc804e08001195bea00801e41560400481465e4003a08002d7071ac08032955eac001801d08c000a08016932206088018081b7c70009a8801e335e44001408002a1c56b1c80403f75cc00b608044c90021088022db1b240038080078d285fec803608007550aaa0880ea0805da301c6ac803a0802f4b00087082960a9564012c238dbc03ca041ec80002080075100b4a48036080605f000448801e223c64002208021e501ef4880482c5668001e080406700039c803c13779c006003c4740012080002f1a3400800601fd640014080366b07fad4807c0292140038984a0c00240a20f9d00001480121fbc98004c27e3a0001a01f05400405b0c2c00c60800463080051b006661007e17ba9402180806949016834815012d48c00b214ad5004c4080fc4300041880e2080024b02b86c80300800dff00276c8048248244002c,
  0xa3b1a4001e0815fa30001088006032fdc0002081c9f9000148807e080871d010ffc80660c337000a20804d330014a480700805297002694802601990000c40443e8000618de3c00380271dc01a40b435c007c08001cf45dd0481ee11536003f408007c3002b9880c202b574003a16770000141efa18003a05fba4002a5c63100024087fd8003ecffb84001c0a866c000c08005cf0030fc80322e731800340203d00062080625100071c80a819249c00600243f4001044a804000e08014330010a0800a0809f9100036c865a080af43006888803e308e04000a0590b800060442d400320821d150013788018227f08001c0800869279930810232a60c000e081227b0004708094163de801a4080065359f6a0800e17a554002e08002695638f880c2080d1e3007294801e0801b6b044eb880c6,
  0x9850ef000028800402475001b83412c005881dad300048b83be000160800a1f001e6c803070cd7c0078080618b002d8480380822c430004648004080074f0043ec804208230800060455ac001e0808af500042081f20a096a100000c8008080074504c004806c081ec4300118480160801ce106b7d8808c080023900d750801e0854b5100006480300800a9969473c8088063084006279426000585f8110009608008c309c2ac8012108ea0001e01c38c00320807fc30001c082142249580314092bb8100001082b6285d74008008383e100008c80280800f4f00eb8c805a0800a57ba97808008082f48f00011080a60801b4f00696c8030379aac0080080116f000f8c80180803e0901e274807608280c7000408802408001a53e26208006594d140030acd6c4000851f9dc000c0bee7c000c07ebfc00464ba3380024080018d03b6a080620838887000074804c,
  0x892d0d000018803608000a7080016131d21500021b6ea800300595280082030c24001a1aa74000045217480002080082903604c801202f5700010080b8d5000630807208004250ac3ec800608015971e540080380800f431da290800456c718007e0814c8d001194800890742400542431fc00b2bd1b90002c0804465003698852283173403541e1d2400545274740058080b7050049ec80381f196c00401753ec0012080014b6dd1c0800e080004709a6e48006022498005408001b701927080361d26dc00280800fe90055ec802008066f5000ba4800a01a220001e080128f42fb1c805a0800679048f30800ed72c84005e080116900850880180801f990922f880423f1b6c00380db28c004c04068c005408016090424bc803229f1100022080a0db00ed548024081742900108c80ae08022e10041b880242195a0001e0814d410026648056,
  0x858cdc00049447e4006608004c7040f50811c0800595036ff880162de0c40036028d400012080062b006ccc8132080d96d007cf8801808000132b65a880b425b5a00156080013908c1fc8038081426100035c80dc08e38c00bc0803e7703e6bc80841e9a240016bd57600066070aac050a08212770000c08080080004f08001af06e241009c159b480042080010d00ea44805408014e7087e2c8028527cac007412bd1400123611000006080015d042604806608026f500192880480802dd3000598800a08009a31e35f48060080068507d8a4802a0800eb900c5d0801e10532400140800ce3064d5c804040f08c004404064c000a080015b147db0803c1bee0800c80d479803ac08001eb03801084e0080480b0194108002081c217000434802e0800139066330801827c840003202458c001004aae4000208025970f8098801823aec8007e08007bb009cf48022,
  0x18576c00421f3ec000a80878d3700003081e008000290c0b10805608019b100ded480100803161056ff4801e9e11c800680b017f3000008800608001fd010d24800c0f140c00e808086d7000b64800667f9f800124b6cb40032080008b2a7af0802e0882b5f00009c80bc080bd950003c48076080155f0cb4308350028bd00070083d3310002d080540844fdd000228816e6c825c002a1bc8b80014080107b020bf08042bbe3f4000c08016e50a738c801208006a10b741080480800191253dc08018503fb00012085cad7000274804608377b900012080ce03736c02a40526ec006e0a5fe0000a08001cd0976148060080154906264c805063d88c002808001cf077c7c80140a27c400b80819d27000264801e08000e308003a10390d9009c675b1000a205f0f40002080321705ef48828804b8380168169a0801740800b1101a6c0809608addc00120801aab0063d08006,
  0x8007c900a74c802a08211270003c0807a08009c7191704804e01e3700004199698004e0a80c9700000c808a06cb88003e082dd3f00056c801c080006d154cbc809803266c00580fd50c00360803be1038b68801e0e4f24005001f42c00a0081a16d000234804e080006718c0c0802a076ecc05001c7a4c01fe081a64d0003b082340801fff001b88801008c880f0000188024080d099001fe0800825d1b0000408003f555027880141377e00010bbaf4000420800161a4b3bc805a03ddb800a4161bc0000404018800126026c4003008003cb0800419006295000c080064701881c807a080051734466880a80373e8004608111fb0021fc805a0800a8b002f5880324d7ed40072b1d63000a808208e500008080c4373a28025a08005c900409c8148080bbdb003c2480480869eb700003c802a3ab69000983c63a0004ebcee8c01020800281011300805e,
  0x738f0005420ea58006019c3080006174bf4001e022080000608029d5000dd48008082baf500040480700803fd303645c803606ec2800680300b800480d7398006c0216a0023e045bf402404d16fc021c10f49401380800a6300bff4801e28e600001e0800061188f1c801808014e702a98481b208008e90887908070039d50000208001cd01252480120609c8003004f3d8000408000170b4fc08008073eb000660800f6701594c8084080125f00296c8024033b6c00660fa958001ed5c8740028080bd0d00788480080801b6b07bf348462080529301152881aa5e42ac02040800167038c2c801003780c000820479c002e0e1480001e081997b000114808a08013df004950800601f344000695f028004208003a9004ac4803c02970c000e08009eb16a600816e0439f4012c03073c001c,
  0x3a1ab00028d55ac0003ea8d65400940802f7d057e7c80ae5541c0001e575784001802d2dc00140648f40034080d67b00030c83ce8277e80216080062b006b7480520ab888004e0803cdd0089f4804208856cd0000a880384d2e9800222c87f4001408019db00a054804010a3dc000e0289c000760329c401529fd6f0007c0801a17002e0880da08051c1006af4812624bdf8003cb757400012380f6c003a0232f8002c08000fbd0df50802208005db0603cc802a02e51800080805297000388806a2a7a340012456930002412de48032c022f1002b2080003b080006b05233d01e0943a2c002805f064006c080bd9b00068480324bf620004c080badd001c088014080017f0f6fa0802408003df438758801225337c00047df2a4003008094010003fc803208009f781693880181e9fe80004,
  0x8116a1000378824608039dd000ec480a4030ab4040208004cd38a95080120803059001c6c8046080107312036080140800d210325488006042ed40024080013dae496c801c080018d0c363c8024080142f075264801808005cf0079bc803c098b65d00000c800c22455c00480966a0500000c8024080018502520c804ab6ebe8001e10ccac008e08016bd0b47e0801a084328b000064817a08220610010e8815021959801660e0f9403cc12837c00060bc3b8001e85aafc004402185c000a08e3ad70000308084060a68000803f358004008006cd00c978801e087cceb000084813e080016f08001b1036d810036081bf37001d1c80140846c6100007c80186518d4000c080181d00ef9c80843ae8ec001c08010f12e377c80fc08128e1001adc80625018d800540801d0900130080426466e400280abc84009e0805597007690802a33f02c00a809ebcc0066198e800078,
  0x8015912d5f2880200815d31000bc8826a9606f4003a080003d080005930b8b10006080155f06855c8024379524000c0813af5002f4c806602da0800360fc98400fc02880c000e64f198007c08026dd0061e08054033ee8001208032c900279c8032084845b000370806601d9b4004c09891c700000c80f6080568d031b608050080074b04fdc0800a08054d100a614807808031990072848030044acc006e1afc00003a080006706c354803c080122b0090248048081827100072c80e40b3a9c0008082b6db0008b4816e08022310e1070818acd9104006008002f59f49ec802408189c10021fc803c0802fcf02cb1480020803aa50016d8801e18323c00823c94f800b008048190147988006080b8a5006ac4811e662f10004a08016d30072f480040800d3d005a5480380889063000094807608004c104ee8881ce07bf24000ea1cae00006c7cc24004e05f818001608012b32266448072,
  0x83f49300005c8042d3f250001008000e9dc2f3080c0092636d000030800c0800bcf194868822a3437240016590cb800360808f4500153c8062077af8003a08001eb07f9a4803e749068007eb0b084004208022b70045c880a00819c2500013880360803b810383f4806e115450004608a36c001a31b2f0005a0804bbb005c748030082925d000acc819c08091610005f4815208008c30075a080fc08d958004008008bf0bd1f88048570198003c1800011acab20801413ac68001c080115f0018c0818042fe40031e0805e8b00099c816a641fb0000a08002c5078d8c80840d48440006d40aa8000808020e300108880280a8ca800020294640052b395800008801fb0001808073850004408036814db4000a08018b900d74080362d777c00d4080ee49004cac80360800c315c3ec082347ff0b8020a08006b913e17c80d8080860900097480be,
  0x8006850050a8803c080955d0078e0805808001a5034e9080c002a750009e080902500060481c6053e980026081b2d500069480f008eadf100005c80ee08184c70001e080c608117df0040bc8132b3abd000c208426c00dc411e94011a08000251ac3408048081b497000750806c080015b2f6c28800863eb58000a17b5cc00180800a630682bc80022c4880001c086df930001f88116033acc009002a514002808008e94ed35c800e0823dcd000070813801b2600018021fd00438080444501e08080c604d794007008001af022c8c805408a59400cc1b7f5c019a0801625019ae0806c0f4e98003a0801d99002cf4802a080022306f900800e19b8b4000a080005905619080d27cbb1c0072080184300148880244f080000420b1c9c0012080085100a068805c0800eef0038e08064026a480078080010f477e58806c05715000600801543004110800e,
  0x800955004b00806e08009358b8a6c80d684670800da1455d400760ae94801e20821ab5000074800a10d400005c0800fb500cf2880b248b96403c234af20000408134d7000378803e08a6dd5000064816c08097d900624c808c0357c4006c08091db0002cc802811a30c004208184c90000c08050090dbc100002080ac3375480066029cdc002008023ad01918480100800d2d00459c80e408cdb400780585e4001e0800265005bf8802c08017c9015830804c08025cd0008588054cffcf000660805975005994807e34f2d800300b6358002008006f70230c88016086df630000cc80420800fa1005748801e09808c90000248020beed6c0034020c9400420800c890081908002080011b06ba1c801808052430012dc802e08000950d548080144e91e8007808023ef0139e880b20bc88c0050c6065c000a0800f4f01521080389a95e000dc02edb80008,
  0xc7f5600030080096b00a5c0805008318f70001608016192abc00260ae5a8500000880780800d8701caa88016080006b080024103170505ee07a910000206703400220232980074080010d1dd800802808053e90013b0807a0a7f0c0030454c64004e602b400004080158f0d34588084482cd0005008123df001970803c0801ab90015c8801c0803653004e6080420f147c003608018350a00b0803808000430a3a00807208025ab00551c803a0b2278003e0be13c00c6080234500e1a0801e0810d23001e14808a080150b00d810807202ffec003a073fc800c80bfd3801080816513000458847a1e93940246080366d00dac8801e08b978b0000a480a02474c4003e080247d000860804e4f2fc40030164554001204edc0002214d92400120a68d80048080a9370012d8800608006d308771480240804283005e448012080149f0116d0800c08000974928b8809c,
  0x12b1c000740249c8001602ab1c0038d02394001e08740c500008080104c5c6000300802dc5025b00804e080a33100da34829c034174009a08000e508a528802a01e9540546080062f00466881500800a930082c8804e07a52c002008016f70033f480720800bf5002438800a080aceb00138c800e06da68007208048ef00032c8006082253100054880365c82ec002a61871800220800647002b44810460b6b400165e416000140803acd003f988052080013702bc7480b4150f6c003e0643d0004e0801c8b05ab84805209ad1000060800283692a6c801408022db00a85c80121e59c8000a3a4a3c016e328c6800c6275fac008a08022250183a880a808082b5001188801a025dfc0058081c3af0002f4816408029ed03a4d480063b668000600800101075bc0803c0800dfd022ee8801e08109790006f4801608051b9015f6080f808022f70342b08028,
  0x550f3800181892e80024089e5000a4080035500a7d8803408000950800713024f6100060fc51c0030043cbc000208008ad0023f08084256bc800062a12d400060829f570004908078039e600010598f800026038bfc0028080038bb7c39c802c19eba4002a080a4590006e8800a08026d5023904800e0803d1b000808803c41f990000c0800cbb00a2f8801c2800003cbb440c04208805d5000084801801ab14001408000892371cc803c286c5400425c4c08002e4ac43c005053b98400668049a007321c3034015050e40c004e080c3cb001300800a0804eb5002afc8002080002508002571993a9000430bb2000360801c8d005dcc80721b0ff00006d5660c003c0800595040194802c0e576c0070087d9d700009c808a080015100c540800208009fd0016b48028080161b0076a4804208001af064848801e0800fa329025c800c1c4cf4002a,
  0x800869008444856e5ac7380030080038f5ac01880fc080008304ca4080720a26c9f00000c8096afb4b000360ad40c00f008036cd000ad4801408009592b83948016080527300f2d0800208126670001e4806c0800305009fec80cc08009a905f764801211bdf8000a0800cbb0171e4804e080015d4026a8801402332000300800191009340800c031fd8011a2b1224006409d3bc006e08303410008f0810211141c019808036e90561dc837e0e05a000d845cc50000a08000ef42c384802a080b573007788804e021924007a080040700fde8803008088d30004188040042558001208002e301154480020975279000010802808000c7029820800602697c0020a0b61c005e080006d0a8cd8800e08022e100177480184721d4001c0800fa7001c5c80540c690c00ce08000e30117108136a997dc01fe3d8ee8059a08011f500192c800e08010c10025b8801e4e229c000a,
  0x28a6c003a080039708003e50157e1005008ecc000480803095089dd080060800191080025901174d00161473a800b408010211838108012080026b0428c480122b657800480800371006d38807a080058102149c8024abe66c00820804f2d01c42880020801f9108672c800a08022bd00a6e0800e2a172c007808013670bdf04806a080008908000b3041a01004412c8a8004c08030df005a608062081e83f0002a480d206d5280498082e6a900090881bc0804c7900697080fc080346d04d498807c08009430172e0800663096c00620802467001510800a16bc9c000c07d2740006080025f03d428802c021880002208020c50030b4801e08008f94e03008014c5baa8000a11a924000208001b70bc8408034080003d08002f914950900424b29c4009c080007108007cd02418d009c08043eb002904805a054c9000083f10a00022099d207000024803e01b560001e5c08cc000a0801d71001230807e08002dd0056048050,
  0x8000490ae0b0802808022e1007f8080140313a800280809e5f00016880362300c4018c080002b10638c80140a657c007208001af008a58807c080170f0040808048080235901fef08032085e4b9000064805208018a72415d8804e0803341035ebc80020800371014bd8802e080d04b0044f4800c10da24000803de440040080062b00ecdc806e212f3800ac9f2790007808005cf00cf60818e0803bd1042c8c801c080142f0022ec80de086f6a100003082d60800277023b5c83d408004a901d4dc8036080d933004f3080760800e95004ca480682794ac001eb3eb5800060808981003674804e080220f002fb0800408005ad08007d30031f90008080062b0039088058080018d05956880780905361000018801808038710004f88120034b480096080033b00594c805c088e7630000d480303f2adc001e0800359043468807c080017b1fe9908030b282100192082968700015c8032b88db806a81d2ac80004022d70003e,
  0x800f1737560c800608004eb00b29880303a59d80024081140b000300804408021c700144880460802fdd001a34801202ccb80078080152b0031388102080018500defc828a04214000100364e0003008002690084c0807a05759c003c4fb36400229ba5d00038b5d960006a77f4fc016802be6c00d207cc6800200805975000e0880460a5e38500000c80ba055bd80054175a1000ba0e541c003c1d3d9c01b8080bdb3005ef48054082ee5b00013c803008000df08002510188e5000c479dc4009608006cd002c18806608592af0001dc801c8d60840002080575f000740804208005a70028dc80520435d8001edb3fcc03260af8b0006a08026dd0030e48074080263f0944bc813e0ff9f800f00800e590037b8802a0800c3105fb54804008002e70063fc80420803bc301a220801402ab480016048bf4007a170a5800e4080566b00fc508120,
  0x800617c790c880240800b510b2aa0803005964000421fcecc003608004c1557610800c379158006208031610090bc80b401fda402ee0929791000010845c34ecb800340800ffd005cd080205a9f50001c080004308002d7150f1900fc08002c5073fe0802608047cb002c74801608027e3001f08800814c738005a5ac38c001c08119750002c4800201fdd80022080acf100036c801403551c004c03ad7c003002310c000c924dd400ae05bdd00014142fd800280801c4500cd3880300588a8008a0ba5040014080b599000a3c800a080017b018a38807808568f9000168806c53b860003208c2f4000c93ae7c003a08000ad08002390d87b100540220080012080085f5ed97c8084080037100780c806c0c6f84021e0801e250007b880120807fc900404c81d40800d3d5a8704802208027950082688030080218504e9a8800e019d4400582a5cdc000c,
  0x3f03c01aa085bd805ee080079d007614802c037bdc003008d7a29000014803a9e50b0000294636c00b422fb1400043ca2cc0018087b34008c7de1440048080c0d300097480940801499001f4480320800e1d08e768805e326cc400260aba90000a08024790014dc805008015372ca8bc80040801d630098048038092679d000014800a03c2d0004a08016190022f4803c08002f501b71c802230e5e0000c080010f080013d0651a9002008055790059f8800c0249b00036053414002a28343003b408001f30d389880f047e2b804de55164c009008013193901bc80180800599117bac803e0803cdf027aa080100800eb7000f00800e08839d500004c80546be00c003401d40c003c03f3cc00142d43940064523e240030080ea89000c0c805c0fa064002a080034700770080282761b00006082b517000084800272d8a0001c,
  0x35b08002a215784005401b5640006318630001408003fb09a38880302bfa78012c3da23000420d186400180832f400fc02a8ec001e15f77801c60801e2500422483fe03e8a0000a08000a702b23c803e4ad7f00046b177940020d683ec00b80fd9740024081125d003dbc800e085ecdf00017080400bbb90035c0831279000248803a25c0ec0002268840001c0801349002058801e080024b293de4800e0800f4f0e735080240804e170008488016082ff2300015c80ec08f5fbd00004c80180800445091304808e206ec8002408027b3000e10800e0815aed00016480240803e2900420480520626e8018815d118001e08016ed028b9480600802975034c24803c08083b900dd2c802825da3c001ed6279800080c8e18000c080122300d61080043813a80008498de8001c72e34000962d41640054,
  0x8b750f00003c80080aa3a4000608027c508c3a880180805897001a08805202b764002054ee0c01d2083b3bd00018082d00800aed6d4ee082dc080067f3f5ef880ea0e0154000610001bb081ee88008082df65000128800c256de000780800c5f0018b08070080060d016ef0801a055484002a08012971269988012b6f4ec000c01f78400ee081e9cb0008d0807221a77c003808018d101672c801608000df023af0800c085b18003844772800483cb2e8000c07570000247292f8005eb65f8c01d602fa70004808039910083c0804e40f414021a1c7cd0040e2bf3bc002a080004f4ce780802a164fac001a081a69f0007b880060840e77000164801e34091000420800ef939c22c800c239cbc0046080007f020da8806008027d102734880540800f475759a081ced09ee4003608023bf032748805c08088030065e080300808d41005c008004,
  0x2026801fa095794008e080044f0bce08805a080001138a5f48044081018700083c805208213af00025880a203ecac0014089f27d00005c8024080493700287c80a20800755004c40810608000bf080015b127be50020aad95c00602c9ee4001ca2722400501c26140046082cfb10000908086087ebc002809f4bf300000c800809a076500001480221d86e000188e3cb000600921ccf00003080aa0d121c00dc2193cc018c04392c01f408128a1000154834002b53c007a0804c0d0008f080240608d800340800de5006300802008008dd1ab3408040080047f00984080e60806ae10027dc80340801337235e2480f81d1d54002408385970000d4801836bfcc000a0e0130004a080096b038474801201b7d80004080002508000e50d5151000e7227ec000a160ce0007e081d4b90003e4800e2b64a8016cbc6370004208017e901a01c81ce08006171c13d0801e,
  0x57d10004e5a9e540030080a9bb003c8c80040800cfb013c148086080061700c200802808008a5033b70802c08006c5aa01f8800c0809fdf00044080040800aab4e1578804a0800655002e3c83b208016250018c0801410de18001008001b1080036d00db190012080157d26bbe4801a0304a0003c082ef870000b8808447f4a0031802e250013e0801dd700a38480c693fb6800280802867000dc8804861ce480020863e5801921f1fd4005808026ef0984e480302c694c00900805efd0007d480120800265267990802a6e30640042d38a3800b62eaa7401c80810c690000d48024080177b042a1c80100800049080046903da7d00540826e5700009c801a0809cd70057588094082f3630007b0800c080183700232880080cbd0800221c2a5c00661000017db6288803602469c000608001d3152820801e096fcc0012080317f0144008048bd0750008c080160702ca98801e08f29e300001c83fa,
  0x804d0500093080660801a7b000a7480aa0802d0700061080061fd77c00120234a0003c08000650747c8802208011830214a480060285d8002c08083ff0010c08096193dbc00b40d0e640028080229d04920c816e0800191ab678083900800337013ce0814c13ee380024224c8000041be3b8007a248dc4002e080033d1a1198805a0800aa949ea44804a0610a000240817cdb000118813e08002410874e4812c08037d500164c801e2cb6d8004c082f24500009080180800ab5001bc0800c08000a301aa18802c020470001c02e008004208003291bc0b480480802b3f0008ac802c15cb44001208470e3000248803a08066970013ec8014c0f29c0096080017b08003590094c10460080000d51360082b40802d4907b42880c0080006108000f104a37900100805d170055c8800c7d3e20004e0801271013d1c80180228b4019e080015d00e50880fc080138109cae0801e0855fc000808045ef0180648042,
  0x840f03000120801e6553a4000e0800c310870088046080430f02c09480140888f010000ac80a60726d8001e0800a618d018c80240385740078080ba0d000ccc805a08005cb004fe08096048aec002408008a503b40c805008002e30ab7fc808a3663680142080cbb300128482007e2f3c00a608936fb00004881dc080101f02f8908006080066502f4a4804e034958005a0b9ef3f0000048054080031d47792c8028082fd7f0000fc8084080015108001c9042a450182b7e990014411d038003a06cb1c006c08001a3103efc801e080d3930003c080c8084ef370000508118080014b08001af0bd60100c008000bf253f8080020800cb5177994807222e0680082083c01d00015c8020080215b00166c81e00b0e3c0208080089f06d8e480360827c790000d8800e40f034004208417b3000508802e0802ab901334480360805d4702b7d0800812a6a000342896080044076bd0006a15182400ec94ea3c012a,
  0x42969c00d2083ba13000288809608009a9430494809208e838004c01fc20003c03586800140800cf70b9780803008005b306f760806a0800653830c0481160801505008d2080a66330fc001a1a16e003701de2c000b42944c8009208001a57ae84c801c08031610022a4803c080050b07f64480140599e401383a387400347e68c4006609343800cc08032ed01a3a0823407a4480042080041b009f54802a92eaa0002608006ad03c124804208023bf00c23080600800c890b2f708036023264001e0801181032f48804c08444290004b080140800d691744b8808a0800923002714800a08003770633c0807a08092c3000d348058185454009208016cf0018c882340636d002f208004d500858c801208004810800647007e19000278db9400d0081a797001824808c08017631eb11c80b808009c7002d0c808c7e4e2c003c080685900ea8c82163912e00084064438001c,
  0x8000c101a40080840850aa9000048802601b88c00580800dbd0ea60c81763cf9700118080152b019fe08032083b7c05e2080468d00171880220805315002d0c804e0da0e8003608004e11679f4802c0ea9c40016080021d05bc9880e406df20003ca31e6800360b10cc008008030a3017c8c800a080016108001850c24490026080214f015224801e0808095000620802a080fe9300445c803c08003a90080fc80840e57ec002a3201880184081b991000630800608059f5002b8c8056044828003c08002590ce240802808001b108001c90152d101680251a0001a0800dcd0d981480b8196e0c008c08073e7000344801e080009d0313488054171e800022080080f1265dc8024080279b01524c812c0800161020004807e033f6001ac087de0d000038803a0f288c010401ba1c013812409c022e94ed00004e080033534cd24802e08e2e6d000018802c5ff5d000220801a23000c848060,
  0x11f9ec007808ca08100007482e008002a10082148014040a74005e047910000e024364009a08122110004208060080095547a96080564bac4c009409afa401700800f2500265c810289957800ba08021af008c5480220800d8d0ba15080420298d400080804a3902f4bc80580784740020137ccc0064080388f00c384805c01dda4008208158b10002e88018080002f08001cd15e8f9001acf03ac0010024cfc004408223bd0001e4802e078300016208023c90a6a94801408002650086e484c00824f07000894829a02922000482936d0002613adbc001823717c00224ccfb0002cbaee28006a0850fbf00005480920793c0008a0800ec3003a9c80060418a000180800985005930802a0800829042db48024080032910deac803c0638bc000a080069d7423688002080aa590099dc804603bce80114081a0e70014108036081fae300036c8012,
  0x6b934005a080013342ef40802a0803b7b00d32c806c2ca12c007801998c00360802f4d0197e8803204281400160800c5b0055988030080556f001128802a07578c004a3c20e0019020394002520809a910011ac803c080495500ee14800c081e661000204801813ec0c00600801da500efac802c0515e4003c0a0ad400240800d13314a94802208000fb379bc08002080052f04c2348036032f3000760801763089484859408ae2470000b4803e01abc000280645300062087e20900008c803c08000890f4754c00a142620001408013570109788054083e49d000130808208017d50029c4802c080045d04055c800419bc9c0050080006d25e77c803008007b5005bf4803a2b96080020080003bae73888090024ed8004c080001d080041b25f801004404b388000a08010250023c480600801c27000ef4809c0800287009f24800e02059000a6b55414005c08016d300566c8264,
  0x1e48000320899a5d00002c80360903fa9000010800a0a8b7c014608141f500029080a2080464501b9a480a2b449b80034080074b01c4a0801a0803b03000604803a08332800540800581003690821803122000540844f17000068804e08000c508001251585c5001c4953b40066080092f09ed188086a2226c0046027e40000608020c5002d3c8030080355101734c804208915b30000908440a88930004611c8a4004e080004708000b30c4e7900140803fd300cd00802808002330d7550801e0801c8b0058d4809002424c010408011d700349c80301e296c001608007574e12c080a408008a50c5908808208005bf0550bc806608082d500859880628a167c01da66c9b0000c08006f75e031881b60310cc001635748000060802ac501b51c80d208003472b6dd0800cb7dcc8001a080307d0009bc81560800133025f5881a40800a9f01a3b082640801c73010e6880103349c8003808008ef2477d88022,
  0x24d6000840800d2b00c0c88006080048102d64c802808000a70dcee4800ec5f720002846f290009e099b5b7000014800a0c24c000d2080fc5900021c801e131fa0006cd26ac80456080026b00efdc809c080006b08000fb0a272d00246aa43c00500802e37002134804e0804c9900dd608096420f940004080042708e58480b6080039702060080180800ec3152db0802a02b534001808002d704e88c804208020a10015b880120809d310027a480520800013186000800220b2d4004299e848007803fcf8002a0802bcd00332c81d407e3dc0190080103d08a1bc802a080006b0a1fb88002589fcc003a08000430619e0802a19965c003e03ea1000420807b4f0177dc800408413db00006c806c080062b1ce66c804e0379b000e6211f9c002a1ba7f0038a2f0834026208003b9003b28800608000c108000ef09bbbd0008081e30d0000f4801c0803929050ba48036080144d1db6f880cc,
  0x59d10002aa37014000a0804f750009d8800e080048b1c68ac803a0803d3f0079c88066080163d040b5480180800d2101eedc804858dc34005c080a05b0072d481360816a5f0000a8809808013af0330f8826a08013f900d564805a0805d6d014ef082ee080e9170069c4808410ba64004608024850957c08006080a061003ad48054080ba55000804803202e688004e94d5c400a808755c900008c802807c77c0084481b6c00920800c9504bd4080400800ad91b9e40805602bdec007008007ed2980748018924fe400ec5701ac000410000b501a5448006080232702005880120ef97c009814cf44005238c0a0029c115378005e080055102a00c84a60803dcf0012a0804e0734bc0070080013700d7f480180801327002fac800c0801085343bcc805a086e2e700007880320801867004de480280d18bc001e069438000e025b8c004208000ef08001190363590036089fcc0006,
  0xceca0000605967c009006576c01264b6468003e0814f8f0019ac80060800e4b130f6081b00801df5007b8081e608a7540214080043f0187a48054b3936400560804fa5000578803a080224f01a22c809608080d7000d3880060ea3b4000e02d31000422065cc0082a32558001e080259700fb1c8050020b1c007c08005ad1b717c801442b17c00040807e9100368481f208001a501ef00821075a4a0002c0802ac50077f8802401bdc0000a08038dd00be2c800c8dd77c0078022b3c0030019ee4000e0b49d2f00000880e808043930042a8801204c74c00388216ec0054080c2c006605eb700024080055d056108817e16a57404761d306001b401d538010808000651a61a88074080051b051f40803c080106900278880300d5578003614443c004e0800b519c36a08048080198102aa70804608008c3017844801a,
  0x80443f005ec8807408015c1038ce080240801949000ce88042940f340004082e967000444808a080150b005f5880240817591000ab0802aafc83c003c03096c003c1b347400fe21a130005e15ac74008c084f397000184801edc3060002e036d2c00080849f2b0000d480d8080267b0a9cb4821c0e9efc025208002935bb358833c0801565001a908004031de800c60be464000c0801543251b44801276bae0000c08001bb17f44880b4109620001808000df028b3080241df6e80038080490d0019288004051e10006c0801c990048d880300802d71027b288014b47df0002264370400389d9d24003003364c005e1e3b400096087cd1d00006c80120da7f00018080305b04be4080180554d0001a08004c702f524802212ead8004208054c50007a4802c0888c7900001c802e08004eb0145e080d808009e3001770802c649f48007c,
  0x1c470007e542f1c008408008cb002db4804eb86710003e080035952f5448030096e1400e80e2f2c00f808004d500815c80ac45fb6402600809a9d00c21481a8081b27b00107480082dc92c003c458d64001648dc38000808005fb375a7880401e85f800121f31f400060801a05009c48800603012c00b4080009701992c80740810189000244801614547000da02d62c00340834c5500009c804430415c0090093782b00002c80ae080015d147d7080d80802bf9003b00831c080002b0800065161c29001e7ac754001e0818c890000f0803001d91000d40801f0d002c388082040614006c0820365000534802a10c368001408013490012708048080e22d000e2080a8080003508005990af871000408042910003a880680808ba900387880880802a8909f288802c8caf70039c080332f00e578814208002a50143dc8056097f69300002880344bed000030080006d041820800c,
  0x5c2b002fc2478e803ca01a67c01a4d66b6c00780822d8d00017480440819fb100043c800a0568500012080019100d50c801e08004c1048b70800801ac80000c08000b50a43f880761d258400381ae22c006c94837c002406d61c003c0267340022309c90004e2eece400140d29c4006c082106d000d6c802a1c4e4000ae17ea84011807f44c001a080017f521480801208007b5001cc480040801fff00af2c8030080042d03a7dc805c080103d10e16481f00275f40020ad53cc000a080092b072b288072869e2c003608008f907ebe8800e12fe3c01aa09852804960476dc0026089ed7100005080d20206d4005a08001a3080044f02b139011a031234000a08000f102a930801a08082b1002a14808e021a200054048798005a0836a090003cc802436a8e4000c08d0d15000084800218f6200058,
  0x803457000ad48138080310301bef484461262800210080092b002b608058080007f044d9080184042800080050080011408018670063f88054450a90001c01add8000e0b24d40082573fd80018080023309e478800608001751d7aec8012084e6b3000048800206059c001208066010002f08052080df2b00680480180801bd703e21480aa080067f002b28802e0bba34002c7624f4001608160c900061880482fe8a8017c0800fb3009d40851a0800ec302910c807e08066290007b0818c0dced800d40528b0002408004810295e8805a080217d01caec807c25bb1c0012080003d080044904099900500800dd50043a8803a08001bb02bbfc8020080111500d214801e080254f00872880180800bc311ef588006cf803c000a081282d001ba88002043b7c000c071234001c67a9ac00440800b8d0103c4812a0cee08005005fb78007c095fd2100003080d20c4ddc004e,
  0x265840586053e3800181b2dd800320801f9d011cb48028241d1c00b61fb5f800ee0809cfd000204800c080089b006cfc805c01b64c00342d7c2c002c0808aa3002794807e085e2f7000160803a1262ac00300c6e940032339c58001e0daf84000a0849ccf000078800c080009d27de008084080481d01c21880bc0800b7b003c8080f6127f2401080b497c04a801f14c001201f5f00078080092300402080420e5f4400a408016070085b480100800a1f0109d4800c0801e6d01898480aa095a3b7000028802aa0aa34004608001c9013e18812808017cb00fd88802210e09c000c08031390007748038080189d0186dc8030083980300014c8034ccff9c001402551c009408061c701e624800c835fa400866568700060a914b000220800065080007f0305f500260804bf100cc4080a802b7f0001c08054eb0009a88002080019900c79c801c,
  0x3b0a40096080033d54ab40809c08010b13677988022043ac4004a61063000280712e0012e34bf34020a0800b990021d080f00808c27000350806a0802263002a3c80320643a8003401ee10001e77b01400360413280030080327b01dfe8806e081f94300016c80d00800259014604802a029d7800200fa318002e082c31b0000b483180f3144021e0862297000110801808246b5001120802808abd0009c081002b005e688008080043f00a4488010080391d0085c880560ca834004e06886001d4080e1970003988028246fa800ea08008dd0de204809e0807cf701706880fc089720003a03e84400020832f1b0000588018080d1d5000cc8805208008e903a23c800c0800eed088884800c0809bb10032ac800608016d92a1f98804401f3300010080015108004250247b1008c080078b0ebe28810e24f454007c08002d74d16e480a20800c73006540805408035d50087a8801a,
  0x362400048080012508001f301785102a80807fcf01396080480802c6900583080040815bff0002888032025484002eb5831800620c7004007650ec6800509a3468003c295cc0003c08761710000c8801e0979b4003c08009f7001fcc8046080229f01a56880320801525078ab480be04c9c8000c09f3f000120803b4501a1e4803e080026b01385080a802ada000528847fc01f41f69b401ba080011904a5208054058a28006608064270017ac8062080207d011888804208018ad08da9480100800191080029306596500500800b9b0060a480300de08c0046031c98000e08008ad002d04800608000ef0f1190802a0800d8100427c803c08045410227cc8022cb7300002602defc001c08133e7000e4c805008003fb048ae4802a0826a170001e880247ada40002208512e10002c482460fbf1001d40803ec50013c8809c03f69000202a7970005404f6d8001e,
  0x7fe0c0006008000b32b54808026088e940006080dd5f000d8880766ce7e400b08d0b240082080388f03bbf880ce082a16f00019c804e0bbea000c45573b8027c08007450e71e0800801acf0004e06002c002808035bf000654801271df00002c080079f030758801e08123d300048480d022c89c00440801a93003194846e08121eb002428801e080b1d3002b04805a081c73b000a1880100802fcf005928800c093e4000203ca60000343b1eb8006c0800bfb0678c080380fb1700040080122909acb080023c0a1c00c402c6dc01760804229003f8881b418000073f8310815e0efb3c00123ed470001008005c9005c1080b008001b102c6f080ae087702100007c80ee1e1848006609eaf7b00000c80300803ffd01d1cc80243287340024080ddcb002e148072025e7802c0080472f009838808edaabac008671ff30003c04f98800ac,
  0x8001f308001fd02faf90028065838031a1cc624001805d454004609c83cd000018804a080de5900013c803003893c0052080103d4c20008044085bca3000028803008108eb0026f8800a0801e3d043f14801e0802905000648802c08060bb000a9080100804e9500255081a0080444b01c0d082101a6e100048080051b026aa0805e03455401e208008a50c25608070048f000012d22724008608011e71d4dd080300624500028a8072000240911671000018800c080999b00ce40802a15af4400020802ea30a4d9880047bace000020cfb0c002808af48f00003c8050c9aacc00c6080062b126b60807c0813c43000918802a04b62401fa9b1fe002e208170530018dc800ac4dc88001808402a30000488066080b015003a44807e08019ed006450802a04f5b40012055b18008c080060d012340801602db1c035c268cc40046080019900c09080140805ea50003c88034,
  0x17bbac001e0213280016080025787bb2c802602ae20003008005ad6cf34080160943ec00840ab12f300000c801410498c00227109a00024cd6c08006008ac3d300007882d208b5040150081c9d30008b481e6c72ad80300081673f0000b8808a0800d0305a2e4805202f550004208000a3170e2c80420251580030080006504d988804e083df7b0005dc805c08001af01150c800a080013308004eb01020100060800d4f00108c800c08022390025bc801e0802cff064320802a080a351001e54802001be6c0018080326b001e7480407e864c003860d0f400160800095413ac0800c59bba8001e04032c0044080164500213480400809a4f00138c8012080132d002f4080120808491000384800c8d2bbc007e0800a755a53b880a20809fb300c3b4812c0804b25000ce480c218cb78006408035510043e081ee22d5dc011208002bd00d9e08138c5aff000c616c1940026,
  0x80f35f005a3c8462080029302d600801a08002bd01db04804203a918004c080258d0019508018060d800014082187b00029880109c457800320839ee30002bc80040800d81042a8c8072025308002a46ef9c0030080286100105c8014105d1c0046138480000210421c001608057470052b0803e8cc05c00283689dc006808a79a70000bc808808025730464048032129d40007c080bfe10001c8800c046050004a0805ba3002204802e0812f770021c080680735b001bc0331880042080101f001c4c85563122e8007808041bf000618804808082090024a8800c0bfaf000180803379001500805608029ab0676fc807c0800dd360b2bc800608016cf00471080140d13680046089371300008480800800f1700ead4801c08026290056f4801208220a50000c08006080753d016b248062991fd000460805639016704802447a15c001a08002590098d880880800115065dd88002,
  0x802e1900082080166374f400380800a970019cc802e82684800300801c4f00634880aa08008830369bc80dc04f194000c080266500e3dc80243ecb14000c0800fe9010f44801a28def000280808da7000540803c080d4ab0013f8802c08002d703715080ba080107b0010648070a01cac003c080d3a5000b7c80440803f0b037f4c8028080017f080027700999d01a02b3d0c00dc080e9a100050481fa080033b69dca083fa0f3dbc00200806ddb018664800a40963800480e812800500800551256198808a08030d101ca5c8066c5aba8006408008db001d40801a08008210053e48054080512501031c804214a02000240801d4b00285880600a0e88000446425000140804ce1000868801008004c700c828806637c80c004ec116a000440802d4d0007888034047e50016a3209d4003a0413e80030080011b0229c880140800c25032de0802808bc85500003083b61a398c0070,
  0x81eeb100049880500802e3f000f08801c080003d4a7bd08014085fe370000c8803408004bd2eaac0800208019cf0db62c8012081bab10005388088080006b080006d0340c900fe1c0244000c0a2e1406ae1ff6b80042081d93f000c1c80120800a21523d50801e07751c0034401e7400020805b87000c88803408005810231608030080492b03b40080b607a804006a24054000a80800fa306d5f0807208000c708003d1022795001e080309508ac30802616687c003a04011000060a0f2c00140824a8700106c80228487d8001e08003c7193c5c80425e3cc8006008004552370a8812608011ef0f555c80180800ce353577c8074080040915687480640307d4006c08a3d1b00006c80020800373cb945080641ee2f8000e099ea404e60805617028ee08198099f7000541fa7c8005a0f469c00060801393177d4881540800377005be080480b64f0001e08003f501545c80620800269007c108078,
  0x486a8007e2a729c002008052130053d480820800ad91e17e8812c080159b273d5080300ccdb0000202cccc0016574aa0000615a14c007e6e8cf8006095d378002608004c702665c80360809c2b0015a081007edaa000200801367012ca0800c086cb9b00017880c0082589d00018881fea53ddc03604a404c01620825bfd0000f88138080022d02612880223905ac009c081eaf3000084800e0311800010110be0004208719b900003c800ca749e4001e7f657800123cdf5c0098080044f01384c8010080fb4700051c802a0800373523140805437c4e800120800a21a6a6048008093348d000014803a0805315024e108038081716d000100802208006f700215480aa08019310027288394080614b001bc08006a337ac021210de70004688334400a429b81c00400800859004f14804a080109d020e4880340800aa90024c0810808002a12af2708144,
  0x73c3c000a053b68000c08d210009c080043f01baf88012080f2bf00033c800e08009ef00218880a202e484002e0c190800900800737008f888060080568d001428804e08178c90002ac800608b4e9300003080083826a00024080094d0028188040080010d00ece8815e08831650000c480601e66d4021c6da8fc0082086e2f100006081d006e6c003cc043e5800420800c0704f894800c081db090000a4804e09d030001608000fb080042d04bdbd00d24d09a00060b696a000061e02040078734acc001e080003d08000b5289279001e4f66d4005441e38c001808c7cc000c080079d00339c8030052a7c000808403ff000104800a19a6b8003009be9b300001880200803991000c58800c082548d0001c080121072b4001e10f5e0003450e0680098044588045001e998017e080044f004d94802c46f1ec00d8021a34008e,
  0x8000fb0b6ee0808034ab600054080051b141c6880b4034db00028080a2310036c08012019974000e0800b6f004400801e08017c901973c80183b28d4000a0802ea3007c8082de080848b0012c48034080001d08005150c5c650074055f3c00b818b40c00082398fc00ee0800ceb0018d88282084347500008481880996ac008218f000000e080207700b30c803c03fff4015a0831a750000a8801807daa8001411cae0001e0547ac002a08c4517000050801e08087710030d48012080099b59491080040800e3b0920e880384979a8005a081e5cb000874805e0622f800c677e764008c30945400520800c07188dc080800a334000ae0bbc71300000480f6309788003a0800f0d00131482000808c9f0002bc81da26003002040800c91039f0880d2a2605c00049ecc6400543c81cc000c08000df023d0c80846ada540032091cf93000010805a,
  0x800a990bce98806c0800b518e91d0803608002ef175824801e081a8f90003788050080c181004198807c08000df1bf6f08048c93f60000eb0be74002205aa80000c7cb25800a4080c7e1000520803c080650b00c578800a0800cbb00216c800e1391c80016080026502342480308a3dd4040a08083510091a881aa1609dc00043106d4001209e688001e080011b0ba48c80bc7c771c0010022af4001408038c9001954806a0ebb1800300ac12800380800aab03530880103806580018cc4338001e067c5c0092732d78022008017e100d42880f02690e800563d930c0016080181d001650801a080244d0c6f14802a0478d8005853d7c8000e0800445017314801e0851fcd000080816628062c03e00572fc00460800f17064608801208000ef080013d01e3fd000e08c92e7000038801c913dd000423266ac00380800b1b00a2d4802e,
  0x9c9e5400720804b65006fe880340525300008822820006ac47ff40024026034005a01d5b0006c0373f80036098ddb700002480981106e400060989900442080006b080025f033c85000e049090006c080020b081928800a057f0c002408000fb08002dd014a6d004a080c37f004e28802801bb88005606938c005226b7b800482a7fc803a829a468001801dce8003e092dbc009a02f6b8005411c9a000782f5ef00020050e70003c0227f800069c53ec003a03b1a800200802e57010658802208012cd044184804a0800cf70b36e080543db6c80028080138101e19880740804b3101d8c0819e08064210003bc802408044ab01f72480464b18f000e0bcabf004a40803a13008818800c08009a3004bb080e205ba34000c08001af464f4c806c10401c000208005d1846908803608098c00b2,
  0x8242b300020881302f4d08012008000c730d0f8803c9c3ff00348080013d00c90080020843e6b0000d480780824d2b00112c805e08058bd01f710801e957dbc007408002954af8848042124378000408d12000080458b0003c08043eb002f788178080032b088f98820a744a14004404d05400820811489001a58802c4a51b0008a59af4c003005d5b4001e080051bdc3180805a3197a4001e08006c5bf7310800a0d281c009003f45c003829a5ec00180bc9511000004803c0800a39521fe480780800b7b0285348042647bf0002408007f72c4748805a0b71f4006c0270bc00065b303000100800427c9183080381dd260025802ca1000f408047b1020628802c08027d1013730800608054190013dc80a0080010f00d31480260800cb500c358801c080052f0547e080502800002080017bca7d814034387528018e036cf400e808010af00330c8098,
  0x3fb67c00080800df30043e4805a06a72000547f66b8002877b1e8002408063430005a080b6080565f007894800a081fee30011a08038080565d0002908036162c5c001602c868001e085b63100005480540a227c002021eecc00dc08005c9009bdc80d40802ccb00ea8c8048080673700c154809407764c00f2080146b00a688822c080760f0001e0803e0800371010294804e09dcd8001e080234501f9dc800c4eacfc0076086a361000078808608886330000bc827001bee400b40802831009e24804c0800b57005b7480c80801feb0029e480280816237000da48036057ed0001e0800bf5008d3c8038080357d004e44801287c7c0000a08001c903b42480140800c6d00217480a6196398003c0528c0000c0803a870045d88030058758000e05809c001607ec00013a02728c010e08002b300953080c402f74800680f2cf8009a08085fd0002ac809e,
  0x56c20001e0f7724003004ea7c001008001cf01206c805408003350e036480140809161000fbc8046080056500aa88800c0835c110000f080840803b450025c88006080310900498c80384a6714024c0b365c00580804aed000b04802a01f8900030374f100032090c9090000148028089cc40030cb529c00140805cd100742480287bc6b4001a08007370020b08028024de0007209714f300000c803cb0e704004208002e38abdc0811c08015370094a88096080341900087480cc084502f000074847a08013eb0761f080cc0bb118007008006ad007d888014080025700a8d0800a316a3400260b8390010008058270074d08164b3fcf800d6081dd6b00018c8006558210001207c73400320de278000a082b0cd000714800603d30800a265043c00140807ce5007f94808e080015d37d9a081e60f8bd400b653973802da08002a1067fd48048,
  0x84e01700031c81180852cb10000e48254243cac010815ed6400841cd19401f804626400640800a1307464c8006095a6000200800fd13e4760804c1200180036080e7f1000114804408002511363ac80180800a6328810c807c080f02b00023480d252a478004291703400620801b55006c408076083dbc50002948048029724008c052dbc002808010c90023f4815c0800115042aa480d208005d106bd00801419a0c8000a080040f08008f900369d01e8028d6c0090080048100499c800a080016f013d40835c09cd00b0000088028080006d1537c880560806803005074800a09e74800aa03ad9c004201cba0015a100009502709c800c0e01e4001a0800c5b0107e080420801b9d0046e4800604d5d0000c080351d0008d8804862fb180064080067f575be0803c0d00f800785686f8010208422710002c481dc080ba0d004c2484f008080bd0014ac80200816103000be4807e,
  0x800755107cf08030080066500227080280802ccb006e408036055d7c0044031ed400907ba504002808002dd3e061c80140773cc05c80800527126d748276080ff49001ae8801243280400500800bc300f394803008105e3001c348052080004f08001398b635100260876d3900008c80660808e8d000b0880060801b6b0321dc805e0d1310003008006c50c8eb0804a10c5ec000a08046e50154f8806e0fa66c004ec4e47000060bd8e1d000004801608052c300b388800c080035f70884080500800685020320801e16fcb4005a085e8eb000170834e080351705d6dc818ad27380001eccb0ac00a20cf900002c01d7e80048088546b0001188048080c3950005d88046080c941000624807408002950281fc820e5128380144080cac9004e308060081870001e080b7d3001df4801a08001df5c1d40800a08013df01091480e4080021d0cda1c8020082af59000104801e08006a101ae78800c2eb5f0007e,
  0x800581003ce480900804111001bb483c2080548f005f3882168ebd9402286200d4001608001151ce180801e0801b3b00a1348066092e0b9000018801e081c7e3000bac8008548a0400280805107002004807a080052f8dd148803a0800b6500942c803c07ae5c009808273e3000094809a0823845000c18800e0800e4b20d3448042065fa800280801e130028688002080a88f001acc81800803f6701675c8022081336900012080660800827015fcc8018040adc00060800137473e98801401be90002a080a5fb002ffc80c40805c4b01256487e8c42bfc00c008002410244e480061dd0f8000a36b76c003c082154b0000b48062030e48000a1fb93c00020800f31019870801608045f701e5c480020819ab7000620816c0805e21000c78800203785c0004080336700450c80120836c050000d88008b971e8000a08006f70c042c80680842a0700022c8082080074f2abee0800e0800a81007cf48018080083fd71cc48012,
  0x8e6ad8000608002a10077bc801808003130848d480e2041ce800140874b1500010080300962c49000020800c333578003c6842b0017208007cf30eab4802681b620004208018b3002b6480520802f810044e881221ed28c0280080180700e2a480de08001a3091998802608018d90b74e48058446244003608714af000090805c0480e8001208005ad1094bc807e16ddf800100802b97006b28801a0800f0d0055dc804608000e90e85a880fcb1d020018808003b9018cd0806402995801d6080003d0800049063bcd0046224a300086080bb5b007dd480be0801e0710ed6880d40317e001ec080139d0018c8806c04d8f0002a6355ac005807da3c002c08008f91cb2ec81d40800fe900ebc4801c0cbafc001208008dd04b8d08002080349d02f5e48028305dcc0062080071f0bc93880040817423000f308032080123100428c8010080133707de5c80360800b9903cfc080a80800c9d0883b08012,
  0x21bc0002e08011a702f25c805a0800239037fb080240818c9d0000a880380807b2b0007a8800c08ce28b000020834e031b5c0160222504007a566690002e057d44005408000fb01155c803c020a2400aa0800d79014ec081f02186a0000208001330fcfbc80189dc39c006a094368000e082545f00007c800a0804be300a2788014080dbad00098080100800c77303ea08068080187f1c44d08046435b64000e0806689009e78803c08000d308004b104433100b811010001d608079ab000304815006051400a008006d39af7ac80fc084f24100003c81ec0808cc500c72c81ce081f5b50000a88162028e0c000606a0f800560808909000a3c800c08161c001c01d9ac003c08490630001a480620800b2d121300802a08000a705cddc8004308c7c00500b59fc0042286b8001d802bfb0018c136698002a0f2ae4005008002e70276dc802a431a100024,
  0x801e4900891c80503d273c000408560cf0002c4808608003f5009898800c0800b89001bd0800c0a3f780012080a24d00975480d0080056501ef6c805408018b9000954802a080006508001512428c900aa56dd7c0028052efc0008074954006c0c0b5c00180801319001fac803c022fcc0082080018d048fc08086080015105660c81ba08014b100bf40824e080017b080020b0e3ced0004067fbc001e08314e9000060800e659b9c00240801297007ec4805805f5d400780800eb900114c80aa62f37800b40c2660008408028bd00b00880b20801b8300101482fa08003b300fe408006080006b031c2c800e0808e250015588090080050900c30880280802ac501b07880060c11dc00182bcf440066080013706c660803c080c347004a8880e40374a0009206697400f60804bdf001810805a08000d3011b848028080098502169c806e7db630000c1a84780060080098fb9933880f40820f5f00147081b8,
  0x80179b103dd0817ad15284000c080a3e5005d848020032d440048caa26c005e1350a800248026b00014080042504a188804208069b3000eec801208000e502fc80805408008270026a8802e09c5dc00740801bc503fc44803c0fde1400d608014cb002f108216053454009869bee40394110f9400140800bcb04e30481980800c7302a19c80fc0947547000014805e080eb810002a08062534eb400701743cc0012080275301f0088050bc03c8001c0819c0000c06316800125ef7f4000c2a7dac002a080564b02ea28801a0803fe9000dfc802208022310c68a0800e087154900013c80060bd1d8003c080047fcf4e8080547afb28002e1d43840008247c5400e4857924000a08210b90000f0803208115250006f480d6080012513cc8080180800ce300819080780801e01006ba08348a4211004b05e0e90002004b550000a,
  0x8023a704871c801c049b2400840c9dd40032082914d0001a0810e0800a2101248483360da078002408ed47f00005080347b5ce800120236f4003045707400900801565003a2c805c022abc0162080013d08001af013eb9028008000e32d39d880540800a8100c420801e088413d0000248002c84160002e036d44001e0812515001158800c05ceb0004e080f01700012c80320800af1010810803c099868001c08070910006c08002080016101bb0c803a08004fd4255c8807ac29b9c005a080094902242081d80800bcb0ea27080120ed3b40018043644012008012b5005b5c80200808b070001b4801c080017b0143948096a8970800da0d5dcc01d4035e8400e8081d0590001a4828a3b29780018080016f2fe43880043ccfc0007e3040a4003208016e10009a080a85906b001de08009251485fc808c080014b0800209030f5d00360803091001ff0800405fb98000c,
  0x123bc004ba0801475006f0c8014092e173000034802208f6bef00006080aa6c03c40036153da0000608002bd00a46c800407a39400381cb4e40034080f0cb0016bc8048080602300195c81ca0800a67058750801c083eeab0000a8807208008f9002f4c8024080072709204c803208580a3000298801e03cb6c0034080043f34e6e4800e0800bb73d1d98801813d6a80046080958f00d554800208001d30800251009c69001804c028005a3be664007e0288e8019e0805df10013dc8040081d14300041480686975c40250080026b00dadc839e080004f08002dd0d7501000a08113510041dc80840800c07033c6c80300803b2303ff848048a8612c002a1b6ae000e005252000be080c7d50004a480140abebc000c0805147008bc4802208000e9113160801aaf78dc009075de64001c0800dff2e1a24800608000832df9788024a8270000bc09eaf8011e01f0ec008c0804ce101b8fc8018,
  0x8002510218e88048080edf70009488344080009d045d3080460804f3f005b2c815c65c814000e085c80d000070800c080251300f1d8804e08007e109a96c8016217950000e08003e508005290050d5005ea40c58000208025ab0b675c804e0810d11000b38806c08000b5080015d0ae4c1019e43282402080814f9500060c80360800841852978805a080004908000e989fc05001808011a5099d8c801e0806f1101741880800800dc9002008801605859c001208031ed0079688296bf1b74022e02c47001980801af302d620801e08199e50003048016080c9530003488012084a67500020480360804ecd03d728800c08025f906189080bc473ae80024081f3bb000310801008004cd016ef080b005299000820ddff4001e08033a101b210801808c5db3000060801a08d198700001482a608bae0000a0801f01004bfc80142ae2c4005208011c30021c0800208007db020444800a030ee8007e08009050023c4803c08008ef005cf48150100003d7b4e6c80aa,
  0x72b57c007c6c96b4007a21f520000cdaaf08002414df40002e080348b0040bc807e0806dc10002588048080063d01888880480800f53003fa8804408006530133408148082d20b0000f0800c0800c250062888012080a52b00030c80620800c31019f708022370194005c081bb590000ac8006080692f0223a8803a14d504000e080025f006bd8807e08002f902879c801806f0dc003c0c36ec00103a422c0060080023908003c7020cad031e02b5a803360809fe5002f64811c08fbaa700001c800a08016cf0340e0801408003c7007c18804008001e708001f70531790048080232703ad5880360817e970002ac801e0829255000840813808000831feff08036080004309b394802608003711c5cb88012080057702ba5c802808005d50f2d3c801408000610c7ccc800c4d9b54001e05c5880034037740005611db2c00965c8118001e0800a1f28015480ea02c1680006080296f000d0c806608005ad02c90081cc,
  0x80234502355080f0667bf000140802add00d1d8800c080028148d270800c08fbaa100003880129ad12c001c08001b75d690c806e4856c00028080009d080017f018331005a0804043043f4480180801e6d004d34803c08019cf0009cc80360d5168007a062e1c00120fdd3000240800eb105d6c880ae02857c00343c07bc0026083232700009885fe080033503e64c803e08002ab5240c080580801fe7000e70809c0805aa1005778800c08008e1001a40800e07c3ac004601a898008049d3f800660bdf1c00d60819ad5000120802c203c18001e2bed9c001e1846f00048088dcc7000040806a0502bc006608034a506eb20807a927cac0090083841f00022c8028081342900039c802a081b47500034880363fc3cc00aa0285f8015008000c7011b48800a080092320a51c8012080017b00eaf08048080023900b040806e08022b7100ff481f85c540c028608019b50380b881ee,
  0xdc33bc005008257b30000bc80cc07f5a4010cc4ea8c00320800107080015d14ee9901d80819f9d0000d8806c342c9000360809e2700114c80ae0802c8701012880320509bc005a080fd5500047080240814fad00077880a0dc3398013e0810bd700219c810418688c001608000a3118ff88006080a46900972c80da0813c7b000ea88090080666100443884a208000fb04cb84801808030230075848078080179b0054cc800c15dcec0026da3a5000100800c1100c630800e080a6df0015c4800c0800b51044c84801c3f1b9c00f23c1ee000880800abd02eb30802c02bdf8006404ec30001a1dcc5c000c08020ed00160480a8042644009008009e30b4a5481c0080073738d4ec803c080010f03be8c8138080e837000e04802451fc0c002c0801d7b09b5ac8004d12a1c04aa080185504fa7081b6080038b0076d4802c080038f00ff4480180804735001334800403e964000601dc88000c,
  0x52f86c0014025ff4004e080158f05203080520814167000144802a0800e9b0099188042080036d01188c803ec39db8003c082ebe5000340837c081d50d0008588024080000b08001395be00101ca084944000408051f500617480200f0f040088080016f0800295089b5d010808001fd00b0c4800608005d1005c58800208005f306ff1c804208026dd0318b0804204ddec003c332224016e0802beb01ec58803a08002ab0800599010a95020a0800125397a108014031df8000c0a1cb0000608090170105ec804001a1b40062080037300578081483573f0007a78024400125be158013c08000530310e0806c40cae800b601d2e4021a08001df030a68801e6eaa74012808031a9000b9c8034309684001808053db000e64803c08855b9000024810a0800265072f388048065c6800fa0833b4500023481e80800011080028d759c35005408005b30856e4809a19c15800fc10b03000c215c8140040,
  0x804f75010560810ac8f48c002e080236b09abf080183c93000008080836f0010f0800c51b9c800722d4a8c000a0801b4f001e60800c104a78003e080003d080027705eaa5007608006471c16a0803e0ae89c001651184800800800f7f28f3288288236f6803d609563400060815601002790800608051b900048c801402f894000408001b100b814801a0800af302e88080061ab4cc002208011830016b0801e1256f4004a1dcaa000cc0829ad70005d880ac08009890028b0836008004436bb230804a0573f4001c27027c013e2c59f8001413ec40001008000491a69a080a804b3300030081e2630000f0800e0801fa50108f4800a08016f910d0408026080285d00145c803a0800b2902f580815201ff64000a080025127dcc8807a080010f0a9ccc81c60a0f9800d84ba75800020808c1d00976c802a0800aed0e57c0807217ba5c000c40ea8400e8,
  0x8004c10041ac83a8080013901a064804a8fcb6000180234d0004858ac60006a91215c001e0b595000801ea3f0000c08043e1023de8808408084f10003d0802a02517400a008136b10034a480aa0226a800061f05a40028080191b000a14800202f1c8003a03492c006808086d1000434802404450c0022080005308000f1063e8900ae1000035140cf48024da32a4003808082430049ac8052080028107a0a0805607d914001e08207df001688804c0822ca500102080c204052c008e0800067038f40801408007cd0020f8800c08101a5000200824c080016113fe9880840800da30c75e0820a3d60cc000498c3ac001811fff4002a84bc40004a081a6090000d480060595a0002e075c9c00cc080084120bfec82d85b1474017ed16e80004e0800b6f009ad4805a0254d00096080d48d00270c8002080041b320e00800483a498012c,
  0x8009f517bc1481e61a35b0002008020110030508024080050301aed88028080051b09214880320da26c000a08001b706d7a080183ca1d000080864dc90000a0809a03207c009240a998000a1229c4001e082ca13000348823c08003970a0540800601ac24001e0929080066080004305eb1480344b9624003c02f3c4004e0800a6103bd30806e3d967c0294080033b021f34857a080aca90001c880200834eb90001d8800a08002e7019b3c804a532570002e0498fc009c08000890b39ac800c080045dc5c2148026080b54b000848800408046b1005a908012081169500122480260bac20002a2004ac00488f034400120800e3b000fb8802808001610230e88026082bb5900094c80ea01bf38005e06bc7c001a080e7dd000158804e0811ec90004fc80760800ffb004470803208dec53000014803a0863d250000a8803808009a901080880880b4ca8010208000ad01860c8348,
  0x822ef5000564800e08009052c519081201e3970008408066f50003f8803608003b90452bc8022081cf4b0002e880ba08029a10052d4802402a63c002608007c306f230800a0802c590008f4801abbc52800340800ad902760080e0080280d01f64080d0bbafa0000609c163f00000c802c0804e3d029dd4809408001990800419015d7500900800e3503b9048006080357b00d27880320804453051e3c80dc08134b70001a4835449d6340134080015d02056c819c118d94000676e5280002b9aa3c000c0804541004e9480960a0e700006082b9cf0001c4803c0822f9d000224801e0325d000cc075fc80204082351f000110800408001b12950c880209a8f8800a015ec28003808009d9956348801803b1e800460800119080033501d4cd00180809d5500018c80427ea5780008080085f4f4e88801c09ace0004e08022db016f2c8006080310301408882067796e4002e630b10006801e0400502,
  0x803901000ebc820e080cbe9001ea8801a080008b09bc44805a0849b6d0000508018559ee00040080042502c520804aba4a5c001008021490265148054080d531001bb4805a08004c713b0908080080041b009470830a08503ad000054806008299cf0000e48206065470000602beec0010080546b00aaac806804f87c0022022e30004e020f1c001e095e98000c08001c1015600801e08006c5d9509c80bc04c3c4003608bcab500002080b4328eb8001092a6a8001e08007cd1023cc80d20332e8002a080072703879c806c081c0c9000b04801e0800cb5056c7080980801bf714336080b2087864300003c8044021d1c000430737400260800f6702de60806c08002cf005d28800608025070068fc80360803109000670803c059cf8002a080adcb0003d4805408025e101c05480042f007c003e080010d01efc8821002c04804c80814ac1003068801662535c000602e95000d2,
  0x1c4d0000e080041b047a5c80180808d0b0030ec801008007bb5538fc803008044f904878c804e0290b8000804ac980078529208007c0805d550009908014231cb8006009dd5450000088040080585d016b1880200800d5519ce0880600f9808002a08003b9ce51b480663c0f88001e080040f03862c80540309ec005e08015f71da438801e089064002613966000540534b80046bafe04018c91925402c608003a9004588815408008291d24a081da0589d4020c080101f012adc80280800139080023b019d95000e02b288004e43682c004006c66c00240687cc008a08001cf016b30800c080010708001eb036949003c0800059152ca080200800bf53bb660800603cd9c0006080165500740880ba02362c004e0838d8f000508800a080085300474c80020809cbb00032080300202c00022289cec0020291f04006c0800e590582948078033a6c0150,
  0x3296ac0024629574004e08008bd001c388042108cfc028a635c20040804b730008e0801537000c248020475afc004c671fc400a8023b14001835522400120803ae10007f8803e080f7690000f480107165bc00360808353012f90805c080015d080031d03ff5900300800b9b24c0f8802e07bef400360801eef001830802a096515500000c80a8081ba0f000d2c804e0e0d3000865f50f4001208000b304e220804649d8d40002080025104e290803a0ad25c002608001cf02d050801c080059f0035588020865498003439ad10003c08011ef1e4c38844408000b3025a7082e2089a54011a025c08002c052f60000c17199800725c77b40006217618001202de6c007808054490032fc80480801279000cbc800401adb4007e080ac570004b080680b182000241e5708003a0804e3700653480f20751c00028,
  0x800fd9000f58805e08000f100f2f4800c222e1c00b4080025715123c80123ff3d80024080191b05aab080065f8a04004e028ff80038081e4c10000e8802208522cb00027c800201a75000ee0800a6f43398c80bc03dfcc000a1721b800980b9318001e0803277015d6c80240f73fc00524267b000020800abd00262c80882bbbac005a08114c5002388801e2bc64400380801f97008bfc8018080028d1d501c802a08213e300011880540803d33001490805e03fc0c00844ff77c037a0818ac700039880f4acb2d0032607185400180824bf500091c807811aafc001c2b4fac001402c50c008a0800ae725dff0807608000e50f70a4806608000f101a0b8800c8c44e00012295dc40026020b3000060802c170019e48022044a60008c068fa800781a0878001e80c1ac002e01b24000143e9528005e,
  0x82192f0014e480060443780022080e42300042c80780800d1f02be0c80500847f8f00007c803608011a102e718800c0326f000240801e89001888800c08022f7015410809408e182d00007882b43c3a0000b2030b4c002a080c491002d48801408028d903f82080a8041e100028080010d08003cb029b81003208023ad002404801e080065319096080f470b4c8004e080023b19d9f482060ecef000300807019018e30803c080e40b00021880460943bc0096084e563000240817672c49402b808013eb013f348070080df0100012c8008091295b000034802e069eb80024080017b0c87308068080a76f002e0081a4080388f009208800a0823a8f00036c805a858f30000e09312400820801fd30050d0802c01af48007605fb2c005c08240ad0000ec80e2026c70002039d69000660800b5d228cd4805827d38c00320329b001660802309010014846a0468b0001699609c0026,
  0x89a17500003880461839e4001e01b180001e080009d08000b501c80d004e0800a31199668808a0808da700459c8002092a0af000010805a08632fb00004c81723c9d380084d68e70018608059f3000c24828402921c009a379428012cd4d810007abebc44006c10000c74fc45c801c080b82d002544800201df48001e0d77040058080155f002d3c808c080283f00841c800408069b30002348006080009d08000f105ca31000876db600016080031d037e9c800815448c00de12fd18000a0811be1000384801808099490009cc80423c2ee000d408035810383488028080007108000a70420a9006ecc377c005808005170835a485520256680008281e280064080002908412080d46b3c48001208008bfab74448022777a5000080803127003040800a0bf13c003808091d90014fc801e0802345007e80802a0807303015d248036331fc0000a080098506e6ac801a0800dfd05cb488012,
  0x1004c8004e08005bf01abcc801616c2900080084eb000dc54e1a8004a0801655005bfc80106c2fac001a54157000287255e0003c03e358002408000bf73afa0828e080042d0e4c6c81ee0804639002408802a08071db0012348012080138b034870800408002ab3cf97880268681fc009608079010039d08004080007f124ba8809209fefc016c0802e7901589480140ccb2c004c0741e4002601bd60001008003a10104408074080314b000848800a08039af00047483360814b4b0002b8802a08105a1000aec800e0800c89045cc8806608006a10023b4805202d3d8004408047170009b080400801a2f00dbf08044262a3800be081395d00042c813408000ef01cafc814e036558008c080285d000f108018684be0008808009a902a870801a083517700008c802a4a19c800700801763000f18802c08273af0001f08028a8a80000c20801b3b121b0480ca0cadb80050,
  0x88599d000024802c080ad5d00b5c48034680f7c00380800751300304801c02aa2c0014081d9e90006c4800a0a7e200048083ff590000f0805a025fbc005a0612d800180803dcf001cf880060800bc3021624800c0806227003b7c80241d187c003e08001610133d0800a0800665070fbc801e080013d024180806e0800509066db480840801145432a34807e41a4a0004008022a302f460803008009d9004740801e0800e57009e34806e3548c8000a08004e112b8448030080903b000eac805a08008c34b1080800208000491060e480b8080486b009ffc8036088aa0078e263ec400d208014bd0301a080160800a810035dc8042080010111eef080120c9fe4001890d0d400060800b2300ac50802a080d523000474802c02e3b40006b524580012080035900f0ac807e23d2f8002e08069a3008ebc800e080108505ba8080280805f11000750803c080a3af009c78804e0f081c005c08036350030448006,
  0x2e11f401504ef18400160809a1b006f90800e0800fd10033bc8012b60650003408004d500d9388054080001d13a040805066c220001808008413e48f08042548764001002208c008a0843d80038579cb8001608001756b8d34800e8ac800005808002510536d080c8080b70d0002c08042080094d03a204809c10f67c012627540800d2a9d29403ee0800139080019100f76900180814da300046880ae09cfcc900000c800c08bd7c033e0800e4b02ea48801c073260000801d830002808a48000300839cb30001208050085aef9000080803608002877b7684801c051b1c00021f51780028338988000208002cf5cfb24804004fb9c002a0804c4b000ff0800c0491280080083064f0000c880700a99f80096d2bc7c012e25d650016208025970f181c81da851d9800e4019cd001da1073b4023a08002390086a88022,
  0x80302301015c807e09cdb8001e080b28b0002a480b21bfd68001408005510e45b0800608057d300290c8042080164f00b140809a080152b0bddd483a40806e9f001e14855804669c001608001b1072498802a09338530000248032414590005a12fed40028061884001e08001c109f09080020241cc000a02e1e8003c080075540a7608008026950005a0800c6d14cbc4804c08001852d7ca4801e080032b0083e880180856f290001c8803e876de40010080224f00f1a4804e0802c93001e60808c53756800360224b40148080063d16cb3c80021a02d8000a13638c0002080094300941080a60800ab50d8dec806c12d4c400748c0d74007601def800141927f0003a0802f0b00954c800c06b574010408168bb00016480d017e8b400f008280c02c4080b11d00135c80203d33e4005216917000560807a7d01874c807c01a75400c8,
  0x53c9401020800cb9471540804808002f900777080740800617d51588802a07cdec00c408411cd00006c85ca081a50f00142881b205f9a4007808000b50184cc8024471b5c0016079c500006049c2c002a094890005a0802e3900210c807208ffc5f0000188038068fd8004e080004908000c7080e55001601b120000e1195fc003052b404002809ffce500000c80ce08004450062a88066080049302704c8036086b4000400803d6f0162c08050035ea0004c10b348004e03de0c007408007d303730482e608003d1218ec881ec0800ef92303a0803e08154090000bc8024af751c009008058ab00034480be0800c2f007200802608088fd00e57c801c278814009e053ec001500eeba0001208009f703dae4802e08002831b1e60801e0a1a16300000c80360633d8001e0800ffb006f2480de0d7580001e0812ae700050480ba08001190c0f3080960806647010be48008,
  0x80002908001a5080c7100240807efb0030a880081b4d7801fe081e1490000ac82b80d9ad4000a1f7f280018057e2800260800e8f011ddc801e1032e0000a6afaf4003c08003b9023a3c806e52f0580046080020910bd8c802cc43814001c080150515746480060e6e5000683e48000016cfaa640012080acbd00015080060800b5d003ccc811c080d951004bf4801e080ced70002f0803a0ca83c00c208062ff0027588604080c1330007b08008303aa00016843714001a080242900154080280800593013dd080ea2769fc004208178f10007f8809e080317300052c804208b1817000068803a34f8fc00423cf060003808023c5001030801e14aa5400123a3c30007801f3a0008a0802b5503190c8058b57cac002c080ac270089fc8046098fe800084f9c78000c02dc7000343720780078cb5ba80050080473500b938800a,
  0x16e8700060032fd002580800a63208f20839e0827c650007ac80220c426000147c90180064c6ba3000360805d5b0011dc8074084d42500014c809a0bcce8001a029f8c004844d2fc00280802cdb06d7f4807a08072250079a081020833a5700026c80a208047fb0008f880960879e950000ac804e42b53000160290c400300235140062080078b00f800802208062fb00489c80a808021c1069dd4806649d1600204303b8803846f9390009808260ad000460803696a6e40064047b74001e0398d00036024f9c010e080b01b00bcb880ec0a2a90004e0801c8d00395c803408193b50002dc801a080009701ba58800a08001cd75dcbc806e88c598009a08018e5000f54804a08008cb051e2080720801b2f0172c4801e0800083080011512f28100300800259033c20812408178490000d8808cc49240019008002e7cb112080b60826081000314800a080076106f6608018,
  0x8000e35abdfc855208000e3a773308032080033d00dbec801811fc54000a1319580012048174001a08026c303f49080841d094800180803469000bf880180538480034082b1890003c080aa044bc400340801b590124ec80f808611400dc98880c01c402755c000614a248003c080794b005450800402c598000c0aa7f0000808026b3000ce0800608049df0003f480520800edb3745b081160887eed00001c802a3c0730006402f508001e08003550044348440080063d2037dc8090080564d000db4801c0804645001a0480aa50cbc000160815f7f00063c800c08004550afa4c80ae034ce0000e01d464000c0816e73000b14809c080ca39000b5480360801d6913e848801c08002ab937d70800c061fc80014109f30001c04bbe80044080056500c850802808011c5003840801e08031450017ac80080866cad00002c8054080490d0026ec8076239a600048,
  0x801af31cec2481b2080004306d7c08186080c9df0005e4804608bb745000018806803abc800f4082044d000b708038256a80000a06cd8c000c080159702e89c802c09e47400ee08069290076e0800820000075881d081240fdf08003c08011e70086d080d40822937000808813c0800a93072c908080030b30000a197fc4015008004090d7d24828408030bf000e0c8004081a25b00063c802634d5a00022080007f01e6e48086080307d000a30805a0803e090013fc80463f7bf0000c080079f0037c8805008006a1002468803c0801c190573a0803a08015170078fc80720801ad50068b8805c08697bb0000b084682e9d80006a080d4dd0054fc8006080092f012960801208041f301989c8002080e951003358802808003df010308806c08046a902649080140abb380030c0c5d800f46d0fe0003c0800fe9035718800608000890ad19c802a031d8800080800757020be88036080c4cf00245c80d808020c3007b348094,
  0x8447350001ec801291bfa80008d15df8003a0599f400b62f0af80004080e83d003270803c7d69b800381d8d780192080008b080011509a2950190081326500017480aa08085e1000250820a1e6164001e08023e3003c80824003d40001bc0800c410040a880423b11540058cc5d540024094884006808033cb0091c480340801a6b003c3c800e13a1b8002e9ef73c002a46c0c800e4080003d08001fd3609c1000c0801709018ca880240807fc90004e0802ab8cd4c003002343c00380522140004041e2c00325f435000b808006a10143a0805a0818fad000114839e03e0f0011e081242d00026481200b3ebc000608001a3140b088002084749d00008c800a080002f08000670ce311002c273d1800300597080006084f5c003c08029a701a17c802aa6e6400046080003b4ebb14814024854c008ac25a200172087d935000024800c,
  0x803e33002f64801a0800df304cbe0807e08001f70c8384800408000970a533c80f8080017f00a90c802808001af02f25c803c35ef8c008c0813dc500011c813c080b2f900042c806e0802ee705ba98806465d3f000140e6ea8004205929400a6080147101ed988014083d98100005080b8080119b002a60805a12270c002c080064105cb04818a080079d165240800c0613f8001e045c6c001a0804f2502ca38802a0801253093b448046080071f0022c8802a191eec008075856c004e042ba800cc09b9425000010808808027b9001a40801e080009502dec484c40e3224001eca1fc00028080004f0a4970800e0a7aac009a080118d00d92081443cadb80014080046906355080ba2c27a4016c035cf40198080008b06a73480080800e9b014cb4803674a5a800122e1d64001c27dc5c001416b2bc00400858b4f0002f480660909d3f00001880180fed480006,
  0x211e000200800dd30184a08024080006d6c3bf8803606d9dc001e720e5000360802e39000ac4804c4e509404f20801f75002328805c08009050273108006073124002a0801f8501699080120804b250014e4801e14e4f000040803d1b000d688020137cc800122c8924009c08211b7000b5c8016080046908005e7007801003e08203cf0001b4806c080ae4900123480a00800107080010f097fa500de080224f00d410800c08003d10666a8800e1a38ac000cb26a240094098616100000c805c080081500e86c803a08053ff0299d0800c080010d0b85d8800e08aed40018023e94000608742bd00002080ee392874005c0800b6f081374801868d97400361d89100084033ae8000427972000ba723f84030c03e8740026080a3ff005308803a7331c402fc080109d008114827a08096a1001038804a080049d03982c806c0fde1c003a085b5490000d8802008009a9308608803a,
  0x20a918002008072550020d880460801d7d051da48024082dd8b0004148024028f2c001a3a9dc800160802a01002f4c8002080280707a0d8801c0800ce500a1a081dc08003cb073238804008002e701bc4880800801c3d01592882740800239080026b051601003e0583f400665be14802e208157c7001e64800a080346300492080126701dc00d8024e7c0044080031d00c77c8154b37b04002ab280a800420353040030052164002c08002c508004a300640d002a075c98001e08016750017a480540d38bc038808c95b1000054806c08037a3001c5c80120808ecf00f768803e0807ba9000adc800a1153c8003c1f4a00004403863800880800167838a28804a0809bcf00306480223c459000200800161375e908046080006d0672cc803630481800024f7a7c000c088a4270000ec80642ab0dc01141d9e2c033008008a505439c800608000e989fee080bcb39a580004,
  0x747dc0042078c10001808008bf00ae4080420b85040028080003d03cd8c801403c304005408105d90040fc80a202aa48003c08254930002608030083279d00008080a00800251080048b009e4102d608020c505e314806e93bfc800901e58d8002a03e3cc0064080189d022914800e080db6b0001608040399f60005a27507c0318082ec5b000084803c3a39a4026cc106040012064fb8000604a42c00409e2cd40014080bcf30006d480785f07340010029274005c080024b023294808a08005cb00a868804219d1a4003a08000710a350080260360ec0004080030515c66c80b003f6ec001c0bdd14003e051748005e080006d392e748014080310300089c80880263f400120800cf7012780809c0a81080014029de003420859ee70000348018025d5c003a081352f0001688036080277f000c84804e08081df000d50806c,
  0x8a9900056080107318756480ae0800a7b00753880d620ea6400da0aff780496080028708007610090e5010a02b6d800ee08109f700087c804a04e8c8003404f2f0002609f1cc000c0c96ec003c12425c001008054df000fb4807a08025b1001a0081661164e40020080017f2d1f84801c14913c001808022910006b480a40801c8b052b7c80040805df10253d4807408de74000603e0d8001008001251107d8802a08675f500006c80020445f0002e080008908000ad0466a50180145fa400a4080b11f000224801608078ad011d0081da0800ec30048548626080147103d30080340801079006f18801207f9bc002a080022d0574e080261169740006c24fc8001208001a300892480123da68000a001c5c0000808000fb9ee390804c3175f80014080035b0058308040249ab0001a0881e650000ec8018b13ecc002e085ef000920800be100c094800c,
  0x80258d0e1aac80362b913801c2655ed4052e080438d03f658805e7ed3ec012208080c90080c8804e0e8634002220e6680008080025100aec88010096c18002a0401dc002a080690b000720800c08002936a22b8809c080052707edb0800e0800b51002b54802408009f52c6b7c801606d2c00006100004303513c80060df8780012029dfc000c22ad3c008c080250100dbd48096080222b02d3688030087968006a69e364005608016c3000b08803c080110b014c50800608035650040c48084188e9404120811e870001c883b462e5900014b960f800820825c13000084801206a0e000980803c11000d30808a25d294003c08696bf00006480220800ad9025f20802c08009716c9ae8802a0800f17410ce48012080202d01f3d0800608020e30b4ea4806408001f701aa9c802c080f5990018d4800408000610c04bc80480806cf500045c804408009250e7124803a0478b00030,
  0x812ac0272140f38030c080846101166080589072f000560802a9d04a8248040080027708002f500a68d0044268ff4001e080a7ab001cc08052030d5c00f8085842700006480366941c00108081f3130016f0800406fc18000c08006850e8d7080180803cdf019c20800c08002c500502880360836bdd000144802c0229040126080005308003fd093da900a8125c78000408016db01632080360800517008d6c800c92d894002a0e4978001408007090093a081900800427369e40822401b69804da080082100db2c806c08231b5000424801608003552841c08012080b579000ce48018080049d0b67548012cfde18002a01c9740038080e363000adc800a08000d30ae510800c0d04b8000c080181303c9c080120800305394a34802a08001fd0076c88060d0d928003c0800fad060db08062c77924002a080268f0582c8801213138c000c081680d0002e4808e0efbe000d80800283028fb080e6,
  0x6959c400120810a2d000120809808005b3004c908036080f121002a04804c080015d051234800e186310002803300000180802d8900f6f0807401d07800600800305362518808e0a86a8300000c8062124af801bc08003f5025c70801c0452580012181e9c005c34207c00c408005a703ee1480189eddd40012c2e3e0006c080151114f7d8807e042e340026021a40001c6e0d4800540ac560011c2179b80024211fa0001204007c00160d095000da01bcdc01fc080013708004a902a1d500c80bb79c006c080a3b700c53c81420827a7300007880a2c06054015c05580c00f208000bf0800139125e1902880804d2f0002f8801c08094970019b0802c0800883024628803a08007b57ef66c806c0c76bc005a08006d90b1d38801a02ece400043ac74c003232522800040c75f000560216340024141d540040,
  0x327f78000e080019100f19c805a080a09d00107880060814e490001c4803a080127d22ec18804408004cd00f7d0801e08035510026d480460800071080036d077269002008039eb017888802a080637f00281c802208045af0029708018080094f2e3e0080a20bac3c0180400000384436480b60d5c50006c0f731800780c39e8000a080e1bf000abc859a042840005c08004b10243988006263374003a08006fb00b088804a082025700019481b004e92c003a08013810c70e0803008010e72790c08020027d00001c0f3048003c0800c83002670806201bd9c00ae0802b7b0099d0802e08000490537cc8092080408700049080062cea5c006465610c0012124458004808003b30660a880440822c2d0003a080ae054c34003a0803805012b10814a080621d01f6bc801402dc1c012002aadc036069a93c0016080116f013f6880ae0805b8700833480722c737801ca080046305e4d48028,
  0x80074b1723b4802a1949c00018080044f0a739080d208062650159c480360803577075a0082fe080062302eb3c80082cef4c016e79b4880306082188900061c80a608198eb0000c0804208a294003808013f916b6ec800a080026502a1988014080db91001450803c087a6f5000028801c43f860002411e938003c2fc8e000242a6228000e082187d0004ac803a080363b000738804208001cd080032904efcd40ba084c8ad00015080d808012af25ab2081e008116b90010e080fe08003d7017f2c82ee04449800400bccb8004a4f3c8400c6096b68014a0802875002a1c802808000c1018d4480a80810a030001ec800e2608e8002e0801741047a0c800e08038990156a080460800bf50047ac8056334d7800cc08070910016f08138081bc91000220808208014bd036ec480123377b800c00469f800f67e8a240134080007102814482509eb16401e20800b2954e500806431b4c80048,
  0x80235908473880a40800cf70295a080d0083192b000540801a0815af1001c7c802837329c00060801421026f108054162af8002404e24000f8102af001c0067e30009e0800a991b19048004080095900d794800608008dd32748080780800059080016f058d7141ce0ba84c01ca08001190225e0819c080376100c64880c8080205f00b7e880660804339000c2c809c0461fc00060305180040021d080006473ff400240805aa301d1b48020080f59500013c8016242d780078076e480018080076d0762a8800ec46fac000c08022a300070c80600801bd904e124813e080160f000cc8802808005fb282708829a1e222c00f0022ecc02d6d9186801ec080033b01e990804803c6c0002603a27c00100804fcf02172c8006a19238003604497c00a4080003b082cac802a08000e5080024b0e5cc1005a08025810016c4802208cda8015608010af0231cc8014141be40030,
  0x80298f00ce7c80980802e930060dc8010330b040018080ca0900252c802a4c3b30004a185fb4000c0804a7d0309bc802809540c002a080844100024080567f62d4003622cf4800420807dcb00e41c8040083396100018c80920805b0f011c0080040800a9903baa8801e12f324007a021e480076080676f00bde48042080033b00b4d8801808c4367000018803e080006d080038f04e8ed0010307a64009008043250041948158253da4002208015c5002ec8802aa95f0c00a8096354001e0801aff001128803c0800af100dc20800808000df3f0c5080401e1a700032432914004c08ca33d00003c81ec0ea24c0078081949f0021cc83140eb8d4010c080eb39004a64801a080038b0250d8802408005cb605bd080660445c400161c7c28002c1c024000404c65c0004408006ad01920880cc08000c508001af02806100ba08009e300f26c80120805461002ed8803c0406d00034,
  0x18000072194b0800602871c003608003fb064a88802c76f3600046a30e5400780800d8112b06480741524d4011e080003d080018d153d810054080166f0018a8805a080008908001c131638d001a126a10002a4a8afc00dc08003f5146f94819a494bf00012a7fb0c0046080008308000ef2a8a01008c080006b0bdcb8807c100e90002c080238309750880460800fa3013adc800c080003573f014805c0815fcb002a4c82c42b5304014a0800373024d60804e080019103ba44805e08004eb18c288802a0bef74001805973c001e08043e7025338804a08028df0007cc800c08119ed0000d4802e08005954ba5008068080007193011080e2ca0bfc0036080025106c00080320804b0d007564802e08001910182408030080031301aa608020080004f08001cd2ad0a101da032fec0040178e5400202ede3403ac03044402ee08063ef0035e880aa0801e2b03eecc8046080ba7f0003488018082774b0000d88012032a240030,
  0x573c8001c09a3b0007a0800ce500916480340802db500147c809c0801acf009744806807da7c00b40215cc043808c4f8500004c8006cac8c8002e0800c5b04791c80240800223056cac804e2aa338002a08028c100369c803e0d8f8800165681940024a21d7c003203034000820803f37004254801e402900003c23b7e800124b867c00de0800a75003a98801e08005170a29cc80300801bf70078cc8020080914f00409c80340aa4f5d00000c81dc03d81c019e080368b000430800a08019511dbdf480320807b17000448801281f40c003a080032900b6a080a44f9178006008020ff1082a88010080098f31156880540f837003fe0801bd1005384807808023bf0007e4801c080122b002d8480180846bcd00006c80aa080018d03254880160bb824004e08002651aa4e0805c0800bcf01a7b880301c0e98008208011c311591480c608007db0a7418800e08044db0077a48136,
  0x764bd402a07f0e24016e0800841427218802408a16bf000030804a081db15000d64801008056ad007b24800807e2b4000c08021dd006994806a0807a11000f00803208017b30237448012082ba6f0000e880184ae718002e20a0b4017c080083f034f6482a0442334003008018eb002534802a08000b3039d008022080e7d7000684801208d6d8000c0bb98000bc0814cc9000158802a0804f6d00b6ec80e401e4dc0034aadb1c002646eb48007008009fd0110e8809e087347d00004481027c512801f2080095f01630c8024a60354000a080004f0348a880065ac24c01200361ec00181ad1ec0024152394005a08366e900042082280805957000c3082782ef82001ce01b5a400362e1ab80004080186700d3b08012080039744da2c801401d36c0004080224b0098348050080679100ef1480100801c8100729c8048090bac003c078ccc0026,
  0x80008902eb40810808007bb03427082a69f025400b40800493009d6c801c18462c00aa0800de5003af080f40801a51034068801204f434021201c340002a1be674004e033e50000a1e774c0020083c629000074804e080f463001ea0815c2c86a800a60e81c400e4080005308002232614ed006c238d04017008020b9002f24801008ed8570000248054628cbc001808006d3003b34803e0801127134678801c08119a700201082e408009897a48f8800a01b2dc02a808007cf3ffe0c801206de2000220b613c006e0825c430001c080060824a5b0000dc809607cdf80012080b52d0007348034d66adc005c3655dc00d289a7a0003a0800b9b021714808a080636d0005b8801e080f79f001e6c80c808001f3080021d03a185002a8b9d68010c1c04a00098086c8390000508070080654d000330802402e27800e0080006d08003df0550e900060801915002d04800a080018d35cf88820a,
  0x800d4f005a8481b00a1a5404380497dc036608000e902eba8800e31e76c00764bbfa0009e6c7e4c0052080065301ae8080020800c6d61f5c4800a03cf18002c0803599000a10800c1fd498001e08009c701807480540806ff5012bcc80540800c610022e4804c08005cf00f2f480620800aab21c3d0800613b0d4002808010f3003414800210003770bac70801e0801d230d0994803c07329400c60a1d7000a60801bc5000bc4801a080024b1a4190803408019db0c5478800c0d065000500810127000590812c0802dc7000cc881cc08000add9ff20809e33bf2c004808411c030a14c400006c0896e801800ffd6800c6080014b01c47c803e0d5e6000c408000a308001153abfd9000c080cc19000180801a080470f000664800cb2d02c001c08009230215dc800607b09000ae9e6ba4001a033020000408000c103a338802001c7c8001e08a1263000064804e,
  0x800161033638806c08000ef03bf30830c04ed4802b80536f800e859d378010208007eb026bbc81880807be9000d0c8022080043f008e20808a0800815029d5480260878c0007c033dc8003808001d302dc58801e08056170245cc804608004d5002fd080020801d69028f7c806008c36c000603fec0001c1050a8000c2e5210004205fc94008a31f488003e08001df026f5c8004064a4c003c0801763171c9c80742586f40046080481d0016f8803cae1410001e0468fc005c0804807002cbc804203d9b8059a0800b6f02062c824c080b68700790480cc0802d1d0084d480121457900046080175d0cf45c801e0804735000d688002080135d0c3b9c8022aea3200018080021d08002f900f6f1002a08003a980f1848038080dd23000ba4801c02d2ac0032bdc9b0001e080048100d89480dc08472db0001748048108a7400960800137c75060802a0528cc0024,
  0x80033d004bf083cc08027b90016c88096417d4401c408733d30000448072081c0e1000080801e080586f0020b480d243b860002e934ecc000ec222c800281dd3d8002c184880003408005f34a24b8802c0800295080036d005841002808000350664b0806e080913d0018ac801e40fc2800bab0710c009608008ad005f98802e08005b333e7e4800808018070212d4802422adac000a0801069233d30801a08008ef0131b48036a84f7000040ab49800d40811a3d000320812053ac2002682f4b7002e8080007f04734082ac081023b00436880320801c811b584c804c0e082c003e0c7c90005201eb64002637b400000c0e81d800ac08000bf2031308014082a2c500005880240800481004a6080180aebb0001e2f6adc002e46ac58002c141d000022080051706384c8024080189b023d9c8044d9138c00460808ca7000f60800808004ff002cb08054,
  0x50805c0098080599900ba64806a0800eb70027a8807a08000c00c00c3fc2d000004807e0855525000088804c080321d000600800e0834b230002cc8036184ad8012c8712a005a009ab20022e0801ddb0084448004129324001808019b500432c80240800c950586a48012d0cce0000608004250197f4805c080016f080039704a68d001e22e7a0005208051b9003eac80620813951000578801c081cf2b000540803e0801979000974800a08008e100c990808a08000593f4bcc801408037450661b480a0d70394001e08014e7000c788054085cf2300015080060938ef300000c8018080d63100482480260825eb5000ed8800c01a170001c08008cb0e47c8801e08005cf01d22c803c08000df03d554808c0216ec000a582438008008014991ac848802a03ba4c001c080010f0154448002041348005e08015c100fb94802408022f7000654807a067730003a080594d001e3c800807405c007809679c01f6,
  0x5253800460800287009a5c800e3c62b000346191b800c605718c003e15db80012646ca0c00d605305800ba080738100024c81e0085ccf300006c81fe20bed8008c0804cf3003440823e0800e8f0035dc803c0804609005e2c80e4199164003e159308001c6d3cb0000805b6c000340802f4b0024188014080132d38f450801806bf00006c08041f9011d88801c0805a4d001770800e080260f004db48058082dfa300006c80de08001335654888014080a805000a40802408135f5000118800c08001fd018d608066080d69d000fac86640800f5b022f7481fe08012bf040dd0800c0804c93000378805c080025711ba80804e0807441001834801c02d30c0032080002b08004070a1ab9001808001f3080026504b599000613c5a4000c0390f4000a080078d0285608056056abc000c08005110b52d4805811481c0048080b10500576c802a1abe78002098952800ee0800ac114bf8c8030,
  0x8085ff002274809608026c30011d0807870c3800414163a88004a080468d00082c8018cf98bc002e081f69d0006788002029f2c001808eb47b00001c8004081e0d3000c54801e0801feb116c408054200f2800060801f49001494807e08001f3062eb080080800b930aed00802a083198500004c80060801c2b13786080d60baccc0056922868001e05b25c003651d3a00036080bc23009914800c90b29400280300fc000208006a3004c58801e0800a9701a23c800c0821523000e54805a08277cd000940800a08008ef0093b48086080017b0246a0805a4739b400540800f53051614800c3369dc00540800737d248148156080045d07a008807808033d3001b5881420350dc015208000bf33dc40824608011591340cc801608046d5004f0880420800a310077c480bc8bee8400d625a16000aa081a5790000bc801c081eff700021c8036080031d0948d88008023408001e101d740042,
  0x5c40f800ca0800c831780a4801208005950d51e080fc080062f007ff8803e08069b300281c802a0802e9308d3288030067418000c080a5c1000220800a030cfc007808d5d1b000054801405eebc00d24cc31003e8062d00008603e81c00343978e400080801c3d021554805408057ef003f44802a01af80001c08001af0169f8808c08017ff05371080c490d248002408540350000608044081068b000cb88058309a08036808000d308000e50112b9004e083c3b900017c807008025d90081e480023a6ac80040a1d0780018453ac8010a04fb5c00e819592402f60801e95001cb8807c0905a0002408e02c100004880200801a2310db78808e08003f501641c8002196da80006081e03b0013c480540814be10000ac8040081da4d0000cc80064380a8003005470800020f24ac003c4ada84003a01d838000803f0e8007608000430646148048,
  0x1b5750004208000670800101024e15008217af48001871b5480036084cb1900009c800c080040f015fcc802008001bb080074b00f945004208086a7013450808e0800265064f8c8066080016f0800329018d3900021fe38c00c401eec400540803637004b848030041a84000819f76c000a13a970002619f06c002a22727000124668ac009c0802911000634812a0800eef04b6c0803008007616f6c6080080501b0007c08006d3038028804203ae0c00363358c8008068e04805d601bcac007e03df4002c403eb1800dc0c7800000c08026cb0b8f388002080078d58480c801c0800713010eb4801801bbc40074076b4c002208001c1273cf08006080236b042edc800c0aa43c007a08001af012f38807c0444c0000c0802eb7000708800cd36e30002a02ef140018081773b0009cc807e080026b137b50805a0ff41401160800ce50c4e70818c,
  0x325540010080752500164480085dce6c00fc2313ec0070097f8c001e081a0e10000c0807808004bd107550806c0802a65045a38815861b5c80040a5385806ae08056f3000c8480240800097ce5e6c80445dd7ec003a0800065029388802c0c9250002e01e1a40054460d4c001207dd180020080ed4100122880067b9f940012080083f11f7088006cca3640042ac32f800ae41e88c005a01e008000a042a5c005a082492b000090801e02799c001a08001514c162080220801327002ed4801447d18400300801c0900325c806619b188002e05ba04006602e6e000ce313c6400820c0480020c02ba38026e08002ef27b1fc801408980750000448060080046909c91480b40808eb100ab2c80700800277262c8c800c03957c0060080c70700012c8096080017f08002e30522d9010e0d992c006650ce500020,
  0x36120002008000d303226081d41533b803dc080001d08000fb996601005a08040f900191480083178dc00044940dc0042080010d02a150800608003cb00ca8c80120824157000180809c0800883b09a18803208071d100f1e4813007788c0098080b69f000284805a080ea350031a08060089c60003a084cbbb00023480200f409c001e0800b7b313df080640815daf0003488014c1ac0000120804205001afc80040bbb54009c0804771004ecc800e0800fe941af80816608013f90065048078080008343e75c83861154f800a008000fb166428803814cd6800dc0c67b0029a0d69440032029a88001008ed28006208002930e6c84806608002410f7378805808040250024d8800208100e1004eac80540800737005d7c8060080276b00508c803408101bd00014480140803b2100a8948028080546b0045b4803208033f10176a8803008019c7008138801e0eeda4001e08011c51bbed08076089fdeb00009c80b0,
  0x8023290656d080025f8f64001c2a1ee4002c0818a4900025c8006080669b006130801c6b377800c80801ae3001088806a0800fd900114c800608053410073c88012080015b02b11c801a04dc9000180806da5014120805e0802fab006b7c805a08e02f10000308050080161b002f9080ee08010871beb44802c09992fd00001c80d8080183b00256c80e4080316d0008b4800a08006b900a590807a08027e30006f480120800a6f229148817809046801203e6148034a05dd9c00b808020ff01da6c812208000c108001070f8501000c02177800ee04682400060802e37006f0080120800581090174803c080e68100033c804208430970004e0801a0801e2b0d8f34805e080201b064fb080ec04ddb800460806c83000e94802c95960c002e084f2cb0001c8809c07f9e0008c0800ac118233880840650800120080df33000640800c078ad8004c081228d0034508050080089f44b75080a00800db70459f080206d943000e8,
  0x10000130800035447671003c024f08003c53ff00003c0fe648003a050814011a1bd260053a080325d00081c8060080259301263c801e508590000208051d30002bc801228472800060326e4001e0801093012e00802e08000a352e0cc80020837e001cc01c69800620db9d40012080003d071060807ec9897400284118640044245aec00a608000a31abe00804a08541670000a4815a0800527016ed8801e48d614003208988db00005880a001d0e800240802acd0ac29080740800067035408801c49911000661a14a40044bfb36c00781c3834007e4ce3b0001e08001f30800281007e4d04f093fccc00320660b000168f77bc00080800d13001fe480ca15306000860805a9500380c8004080614b011f7c802a082cecd0000788078080244d00c46880260803f7d00f6c48006080663b0119f08010082f12b000690800c08000970e7fd880e4,
  0x81a4e300021c80200e1bb4001e13c988008408594cd00020080180800a3d0082d080101424700134080048b04e75880940800c9d1251608020080e6001780800043080008b04cbf1000c9f03a8001208000df01620c800608002d756602881ac0814545000770806c080b75500714880780b4de802e2031bec02dc0800083080033d03e24d002a0805ad3000e98804e054ac40058665f64001a08037610013e880106b19a8003610bcfc00425a2418001e08004ff149b14805c050edc000a08014750bdea0802a08107ab000a7480860cadc000223bc244000c080151714400c806c080044937a55c80120800277009a38801808006fb19a8f8805a19b8ac000e08922a300009880fa0800be100897c816e340908011c278f200040061f20000206b494003a0819f15000d68814c08017cb006dd080120803f3d003a64800a08007db4fc09880383f81b8000c0220100090,
  0x80fd670027b8802e08001d31d2854805c0800cbb11a274803c04ef3400de67f69000105e1f1000b60807aed000ba48220179eec0012084d2f9000060807a08000973617cc8088080001d08001df0b9ab502e8080293f001944816e083d5fb0000f0812e6e723c006a1dbd40005a0e02740050092e54002208000bf03646880140e4b80002408063050003c880467f6a4c00020809ac3000578807008054eb0005e8807a0bc404000408000e3080011504926d000203ae5800549a35a000120532cc00c4080fadf00123c80200287e4024ca8f6f40006080257302185080a6021f0c0180263844000e0a69a770000088168080ca07001fe88016430bfc00140573dc001c0800dc90017948056080273500aa2081ae080003508000490836f50080022c84003a08161210000f0801846896000902e17000078080ab11001c50801e08005f3004e6c8218c22f640010,
  0x80045d02585c80460818cc500256882fa3fba8400080c9cdc0012080015b07706080166e388c01f2080fc370000f0818601ffa4000828e904002a080977f009a60800c0bad28003c088afa1000070801e1bb1d4011a05d6e0006a08141550003fc828a081e6d90002f8807c081ac290003008008b1cc70000608314b3000584801008003c71c9524802c02d7f400660802605001220807608418c70000e4801a080008913eb80806008014bd150040807608018c7012bf48018080679100024c803e080060d0b5418800a55eedc003612af6801a4080364d004c2081f40800a93003338808e08000e308000e5021265002a080d5770045a881b80cd7d8039004349800226c774c003c080002f1c8eac80600882207000054801e0803d2d0033c080380804c730034d0801c0801d4b0487c88002080d70b0004c48034080021d0f1074800c0801a4d0e2764804408003970a379c8016122ca000060800d4f07ce0c803e,
  0x467e5c002c08043c701762c8006080019901587880180800b1b00f0e8802401bc20007e0802a2f00242c804e0829341000088805441b1e000300229c000ea10d194002e08002093491d08018080027701d8e081220763e4003c0800a7f99b644805a070430001c08001a3252fa88062117ed4000c0803e230020a4807608005150095108002069a7c001c085007500012c801408002ef2397f4814a08010f3467648836408001f708001fd08c0d1000e36aa8c002409e08c00229867d802f60805d4700116c8040aebe440044080546100372480760800ab5009678805c080458f02a590801e1f3fcc0042310ed0003c1da66800d808006df042ef8800a08005517c94dc8018026484000608002a1206028802c6826a0002a02761400ca0801b311320d8806008049690005b8810e0801f6700116480561abe5000dc01d658010e0802335013a1c801a08784e1000118802a,
  0x91a500010e08003b309f86c809a03d2f000ba080006d11718c81920807267008418800c471f00006e0802f8300247480b80800241008a24802003c71c001608001df062d48801408c420000c9e94c8003c08055d902ce3080ae3860ec00ae080f2ff001d6883581e48d800420801fbb012d14804208000531c56608002080020b13a75c810217f31803424b8734003a08010a501d2208008080032900fcd0800a080501d0210fc80ae0804f3f000f6080720a8984001e08006bb024a80802a0282e400320800455006838803008005572da22880460950dc004a022148000a0805b9700291c800802d62c00f00249dc002a0804f850078d0805a169394004e0805b4b00b86080720761e400a008024f50efa3c80742dac6c02140d25ac002a080013d021d0881b602c1cc00a8080321d07326c826408016931a991c810e08002cf052e48800208003351dc30c80dc,
  0xd5b7000120813d8100021c8066082b7cf000180802a92264401220801a0300720880f4d34400019a08033d30014ec81081a5b740060493c040022245a780048306fa80024144060003608165f7002a248054080047f02bcbc805413f38c006208003f50d1ce080ae0801ea10556b481e604f178000408001df02edd08042080229d000834800c08009a909d5cc80300812b81001b6c81b803b0ec02100873b6100009483300484c4003a419e50000c1667880078033828001810000290f7b1880360804193001d1c801208006170074b8800c0800d0f0040508098028e400004080029509a0688038082961500063880460345cc001e080041b1ae080800e080269f0286648006273b38005e0c33cc000e080010100f08082bc080ec690008b880a20800ef90be2b480e00800059209abc80103fffb40008602c9c003c0800089080015d0475c5001c0800aed2d74f48212,
  0x17f020008a0800925002b24807e08000c70d6730802208024dd00273c800e040b1007ce0631b4005a0800223053020800408004810053888012064a94003e7c10a8002e080006708000b305b465000c08e2f0d0000548002080375d000d40809408075bb0032e8804808006c500ec88803c08e064500003080380451a00016386d84002408028810e1bdc80144dfb7c0016024d38006e08075a70005b4800c080864100a1fc802a053270003c44b208003a08940c012e46c74800a65b75d400f20800a7b003d2880340f3510005a05a89400601a3d6c0264081fe4030e0801a93000b78815001d5d8000a0800443027c548014080f06700015480223f8e98000807abd8000608468dd0002b4800a08031c7000f188014046220005e08063c100518480380803605000a94837e08003e501ba88800c0800b5d01c0a0801c0800e951f7148801a08052b10016b48022,
  0x800419169054812a059f40019e080157d05645481701e8764001809c7e400040197dc00020383d8001604c7dc003e0c82400018609e30006a080134904b894806e0800463003fa0802203c42c0018570054003808001eb00895480cc083a8190001dc803a08018d10a2b70853c0ee1d8002204896c037e082141f000b5880c208006fb0653148046080032b044208803c08007730127b0800c080080f20f988802c08f8dcb00004080c408001bb080030503d009001a0804d9b02cbb4801e080217d104258800cb72cf0000a1de2fc000c02c79c00420800067088e00802622510c00040870d170001bc8062081a91b0011a8800c0800e7d3cf6b08028059b80000808002e7004d30804e080f865005cd480220882009000030800806d880001c4b53b80006080089b060834800e0800f4d003b2080c0,
]

theorem S0 : RSFrame.seg 52065193000000 52065193997774 0x410400000110500114000114100000414410014410104104000000110004010004104000505045000004551400450404450510005151040051450510514400010540110054014510411414510410115540101411014044540451440010055451515511011450500445455051541150515411454515400401050410510451400500040555411455454401555550551155555555550515555455455555555555555555555555555454555555555555554515551514555555555555555555555555451555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065192991808 0x0 D0 7542 = true := by decide +kernel

theorem F : RSFrame.finOK 52065193000000 52065194000000 52065193997774 0x410400000110500114000114100000414410014410104104000000110004010004104000505045000004551400450404450510005151040051450510514400010540110054014510411414510410115540101411014044540451440010055451515511011450500445455051541150515411454515400401050410510451400500040555411455454401555550551155555555550515555455455555555555555555555555555454555555555555554515551514555555555555555555555555451555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065193 * 1000000 ≤ n → n < 52065194 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065193000000 52065192991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065193 <= b) (hhi : b < 52065194) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065193 52065194 RSData.cov b hb hlo hhi
