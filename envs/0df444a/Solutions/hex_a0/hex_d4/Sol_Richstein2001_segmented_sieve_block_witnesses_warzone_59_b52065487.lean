-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065487
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:33.572698+00:00
-- url     : https://prove2.me/submissions/158a1e57-1761-42da-8942-c1c08a16b9dc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065487. Every even n in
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
  0x51c94c00065c1160004e054f7c0060080336700f23c8006093985b000028803c0801e6d0c5f80803a080fc43000f0c802c080545302d87480c430f24c00500800f67005d148006086ecf5000080804c0800083027ee880120801273002b8c801804ccbc0014080240b0eb82c836c08e6b4016c0801b47007bcc801a102ba800043b9880000610edbc00960e25a800de2554a40084cb4b64006208584000404ad54000540801e4f00d158823008658e1000038801009cae0f000018800e080033533bc0c8082080040f225d688036b06de4003e080038b01c0f080780800a9301352080100802f27004b0080140817407002c388028023d48002002e868007602cde4005c03c92c00b40800607454154802a084537f00005880584d9d180032080103f029884801e0801565000cc8803c04bd60004e08049b500033480400824e8100006c800e08013070083d89638,
  0x1a74f800b4503d9000d20b232c008a0742680098080114700f3e880700802d43000f1880500802135034d38800a0eac9c007a9916c0006008006df273d0080721f33dc006408030d1020d248054db80c40050081827b00016c85c854681c0066080003d08001f3246d51000c0808231003fd8802a8f67e4001e553ba80060080013712a18880020804a1d007e1c806c080061f180bb481e0080062f0aa3fc80fa5739d8003e08123cb0001e4801e16330000065e0da4000c04c57c00220bc088002c46b940001e096d3c000c071b9c00180800095080032904e245010c08154d9000e3480480800e5d033a74804e08004d5003ca880b40803d6f00e490811a02bb0c03a8967a1c00180801763013be480b0080017f00aa14800c0814fad0002748006083ea4d0002c88018080d77b0013e8801005f95800960a9546500000c8006080055100beb081320802821016b8482c0,
  0x61174005208682000e03238a0005408020c502ba1880640800061080016124db9101ca1e44fc00a8046774006416671c00320819c37000c208022080013d0800599010a95001208032090007f8806e083e0590002bc832208031f70004f881565bef54000608000ef08001af0b2b610012025be400681f0664002e0806fd70009908018025b60001e08039250016a480262de67800c0080085101b4488186082b30700057481de0800305131550801408016750020a88048364b9800100804a3900094880420800167026e5c802c080017b067b1c803c080fff100018480060803611047c78804c08058a3000b40806c081f48003c08b01b5000030802408003733cef28802c1bbf9000060ab6f4009a021e70024e10e23c04b00801231002a14800c0800dab001acc80343ca0bc0050080019905aa84803408007eb0513cc80180248f4001401b49c002208008db025a1080560802c770221fc8016,
  0x3bba4005608018d103e60880063438bc0028080317f00309c803c08025d9016bcc80080800595b5e454800c08007cf02b1e48010080009d08002a50349a5000c0803f3b00714c803c22e65400a8b7bde400480850d130000cc8024075dd4001e387498008c44b46000520bdf240008029c440052986d18000c080b27b00129080b408001a50f14b8804868c4d8004e05a44400120800469004b78802c08002f90070a08054080d01f0015f884aa0801a93058ed48124080061f085ac481d02d1ce400e8080058108cc9480300953dc004a0675b80166080080f251a0c806e0800071568e70800c41be68003a0f38f400020800c890082c080281a47b00044080032b03054880045a37e00036080288105d7bc8054080092b097bb4803c323f4c005a0808ba9000f60803c0b88480140087d909000038801217758c00521000013244860801e085d4c0050,
  0x58a83c00540ca7b7d000004802808170ab0000e480fe080e23d0064c0807e0800529041ecc80160fee98006e02b21400a208085d3000bf880120802d3b003a34802208044f90024f0806c0cba780078045dc8007408090af000da0878402b3380020043048002e08037f3001cd480120801da50183d8803c0800f070047a0802c08004cd1165d88030100e28008408001c115c0e0810604e4740030080245f00d62c8042080f7810006f0800c080bc23003e58809808018f51f73d8800c080215f0399708030080132d004f7080100804ab100cb108068080094f0049408058080013748021080300800ffb078c9080840ff8e800cc1c7bb00036080076d0069e4805a0801a870054f080540807c7300e2c880260f2594008a080c5c3000908800c08464c3000050802a0802c5900056c803408005030088ec80c6080109100b08880e61f08dc04ae080048114a96080440eeda8005408370670007f081fe08025070505ac80a0,
  0x8001cd08002dd00fbad003012d104003c08006650070d4803c08322a50000fc8006032a18003e133f6c002a0574780006080220f06777480162607f0000e14fc54005878ba3c00261fa88800160287c4000808112ed0003d4800c08065ad0040ac802a6a49500064080153d0013088006021e1c003e08032c9000980801c08002830063d8807202412c00740b00cc00280800067027984805c08188c5000d7c807008006fb00e184815e08013d902b7a882e001d088008042e878000a080576d0020ac80320800cfb77de60803408003cb46e0d8802608020a105dfdc80404e806400620807a7d00309880a0080050b06ed4881d001b838002208055b701035c80a408a8a6900004c80d0088208d00012c8210080040f08700c8068a07084001c09126c002a080022d00fa2080080800e35039490800c0813c250017c8803006b828003611f024003a08023a711ac188002,
  0x8130af0000e48006a97eb00038080ac9d000a60805a78566c00b20800095022548800c060690003c0868f69000048801e0a9c12f00000c801e080010f08004cf030241003601e9b400500801faf075df48004055b84001e8b46d0000807e0e000340800305957b28803ca666800002083910f0001e48166069b10006608054eb003c0c82120807b710002c080a85a10300406080048b003ce4812e0800b5d013438800a13e4a400266e2bc800340e3dc00044446338000a03cbac0030080061f015b1c8012080444b014220801a08091f3011354802803885c0036080022300a95080b41ac0b80054047be000380800257080035501e651004c086ef530000d8802c08000a705eac0806608051b9010dec800a080078b00b5e0800e08011c5002b3c802808008ad0042248050366b6c00420800373014f50838806dd4003b60c149a9000004807810cf6c00780802e1f0007dc8280,
  0xf1938004a0800abd0ba08c84840a9af7f00000c809008001c1014484800e02266000960203e40094090483d00003c800e0a2881d0000108030089ff7d0000d0802e063e4c0090080094d0cbd0c814c08003a900509c801c5ebabc00260801f990843c88004ae6750000e88e8e4001e0b5c88003c12cfe0004c0800083054b58801e0896a9f000054800e01eb50002208011fb004f5c80ba01b258001e08006f7002c7c8020080280300aab480280801871044cdc802008062a500037480249224cc011808049d30073a4805a0809f9100018080d2080d7110001bc800c08020e70026ac80200426a400d2080060707aa2082e05399a0063808001994fce508016080570500138c802a0823aad000b7080240833de50007f8805a51b36400360800eb90138188008303c5800820800cb500636c803808077b900561480720810d110007a0800a08f4f2b00002480566693a0000c080063d0065188016,
  0x3ced400fc22d65c021c06b1d4017496493c00280803b59014454802480a38400cc0876bbb00002480440803899004754800a08012b5003228802601b6c400880802abb000e34801e086421d000150801409e2a19000008802408003590094c0802a082af59000674801cc8c0940152080a18700187080041b0078003cb89290005c22f29801bc0d5e2000f41523e801920947dbd00000c803c08004190078848092080118d3a3b5880220800be10450e481320c0d5002887d3a00008408b7143000078801456b5d0001c39acc8000208001cf08004550100f5003605627800060813d47000334801c08003730042848018080118106cef4803c0806c6500c414809c0821d4300015c808c080122b00ffbc801e081123f0042108070080006108000e9583591001409003730000288034080015b01d6408044080068314e588801e21f8cc00fc0802e7f00a7b4809c080012506b6ec805a06f0580010,
  0x29604002408003472f55b4800603ad400062ac0ec40004080514700bdcc80600800acf00206480020870a5100005081ba081d85700024c82067b9a3001f6087b9b300002480740802e0d0005bc8004044b5c00140a3e8c003c0800edb08200c801001a88c003207e0d000100800443009450803c048a68001e37bc240042c84fd80018080049d00ce5880065580fc001e0803445019320803c08010210028c88014217dc00004100002512d1b88054080023b3046b0800601f764008c0806dcd000434805803881401980800371009dbc80aa600068005e105e0400780800df318c69c80bc08115e70000ec80ba0800e951807a0800408014b102ddc8803202318c001c081c27f0013ec801e242ac00248159650011815528000120802665004aac8044080004304e41c805405bcb4001c3f1dac001408062ff00023c805808006fb18522c80f8,
  0x80963b001e348076080b70d000e28803c080191b19629080022d5074001092cd5400140dcfb40148080be25004df4803608094b5001d58800c0804f25002370801a1a3dbc00481b208c0114080062301c68482162c08e8007e08002ab0086e4827c08227b9000094808808000bf6a467c805a08001f75982608068022490006418c7f800ea0817f5f00284483200197fc004632c1780014080002508003a927d181000a166d3400060800e27140d608012058cbc002008059f3025c84801224b998000a01d0f4003019c6d4000e04fc48007e0e441c001208297cd000058820e08001cd024774803008000bf02ab1c808408007cf03d9a480380801087022a2480280387fc01942d40840082d5a4b80036080015108001f7011e75000608020890588c080bc0409a80048243cf8001202978c01560801337021808813e8b64a401b03f17ec007c,
  0xbc8864006699c3a000060802b69016c2480160802593000b28800608032ad03657c80241a69ac000e0800301046b98803c0801a1700cd408040026040003c08012790a6a8882d608f8189000054802a06d4e800b408002b300d7a0803208005cb00c2ec803c0d2e74005e0fda28020c50603002500d863000865e6a440096477fc80004080108700e4f08068b76e80004206dae400040800e5900129c803244f7d0002e11f7fc002a080072702b7a0806881dff0001208030df0321ec804c0fafbc000c080157f005d84800e080026500fce0802e08003e50d481481020800959002c4080b608000ef03ea1c8250080010f27288c80985ea65400100801a11068e5c80c6080002f066498801a0800aaba44e3c80ea080246b001150840808002bda30840801c34cea800240803f8b0024c08018080013d080025102d8d1000608007452acc84809e0837547000098800c08122d1000710801e,
  0x8001cf0134b0805a080017506c5bc804811b514006c03b5b4001e08013870031e880dccd7340002063cd0000240800281005bb88018080044308e898807c124a7000600ff81000380801a87185060801e0a0a8c001c08000a722445480840804f490383c4802c08a7fc00a008293c300009c80507cb7c400b22b46b806c85c2af80034049c5000bc08968410000f8800c080cbff000140804008001c1185ac0802408006850055c880723c40d40014059aa400061d1be0004024d32000240801ec500e8f88018080563f004cf88074350c0000180807d1b002270804e2e2e8c0030080016705574480580800593043734801a0806ff5000dd081020804339000bbc810c080006b080082702d7bd00321800005d8509080d0065bb001fa080019104988c82260992d00050070e70002810206000722d8fdc013a03dd78010002a768000e,
  0x800a8b0cb8f0804e027cac000a08003730194a0802004db6000180acd900150257a70004e0a8f4c003407cbfc009616c2600024080049d70ab98803045bda8003e0800dfd11f74c81082a4dfc000a0820d4700013880300800337d41678803c080033b020f40801a08009c758ac0c81320ad5a8023e08031ed028a34807e08601cd0000308050091d60100001080d6028044026c0311e400220800665002598806209d68bd000014803a08128d50003f080840800371004998802a1aa99c004e027fd800141c9fd0003009d38450000108006080111503df1c801808e894000c080065500602c8076c71a3000060801ab9017e14800808011ab00347c8060388b4c0034080158f09dddc810e08005a7003ed084f80e11800282080033b080048b0143950012031728002408044a1012090800e027364006c08010bb00125c801c08137350027fc803809917c0012,
  0x8014210018848026121f0000660e17340072080025fa666908144080158f1120288168080ed110001d8809c384d40012c5feb98000402cca0003e08139b500052c804c08009a90776dc80e609998002580800e2700479081a2080014b03204c8038d5550400100806b5700146480320232a80040037ba800600421f800a201e8c400849a20fc001e04b81000065c8d3400f05f91b402fc2e087c00064a0560003610ff6c005e1145e80014240c5000366a081c000a0871db500009080bc08030cb007aa8805208015bb0e5c5c804802199c005408099bf00168c800c02001c000810f1d40022080566b00057080320800a570033648106080147104b4e0807e142b0c01b80326cc02c80240fc0122080059900ac6081b60814afb000154801808012fd020ce480040800095080022d050acd002a0800b65b835a8802c,
  0x81873900028c802a1e9f68031008003fb0800653006ac900860dea84008e060240030208007b501d864803a2332080020080276d0155f8806c2bd2300094080019900b38880a20803ebf0006fc807e5ba328005408002a52bc7a080080271f0001c08054910009188006080cde500015c8014061c7c0012080035501bc808030082e7c30000a08066024d94000a3720c0033608051df008f1c81863e58a800d8091758000808006fd534b1880ae0ccd54000c3c457c001c4e9fb400aa0804fff0275188006080e71f005fd4800c019d0c010c22c6ec004a0801b2509da188024566290004296926c000a0800755001e188008080c0f10001e8801204c41400ac08005ab096054810444978c00c60618c8017e68340c03180801f5100284480540801d4b000b9480fe090798100003880100800a570073f8802408010f1004200801808913a90000308042,
  0xd3778000608003c70137bc801e0808365000850800c08020ed004588801c0617a0009293639400760806fcd00039080020d5acc004c08018c1048f6c80320811ccb0016d0803618b36c00402ae10c002a0802db509303080180807673008b208056080291100080c80660536f8003008001a300f5c8805a08008a50055b4802a0ffec000242ccd58004c9860a0000e6dc4740024037f34002e0801741002b20809608706090000b48062098db8f000010801e817b1400549ddb1c002a080011508001d300f539005e15b64c02280800047098cc480b41348a401b20395e000e40a78b8001c082bce5000960822a163874002e029e50001205fb74001a080189b0029988072080186700195480540801aab1c4f748066020a40005e0803d1f00feac80420809fe500060080540802e25008c8880360444540012080010d08001a5016e19008c080043f02bd90802a,
  0xd5b4c03ba87b5b0036c08001150295688062bf8f04002445791c005408029e900a6ac8054081cac000a080064100d33880120800c073c06cc804a258070006a0201fc001408030fd02a29c80046f795c00620800293017488801e0800737004124802e08018130092d0803c08031ff03529881809191b8002008021f502cc78800608000ef0c0a94803a080081500295880380801499012b78815c0ee2d001e009729190000108046080044f465414817a0803001082f5083980951a0004810c0d00066312f1c005e189618000c08112990004b0801410f798004e08010392aca7c800c208e4c000a052bc00018181dd0010408100c10001788012097e06d00001c8136088171b000108801275858c00900451a4003208062dd01e110800a08023c901bd44805a0803a510367f8809621b2ec015e905c20016608034910057fc860001fdf4000e,
  0x800277007490814a01fe8c0262080001310c728803c0800dfd01590083741aa9080006264364008e08008210e421080060802bfd0065dc803c080a3e5000234803e6a06d000527fdacc00260800191ad5700805e0d308c001208005b30f52e0802008058b5001b2080888461b0005a08000c501caac80b608539470000b080240e48a8003c0833a2d000070800a080f24100066c8018080134f00287480380800949009cc480a6048510044c080026900ca78847408020c50c63d08114080006108003b90676d9003ad39a04000e177548003a166d04000c0806745023ae48024080032b01d76c802a3615f0002a08004d50ca80c80380707a40064c8a4d4001e34a2c8000e03b854003ad92fd8000e08065c500415c800a080006522cb78801a2bb164002a94d980000a7b06b4005c080035f01c01c80d208174890003108058421fe000480800151c6321081e6,
  0x800e2700daac804408059e30002748028081cdc50000fc808c0813435003f1c802a05dfe8002801e618001e0a530c00bc05fc0c01420800455498f90800c682488002608003f101e1cc80180801da7001c64809a08010510220c880d228df4c006608009ad062a48813e151f74032c04054c01de0874bbb000108808c0a550230000108054080d7150004488058080074b039be8800e04fa5c0064c0d50c00142a013c004c080086901889480b405f424001413bf14008a1fb9b0001e020ffc0034048d14004a9fc2d8002e11b32c000203a5c80010080013d0146288084080025103cff0800e06b2fc004e080b37700360880ca080efc500672c80260808f1d005428803a04c4dc00ea0800dc7023d9080bc29ff78002405d3700066809774004e02c278004c080074505bc50800808001f308004ff018b2100300801d41025e408078,
  0x810b8300042080200801e25005320801c08009e3a3c878800c0d6290003e067ec400b208007133237f083980800469006e008082a2501c00b423d35400c617f5f800c82604e8002abd6d340096080122b001fb880040807c8b000810806804102000720db73c001e08004bd00770080d2080281b060df4803420ad4400a8085805d00006c8042281820006e6d800400cc0800ffb01934c804856c8940028028c2c001e01d490000e08001f7080041b00e78d0018080048b43d374802408d13c00c00855cb500008c80820804643012318803008020ff088698806616f65c00200da42c00d89ba3f4002408147c7000a1c828070a0ac00e6080ed790013a88492038b0c00a81f39e40010080078d1da0fc803c0892867000024803c7c380c001408010af39ab4c802e86f0400068049c90006415ef88003e02312c0028,
  0x1c646000040f76c8005a0811ccf0004bc808c08002a5012b2c83b208004fd059ce880da07f1cc001c080013301110c803e0ada40001c020b98003e3617840166080029500654080844c80a8001a080062f00923c800c09554c70000148036242000000a080014b08006df00c54d00b00802867012d54800c26faf4024c099727f000014809a0fdb18002408007572a9ea0803008009ef3798008002080541300166c803a08030fd041868805c0802225006310801e0800509004d448028091ff1b00003c815808059bd001174830c1293bc003a08140fb00139880080800b93001bf88066080854b000d3c802e08001b7049830806e080648500121c803c080156712c89c80041af9c40066088290f0000a880900bde8800240f8940002c567b7801500328b800b203e994001412a8dc0052044c880092023014007808047b1003ee480580cf0840006080007f080031d04d1d90054,
  0x45658002807a598000e08f576500001c80040808c470002dc80060801e0b02e488800e08007b500e7dc801608000c5080021d169f81006e08008bf00b18c80940a3e9c0026816d70003408034ff02284880a808001c108001c9019579004a02238401da08079d5019f7080dc0820c93001308803e080038b08004ff004ead0030083783100010c802e08002ab01adc0853008380170000e0828808010510a9d30801808085f9005f60801cb320c80006082177f0002ac800c0800a6700eed4801e080135d03f22880122208cc000e0acfe8002ad758dc00040803f7d00078c8036080016108001750c5a01004e081cebf000654803c05a83400080c27dc300000480240807ced00057480640667a4005a0800b230265388060080815900ecb8809608038d50049d480540dfecc006808005270050e480220800e090016b0801a01cd14010e04c12001560801d7b0056cc81ba080cb63001500807408006f105bd78801008aaf29000018805a08002bd67728c8032,
  0x8b45d8007e08007f711e1e4801e0801d350c3320803c041398001608000c110443c806c0800e950030fc800e8ffc38000a0803c29003504807e080094902afa8800e0810d9b001114806a97975800180801f0f001c68801201bdec00ba08022870022808054049c6800060bae4c00182576ac00420b602800a227feac024e0800cfb001d3882e6080acaf0002dc8060086d2670001748042080173300a308800e080067923797480060800061cfe20080101040a000180813c0d00039080900230700054080047f0dc8a8807405170000340800e870116e880c894af4800940b7720001a05dbfc00b808008dd00269480020ea448005411663000220a7112f00000c801a07db78004c0800101080028302b981004e08001c956916c81940a4f2c05f808ffdeb00003c800c0800ec300276c8020adb49c001c08008cb02f754803eab0bc0001e082204f00016c801e,
  0xa40b8800e80dace8001a11f1d40096080031d00fa7880e408002a10eecc080c42c0d7800866495ac00540347cc00760800e5d0357788030080008b03ba488066080065b00fe4c801409f0d23000014802a1e6eb0001c0800bb9002d78804e08004e11432ec80c0420b94013e0800f0b0052e081a408098e300046880c29b686c00f6053f68020e0577d4002601d000001c086830b000168801e0a026c007a0800dab003758808a080097100175c803a81def00308080065b00590080180b8490003408004692c1bb8800c080005302fe5080320862bed00004c8042353e8800064a032c005e180ea0001e02d4a4000c18e12400204928cc00240802dc501c594802a080020b1035b0801e0b703400040d626c00ae080051125c3508084080095991f6688002080179f000b9c81fe86b2280480065af80240a41b180018,
  0x82b8e800e408008bd137c708620a1ec7000160827f9d00083480020dfb20004608003cb01989c809c02a4bc000c2a8d8400025bd1400064028e180006100001f080002f781045001e084c5a7000150801485aeb800060804e670043f480040d0b0c000c080002508006830c0e05006c08003e5017f7c803e453058013608005d50086c48122080009d024d8880120800a6301763c80720806e9f012dd0804c0801669014fb8803e0a9d44003a082c5e10003a8806807e1d80060088eb800d8a38fc8001c287f1001320bf124000608004ff8060a0801a080483d0083a4813e089f5cb00007080520b0bbc001e0806965004830815c08042050217088162081da0d00027c82460efdd8020c28e4300018080071f794600804e081f1ab0004c4809665da8800280800f4747f1a8800c081154f00021080307a0fd000020d7c0c000c0801d1b04b6348036080349d049e688018,
  0x791dc00323bbf70000a08006d30735cc8038080144d14a0ec805e0802923013b90805a7ba7f40068080421900dce480420813997000ab8800a6714b4005602220800100bc77800908b444800c60817f4b0000cc805c057694004c08000c70273e480c208011ef030e9880e2080a723001af4803c3756540378080042d03af2c83ba080122b052098803e08028610013ac80642b0a64004a5914d000a2086344003c080037371de14800c0a447c000613fed0000c0803af300d688802a0801c45001544802408012cd00294480183883ac000a08f105b0000188044080191b02b9d080fa081fd6b0000b480120801aad04fc088018bd0528001a08010c91178fc8016a2ab480098057da8001e3664fc003a1141f8002a0800e3b009f84814c7e7b14008a0801393001a0880fa080565f006bc48002028d3000180800277076b4080c004bdc00034,
  0x556040016961dd000061dda8c000208066950122008052080040f1f4b148048080033b0104f48038037b2c0094089784f00006c801e08a69df0000a8801e0800925102d14803608022e5007f5080560891c4002a196db003c084751002b201ecbc012a7c66f8000c080d085001e00804401d458005e0800cbb005cc4802a08000df014148800808000e50149c8804c0534c0005a0800049047304801a08003050310a8802ece0acc0072080ec7b00040880784494a80014426980005e096693300000c800e7cabe8008e02d4bc00300801b23001b248032107cf80016082a12b000534804e08006fd6237008026274804001c0807ce5003dbc811a0804d29009588805c0801b9d0e6d1081c808005f307820085222ed2dc0006084a24b00025080c4828c480018064c38002062be98006662a1fc001c08001fd076d7c800ebf12780022,
  0x747c880006080044f025f54801603c870005c0803bff004d9880120800d69053534800408028df00af4484644dd6ac01a8080207701193480120800bcb008070800e03dbf400600809095003e44805e06caf8000608002a5005ba4806804abac00423e9e78001c080041b00c00081da79e6b40026080008b080018d143c01000c086f2a50000e88006080271900376c80401449cc00440816cf300053c8004080062f62b49480141d08fc004608004d583e4288030337b18009e080621d014bcc8028080fd510004ec80120800377276ee8802c0800ceb076090802e08203450011dc805c08019a300c81480ae5ecc400010155220012e14dc7c00de080085300d32880a81129d806541f2650004805c380001007f9e000260800f4d054a6480700800c2f0025bc80301d49b4007808014e70152f480980800851064b2c802202f1300006080496d0059c480120b0dc00002,
  0x8017e116226480ce023c00001212aab400a803c0dc00760801c3d000ba0802a0c777c00e00d4ce4015417a27c02360832a0b0000c88028080017f05bab880180805cc3004b48800603384c006207f478002408007e17f14208022080275f044b44801a080009d138248803c08000c70128b0804e613354002809696e100000c804206a98000c00dc50001ce08040a300132c825e870b880038080029500df188054083783b0003d0800c086133100002880160d7e44001e0803aa506453080260800c5f14ce7c820a08006831477f080fc4062980064080259300225080620800dff18c3048010080783d0010448014080030102ea24806a7926f000a80802ba90c9fc0802a0800f07007a7c8018a8695400b405b764001a3865a00040083c089000420801808659f900015080262e7f0c00ea0843beb0001d0803c1b31e80088080023900a84882280241c801b8,
  0xb51860006a0803cd10004ec800c03e94c003e08008a500c2c8803a7b2094001a18fb900010080008b08000e5037bf100cc08007db022d2880aa0807a59002dc4802408019b100188c80060800a7b011ad0801608061c70002ac800808079b70144ec804e1a30a80010049608004406f070008a080335f03dff48048080722f0101fc801e04d930003c081e8d50007d8803018a768004004f3c8002c47762000220801bef017db480203e42cc018c556e8c01720809185003de08072080574702a98481020634680020080184900314880640800283017190818c1ec738012260a0f4002a080a3af00058080700803c0d0006608030cf03c0004e4f9e6c00541e85ec008a1c0ed8002a1284cc00320803275001790803007b1d0001e89779c002407e5d40036095ddef000020806c080205f0007a88034092b2000f809b870030a,
  0x8034690623b881340805e0d0003108018080326b02fc20803ca131380030080aa59000a28800414a84000aa039af400ae5deef0000a091fec007a85d01800040d69800074553d180052080058121d8e4802a080033b0350a0800e183424005e084e30b0001388012029acc002008092c5002a1480120802777001f40805e08023f9003414827e080535d0140088076080251300c3b481f208004630a67b8812202a59c037c0807fcf0130ec800c08c5bc00300801b73006b9480263fe61800540800be900ee908006b9740c00100bb7640012081f5dd001440803e08049e50004dc8010083c78d00003c806e0809b77003728805e080127d001e9c80080807bfd0046fc803a08008510027d880360d0b5400261275b0003008043e7004150801808034ff007dc0806438e2d8002cb578a000ea5e58d4017808570d10000cc872c08037f301a58c8006080040f03f9a8802c,
  0x8000ad08003b3040d89005a05d0cc001a56de50007208000a718f17c805227dc38002a38b194027e084e68006408004e197ae50803603f864003218bce0003cae8f68009a08006bb233c94807a080120d000c8080286b67f0003631ba2c002c13bf94004c080480b00069c80329ce6f0005407b8f8000a0800fd90208bc80f2080033500721080722c7fac069004146400582bb6cc002a6988f8001208006f10db7ec80609c95ac000c0800097017a8480e608010c12819008052026bd4001210e348000208013c300aa5480280800ce5096d44803008079d5006edc803e08005771bcdb8809c081ddeb0017f0807808018710013a0805aa8a6dc0034180001d1f4e748054c60e34003815d6b40036080102b013ac0809a2f289c003c0800a67005c64801ea86108007a8e504401060800de502ff888308080024b02b67882c8,
  0x8001bb080029501f951002a0800043040944801208139bd000258807216548c000608025f9004e488072361c74003c087cc55000024800608004cf002ee0802c0808b070005f88040080ac9d0009a880669dba5c009084d73400120476b80060274d8801040a03653000010850a0800a610024148010080625300a704804208055790007088084080179f00ca50805010a33000300800455004b5080d2080085d77a434802a092cf8006a2a366c002a061ad0008605e8f400581a9a54013408f09b9000014803c4857ec003a080011b6e7000802c1ae958000a08014b100101480142b72c40034080092b047c4c8042019c80001e08000350821f48002080629500694080a60975e4003609e241900001880380d2bd8001004c938001808003d72dab78802408045490319808006224ebc001e3ece980110034178004641c2d4032005ce34006a,
  0x8001eb04caf4800e614650000408006a10087d880920f5584011e1fe3480002080033d01aaac804c080061101c3ec809203c44800280800f590136f8801e581214006808077350009dc80880800cfb03912c82ba03a298016008003b95c629883aa0805d5b008a948028080785900032480a83bb17c00660805d3d000a0880240a94a0003808027af004df08006082a48700026c801e1d87d800309fc1e8004008016ed007bd8800687266400d80808a8500a4f4802c0804429000a0480060811fe3000a588006080062b0139ac80820801271096168806266f4240324092f0c046838c7dc017a0803bd700b2d8802801fed80018080c2a7000498805abd0bc400200c86653000004801c33edb4005a0800241011628806616710c0014080105100721c805a0818f95000e808006342fec001c096182100000c80144f547c000c080006b03efe4800a0803ec300a488803c,
  0x2d0364004e0804be300077080b402261801204bed5801e4080000b52f980810a082550700071c803cb5fe140030081b9fd0002ec8070080329900128480482f00640024082991b000084803608bb2df000030802a1762440326aa0ff00028071e800030080005336d56080320800ffb09715c8046a7b7700032099a94003407e6e40066a1a2b800b0347a68007e0800239098eac819835c4f4001e08001cd019010822e0800f5b41344481bc081f46f00072480220800443006b88800c10000df1960e0803c08004b10440e8800c034b30001e0833ac90001ec800c086b8df00015c801214ffe8001a067d5c015608006c502c498838e080014b03d194803c027e34001e027b28009e12e3ec00280800b1b0053c48054080010d08001c90a917d001a0802f4102bd808066080044f017c3c800a0800be90bd060809e02be04002832649c0060080055736c5dc8024,
  0x6bc538050c03ea5000a60800b930058bc802a081cbaf0000f0801408469930001b88018080529d0058288018084bc3d000098801801e8d800c01313a800100d54f8000805ef48004808023c90baf68801c080093504cc80801808000c5810e10806208006d900413c8018073cac0046a05f300030058b90003008001610161708018081bc370002a080740800407004df8804608011ef0100a48048080d37b0003cc818607f6b001100804ac50225d0805e08108110004a4800e080006108001fd04af09004208009c700e9cc8010022584003609c168002002037800ae080ba5500099482e808003013c4fb484080818eb7001dec810c0c39cc000208002c50073f080180800b9907eb00801043c1a0002a080fd0f00014480061d4780000c0801871002b98802c254150004c080005308000c11963390032094444007c080135d00d224801e089e2000300800a81002e80803c0800101340a88803e,
  0x816d170007208044082706d000f28801674dffc0012080030505eb78804e0828fe700014480d40805c51001f7c8102080c6eb000200821c028fa800043a7f4000b00807a050018e0807293d39c00fa169ff800120806109003cb480123e6c40005a030a8c004208393dd0003a880741ba120032e7cbdec00d80831985000474803e0801a21054d78803408007cf00b5b08018080049d099600800c080052f006c48801407a6c000360800935005194805a0800c9100656080040222a8030e024c5c005a08000c133b3c88052080a3870049bc802608009770139488040080139f001368807e08a230b0000b4800e0800f4f001e408058080138b02cfd08012080045d080055100747d000209e3d8002e080141b018e948042080bef30003188018036be800146eba50002a0cf3dc00a20802905070a68800c31f2800012081d0f90005cc8060085af8300002c806608005d5008b1081ea0803d1900c1d4814a,
  0x800d2d015000804a08006df9fcac4802408041e700052c801e08227a7000268805421ae4000ca0805c8700792c81d6080004f066d00858208020ff0cd654800408000290741848018080245f0012cc80180a0d2a100000c80200862e250000ac8030082a65300025c807802cf3c001c3d28040002080038b495ce88058081dd9b00007880860802635002c6c801e0800c89001b70817a82612c002e0800f7f059b808020096140000408064f7017ec88026037d140052047c2800083a30e80064080012502a690801221645c002c089854006c11f2ac0088788ab4002a0800449056388804a87ce14006a08005952fbc50805a02a954000208b408049e0554d400640800ffb002d0c8036080058f002e0880181c92a80012080259303a32c80623ee97000c40fca6800cc02169000e6080006108001f3038f5d011a0c1b10003a0800f1700d98c803803f86c0076,
  0x1e4f6400469c060000fc08004250044e8802c0b6c30005e0800829725364800e4479980312cc811c002a0800083b2d860800a0801a7b00486c80ae01b3900060991dd0001e08000ad080039701aff50096080002508000fb0bbff9001408014e30024e0805408261670000e880060972e11000014801c080119b033aec8032054b3000220fed840012080004708006df044b390050080254303266881de110cac014005bfc402448b0a3400b60801517024b08800a6733ec0044b73de4002e083651d0002a0802603605c00760228a8008a080188f026fc4803808005a7066b2480a6d22f5800020308e40006378c080034080139d102a20805c08024cd0026788066083990d0000c480103ce0c40012081402f0000d881b0080028d557238802c133a200030647fc00010080001f0895208054086dba10000a880120801b05003b4c804802ea34006c984dec0036,
  0x802ddf005cd0805a0823737000384800808030fd000d648036024760002a080cf7d0003148004080015d0911dc80e6084b8770001a8807203f01c00ee029a18024801c98800ae080143b2597e483c601e58000180708b0002205a09c00067de80000181deef00044376ce8003442a3e000420802fd10018fc8014081fe5b0001b4806a080040900c1e08008080139f0987d08064080060703bf28800c080016700cf908014080009508002bd0226e9002e08080e7006aa4800c08009ad003a4480200827827000304804619f3f8009c08008a5056c7080e682cb34002a03ebf001680c2b60025610d9ac001208005e7011550800c0800d870575588050143f48001e089a3730000dc843008001330800269032f95003802e3dc0024022274002813bcfc001801c26c0090080118d002ed4800208011fb01a2a08022080020b0886a4808410629c002c080f0f7001d0c8018,
  0x508fc001c080035b00a9a4800e0268a800300801db702109880180801e710234f8804e08021850007b480965a68e000dc0801a870194b8806c0800233140cd0803e08076df00023c816e0d161800240801d5d00a250803a33cbf402062e2e30037e0800251008164816e033388006c080144d0031408048080001d080030136c3b10018080013705a680802e0ec5a400183b43e4002408043370076d480500226b4001c0800dd5585024804208035bf02de7080c808001b1012ec0807c080267b00c228800614b32c00240e6eec00d2350610002a57bd9c00381b571c00a00803afd0005c4807808002e70076bc803e12f520023a08001eb080029500aa15039a3a6f6800060800a930047ac80720804c55003438805a37a034000c1715f4001801bb94005c080023323e2f48012080730d0059f080060855a1b00004c80180e5a54002449d4c4000608000df0b78e08028,
  0x804417003624802c036dc4001008080a500cabc801409ca8cf000014800a69f7f800262ca64c0018080dda10016f4801e022f9000100801d3f0044108036223be400140802ce90025ac802411a82400720802f8300b89080a608037ab002cf481e2065cc002620807ba1016ddc823c0813c6900059c801e071ca800a8080013904ddc88066a7f93c0028080d973000774806c080021d021b4c806e65b648000a08000c51e1eb480a4080099b00694c80420800e2f2614e8805853bbd8000208013df002ddc800c0800c07051c2c803a09d2d8003073daa8005687ddd40012196d08000a07d4b4000c08013f90b94cc803209cfab9000008805e02340c019413f78400be33b0880228080314b0011e8842e0800bc302f254801e019d8000a68c27c400f00cc8940014a1046400160804d2f006000806c17eb4800480801e2f017a788026,
  0x2126a0003c08000ad01603880501db5b8001002d168002008065a50002c8802408073e7008960805a0ff394003c081186100196c81d2080193103cc90835a2129340002043448005491d9f00028080017b08003df02ade1045c08109e7001458802c085314900011080480802351038180801e12172c0016080064700ee3880740800ffd1200d08028255a2000660801307001374806e0800c91002e18805e72305400363216f000140837d7d0001488052080026902709c8032036e2000660814425000134807e1741b80042db209c00ba0800e571f7660847201faac018243dee800222b001400140800313005e84800a0808eff000c188090080dc750062b8802a160b3c01d4080913300213c801207b5e8006208c4d4009a180001360f780803c3a4f2800140800d2b038ce0801c0800097080068501f7e900781000011a06ab8803208019b104fde4802a2fba0000b2,
  0x35ca58004016ff38000c080191515b850801408006d9131938803a08001c1010e848146080074b0036b8816e54059c01c208000f13c8098802a08001611a23ac803c3637b4000608030710092f0807801f8400064908b380024080076105e41080120801d7d0210e48002147ed80004080006b08002e7107a0100fe08300770000d4802a1e85f0009008082850021508036080024b047d34802808010fd004a64800c09fedff00000c80300840d9500036c826a080027704b16882a601fecc008408001af097cd480025453b000640805b2b0002b8804204014c0258080165501472480060803d33002c588044089a20012c080285b000b78803c09cfb000060803707003a7c80241af6fc004c168a8c0084080233500ab0c801a0aa228002a050c6c004065cf7c00860800935037b98807e081143d0011148028080b6db003054802608005d1163930800608004ff0030f48078c0577c006a,
  0x8032f9046398805a177f3c00120a59f00018080739f0008a08002082777b0005d480226cfee8000664e48c008608002e300a4c0800a0849c93000054801e080010f01fd70806e080539f00a73c809cd5b3d403b40808c27004fe4803a3bad80006c0822c37000c188024080254300a7a0800e0c0dac001601a1a8001e08003732de7cc8002080e2d900038880ac0801cf9002b80803c0800115080079f013459001208345400602616cc0024080010108001193d496500540800481446a0c821808234d100055480d80806f9b00ef9c80340802dd303c72c80060de0600014080169f028ce88048081f2ef000668801c4d4390001a08127a30002548004080004f080018506f4bd0084081eeef000f3c807a1583480028778d88000c288e1000320803f9100626c80be080cc9100015080187c35c0002a0850b430000b48122080028308006bb005bb90202080080f002fc482f408001610326f48018080468d030e4c803008018ad001c2c8002,
  0xb16e4c007402e324000c084ecdf0000c48084794d04000a112fe0003629b194000202c8d0000c22ad8800a0236178005008003710537588138080014b01ceb8887a0806ccb000c3c80145e80ec00060894e000162f48640012089df0006208015290194b4800a0800805006498800606f984000808001a3074d7c801c0acd640012080006d1c77c080182864d00044793358003c0813b8b001810801e08016390012ac802a08006f70155808082099097300000c804e080049d5ee660802a17301c006e264130000612f92c000c09bdd400b808048ef001fbc805601bad004ec4d59b803f0080629f0123c88040cdcdb800504dd6c80024080a5e900079080180800035080025905702100a61d7624001e0800821059c88802a1baa940048083e37100057c8078081396f000204803c080020b0a9be4800c1db8540006,
  0x56dc8002408122390019d0804203f29c02ca06504800c00c3b18004e66ba74001832c7440034911de400080800c894496bc805808112610007448014080ac9d0079cc8012187f58000c0802b3d001400802208007db00c474805408008e9001c74801442134c0034085925100012c8014082c1530000dc8028d343ac00083c27340018080ce15000f34807e080002f059ef0811808011d70bade081bc08000a3021bb881020802aeb023ab485e8080807700090c80260800ffb024158802a080042d2cd5fc802a080359b01eb2080360317bc004027ddf400920522d00006081bddf001214801202a32000286da610003017ceb0005c08014a10098c8802808003e502b60880320803bd103e2648066088528004c080025fc9fea0801491a0c80078dc03e800d2080017f03f0d480160800e2f031c08803e0c4320d000004806a080166903f5e8802001f2580016,
  0x73de8005a02718c003e027d48001e084768d0000c480e412f8540016080026b507d6880120835e1b0005dc8072063c60001808010fd00111080020b494c000a0abd38001e03503400140802b6d013f24826408079f300025c842c08007bb4fbd0c8034d8153c005008baedb000074801208003b307d528801c0800b1b0066f0802002477000e80800c2f1420e080120805ffb00a62c809653bfb0006601a6c4008c0b9a2c001c02e89c005a08000bf080018d120481000e08003d79a47ac800a1b5550001408001a50099f8805803d3f800d21b4fbc0008080138b068074802a0fe75000821fdd8400122d36d8000208000fb017104801208038e30029e080040800e17063b58806c0801e17002dc0800212976400240cd6cc005e08bcc8100001880b41463d00054088ddb10000a88372989f7c0126083b66f0000a881b60800ce3008b1480aa,
  0x8003f50043d88040080006b07e0d8801e08001eb1695e480680826ac002a108608003602a93400220820d2b0012788006a96fa400381b76c4000408018f50046ec800c080006167ca64800c057b1c006e07e50800640800a670033608114080030102f1d8865a080015b0106d48038088b77d00008c8028117bdc00020807e9d0001c0802ed5c18c000e9358e8009c0804e2b004c30806693be1c006c0eccb4000c26686c000c071c5c003a08550c10000788014100003d5c0c60805e1fed8c00060dccf80068040d48001cb29a1000140301b8002a080049301a35480220800cf7013a70807210d58c00486d00d40026173bf0006c01cc28012c08001854e48a081800800dcd4e4f6084b00853d110002c080300800755089720807802497000280411600014049198000a02304c000608417cd0001c88048,
  0x800515ce32448032079c28002e1649640002088c7800700809bb7005e088032031e64016e080075706ecf8809002f9d805c4080101f00ce90814208024bb00696c80120838edf000348800e08000e509a6e4802e0800137a86330806808002d705cd408024bfbbe800165d9a14007808455890001ec805c08018b90072bc802e01b648008a561ad400240800223150c9c801408006b9a097d4801209b5600034080055d00472880248fa570003c080002f08001a3072a39000288600c0016080a8c1000d08804226c94c003c01b24c00260800c5b002f00801656895c0212080477101f27085eed993b400061c2698001202339c00b2080007108000b528bcc100840803d2d0007c88048056628002408004259e4120804e0eb374005c10f5a4001cad9cdc001e0800b57023088804a24092c0030080009d9e1d6c80166a0578004273d9340056,
  0x8007610076e0802c081fe3b0001488010135a0800660802ab90005dc807209d326100001880ba080071f0227f4815e08018f5013df880c60233ec035e0803029005640803224700c0022080115f02362880083f1b580052097cf89000024801a04e7f000780801c4b0017c0809a031374012005ef44000c387cfc00420800e7d007e90800808007eb00452080a6063d8c000802db14000a080277300189080a203863400cc01b69c001a0819dd70020e080fa08326b70000548050080315d002a2c81fc4a66ac0048ac48a4006e08006830077a8805a08005ad16523c80060af89800842131a000a803665003dc0806e9301ac5880720846c370000548042080048141c9d0802008011810036b0800408000b502fc28801a81cc34003a080010f01038080540323b800440800c0b658330800486311800623d1d4c0100080077900393c801808009eb006a14800c,
  0xd4a018010a08000e311df6480c0518d74020a080e62100022080645280d800f608025190562d480da08001b702c108800408002ef183330805a0801f9100d014805c089fa4002408003f500ef7480a093dc44018828787c00dc08001990885b48048082946d00015c807408010c1002b0c8082080888500fbb8802603851c002808001370243b480063c747000560800cb9232a448016080010f011bf8800808015c504d2d880180b097610000088058080037101d928805a18e634013401aaf4004e08004bd005c5080dc08eb19300004881d608b46c00cc08050530082ac80d80800fbb0029b4811a0817d890010908022054ce400120800bfb2819e8801a026af400f4c3546c00440249dc000c080575f000c34801c080003d1819ec80669219d8003801c29803a80802ae30211b8800608010af0046b4800a0800595005118805c03097000460875c2b0000548012047f400030,
  0x800c89001c6480120800cc73666f88058080001308000bf1f7e09003608045bb02f034800803382c001c08023ef004b3c800e08011f50010a8802e0be884006c1ac06400320800eb70123d0800633196c0252436a000084044ae8009621b1dc000409a9c3300000c8062080008b077f00802a08002ab00bbb480c40b313c000208039bf00bce080709c534000143c2d6800040801349009b10800e02e64c00280802a5f05fa0c80840820c63001344808c9cdd840004038ed400660800065147b708170080052f0ed77081d808056f3005be084be1d8b14001c0802273001bcc8066080018503e820803c0ba5e8000e0e31dc000a0800029080010d0c904900fe5809f400a6412b30000208011fb03553480280808837000834800e0800a632f17c08004082b6b1000108802a25c7f400140261ec000401a64c001808031d501a2bc8006080f69700286880380800b990980f88040,
  0x800445006138806602916c001e0f4650008c01db7800fa080a7b900074480f83c889c00be7dadf800d41285900142081267f0015e480503a39540006021fe0003608065b9000a8480c008003c700416c81c8080026b00616c803c080098f3d1a1c803a033d98000608017cb045444806233c6080052054a1400780a0cde300000c809208000ef08001370cd2d100480800335080038f004ea1013208007e1602c84801030ea540018080102b00617480060829233000060801408006ad0021688046933504001e0800c5b00333080060da55c005a081893d0000f08012427ac400d2065958030624791403c008d8965000054801a02bd4800520807e9100cef4802c6aba24000670bca00030080017f76bd008016080136d09d74c803208020b90083908054112408007e0a13a25000014814e088f617000090809c08c6b8005a080341304f8e4801e04c518000e,
  0x80dde9000108800818bdc80024074300009c08001197683f880040815ec50027c0801a217fac001e08577e5000110806c0b0ed80046080ab890066b4801a037bf8003c147f400060080006708003b9078f8101cc89635802840808ef70004a0803c3a5308000c08123df000f50803c407018001e08018850015f48016080059f2a8c70801408189dd001e38806601eecc006a0cb1d8008a080553d023934800c080485b000b7c80180803b23003e64801406e86400420800095080011b01bda103a22237ec000a08045a3000348801e080259f0a76ac808a072108002a080326304464c802a080028d2d1230801e0800be96045e4805c081d9510014ec80ea08025ab000f0880880800329006fa8802602842c000604c0a000360800101347a7c808e08012972067d880422cbd3402283b6cc40104025354021465be3c002c0f847c002a080031d00b4c8801e080a5430001cc803a,
  0xb88240014b2751c00220800239009438800210ea0c00821721d0006c023268002a01c28400ae4cb2280054d56f0000bc5451c8004608007370029f486da301fb8004e0a432400fc0482840076422178001e081f6b50001bc800c08000a72b710c803208013193d907080540805a1700119880400801a35001cf8805001fe580006099f640096085af3b00017080160801f3905e52480080800593136fc4804c08426b500057c80240800c6103a50c803623ba8800620865b5100009480de08916800360805d3100246480160800125080041b02eef100320a16e400126b8ef800220800fb505c5ec80120808b07003480803e02e0940076065fb80048196d5800662567f401322b1628027801de2800240801813060ee0806a37383c00f60389a001808fbe6003001538a0006008002690096608024,
  0x8111fb004cf880180802d61008fb8800c02b2f0006201a86c002808039bb000f24805c020594011a0a67b001420800551618624807e080091d00249080260804025011aac807008001370240cc802a092cd5d000030802483077800f008000590800089079579066c08019b10019b08026c8d8a4007c6a9134002c08087bb003af4802a0800de710a54080341266a80026041794004008000b3080017f015ad5001a0a598800226935c400680224a40006124708001208054370006448082039150005008011fb01151080580813d2f0029408180080215f00144080b008038dd03836080340800e27002b68803e082850d00046c801e08000b503154080181ee350006608000e3080025103e1ad0064080699700c06c81408d9dfc05523b9798002a091544000a24f870000e051c040046080013703a488801a080a0e5007964801e40aac8007608046cf000c3c801a09bff8000a,
  0x8017b9007acc80402ba10c002a53df3000aa08012fd00164c808808044230012fc805a08001e700d9f880b60e42fc00e80801ecb005b44801a0806661008b88802a0c38b401d40800edb1d223480402f7c8401d00330c4035402a2740012b21a8000a0100002faf7ac08036081631b000114806008001cf048bc480360839d750000a8801e705c0c000807079c003a05677800660807c67000474804a01b118002808079f30145f8800e059564000a1ba45800361d6c64000c080017b0800509019ac5005608019ab00bc488054080b755000fb080a609036c01440cfa74035c45aabc01a208474d900006081ac05b928007005afa80002087f0bb00014c80040242f4008c08009850059e4803408652b500003c805ab931d8007a0800115108e9c809608009ef0cc028806c080886100e0b0806608001cf01238c80063577b8000a082dc0100087c8006,
  0x1064880018080075700d998802a61953c00c6100db801740e9cd004a012ebd000360800e6b0cb0a480420802e8506182080ea0d2f4c00300806c67005dd480820254b800208d9358003a0abe64006810940c007c02988c00f2ace248003608001f300c434803a30346800980291e80036080a1a50002a4801610cb60002a08b5540030620ebc001e88e4b000262240ec01360802ec1023838807208184df0002ac83a2080004912801081d4264cd8002008003050b0db8802a6ee454003caf0cac000617e7b000e41c6dd800420801c3d065434800a08024bb00891080381de480016604be7c00660800137012e5880020816c4500064c80a29413e0014e0801021016fa481c208024cb001c80804212ff54001a7c2ba8001e01f874009608003e5003ca08016931ca40038,
  0x8000e53be14c803608004e10311108044083877d000188803406ea60001e080003d08000c113dfad0008081451b00013c808a5a5b4000541debb8010208000a701f64c82a687c2d800b42896a0005a080353b005f1480d608000671398008026080033724f814801c0e022c00780800b7b077a9c800c08000df03bb7480060800c110076f880360749f400662f4c900044023cc80064080003b08000430e5b61006e08096e500766c800a099f900020214c30000a080018d10a55c8006021b10003603a344024808034370035b484b6080017f00e3c880100800577080071f0029b900181bf078001e0803bb900075c80268bf4b0021a0826ba900030c802c08008bd3cc3f480280800b9b0033fc8078084a0c300006c801a0dff70000a08018430015cc801808026270c8f348012080b951000a388026049bc4002808021a10160bc8036084a9510000608068082c0930006b0801808178030000e0800a0804a1d01bedc8042,
  0x801ef7178ba8804abb5cbc003a08056d50105f0802616c84400cc04b7c404060832e000ae08009fda789a4802c08262c10000bc80240c5e9e300000480a208002ab070ee0801e080019105ef9c800c15b1bc001c080075107ea2c802c03afb40060081f7ad00008c80b2311058001449721001e694ddbc002417d2fc00768b0b3000680f4d2000481f2a10006a08262450001a480662eb1b000303f9b70001e7e5d240014499e2c00be0800025080014b251431004e080738d00020480ae155988044a080bacb000a8c803608010b1043728804408122d5003cd080760aa3ac000e750d880030db67b8002e0800ffb06957c801a08002dd051cc8803c2c5280002403a318001e08000830458e4801c0452c401b0033d7400629db92002d0061f0000ae08005a7333b9c806c01a824001c06e274000c,
  0x3b18ac002c1dcc6c01a401dbfc00120801a870cbb008030080026b006fe08058478ef00032209774003484bc64000e08025bd004b3880460bb584006c0800c2f0406448062080046900bea0818609339010000148034080559700660c80140faeac00be08002834e47e882220810e7f00044481be0fff0802200893755000018801e0800e5d023f04801a02dc68000a0800c9137d0c4804208004c156bbc080b408001af8d9168800e02810c0006080295d04b05080040812d910003a88008098d8800d0080062f05e4e881ac8eae6000d608007c3012edc80a83e637c004a080074b0853d0802408000e3381b98803c080092f15ea50800c147518001e0804ed7004bd480ac080015b06726c8006094368001408009c70027b081d80800649002f4083b60800a1f0029b4801613e0a8004a60847c0006080007f01dea8801c080005971ba70806c08079b10047b880d203a9bc001e,
  0x804d83001498802e3a4a3c004e08020c300948081223e42e400f00809af70002cc822665aa50004e06ed84006208015bb3017b0810008401210001b0801806ee8000360e588400143b10bc000c0808189008b94809c080227300206c814242fac800f00800ef9002a788008084f397000118801c080006508003710db45100e0080024b1c91b0812408004cf096fd880ec09b5f0009656a02c00468f6bc800960801afb005f64811a080116f02599882fa0d2cfc008c0333340006080119b0f5aa080040800bfb16ab68803c08006fb254520800e080055d007dcc80420809a5500044080be4dbd1c006e0ac72c900000880100800293006c48801408be200018207310001e080124701439c803a08002ab006b40823a08001bb1b744c82c6b1a3c000127c41c40004bf529c00b071a764001c2500a401ec0801795004e84809e3ea8680018657128003a,
  0x80bfd50063ac8268738f54028a08a240300006880d00851db10001388026080146f0020bc810208004c702594883d602d03c000c080085101fd348020081108300244c801e440ac800060800d130016948018080097100f01c80a04f0944003608014cb08b410803c080013300d7e8804808016b5003318808a21f6fc001e10f968001e085704001a0800859002458805846d5f800bc082617300014081448e238801c60d728c00540253d4002024488c0042080afcf002440802a025c7c0034127074003208023b100bda080301a5e400120390d000160552fc000bc0b2b88017229f0f4001808133d30001d48024080003512663c802c0806fd70005548012080bb9d0003d0807602b764001208004cd00a0e0825a0800137080033d00c88d00ee080020900c270c104080142109fd28806a100003d4270bc8014080189d00338c803a0800f590c2d48809c080ba0d0007e08014,
  0x802e2d00568c80720829cf30000f8802e099bc77000024800e080051101a650802e02cdcc008c08208c70000ac80360800557003fd08006139934002a08f254f0000508022080555b00204c801208007e1545568801a08005e709a79c802a04dbc00040080018d01974080f6080098906c00c805007a06c001807cbf400a6145b1800ea13d52c024c03482404c20802c2f009ee8806e0df0ac00360806b870017808010156c6000440800d3f002978800a6ca20c002008204850001cc804e03bba8005a023ecc001008000b302748c801a0800c410198208036080017f06e8b48072084610000c08001a5064d48801e4ad044000c4a353c00760ecec8002601a3a400400801f67003e7c8038324814001606bfd00018081052f0017a080142acc280024552ad000286671a00086a8cb84003c1438c400101e99840008,
  0x879fa0021402479801d6045574005e0812469001a10809608019b500471c803208025b10272c0801c4b439801c40800b7b27280080ba02c704041a08019fd006518802a3391c4001608c4c03000018801aabde5c000a054c90000c08004b107c788804e084672700029480120967a7d000018800e63295c0034088a3d7000024800e0ff8c800242b1d5000300f60d0000c715028001c511ce000f00801e0101a4c080148f6318001608001c900ba6c80aebe9c50002a0846ae700003c80020803ec9027818803408010730067508032028d8c006a08000df0800565010429002a244ac401c823dc54002a08001af2ab16080b6080e58b000ae4801eb6711800960801a9300167c80700532a4025e080010148fb70816212af7401d4cb718c005c0819b230001648108286d84006003cb240004323b2c000e08029e3012cb88006,
  0x6f721800e00b55f802f4093cc7300002080a801cdf0000a08028df0acadc8024089627700002480141ccff4005a0800a8102027880c00800c5b014078801c5113e0009c08252950005588078c95448025e080021d080038b009f25000c48b27400021ac42000060808e690001cc8070080b76d0003b4803882cb7c000408003a936378c802008005d1006e24803c0802e030279a4804009b31c006008024cb00089480e002302c008e0800773008ef884ee0805921000364801c09a1dc004a080004704f480801008012532b43a0803c080179f03f408804a14addc000608feccf0000288040080139d004788800e0800e570046c4800c0801c09019fb4800c081647500076480ba0a68280010084dc5d000138801a0801aff0af834801201a050000c6b0dc8005e081096700018c8080c1eb3c006c40e5d40004080065b0a9d3480060ad9d0006c01c0c800602081e8002c,
  0x995950000a1efd74003c08002bd00decc801e074f8800260804e8b00710c803a01ff38000c0465f000aa63c5cc00480e1f7c00a6080e6830007e08018081cc1300021080c0082abe7000cf0818253bf2401860800d0f7056208040080011501dca080b01d7f4000b4080013709c1a88384147a300016055b0c005608000430aa1388010143a78001e08018ad0256a4800e3e49800070080135d38d7e0804e639ef4005009ac0c0034080008b080052f03b13d00080800c4100f28c807043be1c00180800dc7017964806008c0dc00260ba3d0008408a4dc70000c88028081a3f3000ac8800809e7a9b000008802208237430001d48182593a20019e080051700fa6c80160800191017e98808c0802429004fa08100080c9d900672080480c3ab00044080067900b338801c346950000e1577e4000a0800f7f1291e0807e08002d7080046300c92500e00820f0900032c808e,
  0x2da1c8003427a3b0000e0ef26c000c08000650c88fc801c030abc0014080044f07679c803c02d754002a08000df01081080a008085090057308048080031d007e00805a072cb401f4043cb40592080015b0323408014080069d015bc8806001cee800300803599012c088160100001f155e3880240bf4f0001236eb140014080442300e58480340801183009d44802a36a368006e11519c003c080e053002204800c0803daf0152ec8064ac6fa4003628f218000639bab400aa0242f800420d61b40040080047f00389480060804db100421880ea080b8f70004a4800e0811261005158801e08006cd00556c800a076128034204ddfc02040800c070295ec814008086d7001b04829e08005097d5c50803e0802b27019294803408005ab01413c802a080295d06e0b8805649e65c005491a11c001832582c0006532558005408032350009e08018,
  0x80025711c77c808e0800f250c7ba88078da4c48004810000c7158f5883380801f9d001768800608004090d4e3480be080489b000fc080260e3824001038f81400a28a7b900090188f1002160823c59000684800208004198b7cc08004081016b000678800612c6540014094075b0000148012b439a000900800e5708414080e80299d0006c034758005008004a302f4c8806c08070ff00032082f80806b270002d0804e09147c00b00822a05000fc4805a080034702d400806a080006d08765480fc3ae4d40014081c0190000bc80064f0f000054051808000a049bcc000c2811cc001a9d4f68000cacd0e004c00800b4700be20800c080021d017ef8804a036764002208045bb0006f0803608d114005c083154d0000a480822744b80198a01118000208038c90004ac8024200bac000c36733c0052080963b0007508050022ff0006c,
  0x271ecc0014159524000468703c003c08013bb000e7c80966f642000f67863cc025811e31400600802501000c0c800e381898000a023694001483469400060801fa50070608018098e10001808006fdb2cfc0801e085c90b0000a4808a24095000342fd4980044081c48d000500805402a398003a158bbc0024080107b004fbc802003a08400640802329001af48054081093300258c80244559340030080016f011c04803c60d02c02c60271c00124081f00d000618814c08005770302e080c00802629000e20802e0463d4004a0801583001010812c0800833da5718806c1442c0004c08023590006d88048080b0ed0003488098bbd42800480800e950015388252081f5dd0000f480061086b8001c2cf250003c4dc68800600802507018528801e2484e4001e08018d904b9c0803649c254002a08008410c7f808056,
  0x933a8c000808220400220807efb0005108024059c5800d835aeb80452080785900c04480040801a2d0164ac803808003052ebae4801246dbe800520241bc002c0805345003f7480060802441007b70800a061bfc00080800dc71f4854800a035f8800500805ad30022a88006080094f090044806417913c01dc236414021a0dcea800384e0fb801d2080000d43056c8012080277f003c60800e0800241074b2480060804f6702360880160804205000b7c802c75802c001009b154001e081bbf900025880c2080240501ce64800a080014ba560008056080141b001fcc8318080413500dc84804c08082f900570c800c09cc84001207e8d0000e082f5150004ac80247268bc0016080017501284081081ed83003f2178394028008174bb0003cc800e0972be3000010800c0800b477e24f8805208008ad003c54801a02e1c00010028c20002c2ae038000a,
  0xaa35800020804b590016dc802808012fd064dc4801e64d448000608004c7148b248068080814300776c80101ea08c001401b5bc00040878835000084808008475250000f480e8080a6c10012e480380800527005bcc801c08013572de7e4814601e50800181746c801aa0813b610001ac80f0080f11b0010848522061d300010080018d037b3080120e55fc00480ac9b9100000c80260801511221290801c080c0470047b8808a0801ecb122fc4800e08024f5001bc880642573400012068cf4000c08b6a4002608005110269f8800c08281ab00016080100800c41002a008042028704003c08c9f400fe3e57f800660809d31003f34801608000a308001511a5e310012024d7400540809d15003aec8038080092f00b0cc807008ab7670000cc8212323d1000164b10d4002408010b100c2c4801e080004920ca60803c080813b002058804e0802a97033ad4800ca54c2c000e080207d01f718806a,
  0x1a93c00d60b24a0001408008bf02c428800408010bb001a70801a080176307116480280804973003cfc80080bf256d000004802e080004305a180805a080134500618c800c0800c0701fe3c803c08000610289ec812608537c1000090804e084d80d000084804403208c001e08000a3080045503bab100040800be9011ce8808008046c900e9c882aa14469c0014023eb402ec0bd47401fa8f3bc0011e080684d001d9480380805ca700042480160305b8001408017bf0077c0804601bf0c00327a53d0001e8f1a6c0016080160900415880061c005c0026091dd7b0000108060082059f0000b0803c5a9658002e2a2754006208005fb089ea880f008024cd0019e8803c06dc60003431bbb80030185d4800ae033264016a0801c991115d8825e0c196c01c005e9ec012c01cadc032c0800bfb275eac80120814f570005688100c75f1800180800407184ff88018,
  0x80f72d000870828a080035901005480d608d030007e08000e9080018d25964502de08011812b11b881c80597b8003a08032a7015cb4801a0d5640001808003fb07def0804c080035900652880120805d4700d26c806e0b0243b000008805217f7e400541082dc002a0f46c8005408001d308003470120f1002c102118000c08005a70b8c40809a08340c900008480aa03eb28002408012cd319390804008070a50019b080421ebcac00660898ccf000060808a0802f750170348018089615700005480440800f952246b480282d21cc006602d7c8010a08071f500d17480900f2354006c3d049c0052053aa8010212d5e400620800acf129bc080180d24d00012087176d00007480648d83c4005c1f9bac002e0800013a62b10805c09a02802f8081228015e08078dd000274826a0804bcb003b388072084f6b5000044804c0803611039abc800c13a1240080080042d00d5ac803c,
  0x8477130000cc80f8080089f0128cc808a06ac900034124a580050082db29000208801c7653f0001808000591905c080a808004d50098d0801408028db021868800401e9c0002408001e70800259007b49001e08031db00a9ec80b602e390001e08134ff000214800a9f9f0000120807a1500468c804a080099b0018c8804e08052c9000d9c80d802ab6c00ca0800a31189b88803208bd6c01a4080068506e7bc84e60801c2701201080ae08001b100ff44c0160813019000168800c080110515ad708032080022dacb004809c06ce5c00180fee64001c0807d530011948012080147504dec8801808001f3055e48800c2ed9a001d0a71f40000445ea780114080dd9b0002708024080089f5dd3f8802602341c00247763a4000405cf4c004216baf80038502bc80042080025f40b2e480d6083bf570001f880180800cb5003cd880860ca31e500000480480800cfb023a4c802e044ca00078,
  0x800e6b173f7c801e080074500859880620a29d400660800c25378868803608001c900c2cc800401c1ac000c73808400264e01c0007c020fe8005008055d9023ba8804c0801709000b70804a44a37400240801625000acc82520784f001cc08028c1003a688026080064100265c809a0eb998001e08000ef080033d0262d500fe08001150e5cc0848008041bd003ac08018082496b00007080060804dcf00c0bc80160327d8004408054550039d08004656fe800743954e00012080010708879c80461308f0001e09c1d40024093f51300000c80900800e2f1ff65c80180801279039354802004d0cc005811886c000608007b546d5e0806602448c0002405b300070080042d08a7b08008080454900782081f0080035f580140832c07acd801de0b2e3c00183c879c009e080083f1a3740800c14daa8002a9d65ec00101bdf14001e03c25800a2,
  0x80970d0022bc80200912440034080164f05e89c813806c4a4001a0297e8001208021e90014248018107edc005208000110800115435601000808006651e97d08166080004735361c80e00800067056c1480580800805009b1c842224973000a20927c6f00003480600800fa30013048022079cc8003c080011b080015b0fd8f100620e3cec009a080008b080026b026ec900e6080142100be4c803c08120770000ec809a0800df314ff408032095326b000034800a15c4380050125488001013c9f800065faec4002a08000950ab8e8808a4326b400d408146a10000ec804608005cf080074b002d6100060800101080016f0ab925003c0800f0b0173c480c856ff14004008123df000dec803e0812f010004908064080009d0753a8824c080024b8642d0839608000b307f404800e0800d3f3247e8807c07fa10000e08008690db3f4802a371d4000360811e9900029c808806af8c02d83f7e5c002a1058c0002408065ad001298800a,
  0x2d3b0004c1a2ff8007e15b0c40008080134f00400c807008015830153e480bc080018d0640ac80e2080007f01c290801402d818007e2de6a400d214c88800120800edb038f6c8052080065500f3608012022cec008a080577d0009d880541eb8800044080146f0dd7b881203db7d8002208052450006248032439c9000120801231013834800a0300d8003e08084cd00034480467650f000300801ac9049f5080fc037608009c08005e70030c08068086a61b0000d08030b6645000881bf9000408080056500eb50802a0ab72c00504c6f9c00523882a8041a049644002c081248b00109c800c232d14002206a1700008080d16b0007a080a0434a600008081f3a9000370805a19ae9c001e0806dc1000e60802a53b8d400100801387362cdc800209024eb00002880180801105020098803608001b7027544802a08005db009628803a,
  0x933c540254148c5400dc3017ac0032274880045c0800eb10212c880040800481011340800608007eb001cd48020630314003c08050030050cc80766ca89000e00801d8709ceb080b2682f5c000c080072708d0fc80240801d6300c7ec8002103fb800126a570c00840802be70006dc802446793c00780805723003bb4805208078970007808018080082918c8d0805a08002bd06416483020ae3ccd00000880c605f2c4007010a7cc006e08012bf000d30804c080f8d7000708802a58ce54003c2cd96c00fc2603dc016409aadc3000014826e085640d000090808c08005ab328dc88094171510001408640f1000028800401ae20001844ae70003e08294c70000dc801808001af0bac74801e044ff8004202434c001c0d434c01c2853de802c608025930e4cec802404f094007c080382104cdac80421b3738003c0d37400008,
  0x80074b1fdc888006080058f37bfb4801a0761d8001608047230003cc80b408017b319e6e480240800097073764801806717c001208002ef1a55188030766ba8000e081a0a50005d480d208c1e80082080006b080011504931501e808020650012d480040800b6f0031a486d2022e48001ea0b2ac006808052db0090dc800a0800503003eb88012859704003c1be97c002606cbb000580801fb502b9e0808c89f2780006080244100410c8012117b98001602bd340026080019101e3a0803a0803ffd01cc8c805c11a494000c3a7ee4000604d990004e0f5e6400480801ad71433a48052080006b02cdc08030080159b052620805c35af58001e0d849c004e0801307002530808e16da84004e74e0c80080765e3800280806631008b68803eb99d44000c161b640030080dac90006a4802a26828000160801feb018a14808a94adc0007e,
  0x80074f07bb3881300f6fd801ac2a722005f80819891000c3080f0080007f1374f08014080003d080011912d8390034080130d001d40800c080175d1311d8801a38287c00468774b800360802cb30124a48030080ae4900036c8038172364001608007c30f4b00804808003b90106b08038080005932600080ae0a37d4000c2a8a34009a0993a8008c0800125030a4080520800c95005064800e75dd80005401fad8002208005ab00f8f48006054e28000608005b30339cc814403d854002408001250348548038359abc004855d7ac002408135c007e086f7a300009881300800e09004c9880900801af3000a08803008001c994798880ea080135d000dec83ce02867801c80800d8d01017880607f2808011a04f4a400107337c400020806c730003708040564e70000808018c70063e0800a04b42c003c5a3c2400204fd9b400d201bf100004,
  0x29c1c0012030eb8006e0224cc00c402d72c00c20800cc703ded0825e0800bcb21bc3c8040dbb43c00e638306802a40802db3034a40803e0e86fc0028080015d22e534806621a33800060816b410003cc8020288a0c0018080cac300064c803a08fca73000018804e080a1b7001644804a16f88800ee479e8c0024084204001a4623d00004080399501e6a8803ecadfb4003008026f5000ed4807808003f1018bbc807c0800a2109bf0485460807ded00c85881a008048e5000788829e0804541009f84802008009230cffbc802203a42800260802051013ec4800a08019fd00fd688014096d315000010801c32bc98001e0802f5101b15c80980811da7002d94800c47798c001c080074500ad1c800c080020908badc8060101a6c0062c58240001e0800223068e2480480802c2f05044c802817df540054088d1070000fc803808021c10d0f0c801e08255a9000cd0803c,
  0x8008f900d20883464bcd1400f80d92f4002a28c378003a0800841002a24801a058fa000f411d1c8003e3511dc03fc0f6b44001668a5e8000c08008e1303f008062117134000c08ec87f00001c80220802ddf044820801a922474004e0827e690002f0801608020b10042248090080058f02f3c4800e0809413000fb880060cd81ed000004805208001cf1b5d788002a31f54000a0a52a0006002d2a0003c0800511004f6883380733a8018c0500e00004089d63d000018803c082dd0d00012080061b1dc4001e0800a9f22b858802ab45fdc001eb0b2d8000808044ad000ab8805e9c15cc0014080614b0057a4811a08002e3080033702e16100769fe3dc002a0806ac1017be080c827b8d0004c080b4130002588050d5c66800042ed19000260801159000f4c806c0817ae900062c80040801b4100ad4c806c0800dab193e5480b00230d40088,
  0x901671000038807c96ebe0000608046a900c3cc8008019c5400160d8c1800180803b530107b8802c080016104caf0802a087ec3d00002c803a036a08004e0e9e440036032940001e3ec88c001e08001eb259db880420c975c00140f0dac005a080137b001a1880f06a2ea800d204c5f4025208006fb9c7540801c1102680048199638005408006110030f0816208088670095dc8008d6def404c2031648000a08005ad00786c8014665da40016080021d080033701df1100120a569c000c08027b90008ac806627ed78000c0808837000b1080300d4f70001402b8c800240808a0b006aa0802260498c0012199998001218528c005a01a760009c0800d032248f88056080667d0065cc802a0800c7303006881380df808002e0800313135c5480301d21dc003c080467f001104805014509400ca1c4c10005c,
  0x8256c70001788012083d3610002bc807008045bb002d9c80b6040928024a080016f03c2948260081d9b300014c831028109400262b53b80022080017b06bd2480061455780032080007f0c3dfc802a0805f990220008030086bf5f0000a0802a080e749000b9c803a190848003e0b19d4006a08007ed00dd2880b6080160f00517c801c0800259751f14802c0801b05007f0480280801381027d8c800201ca7800581e8658000c080266f009ff080380d520002fa16fdfc04feb37c70000a084129d00003c803207c3a8001c700fe000600800f4f0382e0800e3336c4000a223bf000066824c4005002e26400102317d4000c08034ff0154ec807ea57e30000c080058f08007cf0032290020085928002808003a10122b88006080702700036c800602985000140800fd10677988064082780f000060801a08b1e93000014804001d9dc0006080003508000f10848a100a4,
  0x85f189000038802a0b4d84004808062dd00248c801277fec000543b66480022080a56d0044dc802008002f9007e2c8018080551b0316cc804c08000614920b480080f820c00364b25f0002a1825e400cc0b22f400fc08002a5c8ec7c801608068990048c0806e33f4f400060800b93001988800a080d9a50001ec80fe4a4518026a0801537068e0c8018069614044a08000530600708052038afc0012129b280024080d37b0002a08060080463d00306080e432fa180048081cdcb001278802408258950003c0800807c21000165c0f94006608000e9019ff880140800653005f90801e080366b000644803a0800013080004f2dae610030051c00000c08042c5000e8880f0294e880008080036d004a98802e186c3c00060a0230001201ed2c00380800ceb001c1c808208225bb000918800e0809f53000544803408063c10004ec80c803541c014808003fb01da84800e,
  0x80005920a828800e02e9040040080a3ff001b54804208003350ae9a880120802a8b0d47548002080184900215080403e0a900066080042d00873c800c0819a9300018c803c4011240074080061706fa4c80400ec574003208001eb0a85d8801208198eb00044c800a112a1000300808c8f006e70800e0cd7f590000048046080166f035d78801a0b749bf00000480280b265c001e081552900154880420847b0700006c8062cd2f40008e49eb4c02e208006c506b8e080089ebe70061c9f57d8006006ac98000e0807b8b0130b4800634387000280800ce3001fe080ea08511c00240800c8300198c8008080349d043ab48006080351d00218880242620a000280bed70003652a4fc004208001850772e0802056d26000120d75dc002a080021d108c88804c0803d21007050800c0800151018df8801e080064101b9cc80329099f8001e291f1c00541330dc0036,
  0x80574d0007388006080cd490046d4807a494788000a080026911ed4c804408539f900007c810608000df5264d0818e2a34fc00f4af227c02be08c3d003029245a400060802db50055a080462efc5c00020808acb0044b08010531b7000a408417fb0000e8806408004190288608012086d1c900003c806207cdc80028082c587000138800208001c1008f5c806c080064708881c801812dc64013c0801115012ef4802c172de4002eb05d7000500800a9900823080cc080e419000d5880c408002411a511080740936f80036080035900bdac8018080120d07733c800c080d279000634803c080197902137480a608001250dc9b0800c080a1290009a8809c14b5c000e682b0340036460948001208006b9006d9c80040800a6f00588c802408005c9008fac80180800dbd13a3dc8030065c1c004e6e8638003009076e3000018805c080010109f4708738026720002e02def40006,
  0x8013071a59d880f01cb398010608019971eeed48002080cb5900392880b408005ad0042a0847e0ce82c000608016970146e880061b6c6c00540a1eec00140800a670084dc80100824dcf00048c8014080357700043c80042e2b640018080103f001794800285dc18001e080102b0459c481780800d1f01901480660801cb50015c0802a024a4400600801ca510b1d480f2058d4803d6086fab70000848006398550009e054c64003c0807577008c0c80d84c3924001c0800a99004fa4800c507144001e08696a100006080680939049000010805a3782cc008208002a10bffe8802ca42b4001360801bd108c9ac80082083ac003a08a0f0004205b4c4000608066410038408012095b9e30000248086154e5001240802cad00d6c8803826810800123c359c000a08016190047a08020080146f0daa208046084425b00021c8018086c8cf000084808a0800469058b30803c,
  0x8000ad06b2a48038080065301c28c8016025bf0013e08019b507c0ec805008090fd000514823a8da900020a8aaf9c05340850b9300013c802404decc001608d10b100003080240800233011448800609a2f0300000c800e080013d0279a0800444971800243b6c100002082cd9d00058c80160800061063ea08020080089b023120806a080131900cbac80023688d800100dcbd800480800503b53e48805a08008e100d7648072080f7cf00024080687445900028086416f000120800c0b6508009601cf5c006c08002651d7a5c805c080017b01aa04806c0800bb900221c80f407629c05d0080503f03555c8176080079d4e6580804608020770055ec801a0800043406dc08012104fcc0010080286102fc648012080010700e8c88032088d2cb00002c8052080f9a9005e5080180800a8b4cb960800c15c8b80078080163930a638806e212e2400640828fb7000a8c8068202b04003c08013f30029e481da,
  0x8674c500006486426f1658002e05e1c40014136a240016031d58003c01fef0002615b84c0006db44480054b3fd50006a01f5b4007e080025f023460800c08006bb02a078809e08187c900224c805e08039a7009870800e09f8a4009c11951c005e080243d0a49408006343fd40096097781d0000188006908094001835f3c40018b7f36c003c49b234001808015c5002b74800831444400541552040024080016100c36480ac08004c76169a4801a08354fb000428838a08023530069a4811e072fd801d0080062b1e2ba882ee080087103629c80041d7ce4001a08002c5009220803a18c90c005608039910005c080be080787900177c80060f9f78002c098ba00022047754002425f494002a0805bb1002d00801217c0c400069491d0002c0800d810027b8800c0800b2d02b16080280814a350006908072,
  0x18460c002a08008cb0067488012080058f3fbc74807c0800fb50054e4800c072714007809b61eb00000c807238e3b00042080160f01a9c4802408032f301f20c805a08016e50071708012071e2c0038083ba850000bc802e081718b0001e0801e080492b01647c808c0808951001dec80ac0198e4005609957800220800ec3095bd480f2083d5790000e0800a98d714005a0827cd300031880540804b0b008fd0847a1c42d403445b5554003481e22c00a80809a8b00038480080801a4d136f24800445330c00321f3180006008002330434c080c0083c80300064080128bdc54006408001cf080025f086695003205d65000285117a00050054e00002818dd7000322cf7ac001804c64c0028080039700c1ec801408000ad059d2c8012141b800070532560000608000fb0c02ac804208000a7339e70810208008ad0a2a2c80f88143f401d802e35c0008,
  0xb58280036084b1ed00011c80240b49f40042026890003c0809b450006b880222eade4004208006c500b3108002082060b0009148030067124027a08000ef06ae1880140800a390035908072080b8c1002b04801e026d10000ab1854400246c40a401b804b8a400b205aa8000d80801c8b00ff9081220801ad700163481da0801aad001c8880ac081cafb000180813489bcb8005895d82800120a8ee0500000c803208021af0dd060800c080071300b88880120801bd900112480ba022f30000408000b5087108808408003010e15a0800c023b08006c080108502a3f080f850894000a00801159080100801e080008905af548072080175d1adea0800808030b901531081ea080220304c98c801408050e30043e480de4226480294080bf001b08e0f9000460800565045a2c80422dbb8000ae05484c00a41ca5e40010045d5c0024080061f09d4048044,
  0xca2e6c019e080149f00c19080fc081700b001b3883c008023a704400880d2766fdc003c08000bf08000d301e695002408161050012d480480463540028080010d0f21cc8024080062b01c6a48018080e93b000f6c800c080058f0f357c801e02b848000e080416b003154804c08002e728ea4480600800a39144b6480801f657400be0801d531bef2880ea02721c011402580c007e058bc000a801c470001a0ca3e4003626c4d0008a0803413049ffc805e0804b0d017b80845c0aa2f801bc02f430001a02f9cc001803494c0078080085907c15c803a08008510669a8800c0800313041070802c0804d330064188006080194907910c801c0822cd300060c80560803aa5000968801e0801e6d05ed2c800a080009501e918800203db1c0012ad815000ea08080ab004b94803c01ab64008442607c004208000b3014b18800c080022d05d2c0806008004250088008052080003d08000591a6f95004a,
  0x802f8100096081040802135036cb8802808008e90a5ac880c006c4980024080153d004080800608001c90b1e648062080110b008d7080d031191002607307f002e00800bcb05d810804208001d30121748170145b34001808182c5000434800a060948006e03289c0052080485900de18804e1b71ac00144648fc001e8476d8008204440c00380800ed52df094806026f66c002e16e5b80098080090507e90880280b0628000867ad680022244e840044188e1c003408037ab00809481e0080041901fcec8080082197d000164802808000834b9144800208008bf00a900803601d20c0072595690008207efe4007803d80c0006404490001408088850008d8807206d26400520800da3078600804e0800aa90ba8ac8074034e640054a7c0fc0046080169f01da188030081ca5100043880fe080035500670480a603e76000da,
  0x8002e7014d4480361cbd60000414d5b80062082697700017c805e08032ed021348803c02e920004e0802a6d019df480800216ec07b016210c004c0806fcb0002c48012080035b026508803208011ab0547e4805804671c000e0800c732e35c8801c84cf000066040adc0024579a2c002008005ad01fe7c804208005090154d88016080077900cd8c806c67163400020800b3f382660803a329d0c000c080067f0cf594802c080023b016d5c808208006f151aa588006080010f0e847c803c29868c000c388cbc00320975080058080f2f900052881e0455f880062b8d21c02f40800bfb0488a4801c0c8e8c01a4080064d723cb4803c0453cc017c023c84014a630ec8004208072cb00115c80180e30d4002e1677a8000c3079b0008c08001cd8605d880220801079265194804e650cb8003808c64bd00003880060801c8b0014cc802e,
  0x8002ef41f534803c06e0fc006a883ef000080803d6f002540804208002230377748016080044f039b7081d00955461000010829e080096b02a7bc801824d53c0066080003d08000499a6669001875838800360680ac002c08069e3000c6480466aa26800e40fa410003c023118003e0801c55002ad4800c080310900c9148028080457d0245948008080023935614480ac0800a210e2a1c806e33d310003088f1b000060801f97002414800a080440903849080de08003f10096b4801e0800269d5f138800eb140b4008a01b028010c8aac500140081ba1500019081c0095bb0010408001cf1ed798804808010790dea58811a02a9dc0114034ec4010e088968f0000808150080077953d6a0806a080074ba2b19c803c0822681000b7c80e608241630002f8800a2d288c00020801f49119fb0801608067ab003edc804e441c7800de080078b004c4480180a9404001e08025cd000cc0801a,
  0x818eab0000b4800e08018df0088d880b408003130938208042080100f192e548040800cac002c3f821c00600804c73000bb481de01d65801500b122806320801f0d00748c80a80800eb74fa12c800a0530a00024150a38004a09e11400483fb7c4001e08a0fab00005880060801fb50144c4801e01f9f000125e43e4000409ffcc008c1ec8a40016080098f00ad40803c0803d970006d880420b7a5c000208010030038c08024072b980082082398f000594804a080096b002f20814894791002b40817e9700009880520800b7b17022c808c08020ab06c5ec802828fe84007e080055d300660803608083dd001ac4809208004b163b8708034085da91000198800646e0b400240950dc001aa2d1e00004025b18000608009e307c254806c49c65c007a080641500028080782a4db001800621d0038e0a48ee100000c800808172790004dc8024,
  0x5dea8008a0c6514001e18cc2800660528140082081caff0007f883ba0600fc027692df1803120802c93018eac806c1829f40018083931f00009c8026080227f0b3380802a085e5410000bc801e0808b07000350801c08002930490988048080143b0036488032080037104ba048006080be15007bf880187c91780042044d44000c0802a9700a7bc8066081fcdb0000e0801208007730409ac803a080040904e3a88036080943f00051c803e080040705ed60804208002a51ed2648054058b2c0346080580f004e7883440800503012fa080280802065085710802c080e2c900486880b48e84d0002854a200000208024f50076c4805a080062fc58bf8807e08008710029cc804608019a3088a40804808085a50007b080ba0ac5c5b00000c806808042d30007ac808a083cdfd000118800a080003b567da48002023440005808021970200d0800832890000243b54c8004c01a9a0000e8325740010,
  0x800641016c0c80220840e85000138823c0800d8d010810804e08074b70040cc827c2ac70c00f6086373d00005080340800a4900e3b8800c27ba3000240817f5f0013388044080ce65001120804041fca0000caa1558005608005932eb92c8058080056500ce94802a08003f50038b881620803fdd002b2c80bc080485b003e24800c080c3bf0005fc809003083c000c08ab74004608002a506bd00807208038ff000ccc82c608000a758f4b082d0071e700154080526d00097880060472d4001e080011b01a40080200801d4b010fc0806a08008db003f6c806e1372300004080080f003678806c474690003c080010f080061f00dbd900140fee70004008051e3004050800e2ba3e4002a0800bcf118d20802a08054eb00890c801c080003b080024b3dbf6d00144536d400820801981000bb881040800dbd4e2d20801e31be74001cb09934000c0a995c001408024cd01b1348016072f00003237d5cc0012,
  0x2cb5c0078081e6370011348096354ae0005a08001cd00fbdc804a7c90d8006401fcb0002404b28800380236f8012603c3bc0142031218001408002c5604fa0801c0805db9017a18803e11e84c003408004eb0041ac801208001c1015720801408001c95734d8801e080a72d001b44807c2693c400240802ec3000f3c802c74c3840004074ae40054025a040042041d30001a08660ef00013c80f608044590093d082e6265a4c005c03ee1c001e0819500022080023b08002d701d2d500ae08032d1011f108002d77e7400300801d87014b34806a07504800b4080011b2f65b080b609ac623000014807c080146b13c614804e080909d000270802608004d50800907002e7d00820495c002480a7cf001da03b0840016080007f0379b0802654ef3c0016080f367000168800223580400100802e790326348048080002f09c23480c6100004f1469588056,
  0x807057007608802a080008b08001012acf25001e0272b8003034768800f21fb0bc00346eb614001a08016f900132880160802b27076854804a080029500f2d8802838fbc800440e45800012908f44001e053a2001300800be900444080d208054d1000a2c801a08009710192588016080091d00612c856a080095f19b348812e07e16c000a0803d3f0164b88032304d140028081180d0016bc803208000b308b6a0804e08000c5221c74804218000079b41c0801c052e4800a808003d72456588002080015d0d7d7c802839069c0002080894d0124608090082c40000c0800bdd3bdaa88036080183b0a5de4806c0c88bc3000004803c0b8a12700000480820809751003cd8801a0803bcb00185c816c08012b901b54c805a082e0430002b8804808058c7019b48802c0951400018038990000a021a44002610f810001ccd8f18002c08071f5001e2084200800a6712ef6081500802eeb0030408022,
  0x237dc8002001cbf800480804c1500d618805408008ad01250080b402ff3802040d3330022c08002e7015e28803e55ac74003a0897d80008a99328000a05b8b401140801b47009c3c8096042b70008a0ec6f400961eecd00002086654001e08003ad00c01080060811be7001edc80d60801a2d0a41d8805008013df02bad8808a0c265b1000004801e081478001c13ab5000301e237000660800b1b004ca4802c020d3401660808bd9000420806e08005cf03739c810e080a4ed001148867e8a885400e40b5334001c0801b05002274801e02391000480800fd100c7e0800c0802a9703ab488060080000b080035b26c5c9001e0800d69003804801e02f490002cd0b0680006081259f0000dc802808000e5074acc8050089700d000104800a080011b080024b0bcb39001208015cd1104b4804232b80000ba080074f1fc9448012080094904f788805c08006651e73f08094,
  0x51768000c0802923097ef0801827b2e0000e0801b59031d5480b8083c8f3000054808c080021d04b76480700865099000054853c056bfc03ac081d393000174801abbfcd8000a081d50300012c804e08002a500c978802058c9880040080af9f00094880060801b37000c6c8014080440b005b04800403a974002c2e2b140016afb978002c080043f02f15080a8080e7cd0002c080606e818000ac508ea80014b0cc0000580801e710616b0803e090b1c100001480520800a7f001b90801a69a41400060801981026230806a117c5400128bba9800380ac25fb0000088028080009d029b68803801fa68000408019490020408024080022302dd98801e252024011a08000c508003df01a2f9004e0f1644004e0802903009f90801a03ff74002e01c5c000300800419b72d6080363f24b40062923e70016c0810e71000d088126080521f0048b481e608005a7464dc08024,
  0x81d539001a7c807808009d9025d6480b4029b44001408007eb002d8c80b8093ddb500000c8024020b5c00b4ad8a04005a08009051a4b408026084d2eb0001348010137304001e0801d1b001128801e08250eb00009c801a080139f0819e88034080002f08cc40808c08004270046a880282255e8007e0c18fc003e0ba4a0009a045cb406507c98a40016080009d0b8b60800608218dd000114801e061818000c08012231d4c00803c0802db3051d38802a02c70c004208000fb042e7080321115bc0018096ad6700001c80a808002c503442c802a0bcd280010033558000c1467c00062071324002e080336b0059a080ae01d3dc00d208007570031208018088050003008002f5006090804a0800e7d03a324804009becbf00000c802c0801a4d00550c800601c1480046908604000610003b3005b8080080809b7700e2d0804c080518f000558804a35e66c002e,
  0x80700f0004dc8060d099c4005a1d6ff8000c08053ab008570801e0802a250025e4801c08015bb00cce480420cb0580530185008013c101fa0001801e1b000500a8d700042080175d021a4c80420800f0704b96880e20859c6900012c807a080163307e4d080420800d01001bf4803c0805f47000284800411c4b400c60c60c000140804783011828803c2c8ee0004ea9d08c0004085e6bb000054801401d504000c0b4e5c000a080490d000dc8801812dd28002c08017270050208172080207d00db0c8096080063d3526b082b2c1721400080801afb031664804008001990800281029755001809882c01400e974405c40809f2f000acc801c197cac0042080127d002ad880243a82a000500567400042a626c4002a08014450037a88012200b0c0040083e3fb00005480261a6d08003c32ce00004607b114002a0801f9d00b5208006,
  0xaa7bb5000008802a01d5ac0054084bcbf00025c800c02c164007c497a6c00560fc530027408081530026b883b6ca7c5c0024080052906dcdc805e0bd10800d208061c900d20c80f608004090112c880180808fab00019880900800e2107c068800287b0d4008a08001670b4680801e0826c1d0000ac800c080098502005c804c1e821400082e2ab4000608029c30c1e988042151274006408003fb003cb4804a779608000a0803a27052374806e0800853059b88801e0802ec100055c801e08001cd1e961080720a2c040010080dbad0055ec801a0816bcd000208801808036cd027e1880b27812e4035a08136ab0006908020080024b015fd0816608001610254f48156085fadf000048807a60fab400d20803c1f05072080b83504f000e09a009000700800d3d6aa0d080902a1050002a082f69500012c8032349298001c0800e570d1ac080b6034544000408012c104d6dc8008,
  0x8001fd02a5a080180802ecd016b90800608072d900096c80060803ec500b418804e8a9ad4005abfe9c8003c08001f32b64d0803c080d82f0004f8800c2507400030080048bc91f2080380814791000970807e08004190056e4800606d8f80040409e7800082dfa58009c080159b0066e0800408009a9016d58809e08032b700071c8030102a1c000a08000f101e8888194080010154a6408028080a0c900033081c8115aa00732678b94001e4e5ac0001808017f5024c30803008003d7639630800208003cb1510248012080939700aaf8807606d0ec0008107ecc00064c8d0000900800fbb00a4208006080059900b984803001a86c0028814284006e084fd59000188802e0846ad10001bc802c08006a106c3dc800ca0e5b4004e08104bd001660803008000b51b0f80800a0800427013fec808a080157f0021d8800c08001bb2072408002035294004e0800c0b0042e0800a08030fb0073148002,
  0x8016b500a76c800c08030d1000944806a149eb000364fc35c0020485dd4003a0acb300026080b1bf0043e4804608070ed0043f8802063c3f8000a0801223001854804e08001a5055938812208003e500f7e480d00800be116b0cc810a08007c304ec70803a080083300582c8012080083f9bcd7880300800fa30ad2f880240802cef0046b0805408069c101b52880e018c14800580800047038748853a0803cdd0220a4809204eda0000411a4f8007a080047f012c648004082c57300039c802c082982d00023c802e0800cbb435e5880386ac59800a2080561700086c801e08042230039e8808a058a0c00040f2a840018080071f0ea234801808019ed01b7d4802608040610077b0805e40cb24000e080e1ad00012880340800b2d5a1d10802a0b81ac0014080391d00d834808e080c70700067881f4191b700330082c72b00019082c40efed8009608003fb0190cc807008002f5062d54801208005cf0040f8803c,
  0x8010a311df9880702acc18002c17dd300096081150100135480249c5dc4006c0296740046a5d998003c08231bf000480802a063eac0018086ffad00015c80087c65ec0006080245f103520808201f1040066080048100d6b0808c08019c703c98880e8502b1807640802e3f000560800608008ad6c479c80720806e950060b0802e08018e500288c80a202f610001408046e5002618800a080004909378c8038054c9400524a268000080804ac300049080426d9c94005801f56c002a080158f01270880266b8ff4001c080033504ef0c804e08008a500c4988066080003d08000d3065695011c080073701673c8240363c4c005a0252b000160803e6503a5cc807408068870004f480d2293fc8002e595554001e080ecf5000240802c241b380016031e8400c6082a271000150835c08019330044c880ba080202d01801c80d80e3fe4002808001df0198848014,
  0x8101f5000978802cb39f500022080025900ab0c80120801ce1002418800e0377240076080026b063c608084080023b077d188060023b6800da60a654002806fb7c000c08000e5080025f01467d00362d6330001208362870003e4804805903400d20c1038027008013670562f884b608013450443ac804a0812f910024088018048958000a3e838c00a808172f100012c803e08001cf433598807e0800b5d0eaebc80b80800a930f5ff480085268040040028a1c0008080004f08000590667dd004804235c001e082b64f000a90801ea4605400420ef8d0001e2bcb04003a116f4000c828411000107c72b000088a1c0000a808018df00c0d080dc08004d50800935003a9903e008000b518afe8800a082743d000f5480a208003352bc3e080500fa240003a0361bc00240405e40032091220002a0805a4d0019dc8166080011908001b700ed010174080018d08002570402190008,
  0x8069bb01978480a2636158003a0800a8b0048b4802a82c23000140c69b800120800a132dfb1481980803d6f002cec83be08002ab007638809c293f4000560ce46400580801ba70075848072080198104b60080620801b9d0038a480d610947002f44b2238008408000a308000b301bde10012080eb5b0010a4800e080f84700026080220a5b1c000e0800dff23f800800c0b62125000008801808003470119d8805ed36dac00980926ec001c08004450071dc80020a42c1500001080040818c710011e8805408dc600050d8dcc003960809883008ee482ee0ee4f8001e0802d3b01b74c800408084a900f60c80900800acf26fb4480ce02f848017a148d5c00a2535000001e332164001c0d8a4400380744ec002208021dd04f27880120801d69003354800802ef1c002e081afed000dc880300800fb515efe8802a08000a705775c8012081bea700105080080801475004ba0807c,
  0x800f4d04c98082e44274380088080003b080023b0f08e9008cb5f27001ae080022d01190482de0aed7fd0000088054092b3b9000010802807ab80005401d68800b4080007f4e3cf0801222b564000e08001b1017210809426311800061124f4004201b67800aa0ed3a400120806785002c00808a0800737065e64805208000353d465880140957bc1000020807801f8700076267ce400f2080094906ede082c40825a2d000b6880160800281755cac806e0800b99003b308330080003d04c190800a08049e5001bfc80249df0ec00382ffecc00b2080b4c7000fc08020080305b06e500800a080050900bcac80202f18fc003008061570011e480700800ad90093848120080036d007c74814403fe3400240806971003ffc802a08ac18009ca7ebf0001a64e37c005808008590da45480300800359030ffc80320800607003db8803408000950231c0809e080258d000e9c8054057b3c0030,
  0x80005308003b30de99d000c03e19c007e05bc980026ad510c00100800c074ab6bc8072ca1dd800b60800abd00341c80781329dc0018080494500467c801817689c006a050d18002c0808f99000f80802208014b70063548128080316d0095a4835203f108002a08006d3bd8544806209bd1000c4080004706c16880540801567009f008048080457d02e7708018080035b06d440802c1678d800160816307002a6c8072080c6dd0068e88008080179b001e58806c08000e9080032908b791000c08351ad00018880280a7c580074085ea001860a85cc01920615d0002a08002f9021b6c80580800b6f00f12c80024209580058023f2800185774b800746db6e000040801b83001368801401bfb0000a12a71c003c023f4c00782486ac001e0804369000588801e2a063c0060baf8c4001413b5b4011806d614001e151d280054,
  0x19b90000833a6a000040844afb0000a8803c08087c700c660808a08002830b18dc801e033270006c469338000208005ad00314c8018b6ce24005403229c001608003b30303908012535c2c000e04bfb0003408007c30ca728800608011d12d4bb480080801b6506c1ac806014a3f402e008017b30e06dc800e0903e91000010807c0d1d18001e0d9af4011c02f93c007e08011e7001b8880780b53b803e872c738001a02030c000a8681a0004208206fb00065480180802eb1000684802c08103210013fc804c02d06c001e0805a950022808036322a6400200800b5701976c8004080271901874480180805ba302cba4801406830c007e08029050005d880b4b0acb0022c7eee3800480800af302914880f2a38944010208002d704ba4082dc0811b67000c38807cd2c8d0009608039fb00093c804208000bfd721a080546151f80036,
  0x1f04d400a60613c800123ea714003ea5c1e800a2080010708003a9016d6d0034080a2c5005d3c803208075d900135880e20800fbb009aec800c08971690000248032080673f0004788084080a793008770801ec51b8c001208484c90002908048080410900c6e081f20ca7d4006c08000350653ec8040082d6d70002ac82e8035754000e0b23119000008821c6d2880000c08039eb00ea0880540805f6301f940802a8d5e3c005e0807ce50003f0806208001a303aa54803403084c007208d61210000608072080d74d001c8c805a32f26800140800a972058e080ac08d17650000188074080013318182080e808018e52534d08044255c38001e08086b70002bc801e08003cb03caf0805e39b664001408005d5072a0c80f40aa2ec006803b674000c3ca264003a073968006202ce840004080028d1b85a48114080079f0282e4804a08037d50005e08448132f9002b408591ef000088801c,
  0x807a5700695481140800bb701e384806803a63c0040071ff40002da0cc8009a01f5fc001208005d1005490802008037ab009fd080ba525d6400120800049419548c06608007d300a21c81cc087d8c700003c824c08004e115e97c836c1da51c000e02c7c8003c08006a300341080225854ec005a27f43800325b17a400c40812adf001524803c6b409c01740800c83005c9480260e6ba000061d582c000609f2180036085ad5b000164800a08ab8050000488062080011918b324800c080252700f934801e08018ad005cb0807808000e508001250923c100600467800084a10d0800460919719000024813208003a9041b0882ac075630002a0806251000f6c801a089f26900002880660821eab00034c8042080be8d0008c880e20ab6cc001a273260002a1a20c4000c38cd640024080028d038edc802802c5ec002c060c7400406f00240038,
  0x5d85f8007a08e6f6f000014803a080052f0f71d080028373f40018326bb40054080b2c700091c8262c062d00200080014b080021d01eb91007008033cb02ebf0805a085d2450001bc80240b625c0054080aa35008664809e5f7350027a08005bf383cdc802408020b900b964800c100006b898b3c801a08003d7064918801e08314fb00010c80820801a7d014508800ed36564004834115c001008000a7054aec8110951cc4000c09e56c001c06696c009208008cb00374880161471d4001e0f492000140845f4f0001b880180809355000508802e080bc6f0005648054080006d312aec800828d5dc0028b2a25c00bc08025cd07736c81ae0800035080011905ca3103c8170b40003402a55801a6082823d0006ec80e408005570253b4806672f4d8000a08945ef000024804e08e96800540800d1f04d22080780800175046ad080082a91a0000c0803f7d003338802e2ff4cc0054,
  0x8002ab01566c80360c0fd800140807bfd0007f080cc080179f0098c8823a0803413002df484020803bd7008b0080100800fb5037320803e0e936c0042025060000a08010c90277748018080a12f00bb2c800671c9d0002450f4480012080028336cfe480200803c97052994802839302400721614f000c20800fbb002d34810208010b13c741880a808001bb080055701a499005e0c8b5c0012083a1800e00800115023f38801014971800180802a4f00b7a88012080004309594c80080ed09400ee200d18003803f038022203de64002a0813ee5002290803402fe08003cc508b0001201ad6c001e0800115058d10803c097128002408011450da790801e0800e6b56d7ec800c31be4c00440805e310085cc80240e6f24000a098c28002408002bd007cb080960a9614000208000e5080052701f0610094a84b48005c080102101a24080b2254ff40012,
  0x7d20bc001e0801607007968809ebef9f4001608028bb0214808032aedcc4014a08025b1001b58811a26f074015c04162c006cbd1f1c007e080016f080025701a81900d609055f300005480c86e49ec006a082cee7000108802c086260004c0804f91008118807408034af03a52083b40800ae703d2688034cdfb9000121965840036080914500af808032088b91900010c803008099cd0092a4800a080023320e0688012080097100e124800c080224f0209f4801e08000e9263c70801e098184002a080900700c5a08024082156f00073881d009bc5b90000088300080028d030e08806c01a96000d80ae230010e08005a701da8c804c08001910bfff4803c2bb98400201d357c00340800427037fa480600e1474022e60bac0002c54bcc8003008087f7000208800408017772a3180805601ba940016080024135dac8803cd3e150004808001cf00882080620816699000494801c,
  0x25b6000f008000e508001df1a7b410044978bc80064080276d0022b0801808003f510044080140801381000e088030080023b04703880120812d6f0001048082080146f03f39080c20840e010000d482c204dd7801700800bf5001d188126050b9c0210306cf4011a0d2878001c080092507fcb0801208011c51966a4800c080abf50008348062082136b000cb080480805e0d00b2c0801804e7d0003a082abff00005480bc0812aff00035c80540e07440022080e22d0007c8802408004bd345e70800896b5600088546db00006080111539e2a48012080081500efa08030080089f03ad40805c080096b25026883fc080091d001f3080e2060b4c00c80b842c01ea1c717800c00802405025b488110019b280066060e2400280803ba702b7f4806e08003050870b080061004b4009608392ff000118800408038e102b470806c08000fb080034706aed9001e0800c6127d3ec802601d4700004090f780042,
  0x8009050461a080740821f73001228818a0833f730006fc83202786740048b78be40016080092b012558801408034d3003380806a79c62c0084080026500acbc81346b578c022c0b198401ac21de1c007608000670385e080080800abd002bd080040800397003fa8803008001670120488014a3c0000078080143b00d2508058080534b00af20803208016330019cc80b808035ef010f74800608000b54b768080320e7a4c000c0e3044000a08000df08003770527110018daa6c00008649070006c08000590860d8808a085fa0b00002c804608018670034c882be0363e40680080565f00077c801e08064c7000380806008008330193c0801687d044001208244e70002d080180ba6c000180853eeb00003080743f5a880004189720001802817000923d31bc000408071ad01b1448008d19174002a080233300656080120805a1f0003d48036080664100059080360494240022,
  0x942100052080023950052c803004a27400265311a0003c1f4348003c269350004e14c9fc002a63ec00001e8086e4000408000c70144cc805a0802d9d0050e8808007df18000c537a30002401c1d800400800445041d7880140802ecd006d00802e0bb8b40002080051501a6e0804e8260f4000a0800c1111a5d0805c08005db00e7388006177394001857ba7c00960d49b0005208052090066cc80863a4a2000280803517001fb082c008001b10800347015791030a080f02f003ffc8036c59eb00024c6658800bc024c50002e08012730098dc804208189b3000c30802021cb50001608003cb0296ac803208003550045e08054086aa7500021881e4080001f08006fb08a4510224263108000c0803e87001d30800c1eebd80018084964f00005880040835a710000c0805602361400240800061080042503574d00220805b4b0181988084080197900c3008030,
  0x83dc6800d601ed7400c60a143000320802345006e5c8034021e7c004a0800e6b4d3e90805e0800329d93cd4805a059280009808597050000708454207978000c08112a900387080e0081e6110019d081c208004490053cc80e20800977079008809208002dd00a244806408393350003fc8044056c6c00183d823c003011600c000c03bd4c00a036d07400601000011118bb4801e0814f4d002d308036698784001e08024af0e98388044080004711c600800c020f4800580801bc51a0bf880200820f83000a58802e0803fbf01b84c803e08072f500d52080160800511320ed48056080009d0e9e8880cc05a490001c3ab588003608007cd06045c8018080058f06549c80421c10b800080826fb90001a88006030a4c0064080b705002a3c800c080d4ab0005dc807a08004c70060c8812a0801da501bd8c81e006c2dc01ec080098f103d7c843e0800013af8000803c8a1a28002c,
  0x2d3144004a09636800ca0800d0f27ee44801408dfaf9000014803c09989d100001480d6b67ac800e40801b7f0008108008701de0001808011fb16745080280800565109ce0801e081248b000444801e318c18004a0802b4f0059fc8024078784001808b6209000044802a0256e80030081098b001e08800c08005990e1730801e038c0c00280804faf0184d480260803457004b38801608010a301cb9c80801c12240066080125300c1c08076081df8100062480480808927006c84805c28bee4007e05bd5000ba0807ba9000acc80d208005ad002768835808018c718b898808008004a900b9d883a8081180d001a38808a0391b4001008006c503adc4801e121f9800063596f4001208016c3013638800c082440001e0801d7b001e6c804208000170800139d5a981003e0803e090032e4800a080042d007230803c080045501b018806c3eb3e00014080082702942880660869bf5000074800a08006cd410dd88008,
  0x31da000425b0fa4001e01c020003c1225c8004a55613c005a7b65e00064083d679000108813a0800a99005324800408001a50a0254801e16fc20001a06a8d4004c080127103d4f48024080c1330001a4806812d774002e080ff850001e0801841ab7000ec02f9180070080060707f038802a08004ff013eb48026690ab804f2080009702e33c839c071f6c003c080493d000bfc80caa0b390001ebbbe340050080072701f03c8006080d56700066880040802ec100468080240816bb9000528802a08007db1a1a5c8026699c68002288fee40030080023308004c700759d001edb67c8006008008531741f8800e08019a3001d84804e8611400036080522701689480221facd00020037190001e274c3c0016080bbdb0001388012080dfa300083480840a0fc9f00000c803c0ea534003046b2ac058208001990f7da081c2080138b32a9248018,
  0xb52f002b4a3f02801a40823f5300110082e2683cbc0088033eac00180808e63003c6c80aa06de8800460eb494002a08000ad014cb8807ebe0cbc005a08003710055c88026081cc25001204800442e1fc0050080062f1d92ac806426499c00320804b590003f88030080071300c008801e01b40400a00f12fc00140ecb94009a5db7c000bc038a980364192a80012c01b378005008006170057f880280812f49000708803208e7d7500006480b2080082904b39080200801231000cd0804008001df008310801e031dac00140802a5f000d548076080016f080028704962100b0080052f07960081540806fd300d968814c080101f068ec080280800e87023370800808058550048e08078080085d002110803c0b17489000008803c0801bd9085a80804c0800293083f8880140800fa300454080944a55a8005c08214010000e0816e2f946403fa08000670431d08086080683b0045dc8052,
  0xcf428c0028059364006c0800fa1004a7c8006032d60005a0803a1500fb94801a3f32a8002e40149c00620800bc3004018801008236710002b8803c231780006839565000d8080031301d800813c080007f08000df7ea519018808009d9004f48801c88a7c000440846259000478801e1a618c0016080009710b5d0803e080483d00122c83dc081460f000c6c80e0080062b02b81c807e15f0e0006607cda40010317b2c00aa080157d001420809a04d7fc002a080015b00dfc8800e0800b47004b5c802e0801fe7000a20801e094030500000c80680803e0f0132dc80be081e955000288810e0f1b540006027930003c080058f02d9a880320804ac3020dc480120970b3700001080760800827a88cac80aed9f128004a28736c005402f44c00120c2038001208072d7002194808e08031430008e8800808021f10134c880640822f250003308038080040f2ba14080460840a410000848102,
  0x81a23d0001ec807408ae59b00002c80040800f67007cbc80200813a1700055c801008010e703a6ec802c081436f000404800a4dfbc8018e08020ab011674806c03451c002a067310002a0801c8102f71c802808006cd03d0d4804a7a3ff80034bf5d1000029deb5400a67304a000480807f00168080244301194080e6b7c014002208019db0079508038080004708001e735df4100ca0a172400c601d2e0049a08093a70080a4802e08b6af100009081c25dd76400080800611012d348042080415900f0b88004080ce150046b0803008001cd03fcf08054083b42b0003d8801408012cd0db1c0804c0806b5f007788801801a808000808006f738f998800c08026cb0007f0801208002cf5a2aa48042b817c8002e0800eb963afbc80267db000005a080025f012bfc815c110c7401c0238e3c025808006bb52d904821808010690038b48018080236b005a74800c07d80c00ac08067c1001ee48020,
  0x80bf71000130801e138c2c006a08080cb0017a0801e08095b70001ec80ba08131cb000870810e08001eb076c8c802a86eb00003872ac10001e3d9634000415cedc001e2a9a50001e4f9d64005c080451304ff94809a080166f000f18801408005b301664081a40801e6d001358802402609005c202ee0c005c02bb4c0054447394007e0800a7b0016d08072589dcc004c080025736c39c80087f276c007e080134f27d658809008074b901a7888034080051b008340802a512bd400200800eed22831c80300802e37050804800a0d1118002608006fb00588480160804859004a40800679ebc4003c2c9d9c0018080062b01e984800c0800a570ce3f4801e08003df0121c8802408020ff000ff080d40801ce100641880ca0801aa71eb5d4802cc950b400880292bc01820800989007af88172085765f0002948212080010f08001bb010f4102ec0815fe90019f8801a45682c00d0,
  0x807d7500230c8006596000003a094bcc002008024c51194dc8016080010725cc2080140800e9b20e4d8806a080e1310002ac8038445ccc006c080091d0b2c0c811e08001396abae0825a0281540084026bcc00e208008ad502ce0845684bcc4008408024df0124bc80320b50b8000a12ecc4004808b014000c0804ecd000e1c8038082853500094c800a0e6028005c5ed510001006e490000608001bb080033d0081fd001a082001d0005f0802a07909c001c3f58a4004a080183b005630805a0811ea30031e4803c081e67f00037c80120803e7702f5c0800a08004bd27adac814c9cbbb4010208001e723b430829408005270def988390146908007e10f1bc01f80800dcd00281c802e06ea000018080022d174ed08060080008b08001f3099cf1002a08075bb000d7480120800985003b888014080675b007f30801606021c002487a8cc00380ead64001c08009350727748092,
  0x80a3b700adf48044080662900044c80187c56a4001c8187fc008c08004691581d4808808007c9026e8c84ca2cc20004920807a1b01667c803608024790020f0801008248270006308008190cc00094061698005a08030370579cc80300802a010189cc800208038ff01ea00800a08065e3000a8c801e4b31b000203b32300010091650002a581394000e0800f17149660805e9f34bc008c0803c6b02b43c801e08000650256d08016696e64006c08001c102250c807a08301250000c8802808087bb0003488012373cec005c2105840052080ec6f00031882fa080064902c034818c0800fb30224ac8410123374002207ae38004e080030500a374807e0801813054c00806808028610030b0800c0805f35000268801c08013691489e0808c495248002e134ea4000217b71800040808f69000c60800e08018670e4be480640801433252fcc8002080007104e688800c3226a0002a,
  0x82384003008171bb0021a4805408028bd000f5c800c0806b95011a648006080f517000208801e10fd9c001808f332f00001c81360809400086081e1af0001ac80dc081e5b1000da4810e6aa8e003422c0364015cabf504002008038c506efd4801208011a740f4c0801c080041909e0b8802a2c0b14000808007f7043ebc8010080007f08000a70e772d007e0800a675737f8803e07519c002a0801d2300a0b8805a070eec005abf7e90003c080591b0073488060080044942d49880b4152e30001e02b69c00480800b030904cc8028894c3c0048084386d0002f48006080006b4b35e88464081a74700061080240cd2f8011a080074b01c92480d2080b7000e8100000b54b7c08162148eb4003208097f70045b880840832567000050801801aa20003a060c9c002a080078d02c688801a05dc14002a1f4e90001008009a300b610800e33cf640034040a040120,
  0x80a29100018080c808000e57d4df0807e67f0dc015c080034710240c80a003e934000208003b946f4f8804c0800029d03c208002080023b00caac80a008001b709acd48156080010105781080060805cbf0002948008049c840048625304001e17ae08021403cae000440801f75033338812c080017b00b180811808000d3080067901d5b10200080188f005710800c0e35b8001ca72800004e0ac0bc001254a140000608010c1046af4803c080076d036b4c808c0807b7700ea8c800a06ac500176080ab4d0006bc805a085bf990000b080ea080016f018f1c815403ddac003e442d78000608006170162748046325320000e080517100070c84ec080085904c0dc8010080001f080010136d5e500485af09c003005dda4005c04be6c00461cb918006c080413f0549c0801808177110009908024ba30d80126080018d0200f48120080010f013764801a0771b80016b81154008c,
  0x8024dd00b76881aa080a62500472c80302136ac01e0044bb400540800a750033648052021d9800180836cd30001f8802c233da002d60935e8700001c802e3b4dc80006039d14002a0ddd1800240ec5b00006239fdc001e08003ada27ff8807808033fd03eda88014080135d285310802e44898c002a02e3e0006605dfe400380800223013394804e081373500225882143d9320028408039bf0270f880a00b3fb800ec042f40005a080014b1cd1bc80300808f9f001604805e0845043000090809e0801c1902f6fc8016080328d033d688084027780020608000b50df544802808000ad080040901ee7d006c21cb7c00080800e5773c2ac805208003c70fb0b880a20813ba300032480fc0800d4f19940480240801b3103474c800c03d32c0026080121f002210803c7659580066080438b0366ec80840802b690a92ac822014db040072080009502ff40801406bae8004c,
  0x80007f0800239046f8d002a39465000f608549e900006c8128080f20900056c834e2d87c8022620dfb4007208c70ed000018806e04cd5c002e08001a509d530805a08000a708d75c80120806899005928805c08001a341906080a20809bb7000184800a080025900a218801201e384002a08039230006308014782f18002a58fb44001208002a500769080280a9020008ad5c29400722ecd5800c80800d0f0043b8807e0db3bc004681669000860800af10581e481f855732c020e2772a801760353b4025061560c00cc080224f011a0c808a08009f70462c0802448c0180038080010f017288802408000f10283c08040080002f3345c080080b81b000a0025dd000060d6c440072080042553d6008026d0e56c00ccd2809c0022080076d6d6a888002790694003a020a6000361713b400481cbb9400509db29c02ee,
  0x181e6400164004b8004a08026cb00092c806605705803c416668000620800233007c0c80242e0bdc00160800df301e258809e234094000a0800fad04f0988020086511d00002880767522440182102e98001008003a999c7f8808437f620001208098050005dc80c803b0ec0030cb60d4002e203430000e080b683003844800a213000005a08e5b40002345d28001c080031d022e3080682159c000062720ec03ea0ecea002c4088cad300006880c001b7d8005e0802bbd02f1cc803c0801cb5076a9480322f8c4000040805e8b000dc8803608625c00d80a856400180800fa700194480260869f170000a0802236d6a40024026f34001e11ec9800d4cea0d000062ec364002e0800dbd0c4a28804e08002dd0105fc8030055e24002008019ab000914801e0807835005e7080d0b55db00096,
  0x81faab00011482cc111754001e0820885000088804e080759d01747c8076040a10000808008db0d9ae0802a02335c00180801b230443ec80c408433c00120800d795143b080189d824000b60800fef03f20c80220850147000090804a085a7b100002c8048082fba90002cc804e1d9770000c08114c10015f88010081631f000438800e0213c400be0801a5100fa8080183531f000e0080358f005e90809404f4e801d61301b4045001e0ac016608023450009f08048080079d0117c0801a3a3fcc0046080006d080008baf1401001408092a10002f88018080119b00fa1880c407ba200044080015d08001911a3879000a08c97c0050080366b0023bc8070080102b01ae8c80780954840032020170009a080a82b00068480180801b4f00ca74802a080050303e238806c0800c0b001560802008030e5006d60813608021e5002814803c08007270193d48068080df550002d4801c64893c021c081479d0005048014,
  0x800115082968801a142e5c006a08096d30003c0802a080103d02570480062a9f6000240800745005ec8801e021b640024080119b0856748014080271900346c800a9f15780036a91a840030a2e4cc003005051400de0801a93000ab08024080380b0078a8803e02074c001608008bf1a2e00800c099198004208022db05006480020800cb9221ba080ba61730c002a01c7c800281a94d80020080015d00a5f8801669377400541d0c4c007408001e7008aa482c40250ac001051716400604197fc003001e7a400440801993009ca480dc080582b0097a480485813c4018c0346ec034e8fd6000150080017b080026b054ba1001e0803b23002b5c802c0804be9016cfc800608001618339c08018080817f009af0803c0800e5900177880240338b0000449d7d800683968c8001e67e17c000c1dfd44006424041400a8,
  0x8010a30f66cc804408a81f700001c800c2e95bc0030087024900002c808a080425501790880040f13800012080c4eb00015c803c0805eaf000ad480c80800fa118b534800c08012710255a48216080295d014bd080ae08043250013ac80a00842e710005348138710b8c0554080107926c4a48016868530001202532c002408566890000cc80069b11f800800803e410003f8804608037450071f480020800283010568802a01c0c40028035c1c00146b3264000a08005b30083e8802a0821d0f000444806c0800595016a7c80620d32e8003008060370004a880880802c6904870880c6083ce350000fc8030080009d126b6480a411bb1c004008006d3009cfc80020818283000910804e080019100ad14805e08042850093188026082ebd90000dc80480b85bc0264bf6e4c01f80800af31a24a480b82050740080075e2c02167e6338007c0800757628b90802a080003508003a115140540448cb7540046,
  0x8001c97d3b8c80780f138c0006082101d0003a8801843e0d800360800a316051248006080135d00192080240802ce300b148809e20e4540082083339b00046881146ad8b000ba121d7c00ae0814e87000120815e04a32c0006080a7ab0003c880420f7c4c000a08000951f338080784c12b000aa080913d0006f48036080728f012550807c5078b8000e3cb084000c08045af0004b4800a08000610a6bf08006042414003c089afd900003c80848b7f9400a2080025f017c40800608008c30069b480aa08000b5080016f09736100fa0802cef00b25c83fc02ae04001208003e5506fd08072080179506b874815008043bd010e5480de0647d0005003c7d0006c2f99d80054aee5d0005a080387d0105348030080006b080021d20b73d404003bd3c0008180ebc003c082399b00064c808211cbb000120290040044030bb4002a0804d41007210807210fc3c0028,
  0x80741500057c81140950c4003c925824005c0801163003f8c803c080119b17ea74800c0826ee10000d480720808a410004908024081069f000478801ed93f1c004c01fc5c003e080098f04f9a8809c9a38e001500803daf010d80813e080079f01259c801608019b100a068806008108730042188048042768006c2e86f0001e080571f00353481883a5ecc006a08001bb88f47080420dd7e40014746f24002208000b50274e080140801a7b02d0e8806a0271a400e60fe828024008001f7080029501ede9012020f36800040803edb00b2508012081b82f0004ec808a08006b90113b8808463b910005c30713803ae3353b4000a08000430800685047e09003255282c00e4080009d02b33c802e0808e910017a080180830fd10005708012085932d0001a4803e28da1000060800e5d029fbc800c0800ffb005e2480048d39240006083091f0007f8803c08008cb0839a080188d70b00036,
  0x8008510055bc802408004fd12464480ea086580f0000a880b409ec70003e2ba20c009a0805437001ec0807ad8cdcc000c08128110013fc80162ff3b80018097f5130000188018081a3cb001a588056080045d004034805e080733d0054c080920808c8f007b1c8060124a3c001008003d704a39481160727d0000c084c7410001b882da0c91440048a6b84c018268a310001007df70048c0802ea3001308800c080e71f0023a0803e0802af104c10c802a085c93f0001d08040084ce6700003080020800cb301c0fc800a039fa800860838e9d0000448006a803e0009008088d30001c0805a0b37c4004e0505d000dc080074f233508811446d55001f8083e5970001208038043eb000c0080220f052d50800c06c058002a081eac9000284801c0825d3f00024c80381efcdc00840484cc0018080040700464c801808004d5024064800608613bb000098801808fc98011e,
  0x800e95045588806c3d9800006608000e901a16c823a0809b2f006cc081d608031b10306ec801c0800139080024102bddd004a3541d800ca0807f1500689480921df15000180cafa000040fbe98002c080046300fb00800a0803f5f0090b4801202bdb8002614a0bc007e08005cb138280807602535c000608e11370000488392a49194004e080993b0006b8802a0800425007fc480820800035140fd080ec0801ebb0282b8804c080001d08001cd174f0100e008002a50065c080a0080098501920080564de5d4009a0804f090004e08032081d08100011c80be08002ab03e04080ea09f3fc01020404e8003c132db0005c080149f17843880e404e8900018083e4dd0001c0809c0800bf5047ab8818a01b12c023043610c01c20a23015000010800a080009708000b5043ee50024080cd15000bf4804a08007db2b88e08012080076d03fd1c800a14dfd8004808022bd008da88086035204011e523a70004e,
  0x1a752c00720806415019be880480801b31000ed882160802b4f0029d4817821b31c00321b2f38006c0803491014b70800408007c9b043d8814ab3a2340026080007f08000a3049e59005808203330000d8802a080136900111c8026080307d0006588010082088d000228803c0808ef7000cc0803008217270004e08002080137b00200c807e080422f000460801c080017b5347988006082869700095480260807aed01933080520800061080055d065b2d00ce2191700094084f8e500010880e689d73401920800e570016a882d408001cf1d19308026080064735f1bc80102249ac000c09144c003c0801c27000a8c814c0801697001a0c80ba0c2b18009a08001d30814ec807815d7ac001e23f32800300fff780014029ea0000408009a94b42d880140245f0005a11fa4c008a0800a7b00207880f0135fc8015c34319001f80808699003e6080220801de10389c4800e08008bda18a00801c08002f938c1d88078,
  0x8217f90000e880e25df90c000603277800240802b8d011c10800e0af46c003a08007bb643f808030080072729f5e0815808003d10f0850800608339a90000dc8082082504f0001e080a2036fcc01ca01f5b80234081068d001f608004080099b76d868800220770400b402029c00a004b384003218000078f1cb88036d044dc0010080011b03ac14803c0898e8d00003c80320800469074860801e0801bd700a384802a1e02f0003a08026dd06db3c805451b4b40060180000b080003b20cb1500660803fdd000e588044080595d000aa08004058ff80042080019908334c804407c99402403c851c00d008003050800313006f3d0012081a64b00070880aa53b6b4000a08000a302d5a080181379d00024080143318b4d8800c0801a3f19d7908006080115f09a4dc821c080191518228c82a8081afed0016ac80160444300044081794d0001a880340800a3d02ec20803008001376ea180800c73f9380086,
  0x807af9008a748024080013717d20c805e084fb4f0000a8806203886c00461ed218001408001990bf960800a0aa2a7100000c806608009e36decc08026080214f00253c800a08042dd001da08012080854f0113dc802608042290026b0802408041f300b288801c19a6d000240800e21094d88800208022b7001edc80180800335015d0c80c608ffa7500003880a612fabc0002d28ae8004677874c0026039ec0010e08010bb034e7481f6065b0800440236300040080a45900033084bc0800de70636d8800e584504006a03f588015008033eb00967880300814327000378801e3dbccc001a08187370000f8805415bfb000240802849006e68801c08037a900a4d0808c270b1800660812afd000e2c811208028810a85b8802c1b48d00028058f8000380802c8702aa7080282bdc40003208561c002a08029c3069a28801c0316b000568f6af4016c09dcd40392,
  0x29e8c00781629fc000c08017090f32ac803c080fe7500015c80a8081897d001d4c800e45371805f4034dc0019e08026ef0012648082089100003c08005ad0047e8800608029f300d554800c68946c006c08001a300894c800c103d1c002a0800f0d002460803808001cd00d990801608000c52f1e1c80020800017c84e80800a080f58300626480060801fd30365a0800e8ed0d40016082f1d30003a88006055b5400120801183002ec8800c2d627002707f8510000e07160c001624b418000e42d874002209f2095000018800e07408c000c08134050001c48004058a7c000608000ad04e00080180ca7d0003808aa959000020803c082c3e300008881ae0227ac002c08325030004f486e4082442500012480060800493023fe0806a1f736400060800cb90a488080320800c910024f480702563ec00481f7c3400780569ac004a0800abd0019d88006,
  0x804c4b00491482400806d4f00e9ac803e0806241000dd080060801df915918480360b65b8013c543d80002008006d3a470408004027288003811c3f800481369b800420800ffb022c0c802403cd4c0004080052f14e56c8018d307c4002408001b7678fe4825808058a3002e7481c409617c004e4f09b8002e0abc9c001408208310000f4804e87e2d800100811407000378800e08003c70053a4802ac224f80094080f319000fc08026075134013e13a0c80282023dd400225a09f0009c0800ceb004a88803c08011d70f1680805005e7e000b4297a4802fa0c2b7c00340800469004a1c80320b4a4800045eeb70001e080062f00255c801411a94c0040698a9c00b043897c000608000f101d660801008000e5b949c0802a12ef64001a0800b8d0023d880160247d4000c0438fc001e0994e670000188012,
  0x80090702a59080280800083052b0080502453e0002e0243cc0090080c623006abc803e0800955024d28813e0961940250080033b031dc4811408001a537e9fc813408001cd00c07c8118080373f000f9c8186080170f002b8081088b2b7000440806c77014d98807008037f3003bb8806202141c00183dc1e40058080130d00e16c801a094870003c0a4738002401f97000880800503101760807a02ae84000c4c3da4003c46df14001e0c5ae000040806c5b00a3f88068cbd448001c08005c9087ff080b40801c2b00e8f8813406484001729424bc019a080044302f2188054080026b112f0080482eb3b0001c0840ca50003188006366edc000208007c300aca880540800aab002480801c080016102e5d880f8088676b000028826a2d3fc4008492c32c005e08232690000c08024080a6510016f8800c08000491450e0801208000c10438b481868625900162,
  0x3b72b0011e080df69004f748020080e0f900022c802862e32c00560a8c38081a0817071000da4801a0803805077390801e5f59940016271668001e08009077f7cf4801e034cb0000201a0e4006a0800493017118801e080122b03bd24811c03c50c001608014a1092118803c2988c0009c0800af10311288014080151f0b2a20805a08030b900058c804e2fd65000060819e670003f4801008012b30e4d2c806e081c0c3000488807814133800121fc8bc00340b61fc00660bf4c00060080071f032b8080540d486800300800161050f28806806a648009653f3d4051a0800083092ec880c8058868026a04e49c003c035d64000a03b928002c7d7a00001610da5400307b1284004e080eed500061880200846ec10003f8800c08000b5080045d018b81003a0832a8300008480f6080075501b7e080060943e8700000c80600801997001be48002,
  0xe72d0001808001252cb7a0802a02928c001208026ad010038800811f69800544f34500004080274d0021188002080335f004e5c804e0811f890007d880400817afd000228808a0800d870050dc80962b83d8001220f574002408140590004bc80380928be70000148076080015d403680800c1360c8001e64f88400260802cff03bc6080185de0f0000a080019103288c806e080646700314080460a97c4004e8c5c08001208055d900c264802a0801949023820804e0803bd7013af480e004e48401fc08007bb2c4714813408011d1096dcc828006806402a208005c92d7460807e3b0c5c00100800ae74b042c80141f2ca4001c08021b5153da4803e080005308005ad0464a900041d622000020800d4f00125c8022a6b31800140202900088783660002c5e4fa8005e0800305010ecc80061a9880001e080394105ef14801a0802e5b04817080700805a01002f708020,
  0x63b64000c40947c001a2bdae800220d58340030082e2850008ac80122cf850003c975b88004a1f6b0400ca080410b01cbf0801208083d70004bc803008002dd08003cb0092f500303f4f5c006808651cd00004c80c608051710007308070080025908002a50060f1004408000c5078cf8801808011c501a6c8802808018d9036b888438b614680024080002b08004810d2691004408004bd019cb880240800139080015d025d61012c08005a7029968801015e7a800180801a2104c488801408008ef05f150826808080db00438081da13cfd4002c8974cc002808001c104107c803803da3c001808020e304e84480660288980046080023916e5f4804a0806da5000e18800669f44c001e019c300028080065b0e0100801e084bbd50000b480620800f9516de008046080164f11994c8072080b1d3000150803c059598002608005770055dc82280874cf500004c82b812f8fc025e0bfad001da38feac0046,
  0x8000250d680081ee0800f0d4bcab4801e122428000c091d829000010802e080011b01799480c24d3ef001722660ac00e4080007f081a14802045640c006408074e100054c8090083a549000084803208b42450000988018025e28002a019e340004080c5fb0003cc8038080035f045f1480420803373000c088496080133700e514801230ba4800b602adfc00240802033051914803a08019db07ee40802c0815d1b000818834e30367400ea5fe3d8002808001070bb278800241c2540010,
]

theorem S0 : RSFrame.seg 52065487000000 52065487997956 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104504110104144154055115555555541555555505544555545145151555441515505545544555045455145545554145155104144155555555155555150555505115445544555555455154155545145155545555555545115555554555155515501155554555555545555155115154555555505155555554545155555554555555555555555555515545555555554555555555515545545555555555555555555555555555555555555555555555555555555555555555555555555155555155555555545555555555555555555555555555555555545555555555555555555554555555555555545555555155555555555555555555555545555555555555555555555555545555555555555555555555555555555555555545555545555555555555555555555555554555555555115555155554555555555505555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065486991808 0x0 D0 7623 = true := by decide +kernel

theorem F : RSFrame.finOK 52065487000000 52065488000000 52065487997956 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104504110104144154055115555555541555555505544555545145151555441515505545544555045455145545554145155104144155555555155555150555505115445544555555455154155545145155545555555545115555554555155515501155554555555545555155115154555555505155555554545155555554555555555555555555515545555555554555555555515545545555555555555555555555555555555555555555555555555555555555555555555555555155555155555555545555555555555555555555555555555555545555555555555555555554555555555555545555555155555555555555555555555545555555555555555555555555545555555555555555555555555555555555555545555545555555555555555555555555554555555555115555155554555555555505555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065487 * 1000000 ≤ n → n < 52065488 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065487000000 52065486991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065487 <= b) (hhi : b < 52065488) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065487 52065488 RSData.cov b hb hlo hhi
