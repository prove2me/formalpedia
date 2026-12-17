-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065386
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:02:13.323597+00:00
-- url     : https://prove2.me/submissions/1844374e-5780-47fc-95b3-b2c958332967

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065386. Every even n in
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
  0x80492b024c248036026b680014080042703d5708088029760019e195c9c02de08005cf328c48801ca081b000661cae5c002448d374005409b66400389ca9ac02324d706000184a5ad000260800b3f00bbb4815608493690001a881aa08030c70006f48046080098900e178801e08269390000b4805c08f0b89000044802a03bff000120802c350813348012080152b134188809a089a63d0000fc8006085f98004e49fefc0006080006b1018e080120e1c3c06b408001150190bc8018080015b148644805608000bf05f30880880229c800240800727045f608050080013300ed8080b402b2280054be97500004080637d0014b8800c08007f7005cd08020080204d023b7080880705000002b067c40030080549100e3548064227bec009201d27000100800c830199b080129903fc004a5b03b8002808107a10003a880320cc188b0000049616,
  0x8013af0021a880360803ea100492c801a1713e8009c080006b0334c0801808018d1022d908042080026b378694807608016090c34208062020594013854217c00e4081111700026c800a05e0b000083f730000480235f000161b4d040096080021d03b028803c080050b00b160802a0800dd5004ecc801408006d3081a7c8004080017f03ccfc801a08029ed05eec88004080044f00f1208108867b700012080e3690006cc80120809409000d68801808d9d8010a080051b0111ec80180808ab30035bc80de5c4238013208000e31f9a3c81800803d73005cec827c0a03e3f000014814a08141670000c880220808621000b1c80240800e5d00d23c80080814e87001b8c80640800a570086dc802a08027b3000690806605064c004e08039e50043f880fe25b74c010819c07c003618cd9000340800049085c98800e0888c2b00007480400497ac000608009f701b54080420819585000bdc8024689e440018,
  0xb2a6400aa080061101a54882b8080ca39005c98805e08014e30094ec84fa0802ea3005cc8806408000a314fd608006097f3fb00000c80740800259130c3c801c07ac0400060807e9b004ba8800c08000612ee2d0800c0802089002538800c080195b001e6080124d7444000c0800f6705febc80381b13cc00460805cbf0019c880200803d330262e8804e08011a518ffc4801e132770006487016800301ca208003e0398b4001c080048110b1a4802a035160001e08002b302880c809e18321800b838059800320d891c0070083a86100063c803c3320f4000608246f70000f0804e01eccc00d20800c950085b0805008009fd0282b0803c18bb2800180804be5000ce880600788f8002ec69cb4003807b6ec00281cb7a40026080152502f2c08084794348001c43560000e014f2c0010c60df38062c9265d0000a08852f700003c8012,
  0x80005908000894a5659001c08016190316e0807e080008308000ef224455001802f31c000c096eb930000248008080bbc90019f482b802737c0022080004f080055703ba4900240801d1b0d7d3080360356dc003004473c002608007eb02f7b8802208024df101a9c8030183f6c0068080501d0046ac800a1160100060338f10008a08020ff00edfc8174080245f015b94801e08006c50c63188378082a7ed0007688014080ba5f004960800c0fb978001e0801f9d00283c808e0800503002f10803e50c5fc003a028b00007408038a70142e8802208000a3c32e44807a2c4fa002b8200b700166b61d8c007e0800a8552db0880240367e0002a120f24005c109f34008a088a0eb000040801e0ccb335000004804c7ded0400020800133107818805a0800f29001e8c805808001e704092c800e6f908800c02aac7800100e0f88002c0807d03002690804e08002aba6346c8058080002923204480e4,
  0x800971b793b4805416d82c00ba08001070a2648808a0faddc003cab314400748be0c401de080055d14c7a880380801a3504d24880b40800bb7062680807008086d700186080180805fc500b37080140821631000878837683e17c012219e17800640eb050003e0444ac000c024584017208004b100b6288056080012508001af0842ed001c08006530044c48014080021d0322f4803626bca0001e086b8b10001e48028080070900888c806c508df4000230719800a81452f802980800e1700a96880bc080008308001670bed010024af5ad80004080049d84ab30803c08002650155e8804810000251f5a3881ca078304028605bff8005a080015b09c87c800c0800f0b3e862c802c5c3edc001c0dcefc006082c02c000e0800b2302bb5080420800e9b01937c81da085f16700006881b001acc8012003255800060b863d1000004801e0b84b000ba1cbf7c00d2,
  0x8000c701d160807a080116f082a0c8216138b8000e202cd3c020c49666c009a0800293066c308230080a355004a90801208000d301c8a4801208005b31005e8800a080685d00231c800608091c100a9988054080062302460080900a85a00006080249b049a04802009b26c005208002876e7a5080260800ed127329c804669bb0801940806553000610801c0800cf7001188807e08748c01080807091000f0c806608085d300a020808c0573680004020dc0001a048d1c001e0800745004250804608982f90000e480920b19e00070080075701f14081520343dc01ea080128f000f788048080048b1d52d8807a3466040012080017f02fa2080b407b878012046bc980120b0cb2802aa08003553d0a0480f21c1f800028080118d0803d0803808021f50025c0802a08006493ec45c8012077d88000408674590002408026080156b016814801608002a110d9b8800608000b3121fd4800c,
  0x80052f00988c80365a329800340802abb003de0803c138558000c0806983007fb080300800a7f0042908026066f4c000621b4080022080011900ecac8054026f94003e0370300072080a1e300018480420804963004ce880b8080159b2c881880500389d800ca080112d030d2c8014022114008e0800b294307a0804808006cd0ee0b080540fc2b8000c04cb3000260809e5100d94c801e095fa80040080018500ac38808a080463d000e4c8086b8c408006a3f1ca4015c0803c110174cc803262aaa80172080029300d4ac839e52cd3801120e89ec01b008005b3018d44804a0800fd95c590080240800aa900a0788022aefc84004208062ff012390800201be240012036448003408018e5014d60803008000a302670080262b7d8c0036bb24a800960800779540ab480100804417005d548020039454002a076b98001605736c004e,
  0x80027700a1b88014086fb0001e080605f000514803608531e500012880060810661000f14801c100002f9cf27c80320801567150800812c0808be100671880f008002f9005228802a08000bf3c2c2480a0084ddc700003c807826c244003e08160730000e8840e080568d00100481f2283e28000416a4c000ba08014e70bdc24803e0812b35001a908076096b85d00000c8032020380002408000a35e1dc880100800c11001c9880784a9d18002c6ea8500010080008901aa90801201f0bc005a080981500f7988020120688000a08003f10086c4803c0809bdd0004ec809020775c00240800683029b44803608005bf0116b8809c0803419004b00803208004a305da0c81300827b5100093c804208038c5001ab880901c12380116ce64c40064080062307a1b48050080035528c49c80e20800071265440821808001a508001eb0213b103ba080092308291c80343cbcac003c0801a350138e48008081ebbf00016c809a08000251a8a288002,
  0x8263cf000084802a0803e11001b18802c0801ec7008e0080220945129000024801214a07800121bbc94006058f9d4004e49c96800440800fb353b510805e0800115014844800e08022390043b8800608027c502159c801008000674fdf1c8026549ec0001e1c339400c4080105159460c80c2128d08002a255bd40022080161518d3e080260813edd0035cc826208008c342003081b0080008b08003290369f100560c3b2c00940801fe71595f48050081315d001ad4800408006110080f48038080141b03d1b4804208028c100158080cc080775f0018e8805a93cf040004080081591a3dc801441e3240024080002f080006b0fbf75000608004cf00397080300801f67001f70800c028be80012066c0400c008011c5000e4480062cb8e8003a2ca4a4007a398aa0000c08040bd022c888006168ecc0010020f7c00183d81d40038080747b00149c805e081bacf001380806808041f3004370801c,
  0x4cbb8000c0800955002680802e0807f39011454800e16e638004e6da7ec01380c17d03000004813c0817b910000b484b008061930039e4802a08001250c8d90803e02ccd4002e080cdd300016880449606d000182fc140003c07eea8004609585c0012037398000c080009d01cb00804408005db013c18808208166990000b48086080137b11e918806008002830d9648805408001e700ef0080060804307004b1480b2080242900081080c2080025144a0c48076086a60002a05a1bc002604268000e40849811000308803c0800c2f02bc4080d22e56ac00a208003f10042b880760abdbc003612cc0000780d75b00032080793f0033c480342650bc00080800bf50bffb487060f7a580086243b44005e08040250022e0802a0800493005154800c1b5e5c005a0800a572f46c0800608013d90012cc800e080082900347880c608002a100607c8034080006b07a5ec803c,
  0x4805005100207b00052cff8f400120372a8003608183a1000d2c800e518f200112bfc544000c0811a1f0000e4805a079a10003808003ad0eba0080fc0800ad902dcc880a080f9b8004e08004c7d44054803c0800907040e84800e0d99d8029808003f100aa8880201056f800460800101080078d01629d0002082644d00092880460b1ad400060802b6f03ab008068080adc3000350803408016f700e2388008b12468000a2a50040014119adc0334083a3d300014481b608000958acca8803c08088ed002670800e082a08b00059c804e371578000c080da5f003be08012614dd4001c549d2c0062c70e40034e5773c40148080022300a3ec802a080229f026f40801e08002cf44d894806e0800335008198807201f1540054080002b25bbe4802e37eb40000c10bfa800324f87240046080020b00b748800e498904002201ae6800e0,
  0xa01748000e0f66f4002408019310a44d48028080011508006c5019105000230e860002e260ba4003e081b425000758806405af000002080068500aabc802ab67c08003a080963500018c801208005770159f0805a08000531241ac8086080132700be708024156d28008a0bcdc4001e1139c80022332b8c02d201c310009a08060bb0271bc801e080040f11bda0802a0801e890021fc80441f0d0c002e0b4408004408020650066a081b008005150277c083a008000292ecb00812808097b1006cd0804c042198004e0801aa700df2c807a08272e30005d8808a08017cb0de17c80120fcfd0001c083bb75000048801408014cb0031f080249da1c800f40801565006b40802401c1e8008c0804c73001fa081c838d29000160801e8f001854800c4b522c00420db3a8001e3d6224001208000df080011901f4e9002a080137b012084803608008830cee38802c0a43500060,
  0x8004190d13a4800c08272f3000064808404364c00d0080a53b00099c80122f81e8003e8f602400360800ae500833080120835f5d00055c804608007eb16d5e080921954ac00185a0d540010080210d0f80dc805608025730083c08036080634f0029d4802a06ba80000c8ddc7800e801b97800c808006b902a03881aa08018130009c4822e08000df0513b8800a023214002a01d1f0008c080052924a2e880ea03d244001e07a338000408000653bab40802a080566b0022ec807812339c00540814e6100075c823402fcdc016e042150004a080263500679c80d601a3d0001e0875f37000024804e08006650513d8804a061754001c080008315ea84801208000670630d8801417aca0000a4a09ac006e5af5f0002a0e1ebc005a38c9d801cc08018372136f082ae9e434400420535f000180800293049b40802a019924000a,
  0x800eb90020ec80040722c4003e08026ad0e82e080c60d180c002a0802e1f025dc0802408040a903ca7880160802f7d08eb6c8038082ca7300040c80480fab0400048d378c002633fb9800120763cc00d00bdf3c007e080043f00ac388180087979900013883560be57c000a0816f0f000858804e080150b0284c48014080011599346480040805053005ebc8026601d60008408006a3042c88812a086d3c01b05421cc00508693e400cc16f8bc008e08008cb0586b0805008006bb7fbe3081200802231004c70801e13393400404c10dc005c0801e130023fc80228e6b7800a47ad290004601c95c00f208000e5080013d01e98100b2081bf8b000c84821e080928d001820804c844c980054080009d08003ad017fa1001a1bf9f401361fb300006e0b507c0058080534b012bdc8066080017f05845882e808000ad080011b07dc29007e0429b400720802f5704beb8800e,
  0x3a7ac00fc080109d0f95dc801a0a235000b40800a3d027628800a080399500abcc8086080214f0134c8852808016c3005008823a080d9ff0002fc8004c7a0f4001e021180000c080028d3aca28805003bfd8001629bb6c00120800b1b0655688078080010f20acd8805a080004908002830833c50032081234d000370801c0800ae5009708800201e62c002a0823da90010a0801201a20c001e080124739f080802808003f502ba7080180801813001500802617ed0c001ccdaba4001e1485c0006602ecec010e080391d006378800602a204013a0823d0d00024883460801ebb0146f480500800a9300995c80160800259019f80800858ca50008202ebe4003208b3a800480800f2900b4088082bff5bc001e0800355020ad88012194de40066081a2bd0000a880620801855006bbc802a080096b014f90833a08003ad15dadc800e08321370009a080280800d3f00e9d08044080159b0125988012,
  0x80404300128481ac83fc9c022c75d38c004208000fb08001190e04c1000e080ef63001cf480220805897000660805008307ab0009408054251bb8000c6e4a0000400804eb5000d8080c21f996c007003e2a400b0080020b0221b480f409b6fdd00000c806e08002417ffad880100831859000078808c8744c000520354cc006e080158f008cc0804c5b70b8000c087250f0000f08044080d1410010d8803408032ed001fe0800e08024fb01bb44803ad4ba1000d40800b47694b0880100333d8002009f6bd700000880469de114025e09b040025e080044f61320c80e60814ea30000b880cc08079d5004de0835408000a308001a30492c9000c074aa00010080002b0d5e408014080097106a6b8800a01b8ac0018085d67700006c80d2080118103d8308020125b30008a1e83bc00126e61f8008e08001fd00984c80060800443007410802c0821839000218801c038b800002046ccc00a0,
  0x185604008a03f048007885f818008c0802fa500127080525cf4240024080003d080014b03cabd00384864f4001c36fa14005c022eec00361240d80070037cf8000e333d540018926aa4006008028ed007edc80580801639018c0c801a0800251019b28802808948d7000048804806367800c85a3bd8019e0a1204049801c26400ea6e2bb8004e58de54002803e3c400441dead400a005a5dc002a073590002a082e4cb000234803c2a8fac0006124c3800088a918800340800167874560801e02f274000c02429400420801693065f288090081614700037880241a7ba0002a08025bd043d648012080d021008e6880540800095018f00803c0f87a80002100001d48c0a4814837d1540038b65da40016046848000c76dac0010250ff6400680b135c013c,
  0x8169ff000d68802a0918ccf00003c804e080010d0800161012d39001407b49000820801bef02598c8014be8c2c000c080039703fbec803608011a100d9a08010080049d013b00813434188801f0088cc80042cc9e94002004d264000a2522a0002001d6200004040e780018b818c8003c0a6830008c0801e07008cd8804212a3e400960800313dbe798802aa04eac05dc0803161000514806c0801271346a748006081e2e30018e8800a2d156c00320803d7b00554080be08001a301ef6c809c08500d100030c8030125acc000c720eac0012080b96300999080a408670af000088801e08001851200648030049e94004e08009f7013bd0800c0a07a80070c8cad80030087f97f0000788048099df87000018806008018071da5b8806e01af0c000a08008e102da0880320b351c007008043f904c91480c6082a49700040881e20623cc00de08053db0185f8847e,
  0x1c9e000aa0c1d8c002265a5e802820827e2300006c8026870da80006aeae2c002a196c4800121445cc00c40817299001e9c804e0805d4f000f30813e0801ab10bcc6480c808004cf0a814c801c1ec384006e080143b000df08028080294700d9e0803898f9f0003a03054c00500818fad0000d480c6080007f45c4f0803a11459401c40436ac021a080350902e02080060801b6501ed74800e1c64a8001808002bd2eb27880602a0a28006408000433b6e808042027ec402c00de374002e08020c500bee080080edf5000120801aad0189d4816001c37400025ad44800280b11680030080332b00262880240800c73001fb080240805e0701a7a8803c0822a5d000210802c063058012c0801f751378c0803c080074b3784d880424dc0b4001e0800d85005e788378d44c0802e60558b4001e0c3d50003c0802a010010988018,
  0x85fcc0005a08000e3080010d356e4d00160800053080006b4e0661002a726c24008cb81c0c0016080166f0089b8803c08010b14c7f10802c092878012608085870131a48012d576b80186080060707a3148030080013973681482ca080afbb000a888024080055dd51540802e08142b5002424805616b818000c0a6960001c0819d59000438806c0801ad71cee70801e07e204001e057f78000c0800097294f00800c05fef8005a101694004e0a6ba8008401b39000e408005930f1158818866d94800ee08011470457a481c408005db05230480104c88dc000c18a434001201c668000608d9cbd00002480080ed3bc004203d20800484143f8000409f840005a0dd544003c08029bf05046c805636d8c8030c081e461000230802808057890124808062600904007e1375c0024a080003b080026b0ae81d001e08000e30c6390804abec2dc005e,
  0x275200004608002a1668e448084b9c3ac01c8b08a4c002a01c6c8001a39061c016008d32400d2080048b00e5b0854e653354000c288fd4003cca9bbc001c05c75400b60800a63067ca080123460e40022293748000208ed2c000a0fd1a0005008005cf005e00804e084fae10000c4802a0400300004947a4800240802d4d0009c0801a08007c9013bdc81d80804531027cb480f808006554b26d4803c080072704e64c804008034ff047cc4801a1034c000480814ebb001490804205e9c40022080d289001b488048037518000608177dd000a148018081eef900009c80120807e55000a988056026aec01f80adcec00760c8eb0001808001c925eb40804a080be21000fac8010082847b00051c80ba41c8c800307299180060080871700088880c20801a3f11980c82080800199080028d00f5c5000608002ef033dc88044091791300001081c8,
  0x82a763000260838e08006df5057f4802c067bac00401bf564002a3e4258009e2d89cc006008014bd0038748226c7299000680800337013640803c3faaf8001c0802485000c3082066d160c0150080b3e30020d4801022e96c001e0802e9d018498805a57e00400480801d5d006c9c818808074dd0072f4801202027000060843d1d00004c800a0ae75000600804609046650801477640800880800af11d33288062034394000a3b6760002a21eb5c00de2faa5001140800d4f001698831a4471ac0016021c18003831fbc801a8034ab8008a0800f53019404813e0e1078024e0806b7500c79c8036080f58d000f708054080189d002c08801e080035b08003b90178250018110c4400104e51540002080364f000e38800401a19000140800251028738800408080ad0039c0801803e9d0005a089cc9700006c80269a3d500048,
  0x8010e7159c00803005256000440800329006bf8808e08005170b748c81a0ca304c00280715a4007e086540b00009081e0080067901629082c6080a65d00dd24800608118cf0049e8802809cc480050080014b0d24d8800c08001df08002770528b1003a194574001e08001f70e1960803066660000680800fd35642b0805a428a04003a0800cb9020aa880c20803509009544803a08044170185708008080013d2c92008052080b5ab000864803201a8a800468fba1c00320806cfd000968818c08736df00017080344595e80134445960006408028bd0042d8801a0800d4f5c8d2480360226e8024608000b504d6d482ee080065b2550d0803c157e08001c02a060006e08019a300433480040808d910005c4808a19ad48001e67a21400180801e170222b48012153ca800600801b37057b28800c01af4000320800bcb00da5c802a080010d08001990c8c190016080083f02553c805a08bb180104,
  0x1c58b4001808001a394f67c800a0801ab90021608032143e4c001e0197000016186bf4002a081a357000180803e080032b0047fc8060080321d05233c800417f184001a0429c800780801b5902091880040813e310003f0809c052ff8006e0819e0d00008c83be08001b7203880820a080025901e1a48020133bbc001c03258c0072080463d00e6d0800801b5000034bafc7800140394700010052710008a06ef4c020a0826db900007881bc10a7f0005408051c1000c1880140800acf1b5de080480805989001db0804e022174003624cb6800f61a56fc006008001eb00e56480cc0ba957f0000048204080b11d000db480c659cb1001b003d610001c08000ad080014b0156d90006093dfbd00000c806056597400189acb240006081b121000270805608009a90039948034080018d76c074802608bbff7000050803c08010210f6d88801c0800607147cc08060,
  0xc14b04003608005fb0f18e0800491f1e8000c06e340007e08019330075e48044080748d002bdc8022083510700028880084ae22800040804165000ae0805a084e03500017480248ba1b403320ca000011e41a48c04a608017bf0037e8804008037d50444d8803c054a80005408067df00a4b8801e2b6d04002408003590058a4800e0800eb137dff880100801271006228800c0802327001e0080483e7f90004e08000ad08003730427d5005431368c001a0652480022219d44001407ad4c000410f7dc005c0800df3001784800c316b74001e08003d719d428802e0800133337d64801a56e50800580cfd68002408020ef0018f0805408007510fa1288026081af5f00062c809a02d4c8000814d75801906b2908042008101c900040881320802a8b0007a4835010709c000a080010f01adc0801408006f1012d78803a2a19440048036a140098,
  0x4ade54001c08024d700d98c8038080078d138d1c803008023dd0eb00c801201cde0007208014cb00129482c466e62c05560a46e800740808f230005e0809c08177890000c88030735a18000c08007f700c1708048074da0005808001510c9090803201e8fc0012080bb97000ea8800c080075104f970802888e780002a616f8c005a0637f80026080312d001c0c808e08003770045908006a9a9dc0024080051504a61c8062080003b123328801c08000894dd3c0802a0955bc00060800bfb0634e080380801f5100b230805806c3c00006678fe4001a080017f08003b3042101004208032d10243ec8016c80a30003808002d708002dd01e5e10048080018508723081ba0801ddb0010bc85fc2532c4010805832400be01ea68002003ffe8001808002f90100788004027d2000603b17e0000e0801693038bb480280802c8700b9c4802c33569c003c53c1bc000c,
  0x803ea1000ac0840e058d54000408045c700c30c802c080c1cd0004dc80240800f4d000f348060088cacb00006480040801b2f1502c4802408001b100c6fc80ae0801e3d17eb908024505fc8006808001c108004550105e9001c9caec0001e080034700c2648006080033b0719b8802408019db0c62d08038080083f6f4b40803408071cb0005e8806c08013f3019500802cce93a8010008005ab0e9d18803c8184900012080009d059184801402a5140042080378d04e6208090bfc8c00202a6b4d405a0080063d00360c807a0820bc9000418809408000e50118e0801a57184400660832e730000a0801e0804121044f5c801c07fee4002a08008db002058803e22f16c000608021f100301080600800b9b010df0801e022a5c002408000e5602e94801e08027b90363d0807657615c00069e5e4800bc05bba0002823ab1000127b843c002a08174fb000c4880060805c4d007c148002031fd8001e,
  0x808563005d4c804201cd6800040801f7502f550820c0801d7d0073a880040802b3f0449708020a7851000580fb10001dc083b5b10000e8809c95d0500040100004f2f9d3080181795200084080008905a5e881bcb989e000320b8e74005e082c6ab0000c084220673cc003010a9fc0004082d15d000864803208060790005b0808a339f64002a2282c80052341154008c692564005803095400f008313b50004bc81dc0810edd00012480601f2164001808005990b4ff480240b845bd000004806a08002c55be168803c0800043034bc0801831daf00006038d9c001e080474d00e718804e872e5c0018080236b005d3c807a08188ef001b6880820801337000e3480420806b3901590080145714f800ae0803d0d0008148042b6f5a8001c080032b00f6c0801408027d1000638800601de2400608882a40226044e8000fe638a7402e2,
  0x2815cc00b21840e0002a08153d1000294800808041b7028f7c80f00816dc5000254825c144c6c01e80f20e4000a0800305005640806808002cf01d4508022029d8400060895e0004a01fc0400600365cc0006080036d5adfc081720801cb700c774800805e66c02d008475bb00004c80dc0801511035c1c806e73d9c8004c05d9000026019db4005a0802b8d002000802808002c53a353080200b143000400801b230ffdb080c008001b73075f0802a0800d2b001b0c8006080480b000810807808008bd0116a080740804b3b026de8814e08004070088ec80684f238c00e86f4404008c0812e1b0001ac810008003a100729c809008010af026e8c8008cd921c01840e9a84028808001f308004eb0086dd00c208090df00036880d0049458000808002f5009f2880100831cd5000228803608014b700e814809869b5f40016085f8000320800eef1e5134806c080227f009cf48054,
  0x4811000761d18340008080296f00181480ba0800ce5015b0080b208071db0008f483da080100f002588820a0806553014cbc80720a51d00030083c24d0000d0801c080016f03991880180800577396198803008006ad00d0f880140801327310ca0800a0801241410034808c08232c7001244801208419f5000050800a080fa070004ec805a0800133080023b06df39006c080910021e042a7c0048057dcc00101d970c00242d7fd40012080006506e9e880bc08031190006e0807c08b08d5000018807208012b342149484505a66cc006c79a4b4014c058bdc001608001c106dc3880264d3a4c000c111ae4006432f1fc003842eadc000a08005512695088048677808001a0800101016874802e78b0e80044023bf00010080005302d33080380c7720015404234802a20837b730004cc80840e0d1c001c04f89c0002080402504b9b080120800c6d23afac8084,
  0x8001a3080085300c5210102080286100c724814e0804c550027c0858a85b01c00660801073013fa0800608037070018ec801210b770002205f31c003e0802db50058f080240320780022080058102889c80260cf1d8000c1280800076080378d006bc480d408691f3000034805e51dd700002081c46f00044c800a0802519010338800e2a9ba40004221b74005078857c00180801aad0313b4801250aa000046080059900362480b40800b516e49fc802ab60a18005613bbec00540803d6f00b1148136578148007a0dddac039408004930472d480ea080017b0159d88006080055702dec4803208001a335aef8809608003e50c28e480ea36f0c8005e080082300540c83441b9944002402867c00300802eb700e2e4804028feb4002a01a5380068080224f090fe8800608b400b000074800a08030ef0650588006080d76b0014dc802605e450005e080098900a5248032,
  0x1db9d400fe10000471a2d50801e0800a21055084809c081e05300172c805e080059900a6208066126f3c004a4228c000fc08046df004ee883960801bd1009d64803608193ff000590802e09bd68700000c8036080630d002808801e08032cf00375c802a0800a6119201880c82464d800a0d26d68001ed3f50c0036080043f00972080020245540012349988001808033cb000ff8800c0800e1d0071b0803a080801d00039c803c0800dfd1325c480260802c9305052880fa2fb8cc00b408006fd0d625485d00800137823c7482521273f8001a13508c001e0803341001f28800496d0e00032539cb4004eb4bfe0003008021af05e840800a080058f01f1c48002083f1800160802d3b00149480321249a8002a78a27c0072159b20002a080018d39394c800a080075145c1f88032031f4c00160800301050088802a148f14003279c630002e5ec7ac007a,
  0x3fda40228058614008c24136c0048081b2a70001c480280756b401640a402402460420f800c40842a0000611688c00e408006070e1c5480020c86f80036062e54002808006bba4f07c80b00867ed100007480ae080fabb0001d0800608c3173000034800a01ca1000120a5222100000c80480252cc00920e918801740800427285850805208013193fbcc480ea0800e090094f88038088058001c02ead0005a0208d4003c08002ab00c99c81b80800581005044808e08008bd039e28806008002e700f9d8819a080002908002770e4afd00dc04df9402c408001a520b71c802c0816b7700037c804619fd40003e087c1bd0001848018452524000608003b951af58805408004451b8360800a0803055048dbc800c235b54000c3c342c00020808675003608803c0827f2b0009e080100800125080061701ab81005403b958004e0800529609a748044112ccc0274,
  0x448000000a08112e500513c801a065168001208aa0d500001c801c08003df03152480300671ac00b6376db0000408001b700e8c880fe10e2140126393ac000e80800137014df0803608011590e1eac80cc080170f0029c480141480b4013608000c7057d98804441735001022aa94c025e2632900234082af970003c8807e08006530036a4800a022d28003009a2d21000018802a241c8c008608000490768c8800c082c719000140805408079b1014068802e09023cd00003c802a0801a8900586880c614fab4008401ade400060a1b68002a084379300003c80121c8690007408007db181aa8814a080033d05f14481480dec5400020874400004230b08000c85c32000440805e75000b4880160802fdd02088c80a8080609d0002ac801a02e67800060268f400ee08077c500048080240800aa9006348807e572574001e080002f08ac0081fe,
  0x8000e508002ab02c40d001e08018b9073de8801e1077b40090056ed4029a08002a5008d1880ea0d844400ce08019150da278800c0813297000160801eb3aafc02c225c8600038080078d0032308072a42714009c0801d7d00749c809c06a054001cc686ac005c081278b00017c801e08006b9c5fe90803a080019108001e701374d0042080163d003348800e0bdaac00280d8c54006608006d3004ec0801205f484005a082de75000558804a1fa044002801a5440402021d80003c08012470800b880ba029bd400060802f11002f5880080801c27001088809a02247c01382e84a402b80801f4901179c80300804969002bbc804a08046a9005290802e080357d008a6c800202d5500030080b5ff003dd080100800c9d12ff30808c0800dab0d308880b414845000240804111029d88802a08000c10205dc802a223a60001e0810dff00032c800408016e5023b74803e08000df080013d1dede10030,
  0x81e15100139880068428440030080164500603c80320805cdd0294e88046094b6c001e080060d01128080540804ccd00f6d8802a080072744ddbc80140800277019274806a08001c101c638804408005d5041e00801ebd23e4006a08006f10c76b0805008dd31b0000108004077b98002a08329a50001a4803008024c501241480b6081047b0003e8801808009eb04e03880040800e6b0086d0811c0800ae7001dc8802a080020b097fe4809008004c17f2a0c80280800853008b1480de08018df0084a880ae43caac0090115eb406360811cc5000930818008004a90041708042100002b803394801a08057d101c118805aaecd3c000a08001190ad790801e0a15bc0024080d20d00524480082bf6e400ae2b286000120d91fc000c0ce03c00420b03e000102a0600000e080e29d0050fc801e080033708003f100daf9005402ed000030080205100c76080fa08001cd061ddc816a08024b5000788808a08006552cf72c8028,
  0x3ab0840014098384002a080370101d878806004c1f8001c062d60003e100acc003012cddc0040075e34007a08071c3006290801c0244f8003217435c002808004cd32d24c801a080fd6700049080900a8af0000a0801de100ee2c803c55d58c00020800de7008bc0805e082726f00018c8054080575f0002c4814008287b900074c81fc080010d59f8bc85de08031db0090688052081d1bb0011f4801a08018850036b08004080222b001938800e21d2ec000a0806227002808800203d2d4000a08001b76b2b008068bdfa30005a06bdc40010080121f0244148086080e0d70015b0801c08002b30917e8803e3fb08c002e08000ef0783c0802a080588d0026c4800c0801a3f09378c800e82dc0800361afec4006a807e58002008a541b000028805e080e837002004804e0a0f2000b401bc1803c0080161b0011e8833e0c92ec021c0804919006f8c8016,
  0x800dc700dcd4801e080283103034880420800251013d648030080428501418480260800eb93ee9788018080298708918880e4080035f023b60819808000b503d4f080407bb0d0007808005f30384c0801808000a7658f50800204c43c000c0c910c00760800137254ec8818008000b508001190b3fe90068347d88017808001e7019f3882e80800b8d069af880020800097074b6c8028080045d04a7cc808a021f90003c10945800ea08026b303657c80d408007ed001e5c80220800727325c98800e08ca4c00660cd8b00090080351d003fb080340801aab04e228809e268b2c000a0803afd000f188092080980500d5ec80069498c8001c0802a010009f080320800851001dd4802a11bd1800d20802eb100afdc80be080263b002418812c0812e41001e00800808002950f5bd080420801f1b0199948172084a8b100004884340800089188620815408054410029b880c60800985248634802405ba6400140742dc0036080317f001790805e,
  0x1000053127884800e01b8e0001e0330640040beb96c002008099e50033a4801c082f2b10000cc802a08001670173b88086080127304e8e4821008012bf08288c826809c814b00000c80d80c9dd400b008cabd300001480c00750ec001608006c564da6080240dedc8000c4be040003c066618001a080135d0abae48024084dfcf0000348046080089b0027c0834e08001a3080038f01b15d015c6388d40020026f84001605e8000038313b100018204e20001604b324002c9c8f2c003608006bb01e1108024363c5800160801e2f007b8480f2046aa8039008015670b9ae8806a1c131c001808004550940a4808c08011a1000ecc8054035644004603679800720203c4005008003df004edc807008002b3080075500771d018e0beec802d00801b550033288048080083f0072688010102a98001e0ee494005a27c2e8000e0812b3b000e0c8004,
  0x805579002b8c8008080629f01727c80061aefd0003c080e2430050688022080015d18768c803008712c000e08004fd070d08805e080026501fb9c8014578b6c00160223f8002608128bf0008e48090080135700112c80580800655004614803e08050830053f0818408d888041404ba2000600817113001c2081c2bbbe1c000e080069d0b600080360804f3f00124c802a080041b04c540807008001750368a080140460e80042029e94007e1174d800b40a4d207000010803a1e40bc006006b5d40006080007f03d2308018080266f0157e080143eccf8009621373c002408033a300de1480121419e0001c080e75300106880800800125587a5880ea03757c00282351ac017c0c172c012c50c6e4017816ca0401ee04d7b8001c023cd0004e080035b0aae44800c0fd23c005a0bc9580026080abd70038fc81420826333000348801e,
  0x80049335c85c802c081d7ad0008248028080002b0613bc806cac995c000c08f10c0006080006d08001af09e8e1003e2f39b400121d678000160802089049f8c803008016ed009c5480124bd050001e85697400f209bc3000128900b400ae03ff100484080122b00af0881b2080158f0010ac817808006f10493748024073284007e0800025177870803c031b7800180245e8001a02dd8400640800509014c94803e1eaf10002a346c7c001c2afbf4000208000e908001d3066ca100241df8a8002a01f4d4004203d0c0000a080178d04fa7c800c01b24c002c2b616c0094080074500621c806608201e900031884be08005170065d482681abd04002c2cd52c00be030798005a080069d077e14801a0801ec10778c080ea0800151053e4c800402076c013208001c9021600803634d3640026086b4af0001b8801c080189d0d17f08042,
  0x800305022194801a0800029080010d135081000a0800373004b24802c08002a100b59c802437862c0012041e28001208060ad000794803017728c007e0371780010080edc5003b8880328cca1c0126080092b01aa9881080808e7f00e288804208065a500bce480968d5938050808003710212b88074021be000181d3b90006420ce3800b4080183b015e4081020800755082e248018086755300006c800808033b90016f4803021c49c00be08016a90fae60806c0803d91004d88800c08368e7000690808a0824c2b0002ac80060303f0009617fe2c0012080632f018840808c080d6c70001d8804e080015d040d448036394c6000060953061000014802a08013910050c080160826f350006fc80aa177d40005a025a7401260428c0059a10613c00c605960001ec0e8df800580304f8000c0802cb70034e080120806f4d016fbc802642ddf000040216780012,
  0x81b4e700080483ea09bb62300001880240800089035bb080800801c3d001c908108086a4170001c080520802e39004aac804a080403f002f1880280804ac30033d8801407ccf000340800b6508572880441dd5e0001808054f700065080168312dc001a08372d700005080480801da5001100805a08009f7020a8c8156080040907f6a0801007d28000180800a67007f50800e049e04000c0800af1014bcc8012555cc800180b9128003c024a70002e1d205c000e082a859000538802a04901c0088080667d01110c800e01a618005e04ad3c010e080013300d68081380bdab002c408004072a685883d801d0e800380800b9b003b08800c242390000a0310ec006ea1e1e000040800b8900145880a80802185000dc8805006d688001611bac400180801f7b003234800e059710002a08007c901e584803c06df34003608002770800445008559001804a9d8006a,
  0x15b970003e12adcc00220800c5f041d30802408189050027d8802aa3b1a4004402013400220355380024076980001e080015b080016101037500780802e5b044d54804a08015491001c08018080276b0051b080fc023078002205253c00445b22a401d4655c0c01540341ac0032548a08003a080481d000bdc80561d44e802400914d8001608022390689c480de0801acf003f9080da0890d1b000044811e0801b7f00156080060803ae50011f480540805aef013e3c8018617c34006608001a500d4108026037d440060080127900c104810808286f10003f480100994ec001a02b28000120819f150007fc8010032184001e080003b08006fb0489010098078230001c02e99800480801e4d0017e881f40803c6500302080360803a5b0038d48028080df37003ce480120800397032340808404f8d80042080059f04b30c802c0801aad00e80480220804bcb000c488216,
  0x80078b00a72c804e05c5f000160806c7701db2c8008d5341c00063fa8580084080095500e74082100804b49002e6083c40aee2800a211343c004e0800095080023303dcf901a008004091063a8818a4bb49c0080080366d05e18c80a03750b400620800cf71f7f6080340803383053868801e04419c002a0471780008080385302037880280807a2d0002588014074860004e080284900e42c801823059c001608016e10076c8803808000e908002c501d0d900364a02840006025d0000700807a05000ea0800608001cd01a1fc80069a2a98003808091bd0093f8809608002ef0671248078080169f1d117c80c008f15c01ba07e55805d208199d500091c808867cdac00140cbffc001c26480400240d77fc003039cfe4002a0800c952802d8800808002bd00b138803c0802669002270804e0800115077bdc801e080173307adc8805a4ae64c002a080458f002d708010,
  0x80033503d95c802a0819c0001223c0c40098080cbb30006f48520159b94003827c01400463e40f000860b9b28100000480300800a9f0270ec802a0800b03031570808436dd98001808113ad000968801008003fd02a16880180800ceb0d627880980800c11005e88801606f684002a08185d10000d8801e0800823005544801805559c00660800049080016127f601006201b524013c0800679002afc80440802ec104471c8010080033b11982c803808011ab00d21c800408022210f49448390080040733320480127cbde0004a0801e4900cb5482fe0802ce30282f08066bae8d40080511574000c0800e5700143c801e3296f00012cf21ac00ea24e45800280e0b98007e214674005608000ad273ac0801808001910102d080287f434000060b220c004408e2ac00281756bc0006052650000c08003b9008b38804a3e29c4000a33bbb00032,
  0x800aed006c84800c08002e700d884801a0531c800360847be50002d480280800517016dc48006080eaf5002b80802a08000b301dc7c806608a1b81000060802a6de4d4004a01e458000418f690005607b36400700295a4001808038210625a480ba0800d038703c0800808019150109708004080017f3463c8800c08005e73f465080380808a8500866080c60800b1b02f764800c08017b9011f448160082fc9500024c82c608012cd01c97081380800a930127c0803a0a0e84002a93e80800780802627000df88078080671301f7288092080fb0f0034e480d60800c77003d08816e1f011c009e08002411c1ed0802eb3c154000e080238f098de8800a1493ac003252a740003c3ff448004008015910028f8807e31f38c00debd0510003e0801693002efc802a8c944000580801319001bf0803e080663b00057481f219ad5001240420a800b010e8480012080013308002ab0112e50028,
  0x80016f3fe97080da092319100001480303bd2bc000a462b880048080062b5bb468818608005fb18a0ec806e36c8b0003019bd70028e0802b4b0009bc84da08008f9004b80807e5fa8fc00220800c11003cc080621dc4a400640d119c00020800cfb081ad080220804c67005b44801e080313901c7708002bf96cc00520800959b08b4880440bb3000036065ecc000436e49c00560210e000be080c01300036c8024024aa4001e441060003c08013070cb0e8803c08015cd1288b08012504b9400ea0800313d5e4d8802601dd940022540eb8000e080b4c1000224803608029f30b9c6080523a7904004e0801ac904b8a080ba01b2f4002008000c118266c801e0800287011030878c08065ad008b4880c0080ac390005f88060080064101ecf880eaa0f994000a7d9f700054082629f0003a8803c08005113ea7508066085be8f0000b480620823bd50003408016,
  0x818f5500216880282a535800846bab40033e080396b0050cc8024080036d00c6348052032058000c080010d24bac0813a08028d504a0d482580a294c01902808e400b60800f5904b190801e0800d875f918c802a5dc6800064aaa58800980800e7d044cf8802e0808c8f00c1d4804e0801085054b10800e080031300916c801c08086cf000474804808168ad000a2c804428dd7c001214210000100800bc356e4a080440855a3f00015881542bc950003c08003d7c18288803822f2e800540802eb100c460860a0800f950018cc81281f8ff4000a0801b91001848805008006bb5aef788018534d18001608000df74ed34801e080051500ba9080361118dc00142049bc005a2bd488002808002830a3848801e08001510383f4800808004eb02d0c4802e08038a70083d0800676e3fc00c8b4903400904334d4004c080302305511c800e02ad4000a61871ac0012,
  0x57e7a00012855764002a080ea71001f488192080157f0080ec81b60816513001d1883300641480036027694000c04322c000a0687600030080cf610004808032080055116262c802411b59400226e82900012080006d08001751e75e5003608052c900f9008030597f6000140800fa3109a0880340c5d90012c090a680030080469d0139c8801e6e0c04001240df58000e080296f00dbac80460cb19000089e2240005201f08c005014152400e208007093ca39880f2a3818403fa0800043080079f042721026c117bc8002210d4b400e0052fc4004808ead31000014803c08069f70003ac803a08058a90016688032080034719a41480280800e090035f48050085344700007c80400f28bc003c7cc80c0038089c47f0000d4805408016db01457c800c08000f108476480dc0800577376224805a08c3709000060802c0801999003578800408005db0053408014,
  0x842349000088800c069d700016083c2590000cc800208e023300004080285dc8d0002609e9d4004c08001c90557dc800c08000ef03d554802c0be775500000480be0b4f600026585b0c002416d48c001e08002336195708028c23e8001be258b0c00120840e770001a080ca080a2290002c480cc08002a129a60c8050a5c7b40070080016105a744873a08000e5062d408054087aaa9000148800a19eef4005608153350002a880160f86dc001208000e30800241139909001201a28c001e058f08000603c96c0054bc4ec4001a080017b042ac080825b4a0c003c0204b4003809d6ac001c03d9ec000c0801f750008ac8032080035b6d402080180803c8901cc3080280804c1b003060801808001b100b3d0800c0ce748000208032f9073c0c80f00800101018974803a1b0300008c08015110013d8803a49b3b4002a09d26000080800de7004f308018,
  0x16b124000408005d100ce6480ce083d24100020880040809787010920800608b255b00003c8026281ff800521613f4001802796c00b026a55c00287bff0c000295b240012008064ab0109008208080496900a4108030080125f00a650800e035324000a28f920001e3bcd3c005c0281fc003c0824fb500013c804208069010126b0809009019001b40800823014f2884a69ff04c00167738b0000808021fb0532a08082038c34000ea47ec0004005f34000b02bdc60002207113c001e085f8d300006080380800b5d012d308078080858700038080ae1a2c0c0004086a3c0006081023d000270800c08007271b56e88020157078000a08001a395d57c803e10ebc8008a0403ac002a1202c0000a080e8db001404800e395690002208cdcab00002480bc08005d50e160482da080001d08000a70875a14360080326f0044a0802c,
  0x660fc0006081be2900018080123140f4001ab64088001e2aab94000a080c27d000228800e39adfc00c60801b0006c753ae8006607ca74010c085195b00011481d6097aa8015408006df0080a0800223b054000c0800e9b0180ac8076080018d080023901b829005c0da420005827303001ca082508100016c819608004eb0a0350802c0801525003a588106086622d0000b480e0080263f0934dc80ee025650000c030bb800140800f1703ded0801c2a9078008a56b40400020ddba0002408028db0c9d588016afe09c006e04c6300018080010d08e8e0806a08005933599f4800e08018131a267080220868f410000248056080163d02060083b4c78928010606b84402e408083b10003f480420800095080022d04e341008a08011c300173c80520806c8f000f788018080ecf30002b8804a6f16c40040070af4008a080b32d000c30800c0801625000f188026,
  0x7ca2ec008c125dac00ea02957003540800c5f3ec4b885760856ac10000948010080259f02264480187697340062080280707ed88805a111a8400a84fa404003411cb8c0048c6c54c000c080028101911c800608004b1039eb8801e083e0bd00003c800c080094f001b5480060929880018080013305c958804e08006cd272694800c080606b000bac80080800b2900454c80a22d4090006608027af000704804ebf79e80016082132900081c804202e608002a08012df01cb548002080b4dd000d60803a0a539c00301ecd14018e08ef70007c0802ecd01a6e8817408003f10800649008971002c0801c130b48088024049190012a08711b300008484a601dad0002e0811ae5001e8480e0080010d08c24c801c08002bd049854800ed9f960006c0629c8006603d33c007c0800eed013b848006080038b3e902881980800259076968803e094d0c000608000ad5cad00803a,
  0x8006ad239aa8807401a06000400859149000060805c2e5ec80016081740100044480a808025ab08b59c801e06d4700026216a0c00060233c8007606aaac0002373a6804900cfd9803fe31b59c00101e57e40078084287b0004ec80142a4f7c00de08004690337d88010081241b0007c88014085308f0002f0802a085f3350000dc8012080a56d003f6880185eec68002e08004c10a5bdc801e08059170043b08006080487900108c807805a2dc003209c5b000107a5ad0007a0de5ec00246860cc0022080975b00027080080801b2f044d40808e9156b406b40801b3707e63c80b603bbf000040a7c28000608018c10099fc805029e94c003608001cd11b8508076072b4c001e6f82c8003008002f58964a88002080042d00796c800604fec800783076e800040ec4600024874c980014082b9810003b0800a,
  0x8002c57a8c98807408083ff002620800a080f4c30023dc801e080a2430031b0807a78b60c00340802cad000f2480242e818c006e08e08cf0000508036b62274001e037408012005e7a801487ed30800aa05f83402800800025080014b20862d0020089f5f3000034801c0800557003f848018080025f4fee348006061530001401e98800040a90e000900c660000380385f00028080040900dec0805a022cbc00500829971000584800a082804500067880da080993d00ee24803c080286700293c806c080060d11df14803008000ef0b86cc803608cf22100003880b26c177c001e08089fb00a578800e123dcc00402ba8740024c35f1c00ce08026ef026ea8805e08006f70179348440080032b01d4a482aa08006cd4b97f8808a53d36c00a208000e901c50080240a1dd800080514d8007e8ff2e40054080240b006b2c80186f5b54001e0dbc580088,
  0x80268f013d10800205fb6c003c7dcb04002849415400d808ac66d0000b4817a0800557b968e08132019fd402c408028df0074ac80200800853010f3480360934fe7000038800c0802b27000b90801c0574080110080080f01529880460801ce10008ac81ac2a248c001eb178680004082050900009080b00805b4b02b4f0804603f2340098059eac003a01ff2000603f6de000da141d6c00840648740018193f3c000c02ebbc000a08010850802c88066080239500951c80780896779000024809203f66805e00800fd10152b8800208014d500d2f4807208001df0800209023a81000a08024df11c7fc807443a73400640ed3cc0018080024108003fd0133d500020812521000e38803408000471589a0803c3c69d80212080015b00a39c8046099b811000018803c08002dd0cd0808048080017f0a58d0804208005c9006aa4801e080026b00b4f0800e8af80c0036bc07b80010,
  0x80113900f7ec808603d7e000100821db700018080c808396a90001d0804071e0b0003822bd0000066a72640004080c34f00063c80380af4ec002208029830221b88030080305b0052c8801e5f712c00920803fad04e21880840800b8d022ab0809a0a46f400440669ec00120828e71000230806408009eb1341d8811a0801fb5008b14809608001070edc4883ae092e93300000c81da08005db00e6e881b00807589006c48800e09333c900001c8010080004f08001f707f5e5003c080565d0023dc805001e5b400040801f0d00299480080804fa900151c802a0800869011bb88004c3a95000aa026744004008000ad0800355015e1d00e63c71b0003c0225e800120ec7d4001e08000e30106a8800c02a0e0008e08000c76800f4800e0d2238001e0800f7f00187c80e20801127004b1880e088f0e8000c0804771001f90801e0800a61003bec81741b02cc015c10264c003c08480550001048016,
  0x8003fd015720800e081263b001b5c8028d99ac400420801d1b001590805a08019ab01011c805408253f70000848012080010f03e7308060081d12b0012f0800608002092c7f0c807226a900003666092402ae080582b00270881aa080280300c14c82160801ec500e6d882160801433050be4812c0c25cc001c08016390016448030b17f5c003e0833ff50000a0804009c7e000780842a0f0001b0805406ffa800380800a2100347880240800be1909d90801601c1dc002a721ef0003c0637c8004e080029506489c80027723a8001c08049df007380800608afe0d000024803c080121d4229c4801e100005334efc080241809780126022ee400660800061077e20816853d09000500800419010f90826a1ddb4403c61868b0001008108730000f0806c22e108001e0634a4001a30f05800102e2228000208006850e3b948088077ae4001a0e71c0000a,
  0x4a9fc004608008ef004218802c08003a904d090802e904c140026080153d002c78800c0800511018dd080ae082580b000f2c805e080062b0051a8800c03af200014143908001cbb5b40004a25788400e40802605002b84824401a52c002a41d2b80024b0154000243c7398002c080cc610010a0805e065fac003202e700004808033d30254b0805808001fd00b9408560527f00001e02bbbc001608192a7000168800e2a7ae4004008016f700156c804208031030287b8810808c2bbb000018801a0ec714000a0808a79007020806c080007f08003a901ffc9000297eb6c00362d8b480018024118004c0800b65019e30823c0800577033a18800408023f30f54f0803208008ef004cac807e53efd0005407a218006013e4580016059124003e0ec120002e34c8e4002c0800aed00ba1c807c0817b0f000d2c8020080232f001004800a,
  0x80f4450005ac84b6080c9050077708074abb978002408571990000a0804e29cefc0054080033502d64c801608002b308c5b080720802ac500b1fc80f6080069d0038a0803c08000ad205fc880923be7b400040801915061be4803c28cfd40006080002f0589f880084baee8002a01eeec000401a9040032131ae8008a77a23c002e080036d0dffc8806808028210091b880780896103000038807e08034630063dc80060800f3100445081fe080927500324482221d3ad0003c08041ef007328824c3746e0000c080100f009178805208000972381f48014b4989c0010081429f00395480500848dd300012481080e246c006408078d300c81c807a07fbb001660c4d1c00060801297009318800cd27bc000120800a67020dfc8054082d359000054806608002dd00b4d881020822fbb0008f4804e08011450da2c8860247f4ec00040801ba7000a5c801a25e4d8001608007cf6c64d48014,
  0x23e098001a08004bd01f70c801e0803cdd001dd8803005eb68002808007e1290058806e02cc14000c042c5c009403498c003808009f70076c481620b8348000408017c90d66e0804212c6fc0066081205f00069080840800f4f03cc48806008d38ad00001880980800cb3009448800c080057700f340805808572f30000f0801e0800503099ad48008080bf71001cc4804608007d36c34f880b40422d0001e083a6810002f4808403ba9c00500455ec0190080099b7b7a64808ca6faa404cc080348100077481322584f8001408015cd180f50800a08057a100b48480144cb1c4001c08039fb016e3c800208255800420800d8d0012d4801608002c50406688182a19fbc0040055cd4001a0211f00034058638000e0408d4001e0800779006cb0807801a80000100803eef0117608062078d4c005a077bd80028bee97801a6080afbb0076fc80e8,
  0x80fa13000de8800c1fb1f00058080010d0196e080d40815b29002458800a0801c8d00d164800877af74000408b3d4005a0800a750526f88096025a0400c2178178000408020110181e0800665a7bc00600672fc012c080187d007b6c803c44c6dc013475ba2c01ea08009f703292880ec0800377006730809c0800ac10c1e88802e0817429000294803009c1ec00a40d81fc0066019ce80262082aa1900008480320800107080020b0a094101361d157c00120804be501e930805c08002bd00fb98800602989c000c0ac874002e080fe930006a88096c34914001e1f97700032080028308002d701966d003c08059210008bc800c09482c001e08202c70000a0808a08a210f0000c4802803d7dc000e08003b900b7a0804e09250400160842e570001f880664c58dc004e0bb6b0005a0808d5b005dcc80420802d07002028801e029cdc02721766f80460,
  0x8018fd00403c802808037d500044480b408136bd0004d4800802293c00120802a0103061080ca19b654001a2759a800b808005ab005fe882180806139002048822801d7b8046e246584004c01d5ec00500cc04c005a0c3d70002819758000020800af1003efc80525375b800081a4688001c0800bdd2654d0801e541014002c080b11f00194c807c59d00c00480800955009e34800c0831b6b000054807a08032e9001138802e080258d0053ac8054090504001808001c9147504805a0802285000d8080200800043035d40801686495400aa03244000460a7872500000c80606091ec0074080205f0509e480ee0803f7d00d23082720a65dc067212d6e8000c08000e5080019104a0b100180979ced000020800a727c4400ba0808fb30008e88084080142f0064b0801a0800a9904c7e4802e040f80003608006ad06396c806004abec0012643a100044,
  0xdc1c64001e080016f080044f00c58900b408002510063f0809e08920210000dc8004029574000e08fcca3000010802210e33c006603fae001ca01c4a4035a08aee7d0000c880c60800eed09d4b481ec08173f3001ff48004080125f01d214801e32d9f0001a0800029127ec48048080fa9700010c801002298c0002080d9450001b880280f9948000c9a95600012086141100003c800c1bed84001e0abe8800420986c5f00000c801a2cc3300004082a61f0001f880541f4b80001e0801709001044803801b49c000408ec44003c0807a65000414801208016091cd6d080540800b6522a29880a408294001300808d0b0004208210080008b0d0d4082240e916801bc08001372155008118082d4af0001508066081219300363c8092026de00034019ea8006008001c1c9a0c8802a6f76ec00180812239001164801e09031800c817b798001808002a103bcf8807e,
  0x800e5d00d5f08080b8cc7000c00815ee9001910804e72d6840016b4c0d800ba0965f4009810c174006405c10c0072080021d104c2880420800c315d6e34809e040b3800541e10d0021c080002f54876882880807b8b002dc882e208f18c007e08d604b00003880044e1da00006080d169000bac800e2a4148007802132800340800191cbe620803008001330768c0804a08001c96549148046c8dea000500801159029f00804ca450680014049e40007c080314b002a48807e08d96c00182800003a2cdfc82540800be90030ec811e08008dd00a0088056080097717c62c806605fa40000a08002b3007914801208004252e8858803608127b700026480e008029bf00313c80249c7d24000405befc0090669834007e080016700ec70803208003cb080079d00649500660620c00058067f50000c066fa8004e0800bb700a4ac8032057a480022,
  0x362410000cc71d38002e080002b25029c800e08002390540e0800a4759d4006c0800509019af481ce493f380180093abdb00001880ba03126c01705ee5cc00fa187bf00060132c3000320800fef004c94800a040c98007e080cb71000204801a080003d05b6a8805a0855ac003c100002f68809480640837b1f0000b4806c080e08f0001d4801a08008530055b880e4085f9cf0000e0800c0a6ddcf000008807e08ff593000014801e08006f1037eb0801c0801cb50340c880b439447000142cb8880040080143301b2e880b60909ff300002c80fa08028df002ad880a40800dff009aa080f6688dec011808025810041f480bc4a165c002e08000e903e550809008015370a0b30801408005d50931b8802e174e34000603fb400056080127d0521d4801608007bb0243a8823c026650004e080148d001f3480a208003d72a95b081b408013691d7108803008019b107813880c80805c770075c88004,
  0x3d40000341cbdc8027e0805ca70002e4801c08b6ec10000248374396874002e0805a7f0037e08018483570012c0804d950003d88012db23c4003c0805f7700486c8032080151f0014c8801e08007ed001cac803a9b62c8001a080c49900322c80720800ac1142550802815e8800018080689f0014d080ec080033500b218802e0800223080078d00bf4d006c08073e5018ec480085de0e4007c14d894001808032e90008c4803e279430001c0e3a48000c546b4000200e6c00002a03da0c005a598f7800ee080166f15ca44817a08005bf009d08811c09ccb00004080030522cc68803e01e58c001e1c7690005801d280006e085774018602ad58007021496800c8080026503572880f0080065b1495d880520985ec900000c803008051a10050dc801408003ad058ad4802a080062f0250d88058a869480078381a080212080006b08000ef046245002a,
  0x542fc000a08b350000e9a5aac00ac08322970000b4818e08001192d826082e01de0e0021c08000e3086c5882420803857015cc4800c08037f100269c8058532e84004408009a9006964800c0802b6f00200c8030080240500f44c800408072e3000894801208016bd1241d0801e144cfc0012083eb3f0000f0806e08055fd0006a480a8080872b00020c802a31ac90001e080045515953c8016035328001a0803127002d5c80282cbc14002a23edd002160800ae50067ec804408009ef067a1481c2055cd801fe46c484017208008ef05f7d8804e080134300837c803e08007790020e0800a08000f1035d0c800c25eccc001a72fec0001ea245a400a0b8bdd40030042a7400020a29e0000a08301fd0004ec8062102fc80258b07a1800a0033528000208afd4005201b0f00038046b80000c0818fd7000ed88082080026900c7748032,
  0xdf858010c0803a87001f5084f8080132d0dc020801263a26c005008059db0222c4801c389eec001203c9c0001a44350c001e0803565084070804c0808af1000bb880f208004d501126c81cc02feec012e0857f61000220804c03e9b8000e080811d008524803cbcda6c002498fddc005a0803ebf001f188004080d8670071d0803c0800cb302a228800e0ac9ac00c40c67d400aa080980b008540814408017d5031a48805aa5813402500df1c400d426de0c003a080080f00f6188030221f88007e08004930065948108080189d0387e482a27815c80088026f58007a1eb284001c01fd04000e1d3b4000a611369400325b8710001012ee5000240810015000348802c0a66c330000108058153de0000c0802fa5000b58801a08004ebc7c8ec80782f08dc006402376c003c080092300279c8032080c595005b40819e,
  0x800a21002958809832ac08003ca1e2d000360800fd30081d48186080363507ce38827c08005e706dc40813e08111df00075480644330d400960801a7d12b85080aa01f2dc0100080085f035f04800608000610800065257b510012323f7c0042080137b1d1978802408001850800269024901002c075c5800060dd28400580800f431f61dc809082677c008c1327c400160800925008928822201ac3400a40808153001924802e2e31a0003c807d98002a068a3c00440494bc008a0800029080002f8671e9401e74374c01ba081b54d00070880a25cc33401ca080004908001af2d361100ae0800d0300288480d007a7fc00061c7ad8000e05e25c00420800fe9002de8807caca6d000800f7670012c082c239000a7880120800e35015afc8028080c65900039c8018235c8c002a100000b080003556b8c1000608004c1004bb480620262300066690ba400d066e18400ce,
  0x90a95000420be9a4000c033f54002a080013700c0c0805a0aa23ff00000c801e04adf0005c080587b021e388010038ce8000223eafc005808a1a5b00003c80080802dc705abbc800401aa8400140801b731162548012080050b00302080460801b3b017124804803086401280813adb00137c805a26cfc000425dfe5400280821bcf00009c8024080e07b0021fc80120800167015780802a0800f5313e264806c6d8dbc002a08000430b9a0080300804e3d00072080fc021e580110080f67f0014f8803a091c4401da585d20042c080f87b003bb8803816e488002a080741b0003d48018080a5f700072480180d2dcc00060b460800762106b401d434f74c003c080005914efec80022c86a8000c454df0005e085493500006c803c08eeb3b000054800e0803a1f02d8e08028036570002a2925b4000603219000080812bad0002e08064,
  0x8025f900c730801c2f41c8000c06f480001e1935b400380815c1f00015480300800ffd00218c801e19154800465ff2ec001ec6bc70008c08ad11d000038802e09e187d00000c811625bbf0000a611ae4001208350f9000618801e0800bcf2ba6c4802638d5f000c4080002b08000431d8de9000621977400c20a112eb000008805403deb004260941f4100001480be08026d500115881ca02750c004008009e361c50c814c08005ab09352c80302de23c00580801ead001af48026082df1d000080801029a2a00008516bf0005207266c000873420c003a01f8d8002a080421f0018fc80060a597800740800d13006ee080d00842d8500054080b6b8d03c007c093d42b00000c81e20283e800b40e49d0058e080571300c0ac807608079b100f8e8800c05d6f000028fc314001e456350002808003f149da008042081428100198c8066,
  0x5d3e78003a24e97c00a208003fb00b7c08096080470f0016bc83aa3088c0016c08005c9009d38810a02ba2c00422dc4f00094080052f591558800616bedc018008008e133de6c802a110bc8004408dd4000101439a0001a037a8400a0040e6c000808187b70000f4804e0801c4508b100802a080a3ff00095c8006080ec1b00026080c00800841014d20808a08164030001ac802a0800c89122b1880282e3f38001208026830d4fc4815808024af000de4810c0800161014b2c83060800cf72bc590800e080026900c33480240532fc00968cc960001e36679c001e080431f000ff8804c8a01b0002008029c3002e70808408028490036f880100df72800320800f43149d9480a002baac002c08009a90e387c80240800059083d4c80040bce740050080a59d00835c80d608012bf001a1080b40802291001f08819408000a3017bc0812c080051702dab8800608412550002548006,
  0x16b948003c092070000e08016550053bc811a092c0df000040809a0876f7300015c80c008006fb009f24809813b1b400a2080badd00923880060ca33c007657df20008c179cc8017408002830800481009561001e08beacf00008c806401f194003608001a5080040901053100960809e17000624803c08003cb0445a4813a0959f8003614be3400761377c0000815517000221361dc000608044bf032760801a0801dd7006d0c8076508ec0000c3149e8009608061b5002d9c812caaadec036e0219380204107ec001422461d4000c0d8e1c0024cc3ffc0014080051b003814800c036c04001c25f584003c081893d0000fc803c08cd9c00180801aa700492c8098082a0bf00010c8006080094d003bd8804e5fad64002a0801279002288803c0800565003b60807025794001160804133001acc80fc0800061070f34800a2bdc880008,
  0x8009d90026ac804a0801349000fb8801806d1a8014408013d9003b00815a08005f300f66c81e0080139f02c6c4801e0216f0007a1b6d7c00be0817ffb0001e0811a0900b4001e0800565020e50800c081d699000b58801a08000ef0b29e48016645378001401d390001e0f6c7402be080036d0cfef882440801b47018ed0800e0807f6d0039ac8028080023b0097bc8014080ddc000608000ef0800199063611401c080f9310023b8808a080038b2e854c80541c962c00e008094c3000b0c80420802b3f0039e881d2085588b0001a480260842a3f0003f88130080c77f00076880bc080c66500073080367254ec00b818eff400680800f95052424801003567c000c026d5402640800989020964800601f1e801b0582d9801160848ded0001848024159b74003c08000a7332adc807e0816739000230803a05ef14002a30289801880800277a9fdc8800c0802c2f0007008010080064726dae0806c,
  0x19ee4000c15ae0c002c080c18d001f4c8052180000508000256c0001406c080007f0cf168802a08001e7251304835a08000f1388020805602b8bc002868e59c001808008c310dbd4803c081f8b900042c80420801777000f18802c082b89d0008608060a6232000047fb198000e34b9ac001e08013f3316480805a083e6b300014c80100810a330025148002080042d2c68e88036603bbc009c087370f0001cc81ec082bebf0002a481900801c2701ed74815e09a4300214065ef8000808005f30389f8802808005a7218f888038110d68000a080749b0127a480660b7c7800261e1ae4000a08001cf08002e7026a19002a050ba4001208001f30836a0803e08003e50bdac480280800a3900bd9c822a080018d080019101b38100600813db3000dc0804602f1fc001406f374001619e120000208011ef01b94c807c080526d00060c812208020ef03482080160cc27c0054080f8350006e4815c0800b0308f61c80e4,
  0x80099b035adc802e0d66c800140800035080006d06f131008a825b84000a25873800c0080059506e028803208016690033f480180800d6905c3ec805e02080800e0063c98024a094dc4007a080017506e0f08054084760b00003880ae1dd0640130080010103a4c481520430a8000c20d470005208032a7039c54801808139bd00081c804a04dc780034121f2000684265b00016080028d00de6c806608011ef2d0ee8805a17667c02c6080aee9000d78800c08342f70001c08064080118300f01881ee0501ec00c026d52c00ac0803b5f002b44802a08140750007b080680932df9000020801008002ab063180800e080500300587c800c0800185047af480660e6180004608199a500240c808013d56c01927168f0000cb78f7800044e8490001a08010791292a4800a081a0cb00178880540800d79001ec08014a6d398023a03a81403220801337113be08066,
  0xe0808004e080e8e1000bdc801e026790000608010b10078e4803002ab1c0032086dffd0000808052495cfc00080256dc0012080037101f0b8801c08051cb006570800c50f7a800e0080463d0260c8807202a0ec0016a716d8007a0b57a40076080030502e338800808007eb004238802a6cfa84010e080044500840880f408002e3005340808a028614002a1e2778001849d5c8002c08031390119308028030f000012892d9400b40802f410173f48012046fb0001e08540e300008480246624b4002408001b1010a04805a62d9f0003c01f33801620508a40314080281f004f3c803c1134dc0124080062f0051fc806094d3c4007a08009f7015598804e28e704000a080048101e528800809482800160800515002d3c800e083a4510003d080581ccbc0001208003cb1b28bc81620c9768011cbd54e00006,
  0x801f750692f480020298100048091bd7d0000208088080006702d0908006081387d0009e4802408001df080020b04f77d001226fad80078113658002c040490002e251f9400c20428f00082be410c030212d588013e6d480401f6083a51f000540819a2946ac00a608013ff00c0c0802008007b5007d008004080a10b000d68806209e8ac00100a23eeb00000c800201e7d000462e368c0020080f0a9002f7480106dd3f4004a0800c89001970803c05aa88001c080001108003d713bd21005402ea280030080c181000b5880260800529028c1c8082080315d000708807801ef78003e08349d300043c801c080013308002e301827d000c080d7cb00195c800c4728fc0038457e14005408017410582ac80420662d8010219dc9c017803d97404340740a402ac20c084003a100010f02ddb08012080080f005604800808006a136118c8022080217d00406880a8,
  0x801c3d0216848014070964005208000d3abec28800604e2dc008c8cdcdc0058083cb150005948578c685dc0048178ff4000a080016f01b3f08012494ff4005608017bf013a00801008000ef06e82080863a975c000a1229400008bea530005a0efabc004c05019c000e9d5e7800240800095784d008070093120000e0c3ede50000048042083f7f1000280803411e1880002047524011208007e1070e30803c0c42180032082d9af0001b480660b2e580360a0fb0803de1502a4010e0800f25004d5081440801da7000b488064080045d08006850070e1000c080084107f87880081b9e680016079eb4000c08272e10000cc800c08016b5026a5480183f35c4002a080036d0e82d880320eebec003408048cd00c024805a080026b00c2b8804e0806ef9011904803c08006a102f10c807a080abd7001b508010080dde7000210800e0805e0d0015648010,
  0x20e00001808018fd007db08028146e8000360802c3902c55c811408003df0bdc84802c0800e210d2c5c802e080a9c10004c881740690f000840800329063f788044254cc000ee08df840038087c8f700010c8028080029500a704802611fd38006a253c2c000e0800815002248808e08108050046bc800807270c003c8e12fc00420cb540002a04eebc006c08007c3072604800a121080006e081794d000404804208001672e3de0806c080082104356880c0099b48037819302800600a097800184331f8006c01b0d0005e08000490830dc802c08002cfd4ac5c803c0801085034c648022080136d074c4080420802681007fec80d8080017b0595d48014b8d9ec006408d0a3b000024800608167cb000c30801e08001cf80ae1c802c1ee17c00400802513000dec80c802347c0052080022d0af1b88032080341b0036c481060800a97010d2882ea12ad9c0040,
  0x45cfc020a08003cb39dd70813a0800f950011a4801008145070005dc80b406e49c000204013000640800d01040bd880080800329004948803408087bb0075f0806209cfd210000148076657b40006e080750700086c8018080157d17090c804e0cc178005a08002cf0129bc8034081a28100033c8024080152b0a824c801408055b700961c804603f90002700808c9f006ba0847008001910130c0800c08001e7056e28809ab855f400384067bc000c048344004e08003772603908016080138b10e7a4802008004cf00fb8c80400446640032080048b4b05808018756790000c03d588002e5e0344004e0f93c0007403aca8014e080129700231c80eab08ea8009e028c6c000a0826599000078803c024ea00062371254002e07740000140738b800182b1f18002a051c5c004e0e1068038e08002ab05ce1480ba08013911a68f88014,
  0x80232f00421080300800d870693b0806008059d10006b080fa4b365401b0080004908000e51af2d502e4c5f47c00727972100186032e3400282e8b7c00303ea834006008015cd0040a4801a53cc00001e090b5c000a0802cb7095d9080080ae02000a825a99001560802795018dac802e080aefd000888802a0800047080006b9e53a5008a1174e00006091f1d7000024806cbfcf94002601c25000166d0b6c002602ab980022425274001a031240007c27aae80012081830700062480080a88a401a20812503002f108066080d4ab00021c828e080017500d128815c249f90006c030e58003208003a900580c80540818ba100016c805e080469d006ab0803c03df980014080505302b15080182486c0003c0809c65001d9880d80801b3100dd08818c0800257080026901a20102681c13d000d40c83d8001608064f100314480b01f2494001c,
  0x80110b00f1f4808e09e1c000260801ab911dcbc8018080b32700a6fc80900274c400541775a403484fa7d402580a7e2400600801a21000d54802802c37c007238e3c8002476800000200800acf0f4c40800a08000b5080068301fd4d0066065a60003c0802d4d000f188030085c947000258805a0ca7c40084080146b003024800c5a3c84003209b722f0000108010080002f08000c11790d100981d0080004e33d36c00840828f1f00014c8024080d48300059c8010080a913001fec808c126f0401d40bd4def000004830a0e646000f80801ca300f070805e20e6740218083b1010005e48118080b9cb00105c800c0804d3300a26c80140d0a5c000c280d740048080085f001a8c802408000b501f57c800c17ac7400100800bcf004a7c8038047da4002e0800d8577c5e080361361ac001e0803379000eb8801e080fde5003d8c80ea0811471000138806082d7a8008c,
  0x8001fd01070c801c070d04003c03aa7c0002080004f02de6080a20d482404720800e090ebfc8812cba2520006c0805bc90006488014080521f0027a0802808004e10049b0808c08333c100012880d602f84400020815c1300194880640801b5502c7c0801e03ae540014439b140166324b100062111b9c004007086c00420835a1d000078802c0800101017dd0802202453400240805e750019bc80fe01e178019208013df0018c48034084156d00042c80a216b46800149a0f3003ee0313bc00082098840016338da8000c0800239611940801426c008004e09ee7c10000148028080359b001af48096080058f06018082e8080005302e83080a4154e98000a0800a6307d99480180800ddb03f7bc8008080162508e81480120f1790005ec1b96c00420f81f00038080d4dd004ac0805497a308000a084f07f0003b480aa0aa3b0002a,
  0x80ea71000510801e0800f4f5367fc801a392380001622e56400bc08003d7ad0ad4802a080b5fd0004b8800a080052709975c80800d5e6c0016080366b004f9880300800679273af8807204505400781e3e04039e080f635000c0881b62b174403400800a7b0029f4803008045550012cc801a6a017800280800de500469880140922a00064024d9800065c2524004a08002c500819880124f2b74005a0812200010080a463001f80801a2a463c0082080025f0344e880085c051800060806c2900704c8036080015b29d440808e0ba15c007208021b50fc0c08038081c687001550803a080fe4d0002ac853011420c00180988bdf00001c803c112a6c006a08011ef00c3008020080038f0066408124080201b001ae8810eb98a4c0030086c87b00002480200824d7b00052480043b636400360323880020080006b18a7f880ae08029a100310480d80993640114,
  0x6064ec02060800241156ec88286082576900018c81b81e9c4c008e080050b29d240812e0825a2f000634802e0801a3505dbb8803c0800cb31831b080180f0de000420804f090014f4801408000650857e48016019758002a0800455035d3c8008080059f0031c4807c097853700002480060801619099de080500807973005780800a080366d00b694805a08257a50002588002080b4c70002a4801008003d700f6e4800c0416f400aa081a05f0003e8801c08013c300d650800e111ca4002aaa27800028488bb0005008000b501b89080822089a40038d956340264100001d80ac5c849e02fa3800240803f3d0338b080820e75f400260e9680001010fe60002c08005ab03c8f88034080009d6a626080ae3cf66c008cbf72fc002e558ed000cc0804e4f03d3688042080051b246864802a080018d589560801208a81f300003c800807cd2400a608025430146a0806c3a3098000c,
  0x61bfc01ca909998000a02193c000606517800aa0803c1f069074805a080299b00e080803010000139aee208076b9b644019233cbd0016808002770a4f4080d20b70540002083e75f000058806c08001e70151c08034041238011c02d02002bc087cd80084091aa00026181f94000a0815af10000c0802008001010d9300801e0801543037b2c808e5f81280014080ca8d001280802e491d84005c08016bd01886c80480872f6100004c803c073aa400a8080267b0098e4800c039fd40042695ae80024080360500143080302c9d1000120807969004574802203d4b8000e5a1034005a080da23002f4880be01ec24003e080266f003b6080f008024df0008c080d208214d3001324800c027ba400284ec48c00a2712470001847cc40000e0807dad0003648048556f3400c60388b8001e1325440034,
  0x12ded000180728600022089b911000084801a085d1c7000218802808014592346a880506b7fc80034080001f08e710806608000651d337c81560bfef80096080045517789480320a8763b00000882ac3e075000b8a95c0000a20814927000a2c80061d65500014080ae05002d28804e3ef4ac00d2080217d07170880c41d49c000260800af13f7204802e080e07100226880240803463005d3080ec08028510bad8880be080004708002c51a7535012607ce300030127e9000020800cb5109d448102080091d0154888060080920301179880400a3d2800020800e6b01619c803a08005d507e5d0806c08034c900e62880540803841019bf080120dd6dc017007432400cc664534017a08027b300d90082bc04fdb8001e08010390e23a480085800340030080295d00707c80288384940060037aac001e080c0310091b08056080303b000794801c08edf400869c1d6000b2,
  0x800755096aa0822642dac4001e08001193c7b4880080800511009028803408008273ac6e0802a0612b4001429d5b4003424f3e4025884f5ac03560803cdd0045e080400442e0000c08142b100037880188a5838005a39e934015e03b93800180800ceb001618801233da9c00cc08000a70ac4ec8030a54fcc0028080113932b17c802a08014a1000d3880502b953800ba080268f0224d4801205f380005e3b292c00a8080048b17e56c806e03ca28001e0c8cbc005208000290817c8801e080187100f26481682393340032080625301b598804c08029e9006750800618cd2c005606fbf8003c6876800018080079f0c5e108238244f20024e05f864001c157584006c08005f300b46c802c21c97c005851edfc01680caecc02423f6818009c0817e3300016080241355380048472ce800fc,
  0x800647003a1882caa6e67400060801b910019d88010080317f01c728800cb199c0006c0800cf7004a88804a586504000a08004cf00504080080f7cf0001608012af0e166c804a09438430000108040080a8c7001830801410000e3039188803408014b70095a0805a0802627000e7c80244476cc003e080032903d3b8807008bee8f000018800e213bb4002e082cf17000630809e0800d8b005764800c05e864004e9c97a000a808016e100d07080160800277033d2c803e0fb968003c389dd000c4081fca30001688012080090509a5cc84b60800a81028068837e0e9514000c7eff54003e08002d70079588042081ae9900147480180800815002674803a94f3e0003003420000780538b00032068774002404a7340012080446f00094080840b4a881000008801e081572d0002a4801208182a50000e880106d67b800a408000df3b7890801c1f4988005a0800c610065048032,
  0x2870402d20800097023b90805a01c0840022080c9e30008b8805008004932856c8802801c0f8002ca38e90007c08313c300004880c6080025703483c804e0a9770003c064b78007808004a30598c8800c0510900002395f0c001e0800a49032390800c0801d75019108804608002d7010e54806c46bce400020265300090080115f000df080360802d8900064c81200800f6b001d9c85f81c2204025a0dc640005208007450a42148002055bc8002e082d3400bc01f3b400040801e0b001164803c0803f3d00080480320d0ee0001c08000a308000e304cd8900540800aab4f788080060800f5b05eac48008080166f0433cc80041c4664005c11a7cc0010ad7b7c009e03b1f8002808003d700b718801a08003f10045d4802202598000380800aa901d170807208018130618ec8024070ec400228e5f60005a0aab62700000c802a01ed980680,
  0x80149f008c5480360800b3f00434083ca03380400741f15840046080021d016ab880860800337007984800a7491d8002408001332f13f0803e0805aa1000334801207adb0007205989c00ba6bd2d8004041b848003c03b0a0006e08008db0dcf4c80283f86dc006c08011272074d480021848c800121b5ddc00dc081589f000744808c080243d0094ac80fa08018b90ff690808c0800185014438805e08038dd03d32c80540a7b7404aa0800713962820804e0801d1b007d648008083342100065c802405c52400ea080ae6b0090c88046067c44001e082c7d90006f080326e605c00520800c890405d8801408eee0000a04a6dc005c03b2e4006605d9b80096093c640190080006b08004eb09267d01b20801f910073b8804208004a3045fd4804e08000df0176f8803408000615982f0802670a4c4007608003053d6ff8804e08001c906495c80a408002f50131748100,
  0x801c8103029c820825b18c00a208001a30190c880180803b1b007908802c09e680000a080035b05ba64800e0838f330004d08028080013734320080d208000890293f4800208001e7026608801e080749b0034ac80180802c770469dc800c159a3c001208aef0000c08050c90009888030080009d05aba880100801c190137e8814a0804e5f0010148014080220901b37c804603669002040805e9f007d288014081d8a500082081c608006b900267c80c804069c03460842161000318804808030fd00754880ea0807b2b00033c81400f181c00ca08004eb025f80800e89cf6c00189ea2e4001e046e9800180801cb7001a08800c08000df0168b0801cb51688004e080006717d054800c039ccc00300800d1f01efb48014078c4400be08001992bd7c080f0080017f0286e080e6080156700427c801603a608005c08003f50b911080044a05f8000e6a513c000608000ef06050081d20801993012c6c8158,
  0x80298f03645c80da13e620005e0803379007bb4808a08016b50a0d7081b0a7f7300026080006108003d705a49d01860949bcf000028814e135564001a08003fb0042b8800c09898c3000010817208000d305253c808408158b10023f4802c08032cf03af64802a01ef28006408017d507413080de7956cc020a0805449006780801a08013810692bc8036311c20001e0802c3900127c80302e4cec00062c9eb8002402b970004e080065b003934804c0ccd2c01260abab0021208149b100025481741dab8402ac0802e0d026b7c802e0264f000681b47e000040208f800120800fa3001be480482efc44001208017e9001e00803208097150003d4801c08000ad08000e9017cf500020802fd100f460800c0207f8002a080179b001864824408003f100e3348006c143a0033ecca48401ba084cc210000308020080143b003950800a04005c00a87eb8a400081505540030,
  0x60c4b800cc08038d70103408030084908b0000a0800c080b5d5000d18801c08001af643c508080080a0b5007a908016080008308000c710638d003201ea00003a087299500006c803201a75800a0992d18002c082f507000610800a9c2334003840c01c002208006d903ead880380804801005a68802e080276b0056ac80080803e050004ac804e08000e5080013307819100400812125003630806c536988009e080ac6100044c830612b530012c08007e100f908805e0eebfc00020812f83001fb8801c0800a6f08a4e0801e7bc86400240383ac001e080010108003fb03672100143b27a800180801a6901224883e4bcfd8000284e0c3000262d9e8c001208001bb08002390aa14100220803995070e3c803ca496ac00181fe09c002a29568000140800e2f006428804603d19400ae0335d00024da2ed800c608000c5336234800e01f480017238a0b400b0080b4dd00016c8034,
  0x80429700074c806608001250298d8803401f9e000620800bfb7c90ac80229eb1e8001e0805d79000d748060026ebc00bc044d8c000a08099ad0018f0800eb7ac6c000c0805585003c9480e4899e6c002e02bcf8001408002ef016bb08052080074f15606c802a0801367139fc880080a5c08006c2814b001f008039eb00381081d4535b1804ce08009eb00464481aa0801cf9001de88002080230900b9b480540802f11000784801c091e6c0014080b54b0013dc806608011ef0e5be08030080958900d78080120951793000014804608003c7006db08014081bddf0002f880040804d65016f208006081156300263480080802333026b04807e13fce8000a082fd9700054c800e080416b002ca88010080032b00bd78806824e2480072080cbd500013c807608002d701e528814408000c10145b0847a0968ac000e0858409000200831c086448000e220634004005339400383ff3140072,
  0x617d0005a01a2ec0014c14624003c08022670012ec8034080013d080031302934d002a9fc2a0003e27587c002808004b101299c80aa086e14d00004080b808005db009bd0806e019e1c005e08074a70008588044080a1530019f08084af4d880226081e4c036c08000e39a8a5c804a02e930000a08003012901b48012b72208000e087f34001008006a310962c806212ed98001603d02c001e064410003605a6b400602caf9c000208009d90048a0805a147b2c000608033c10524208090080092b008cc08024080099b003158817e08363250001a480120920c13000018802a08003b3041d848078080027707ec0c803204a470003c08077d5002a08801e08e8177000014805402774c003610abe800240800e1d00b620823808005030936f0839e0801025098df4825c04998c000805e9fc00180eb59400062d95b000400800e27048bd0800e,
  0x91d3c4000223e010005e0a476c009208005958e21f08054492218003a03033c0012ab8f10004a210e74004207faf8000403591000420800815017bec80f207233800640813ecb002dc080b613ab34002401fe14018a947da801ee31354c029e05d0600218080d01f000a908030ae5cf000160a9317f00000c80800800e75000fc480068d0e080022794f34000808c2c9b000014804608010fd021c78800201fd5c002e08086e9002838800208eb0bb0000148012681b5000420800e570031b4802e01a6d000620811a230016fc805e082449f00105081e830ae8001eca207a8001602d0e4003c04d0dc00cc080384b006e04809879b04400f4080166f29112c80b4080044505ad44801ecf7b30000802a6a000841e4a9800ba03da2c01200800a2120671c805e0805399001188809c,
  0x138744002c04cf3c000a084be530002e8803c1f15b000121dd60c0030080109d001884800208003550054888078080003508002654b96c900be07d3340230080a60d0002bc864210347800fc0b5e20005815cc90000808000a30186a080300802b3108c5c080161b231c00360b2ab8008608001e7031b04802e080553902afc0801808ffd00042080009d3f1b0c800e15d0f0000a0652140042886ea80030081de87000288801a0668740010072ec4000608993a1000078802a0c08ac004e080095910f6f88008336b78000c08368000b20809eb3005f0480841d3634009e39d6d800240803df3000a7080cc85e45800d8080042d00a0488058080188f009e28802a08019511b6b9480300f9dec00381ccde401fe08007db04f65883e20801675000cb4806208013eb01cb10802203c6e40018080090700285c80baaf348800ea,
  0x80050b0089708110080005302fd50801c0d22e80006180002f1840ec80bcbc210c001615550800b4028380001a0278bc0046060cc000d209e6c4001808a5133000084804208000a70314e880187e751800120819b0b00011480060863b8005c0801f9700dbb0809408000a31b99d880d2080127905a0cc8020433a140016c7435800a208011d106a08c80500ca70bf000004809008011ef2346a480340a2e7c00261d9320002a0613b405400da6d40126080156b214840809c0808a230084c8808877017800500e0678000a07470c00500800047088e6480120c5c800004180000dcbe548c044085d53f00019080720803e1d01e614801c04788c00122c9250006606e454000c30608400d8032604005408003fb1b6abc802601ded8001c09d17001620d27a4004e0875e51000030802a03a3140054,
  0x2a66e4007e080031d005250803828b4a0004e28192c006407ca94007402a30400a8080014b01975c835a0801e3d005870849c080006d08001a3022a89000253338c001608207410004c8800e6826c40042075bc800042c850000780800b2300e8b08024b02608000e1e0e54002e0816e9b0006f08008d51e40003a0e20a400080800815011d04800a5dfd98008c080afbb0002b080280805671000540807e0831a8100005480600237e400540809caf00438c8054020e14010409d1cc00060cd120015008000a708000f102198100127aa59c0034080011b00dd048008c7591400040b14d4001208009854b8ef88048347c2800801f3c18007808b971300002880d60839f1300008480320d1828048c35abf000d20822a1d0000d4802e13a3700054080008901bb88800c0647d0000e8b1ecc000a08042910137a08018,
  0x77ca4001e0815659000dc080161e8a6c002404349400d201c038003608091db00048c805c08002d70a1b34810e08001e70800359016e89008208310c005a08000ad63ad10824c080024b2006588014096911500001080827de98c000208002e396e4b8802408001395411e08054058fb802040801b410052d0803a0808e6900780c804a14f5a8005808002413dafb8806645b88c00260805441023aa0815c08003fb010468843e03e11c004c0805da3003e948068080184904a564804008003fd013c7480365cc958004808002570b92c8801e0801079010fd4807e698bb0003e0800527002fb4801252e130001e0819b0d000d84807c080022d00ebd4807209051f9000018800c20c88000322cfa4c002a0804681015538802e080be27000a2c806608010af0023a080080800dd303fb508022133ee4006e08003e5898a908034080052f062d488012d2ba9c007808a1c090000e480c0aedefc0054,
  0x8016930013a0809c0800fa10074388004080b5ed0004208072080046906a9a48002663e18001008116a1000f78804456d250002e080062b02949c8006080390103b3588062080452b007cfc802e0800a9366ab78809c080118d28a73083145ae698003ca5b2f000420800aa90032fc801c0658440008083343900008c803408027b30031a480120800779488f2880360350640062080bafd0004e880121fb97c0070080195b001a648210080026b02ba34817009db4c029a0b31b000221fdbbc001a080872f0028e8801c02ba40005a04dd6c00420804b49004f088002081ee8900148c805208a8893000060804802d39000b051c7f000b40812b23000cf882520802e7904ff0c808a08016cf0b88b080c4b9b7580042c0c9b4002c080008b0c733c8136080079d2d7200824808033410016708064032568001e080051ba69a04803c318204005c08274c9000a5480460800abd014610801a,
  0x5313c000e0a01c800121499d400a0159654002608a769b000098807e080c9170017cc801220e32801ae0800d7901b3e4817008052150018c4817a080100f00513881c60810ca90003cc809c0525fc001a12dd00000a080f21b00027c8012579ac80008080035b00c698807281818c001e0a85780028086f13d00010880800356a8006608098dd00149c8010200f94004e080349d00054080021698c40058080950900036c80ce080ec7b00283081a29e751c040e081e3590004b0803c0325c8000c080928d006480803e08027e30084d4803a08385eb00027080440802479002ff8800acfd17c003c080021d00cc9c80085ca0dc000608001c1212260807808001f303785080400800265beb75080380802cdb00328080100801e6d06ebe08036048bf400560805f77000c0880280282a800d4080050b2c41f0814808008ad00bf4080083f0f50006008345bf00035084c8,
  0xc71c8004e03d0dc013c08000d30a69bc832a0808da7000720814a080149f01e66c810e080064d0041d08062082e82b000074802808004a300ab9c801208021f50797e880a8213b88000e8a0be4007e08000610800653043c3100183b55200042a1d274002a08026830a4768801608041590008c4806e08015d70023c0808a0802141000dac8030081bd7b00173c801601ffe0002008003051d27e08204bf3ca800de0809faf00094c804807163c012ac4312800a40bb250008a08127fd001bac806c8e25ec0090d01494007e8db008003a080118304aacc8072437d900006abf87c00ba080005303eeb0803831826001600801fe7025320831208197e1001b548084080032910e384804a461ce0004208008db19588481060421b0003e3a866401ea25c8c000320805bf3004864808809a7f40020027bd40024354c3400728dcda000a6,
  0x80080511c094801e2b0128002c0824d07000200800a0803d97005c7c802c8f831c0078080282101097c800602c7f8002a03364400a0080116f0282e480c07b9204003e02c4c80006083109d000104804602f8500068081a11f0002e0803a080015d010a94826a9f274800022b2874001208093d70003708018408e0000121867fc00060800223015dd0804808002e30e9840801e0267dc000a36e070006e0802b2702b03480b80800755021384810a12f430004e30641c03ae0801945007af880dc08005b3008ca0806c08000bf1c6f98802a1236e4002c080015d035024802844fe5c000e0807a27000b3080cc1a21780010080028101a6b8802a090c71b00003c803008072d7011844802c080add5003ab4806008039a1003334805a08087f7002e58808e1a4fb4004e080011b07110081aa0803cdf05d45c80124ba5a80002080068502e67c805a2664100024,
  0x2a741000020801f85002c24800ad9c308006e4d0c24002802252400780800bf5004bb4800c080109d00a47c80a2310fe000b007e04000120804cf10003a480242051bc0030080227502c39c841208002a500705083ba0801741029e2c800e08007b5007040808a08001190c6674800a7bfa98000e080026900fc5c80400803b7b0016ec802008000bf01d77c803a0804ccd015918800608002b3481efc800e0803857047560808e5448cc00081bbb34002a02daa0005a084ca8900035c801c0968b5100000c800608005a731474880300800119016cf880444a2040001608016330350948042260a900024060d68001a080295d00085c80e408004a90303ac80a6080009507ab8080a41d13c802a402d090005603af84044e100004947cb68803e0878e4006013b244001603c9c0004808001c1163ad0801e080125f0e907c800612a908008c03c370005e,
  0x81643f0002ec805208059f3001ba880440800e09010b50802a0800bcf02308c806c17748400720801d3f0074008030080008308000ef154be100160800d210059348120020db4002608014e3004a18802a019f64004008001335b9944810408016f709f50c80faa56ca8036208002697dbfcc80120819a470000b0802455ba78002408139150037a0801608d4627000054816e3d3c3801c4188b70000408f6b8004e78c21c001413d5cc007e08000c128998880ae730f1c002a080217300419881000800a21009df88090703308006c02bfe0000602979c000208000c5080013907b2f101060800eed00627c8030080f7b1000f3c83d8044a24006e966ff8004608006bb00ba9c803808001b101ccdc804e08001cf0b6200802888221001280802a9701ea6080e408005db01188880600b2a68007c019ce00048145170001e080028d08003c70091a5001a080115f0038e080220803ad5030aec8036,
  0x4253d800360bd6a7d000004805e081e9df00024080980802a130a799080be08001510605f480440800b9b007c0c801e3e0b90022208000950bc62c80cc0bf39d30000048270a1de6c0150080442900327480462de2c8000c08000351477b080960803ec9001be4803c01cc14003008107d10014948020211f4c009a081f2cb000888801408018c1050ad0802227756c006608000c506c2a0800c080179f007818806c02193000a4968de800a6ca452c0008a817ec00041d81f4002a0ef130004408005ad19bcf8809c1ed3d00072a6349c000c4a1e8c002e082b105000078803608003cb04fdf48126ac4820047408015d700f7c8801e0324fc001408410cf0000bc80420bcf900046080003d04fb6c801a080013d11ca10800c0ac618000a07a2d4003e0806d5d019928806a0803d9d0016448032215e30001c08229450000a8825e080356f0320ac80e0,
  0x8006471e03fc80264729b800480609c8014e085d57b0000548150080399b01c9bc800e080008b08002dd0cfc210022ba76d40360084abab00036c816a0813847001148801e080032901563480540815a4b00175480360502180096080394d0007848010080cdd9000504801a1d8b88005a0800d8100a79c804208003f100a000805a082674f0009ec8018084b1eb00016c800a06dd28001421662000640801e250054188026080006702c6d4801e02b6300094067728008c08007370038908156753a1c000a08004430299d0804e08001b7045f2480e60803e0500327880be12f174027608016cf00384080620806faf00083c8028414cb400560800c0701c600819008001af0f00608180080e22b0001208078080a7e30011108020218950005225aa84005c3c852400221e1e30000c2e3b780002086755b0000ac801e021d780024276950004808011e71b4ae0800a333e340032,
  0x80147111b7cc842608001071aa40080ca08001850bc6948050260d74001c080025f787a94802a0800709009cc08030080021d014be0800c121d28003210001f700b974802a04649000304d1cb0001201cad40028292aac00020807a65006238803a21e274000ca2276c001206547800020833a3300005c806a2ac390000c0801c2b0029b881080811317000798800e080045d0aaedc8064080e76b000864801e083b6210001f880ba029154014a6a6b6005b4b22388009422fb9000020b873c005436722c00220801e3d0d4e20801e081052f00384c800608018e51043b8801e14415c002c08175730003dc8096080074514235880280202c800aa08006a302d9ac811e08125f50001c880380857ef5000068800608042dd00d96c8012080169700f06880465b3c44001a11a5c80024080060703593080361da92c004c7c99bc00e40801163002ba48138,
  0x8005d500745880660801cb500c33c804408007d3156d6c802208000ad078210812e0357f400100801fe702952c80620800d8b006970802208940cd000024800609432001b808045550390108048082588f00082080040c6a68004a02a08c00a0080ad5300096c803c0803ed700b60480ce0e13100018080258d01078081060337d402060801c450229d881381f3588001e080058f004664803a081565b000228806e1348b40052032f2800fc07dd90005c502bb800ea08062dd01699480a6c6304800500a23e80204080be750052d0803a08008a531c0d4804203a5a800120800445003abc801a083f75d000400804c077aa8009604da9c00300805189000a74800602c7f0000e08116fb0010b4803a0747c0008c08005950a0d9880b408016a90562c0811a08011d704ed6c8010cdb63c000c266b8c00182ad4640012080151102f40080ce0a86a4030c,
  0xd98840024080024b08005d100a2e5003037b9fc003c0800a39003564802c09797c00ca08009a9188b68846a0803581001c9c80a00800e2701695c8074080df130004c4803c065aa40078080242908823480120801229000ce080340bce08006808013d51a2ec88042441a24007c08028df00ad9480300d5cfc003002f88c006602a5a000b403cd38004201ae74008c080f779000874806a08002a125e4f8806c080097150601080120802b4f031074802602e0c000529f51b4010459f2f4003058133c000617dcb8003a082ee400260800ffd044cc8801e0806d0d006ff4804608002bdaeb82080fe0802ba5003b5481c80801b25010d9c805208013ed03213081520807c6700580c820808020b9002454836808006f1079a24803c4957c4002e086c8e90000a8801e15c18c004808003732f1e94800c03702c00420801613076fb0801a080074f0040648078064d240022,
  0x7e0e2800a297fcec0188107794018a08002a10800985006421035608006d9005194802a10f1e0003c08024f700acb8804c19f230000c080170f07600880141e533000420800da30271ac807808087b30001b480163169b0000c0803853000f48800246844c002208a137b00003080900800c0b004d7080060802f7501d1cc800c022344003e47857000a81c2dc000460bb6d4002a04c1a00006080071f0737dc802a08005db02e680803c080223104e5e880980bf75800280669a800800801acf004178828e068bf402760344800286080074f5de90480660802beb008358803c400170000208211bd0006448012134878004e0806b05001e8c802202bba8004a0804609006cc4801608000352acc188066080050b0b2e84801e089d27700006080140801d8700dbc8803a3704c4002c0800e1d0016cc8040080007f0b3f64804806f144001e0801e4d000d208036,
  0x8017b3000c98803a08004e12047d480128026b0006879c8a0002411d068005a0a8f2c003c08022e5002cbc803c08004ff0bed9c80060800c310039c8800408020510446a0800253f50c004e57a88000040806c5f00088880200817e39000bd8801e0e9f2c0058080025900825c8042410598011408030bf0149a08108083679900015084380800b7b39fd208168081342d000330801411b7f80024032da000120812aaf001d8c801c12f8f400200817dfd0004cc8012080b0b100442080a803887001540878e2d0000a880503acc88005408000e50fff20803c080009d065918800a0611dc000208099c70037108030082a23f000970807603933c0002069100000c05ea48000a0d72ec0042083210d0000f0800e0801079005d2c808a850ee000584069b000ccc0004800da080139f04e874829a08fe900004080ee19000138801ecb95d40012,
  0x97530001808004b101422080142af3580024035530002a3a1e340016088c2af00003080080810e8b000460802801e69000a80e0e80005c0a2b98001608003590075cc801ab93a08002408edec3000020800a0443c40026080268f006440801e0803e65002974807e08048470059088028a18c9800140800853017830853476c4d8038e085718d00003c803658392000303ea840001e07695c007e08113ef0007c8800c0811fdd0004b080200801105098ef08066080002b1fc39481020802c17017da080340562f8000808006cd07ad0880583310f8000c0817bbd000c608020266660001c022ea8000808000a308001f30200f9002238b1640006822eb800444b7c40003c08449870004288046080114702301c807e0800053080016f376ec10366023664047a080000d080028d12750101b20801e1713352c800a0e3d18002ccf389000160801c8d01557c803e,
  0x8011c53c264080120806d5d002b5c805008001fd080023300a49d00220801445008e988032cd6f1c000a082a1210000c0802c08001f700c778803c080094f0096d0800a08001df03c72c8014081259900236c80dc0800fb302a834804232ff880026081c21700169c814a080002569ce488378080009d08000df04a12903ea09c160b00001c812c083620b0002ec800a0800b230731288012080df1f000e4c800808001cd0e3234805a0800257252d008022080060702a3cc802a218e38003008005dbb13978801e082d32b0000e480440803ad501aedc8016093c565000018801a01d87c00240d912400220386b8002408042f1013b308006080121d000d5c805a08003a107a2b0801808000251fec60801e080026b01cdac801e080134305a0a8808a082d11f000054803c080089b002de4830008000e9080010704167d0032080094d794f78803c0800d2d14f3c0805a7d3264001806e9840088088173d00003c80aa08029210114b880f4429090027008000e908001e702997100e02bc0700010,
  0x8027b9002af8800aab606c005c03921400e40800aa900724c80b8019d7c03a806c2dc001468f7a400d008010393cf39c802408005b3004a6482040583a4006608001d3558db08042080003b080020905624500020826a85000a2880660501440052084ff690000a88012080c5ef000a74802608002570084588028080010f080b38802a0bb8cc001401e11c00a208016db018c5880240804c0d02d9108018025660003cc9ff28004c0801855002a30800808018d10212808090126b2000300800137022600807808009a3065630801208ce30900001c809009ac6c00a2db80d804200896d3f0000c881020af89402400857f1f00030480220835473000180800c08004a300c558801808000fb0556c8801a6a26ec0022080113901d64080180800aa98a43b080aa01b104000a0212580054079c80002a0800c110028bc812009f0fc005a0810d9300547880200848671000038801c,
  0x80a3e10002bc803660ff280024080009708001c90ce9f1000a0800119080017f03b8bd00120801ca5039d9880320800515023054801e02162800a60555fc0176080010108001751430610444031fd80012354b8c001e01f2380054080230b05f89080100804b310007b0800e11e31c000c0311d4002e08005ada26a2080360c630c0018391c4400060318d8004e5b37ac000c080023907a28c801e0bfaa800303e1fa80032088782100001c8048279b840010080715900065480301cba140392080ac15000cb0813e08012970021ac81380800071080015b027a0d004608005cf006ee8803c08011ef068160809c08000e906b0e8802449a2200096080095f0f82bc809620a7080018080e02d002e38800c080a061009d80801e1e9a740140254554003401a634007a01f538007e08df04005408005930f043c800a0800337009810806206e354000c058ea40006,
  0x706cc4003c08005d10072ac802e080b1b9006048821c1f87b0004e100006b080008905246501380205d4039608000e50230e880141485d000f0091d8b90000108030972c5000540807d1d00069880042aad40000208000250fb194801cadaef40020080026906c76480c0081770d0001b48082080ba5f002c40805011c32000100d3380000c080202901d088801209e1d0500000c800e561b18004e080007f03db1c802a080042748b0d8802a0808951004264805a02f090004008000d3021b708014083a9af000058807801ad680054081297d00031080120800ac100922c80342e7d6c00260808ef700d8b8805808003f50b4978800c08001eb08002090be0510002080045d0043b480120862afd0002088030227858002408021a100d18080540cd888000c24b4400004080742d001398800e080244300250c80360a0e50009c08110d700051880dc08000c508001b701b24102c0081f511000740802a08002e381e4048024,
  0x8036590634d48008081581d00086c809a0802881000e7080140206180028080931f00c888809806183800120802737000ddc8012080101f06a400805a0800841506edc80541b694c023e0802eb702f83881bc0804c1b00381081020813d0b001fa480680841b6f00037c8076083f44f0005d0806e35a574002807467c00380e530c000627d598001e8cfc2c00580800b1b14c16c80504a3944008408001a508001c9054c1d004c2e06bc0206119f3000160c0e7c000201d7a000120fa834004e080047fc0d420808e11d294004a02d010026a0cf44c005a0646e8021c0f4550003008002f50b513080160800b51099c2480060801003002d1880060803b9f0430d480380835555000244802804761c0062a879a80010080d369000fa880242b692000fc0809b8d00046880089d9ce80052872964008a08000897283a0804e0808d37006c548014,
  0x80007f080012551f53100a008035bd000570806602db7c01ca2ca4f0000a0801a9300375c804a0800b9303f298812408000530db000c11608089090075ec802808007e1c96bdc804806c99c002c0ae19c00bed943a0000608007db003fe4804403ad14006c01a3ec002a04b560001e03f13400de17061803e4080002b06f4a080045d1758002c022dc000280802c9306d7108084cbe4b800fc0803a4b00147080420800617018b0481be08006d3456ef081180800e9b002c40802408bf765000078800c0800a3d2810a08038080013704a9b0801608000c108001af031d95005a0800419494df0803e0800b7b00734c803c0801a350011cc80a6073290000c080115f0099488080089c75500008880dcb24100011008004a3006fe083700802c41001e008072225b7c004e080003d2bed80801a0c0f640072827998000a1b72fc001e97c6680030869e08016a0801feb04e5148058,
  0x8e24c0002208004a900402c801a08006bb017ea8803c08065f30090b080121dd794007e02c3b000180cce00006008bf81b000040808a709264003a05cb9802be04d82c002a0806c73000768823a080d829002cdc802c739afc009a08058bd00e1d881ec0801d4b03f5d0806e080b83900428c800608622a900002880123c2eac003608000f106da08800c167f8000d8246170005833402000ea020ba4010401a99c003a0483f00008d49d400070081040b0001e08162029394001402fce402100800755002944821c01d314000a09dfc800240803a6700fcc08020080006b5573008070080501d037f20810a080002f05336c826e0800b2300177080de080399500a41c80380830a790001e4802a147ad0000c0802a0101110880160802351006d14801203e0e8004208017c9170cc48068081a19b0002ec8042080010708001b71ea6710082080040700cbf4806e,
  0x5ee8c00940a650c300000c8084a305b4000e28fe4002140432d800de080018d0261fc83141aeeec02f2092f0fd000030805608e2c40094a05b9400380802197004e1c804c08064c700198c8026080394d000a48803608005fb011354801e0807e05009680802808232bd0009f0801406f7b8006a08021e90f7e8480600859c9b00006c8012080001d0d071080560804d830004f480ac04d3dc0030080427d00114c801a08091f10007288004080052f04c350807a0800527295a2c80542f2004013009f56401800800b3f1b46ec81860804f670013f884d4080016700a8008006080606500a38c8038132e14004e43c4d800040800cb901b2a0802a08001cf0aba4480381952bc00480804465002534803408004fd1adf84802608071ad000d28800c0804771023840803c08001990357f880300800dab0034d8807622f9d4004a970028001e080a8d700040480240ab87400be02eba80014,
  0x80032b9a1c1c803cca2e34037a0804e37004df8805805e4580072080042d0fd434800808002c5036cf48048028bc4009c03053c0046091110002c804748008a080383500ef9c8052beb120001208007cd172f148032080080502b7c8802a08027170006d480d8080283f00124c80720800617b05c30802e080018d080021d00f7ed003c080222100cb1c807e080014b034020802c08001a500b45880400801c73000d08801203465c00b608bc2d3000038848a021c6c004232bfe00002080c7c10003ec8012080674500a3e8807808957cd00002880120802c57041fcc80360800503007678805208005990441fc8042030390003e08002592d3d6c82740afd3400680801183009b5c8028045b4c006c8667fc0042080538703003080740802b9900162880060800c911d3864801e501f40001e4c49ec007c080585d001254806201997800600fc90800340800b150014a08030080005906d8c0801a,
  0x8000e93d32b0815a08504b30001bc800608006ad02a33080a40800053114ad8809a08062fb025eb4800c08001f3030e04800e152720004c0802e8500a51880f011a0d801aa0803d1900945c80ae119988000e080152503c16480360800097080013743ce11002a0800bc30c16f4802494988c0012209e900160080076101bd50810406ede8017e0800347005994815608001af08004e10213010014080440900dac880222a9eac0042156f90003610bad4009803bfec00a208009ef002a5081f2080060d1bfe5482a608018f503be00800601ff34001008005ab36c2ac80084b48c400a008006a3338bd4808c1aabec002408010c102a89c8004077dfc0042085ad510002b880360800071080016108f515003e189a700018080006d080011b040481007c0f8b0800a43a2ac0010608008150051fc80ce019b68007c49c86000566ab04400a00800c9d034134809008011e717868c80080800683010db48058,
  0x9271d700002c801e08032f3006490801602fe2c00f80a043c005e08032350008588078080002f04b2e88044080238300172080120e4334006a08006a3988968802436d62000180806b39020bb080744071f800be082257700021c80cc02e5fc0044083c35300007480060801d4100ba2084980801acf000f1081500800b1b06b21080be0800313054aec8134080e93b000aac80060d4de0003a01e024001e08052c9000e7080603a6a70002024dd3000580800347155100801408042dd043228801007a98800743924700016adc40c001e08001af04c0088006080b5a30063fc80548b4f6400240829e6d00024c800601a3a0006c0800eef0340388078080fb750011e8804e080006b080008b024415005c0828bfd00039480ee08048b90061f880b608018df01431480109daba4004a0800a6f003298803a8c03ac001208008bf0039908084080021d015e28811c09a899f000010816c08074150124c880a4,
  0xf5d84001e0b33d0000c08007090037f8803e080a5290025fc800a095418003c026f10000601acac0012273b400042081afe900015c8096088c1cd000030802408005650c0fa880b40800685006360803008028d505b080802a08003d7028c4480720800abd0117488042bcb074007a080166f14e9f080fa73c6bc00120835c9300034880fc08006830357c08014082c18900053880520803edb0004a4801e080013d01b7688014080f2330004908076080038b149f6482125e4c8000480800b031c2710805e0810c810002f480380734d401cc3c80f400603ece5c024e9c8650005204212c0026080dbaf000be0806c0b873800160810e890005dc800808006853d72ac8052495b88002c100d9000f0053ad00018081ce610010c080100a9320006c07fae800560a534c009a309768032a598d1c005008a244000a08003a10208e0801a,
  0x80346d0189cc801e02b4b8003c0eece0002a0823e670008648038080091d0aaa14804e0800bc3006100808838151000060800251008d548036bc3b6800e42891d000740880adf0000f880d8464348000a25c98c000804f07c003a0800d1326e08080e40807ca30009488014080254b00abb0813209188c04c2088ee8003a0242ac001e05a078007205f994002c027e24023a0801231038738802209d35c0044087842b0000648016081cdcb0001b0807e4cc62c001e0800251043398801eabe61c0060080001f12c75c80360800061080008b0df531002c5101b8006606cf7400244c25fc003a080004905b4d0800c0807cd50046c8800c742c2000060800d8d79344c803c0808ba9005a6c805a08332170000d88072080988300024c800c062844008a0805dfd0077588042db18cc003c01a7540014086ef35000034800c080009d08001e70341fd0028,
  0x800097080023b07bd610082080394103774c843e23a1e0005a080350904ec3c8210080008308003e5024bf500020800e9511dc588036dbe254001e08007c300aba080180800abd002c30803c08136ab001678800cb5a720009a5702ac003c460314000e0802a13025048803c08002590619a0803c080017510fc8880c408001fd0a5360806c1da7980008081883b0004d880fc0800427680680803008002e700c2608018035990005408003b982a218807ec0455c0022139d58004808002f922ed6880500377a80084035510003a08010e707d85c800e080043f06bd40802408005bf003188802a01bcdc01600804627049464800e0803a03000b98822c08004fd00bf708080081ce050004f08046080011934ea1480da080006108003cb027bf100a008002e3005eb08012a47894001a08045bb000428809c0809fb3000aa080b208078070018fc8074080c34700039484f60800053123288800e7568ec003c0804c0101a7c4801e0801c190087f88022,
  0x1ac10005a08b6bc004a0199e8002a08003fd005eb4807e080a7d7002198805a2b43b4001e0803a4b00d9a8805e080ea4300471c800856b9c400064b275000462b0cec00240d33a4001e0800f5b0182a080ba08000a3080014b536d6d00f008016db00e394805408001d3080037300ad6500360800ae70685c880180801f671200a880b608001eb0a15dc807602d75000ba0802881019b8484ca0a5b47900000881f8083cb830001a880e2163af400361b36480042b681dc008c85423c0060080226700076c809601e140003a080017b08002b305f13d000c080aa350004ec802a0800095035fa080260800047080004f0516bd0012022c10000408045ad01a718803e08011271c9cac80426e0348000489e560009c08024c5007b4880140801459023500808e0800f6b000f848092080085d61de408078034d90010e0806e030016f48010d53114000e082b393000058803626c60c00c408003010800827004a650092,
  0xb1fd8000c06a590006e08001f7015004801ca43b2c001e08023350778e080240800fef2f2458801424a79000880802b550c7560807a01f36c004cb3d4d4002a30a200036608000ad080015d32517d03e0050c9c001608004490035b88008a2b76800420dff04000c0800f4f00161c801608000e30319b0807a08018f500f1348010080ae71004efc80027da3580042811c4c006a0800ae516b00081626a0e0c003e0800059097cc080900890a63000020800a080084154d7f48008223f640046380d900026080031d02374480460362b800860804c21002414801e08014b118eb908042cc6604001e0803e230019f0807008002bd23c970801e080032b02858481ac08028ed03ae44823e080aba70002a0800e44f92c005ad292b0002e080d6d90025a48320675d8402168abab8001ed55af4005e1a62500030083904d0000f0801e0804d2f002db48012,
  0x802803004f24802208006f12c7840803008004a3144120806e0804aef005ca4801007521c002092ef64039ac15ff0002a0800397024f6c80083f451401a208000e308004e101777902a654849c01ce15fae0006c080fe57005a18801e088da570000fc800c11888400120800f4d01fcb0802008364270000508012080132700397c802a08100a50001b8801e0833ae1000064804e8d3680000a107cc4000e08005d1b4c5b080be01beac003208000a7043f7080de029a5c001234b490004e08004d5527074805a08007db21dcc083523764dc01222c1a28000402133000080811ba50007408046080226300330c81a677c6c800a808083cb008438800c080085f340700805806303000a882d700008a08207950000cc80140c6e505000004804c0800b0301d94c80260803d7b05012081200800955022ba0816811891000040800053080018505d64900a416c78000cc6886580010,
  0x52cb5400240801f91003ec48006080a5a3000870806c0805f77000288800208090b90010f48030020f5c002a4800002893ca8c0120e2e94003c095a55500001c8060080fd97001e7c8024088790d000104836421b88c04e808034c901067c801eb60b58008a080bef9000814803a080007f14dc00807a0806fa30159f4801009421e900002480180da76c00082273ec002208254690002b8802c0376d0008217cb5c00960806c910031e080020801ec10ae84480660b46b0000a08000b36a7d248044080055d6476fc800408038e1038ae480300802cef006534803e9f0fd0006008004270f14f0814808005173ab540802450acd8000e080221b003cec80fc08015b52584c4810808003b3134d1c84aa0801d75027f80802e08000d30169d4803210000a70bb240805e080337300a584802a08005b35a0690802608022310007b480ac373b24004808005118a40ec802008024c5000b8c80280802e6f000ad480603e100c0014,
  0x1d460001e080049300482480480649bc003803d1e4001808000a3027d64801e0817ffb001358802427e39000280808f710001e0802008001a58cf260801c081678008408042d3004260805a080042d019d0480140802bcd04880c831207e260036a9ca85400e4080146f00d7dc815e01a108003a55ebac00181a28b400120803b110016808032080aa150007e4805208001af0f0048803008001bb00f07880a4371c500082bbd55c000814bb04001e0816bb9000880801008000b50b44e0803808945ef000070810008000a3080089f01fef10002285a1c0012080082749e508803a0800647043a64801a080102b004a208072080038f0498dc808e01e5a002d039fa80002008001bb00e6c080c608011ef00c29c83e2a9a67002120800481ae48c480400bb77c000c080098f00387c800c080134f0386ac80060800ad9020430805c080032b01d308800c432f40001008000e3031b60801e,
  0x13697400180800a1f3f5ba480060802185003408800e080024b060e54801c08005d501e3b4800c064b6c006e06f79000a679ba44008608016f903c26880244d2510005801a640001801e8d000e408063eb0002588018080167507cc0880c608000653aa2bc801a08928e1000068864c03ffc0007a08228a90005a48084080ae9b00173c806a05b3b00054081b883001d5880140801b6504636080880800265b1a5308012080a6e700669c801a0801693030388800408036f70039f08006083fac000808059ff0003f480c0080006b63961c80060817a4f0001b8807808000fb031f88803c0800de504eb608016083dcc001a0ae5c0000a080a86d003984801a08006a111eaa880ae08255790006bc806408050e300ba8480200843aff00010481ce080671f0021f887c8080310300ffe8800a096388b00000c80380805beb0144ec800a080009d07b930800808021b300a0c0806a20b4c4000608095b90001e0804e15231c0072,
  0x80050b2e264080c41450c800f0063b28009e01cf64027c080ac6300263c81ea08058ab02edd0805419f54800360c1914019a0800fef1355a8811808be7800260807efb00c4f4801c0803929001794801e2f0b0800020800fa103fbec807c0801ddb00e0ac80123932880026080009d08002ab02293500de01a890004e082c83d0000dc801c18663c0042080091d04a9b8801e08164390009b4802c110e3c005eaba1e8009ebdefd400280800823015b1c804a084f51900027880400d4d4800e01124c80066080010d01abcc816e7b4e40062a080097101030c80547045640042080146f0befc080e2080194902d234800e0801169005a20802208058c7005a24805a08052ff00f108800ca73a90007208004e109977480361a988000320804c730052c4800a081b29f000c788030080008bc8db888012081bb5100057c8038a927cc00880800dfd2984ac80080646640070,
  0x846b14000a0727f8000e0547240016080033d03de60809049dc4000500803605002960803c08024b50bc918805e08051e300195c807874f9ac003c5708f4002a08014a1000d50801e080016f0e69f48038483d0c004011ad2c009220c5600124062808008422c83004e00800449048ab0801e087dc77000054801a08089b300376080646f67f800842bb150002008001372e6430807008003a1010230804a211654001e080036d0cd660807e046b6400880802629000fb4800288d710009c4f2898002a0813391001cac801205d6a000160800281078b04815e08018f501ca48808408009e3011dd08006bd50e40082152460002a080003b0891fc800209a01800060803215008b7c8016080e9d70019508026080419301069c8052080a82b0001e080d4080cf650047f880060802a9d0bb13c8034203a3c004808041cb001cec804e0804f2d0047b8802c,
  0x823029000870803008018b9052fb0801a10918400820808a4f000408803c041a60000e03734c00643bf87400c208001a5014a9881ec519ca0002e6afdc4007208048790029a0801a080358100710c801815bc1400a60800e8f00951083320d8ac400604b868c003c163a5c0096080042d004a988010147af8002a080a3c70023ac805c08012cd00188c800401bbf4003e08007c900c0f8808a231cdc000c022bdc000402bd4c003625015800722bf3ec0030021cb4004a03d880002e0faa64008cd50c8c0028080a079008fac800801dbc4001008104210000fc803c0807e2f005fac81640800c610015f4807031f62c01100800cf7199534800a080ae4f00067880540840f61000210832c10f88801ec084173b0000e080de08005ab0133fc80c4090df9f00003c8008332af400ac26be840014052f6c00a8,
  0x6a1a000200804efb01b2e08030080008909bcc0805a08039af045b5480a60714c0032c080fe05000848803a0800dd301133480aa0801df90009a0818c083663b000058815a080010d08001c915cbc5003c0800f6700729c804e081f415000840802008001df00fc808094226ae800840836d000aa080035964f1a4805a080047f06f65880041a4fc0005003c620001c18466800503d4db8001c0806305000a5080320800f2500143c8052085b3d5000108805a08001b110ae74801a0800a8500e660857a0801475018a74801433faf4001601c9c8001e387e0400121313e8002a08005cf006ccc8020080a8a9003d94806002f95402b0080029341b6a4801808023950255cc8026080568f0011f880ca0800ae5089c648002080014b080023901c85100120828b5300023c818608023c502150080100801e4f001560803e080001723ad84800a1f5db0002047e270004203577c0090084a6d10000948118080204d0d04f480c6,
  0x804c7f00067c81080801aff04e92c8006081c680058a8d6680006985614003608008e901b1e080201efbe0007cb3dd980086028754000408002e308003df00f2dd001218fe70003e08006bb35963c80303f97c4006417bb3c003c08005bf01377c802c667f3400060f7a3000221b8cdc0078a7cd0c001420c8840040080ac3900165c8014075f14004208c780b000038803a08005290129fc807e080013308003010654d9000c08003b998d5a0802a0807a9b0002f480b6080156b0312a080c40800a754d2c68800e08016cf00349c822688d31005d60800445121824801a057b9000c60816c370000c4802842c294004408000892c89f480163b3400004e0397ec00300801e010009b4808451a98c0014080074508546c806c3df984001621aa7000260800371878314807808013f9000d9c800602b1180004080ba7f000480803c0800b150d3cf88054,
  0x800119025e088010020f28007e0803fad017b5c801e08055fd001830800e131894000a080b73500660080360800ad9002ba48074643fe4006008004091127ec8028080076103aeb48036060ab00002080094f0ef164800c080189d001b5c806001c31c00f408002e70079ec8312162b88006e080006703d2ec80520801d71088c988002080254300188c800c080267b000754800608a7a0005802ae10002a0801885017214808008def6b000034800c08017d5030494805a0e6e10004e66238c0066615b48002208005950d4c04800807aa14002e080f6eb00370881e608eaf25000054802627fda0003ad334ac0090221ae400c2081127f004c58802a0800d3d1966e4801c08000590800061b2844506501efebc0006ba5d1000be07641c005a02e0e0001e33e0dc006c2e7b1400020810ff7003d18800c0324d00042083f5d100004c8016080035f0af8c0806e,
  0x44e80c0020549e540010d076f40018080198100a1c4809607cd2800300800c0b9ad08880240217b0011a085cab500003c80861164b00060bbc330001808000e93da120803c0f155800720801a3f09f554805a3a7170002a1b2f9c002a01dac800ca85f65c03c603b178026a0a32fc005c0a021c001e0391c0004008002e75c2a408014113eb8003c9562a0002e080191501b6fc803208eb20000a0800329b8313480201a21a4000c033c74003a027900000808c76d9000050803602078c001c0800a97023034804e0800d2b659af0808c080051101fa18803a0800e8f047bd480b009864bb00001c805e0806a690003d8805c08469e1000050800c08001c9186e08803a527de4041ca53e14004c08024df09312c8036025068017c0804c61002e3080fa080281b000cfc825e08000171ecae08020089da0000c,
  0x805399002da4800a08005b3016fb0805c08001e7199ad880540829b5b00007080a80348e001b00208c00004085bcab000048800c09e520000ca30f08000c080067901fe3080060803a2700b70c80180802807073e54801e08013bb0332588006083b79d00003c810208002a508002e7010939011c081ea1f000110800a0801d4b00ce1c8030461f7c017a0812d250003a8809802a23803ac08004fdafc440806c084d2a30000a880020503fc001808002b308003710189bd4006161ea8000ad6c644008a08599b90001808098080690d001090801208b218100001c807e0800ec34d2990800a4ecf2400323a0a180010080120d03cca8805a08112b70003fc81109399f400244580140144090884009c8209dc00181a22a400240ef56c006607e478002208004e106c72c80c60800083027ac881ec0e133000e008004491cac9084b40800df30015d88038080010f08001154b5369000ca711600016,
  0x4a0ddc006c08e19a9000014803c080006705440c800c02b594003a08027d1004830803608005c90036848036082355b000378802a025ecc004a245a10018c71f6d800e83b3dd8004805545802de080aba70003bc800608007f7010010803c75ef08002e2055e4003208006b901fa6880ea15afb4001c0df62c007e0800a6f264ff080680800acf0585a0801c0886869000078806c0800329982b3081dc111718005a20560400b204fbc00074039fe800e2081857d000264815c080d0810001bc80140801843003a7c802408012df0053b4818a080058f0714d8818e080ba7d00044c81800800a1f02b894801e24e480000a08028ed041304803608000590e46008068610cd0002808000e3080e2080080849c5d0000508004c785b800f6081060700029480123e76d8000c080fb0f0005a080481ccef0023c02e58801a283246400260803aa905e2688012,
  0x84e8dd00007080120800151279a0c801c080028300e6c4807e7120980044043510012431db6802063a13740088042f8400500800fd10026e4807c145dc400e60806f11008a28806408008e1081840800c0813fff002868800872f2c800dc080011b08002d702d721011a019ac400ec35977400540801d21002c1480462c4ea001e608711d900003c804a3808c0005808002770083d08024083385f0001388038340018002208469db00008480320802aeb001af0800c0a8098001e049f3400360808acb00dbd080b8080023b03ac808126287994055a0800161080024104e28100341feeb800140820900012179f24000a0800025080044f068e39000605379c005c08002a501b5e480040800337005544801a08006d903b6788082082410f00111c802c85795c0012080fd99002fd88016080154101bd5c800e022e10002808013070a54e0807e3c28d40258080006108000c108157d0134,
  0x426e9402ba08011ef00469081140800ffb014998826e6460a4015258b33800ac0819c2500159080f80815adf000c20810e1e524c0070080a5d3005b2c802a080b867001a70801478eca8002408039fb0014e0801013e180003208000e3018124801c0806ca10006b48006080204d0028f880540801bd10062108044651c88002208003050054cc808c080c4a5000484801c031e2400d408022a300601480ae0802881001e7080820800d8112c2c4801e1e66900054080041b01a5c8807e08001f3d911b4804a080279b008578803c080f0170002208046083283f00008481d602a7180232080017b018dd4804208018e500c300803c08048550152e880e608005d501d95c803c0800c89016c2482aa0621f000d408f370100003880040802063001d408060921d800060080061f9fdbc0801208005db00b55c80860803d330228708010080115f0081f0803c08029bf005f8880140802c770073d08004aa2158002a01f50c0062,
  0x2eaccc00240e16a400900803eff0215248036023e40003c2f445800fa5a3abc00503e76bc00caae0060003008002417cf5c0824e14e534018c088025d000044806a0803af30605b8806808000a30665988168100948010c0816c03000d808012026fac003c08e57f300003c80086eb664005e080d03d0001f8802ad5c7a40042080810d011940804a08019b1008ef4814e080378d06abf080480802ce108d18080021e8e54001241048800287d0a7800863d2bb400a80c7921f0000048186080544900656081ae9bf43c04ac080195b0094cc806a096ddfb00001880060800db7001464800c39af14004216ee70005c08040b1000e38802a33eaec00760804b7703f6d88014030070000c0b0eb8001608bf14003807a06c00280800565080079f003715000208002dd0df35880163f720c0056080060d112ab0809a12c9fc003c,
  0x80017b026db8801204555c00240805cc900127c80360800f590030a08010080079f017f40800e9a127c002e080b23f001c088008b27f9800160800d2d716d9c801208012cd0647b88020081980b0008188054042100003426e3c803ba22d9dc00120802b6d062d008060080015d08004550342c1000c08001a500ecb8801448b20000c67df7c40154146844000208006fd0160a8803033066800240c92e000604975a001f2088a6e500002c805a0802e370004e880ca080392f0040ec800808055fd0103648010234294008602774800a208005cb05b16c830410d85c0080131d5c001c08000ef08001610b5dad00181fefe4003008001750c5f94803c1f3fec0020080058100c2cc803ccf7a1400420801cf300a5d080424b86d4002e233250019a08eefc3000014800a0323e80018029fe800501799780004087e127000030802a0814545001fa480a4,
  0x30514001e080060d01e0588034080300d008dc08074085b38008e0eb25400620801979001ec881ae08b074004a0831ff9000098804e08007c361696480642ed6c400c608000252a9d38850008001370b15a8803c0800f4f027a6080360804ccd0012dc808a0252e0001c08002330800293007b4900840802405090720801e08011053416f480d2035b800006ce798400901eb6dc003017c2bc003220b390001c0262f8001801edc8003e08005c90134248054080aeb900020c80040802d1f01f4c4805c08003d108004b100de5d0046080015b0800683018bb900560800c0b0020e480128cdb98002e2319fc001808071630007a480180af044007e0b9f1002c0c85ed0001608001f302841c8014080087101162c807e080003d3d37e0823804b8d002b208013ff3a4fdc80322b6eb800280c5cb8004826bd5800780887e8000e11048c003609fcfb7000010800c,
  0x8080150005188046102ec4005008005ad00730c80ae080a1fb0001f08178080134907794080da08007272e4c8c80102b3104001e280000352e5d0803c08001390113b88036080c293005f4c800c0809283002a54801a080015105618080a80de05000060b068400ae9bf6a8002a080017502946480400804603001f7480240825513000a1480a20800257008f5880420800b1106cd44806e7c7528002e08119750008048018080c1e7004e6c848e0800f25030a60816e01ef14014e080006508000b531ec4900260800665025514801c143b7400120800d3f044f40802c08048790098c8805a08075d10089cc801608022b700616880080587f800a601f8b400020800a9343a5588030080d96f002678805218dc7400480800bc304083c803273afb0005262535c0012080300101a778802688f5f401266d91500036033fec0046080008b05959880c001d808000e0d24cc006a0800649012a988002,
  0xfa830000808134000164ccf14005408010690364a4803ca00eb4007e34d268000851d028002a08079b70002b4802e08004cf57cfd8801e0803805002b5c804e07e660003c08005cb007428801e080074b0049ec800c1876440020988c640046080007f080009da3a1a900264425dc00a06dc5cc005a533a18002c08b1e93000070803a0800d2b0107dc824608001910092d082b80a9ec000d21339a4024c2dcdbc0074199d8c004008053950079ec80420e59080090066ca8006e20faec0024082467700089c803c06c93400041b17ac001e038178000e022afc002e0819b6b0006608002080202d019c6c803c080335f00413c803408630ad0001bc80020800b3f360c988018232358002401f840006008010bb3b1a00853408378bf000058810c08000df05a780803e26c3e40006792248000a0803c29010d648056,
  0x1f9b000380800c11018200800408181a90004f8803c080066500468080a808003d10040b081800821df3000270833e1897c400a608004cd007698802a080de5900014480140800abd26e0b4800a028f38008c08000c5047e408078080012508c15080640807d3f0006a880bac8909402d608cb080030080102b007398802026df98001c05b230001e0985aeb0000248002810410003606620c000c0b889400580800a97008c0480323e1b48005a0807b5f0100c4801ea9a4280024080013d02d100803003dca0006c08000f121b0d8808e052ac400600800c91004a1c8036080251902568080740800481009658800c080004705b180805401e088005408001a508001df011cf1002808027530128a08036080980b003fe480081a039c0040220df401620800fd1001f20844601a9bc00ba0800d811afe6080827a9a24001408210c700007481aa08063eb0006a0802408006c5d2d1d88004,
  0x4b67400b4080096b00dbf4802208001c92b5b5880600b8b48004258b3e4000e0eba9800106784c800c810001f30188f88034,
]

theorem S0 : RSFrame.seg 52065386000000 52065386997710 0x410400000110500114000114100000414410014410104514400001151504114445514550504455451015551545555455450551455155455555551554514451455511551555455555511415554451554515555555555515555551555555554555555555555555555555555455555555555555555555555555551555555555555555455555551555555555555555555555555555555454555455555555455555555555555555555455555555455555555555455555551555555555555555455555551555555455554415555555554555551555555555555555555555555555555551554455555551551555555555555555555555555555555555555455555555555550555515555555455555555555515555555555555555555555555555555555455555555555555555551555555555555551555555555555555555555455555555555555555555555555555555555555555555555555555515555555555555555555555555551555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065385991808 0x0 D0 7604 = true := by decide +kernel

theorem F : RSFrame.finOK 52065386000000 52065387000000 52065386997710 0x410400000110500114000114100000414410014410104514400001151504114445514550504455451015551545555455450551455155455555551554514451455511551555455555511415554451554515555555555515555551555555554555555555555555555555555455555555555555555555555555551555555555555555455555551555555555555555555555555555555454555455555555455555555555555555555455555555455555555555455555551555555555555555455555551555555455554415555555554555551555555555555555555555555555555551554455555551551555555555555555555555555555555555555455555555555550555515555555455555555555515555555555555555555555555555555555455555555555555555551555555555555551555555555555555555555455555555555555555555555555555555555555555555555555555515555555555555555555555555551555555551555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065386 * 1000000 ≤ n → n < 52065387 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065386000000 52065385991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065386 <= b) (hhi : b < 52065387) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065386 52065387 RSData.cov b hb hlo hhi
