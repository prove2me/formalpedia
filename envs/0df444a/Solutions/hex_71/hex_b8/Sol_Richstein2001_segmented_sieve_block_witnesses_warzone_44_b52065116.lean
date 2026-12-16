-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065116
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:29:56.388149+00:00
-- url     : https://prove2.me/submissions/ff28fbfd-c307-4a73-9306-994887115871

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065116. Every even n in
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
  0xfdd38028608019cf241a9480e65a90b000c008092d500d910800a0802d7100744c8042106c0800020804453004f4c80364ceab8001093073800fc15e8500060080463d0014d0805608004e1006484800414b71c006e08098c9000ca0800c022ee8001c0801357001e3080360800e8745a98c81b868cbdc01060806fa300328882180800257080026900d229003a088e6df0000848014083d4bf00007c80100816897000444801a0803ba5002288815405da2003fe08005090289b480584a15dc00326b3f50008408008a500b528805208105f10053f48014086b905000044800a09493800240800065348d20800c08010a5004c98801a0801c45068f54801e080097715f4b8802ac8a35c000c083401b000184801203f818002208009fd0031bc800e0800cb501b398800a0746ac00360801b232068f8801208001b7129ef480361728d8002c084f375000080801608549dd00003c80f203c6b015bc,
  0x806dcf0008b08118080006d0800071058aa1003c0816d17000768844c080455301d0508040080337f00129080b612d97c030a080023b1b9a5080080803a670060408046080068507ea2c800208012fd077c30801008007bb022ad0802408001bb08006df00aa89001a08006494a081c80180843e01000034807e0801bbf001f1880de046b5c00300487c40012080a27900096880600358280030036928003a186b04004e68c448000e01afb400280295ec00aa085024f00003880fa9066b4026a0801231006f90805a080009d60e2448014080077900319c801c0800de500a524801e0b0b200020080bbf7000be0801805d370006008000951e4b50803a02e9d400421fa3e801b8080cc4d000a188036081a4c500200c801817a1f4001e080085d097ff0803008026f5006d10803a0592bc0014082f3a700066480a00821149000324802a08b920015c080d45900091880560b560401f00800e2f0016bc813a,
  0x801d890c361880260800df32bc7ec802a080dfb50001b8801608002a506ab3c805608002512631208004bd2d18005c69b6e00060022e2000220889bb50000248024143d5400360198a8002401e960000201addc003456bbb40018080079d006ad4800e0aae177000008805a4149c400280ceed4001aafa95000c007b61006160800ffb00c5dc84820800d8714dbc0802e4c1844000e08021a1007108800a0233c400067ee1a80024192ba000120c65040014057214003a0809d27001860800808006237c8290801e047714001e02ad88001608032c900047480080ac73c005a04c058002e0bc7cc006c0803ff10274ec802608000e306d448805e08002e34fd91c80440801d7b0b3264807008009c7d2449480060800029080010f7c06c90032028294000408000a70800137016a4d40aa237338001c061380002a08002ab00669c800e,
  0x8000c701ac18802a08060bf000d04802e0407b800a4bdb36002520ba943f00000480167fd730000c080560b001db8803c080052700d500804e024c84003c024cfc004408085a500228480d8c4019c024008001cf0282bc800ab23c20008a08001cd080038f00c87d005a09ac005000018802a08002653a913480ae080050301018880061f1f9400020800cb9002d38801202876c0058080123733378c80180800101080041b03f775004e0dc3980018708a08001223c66400320220c0026808036110029d0801a08031ff0145cc808208079250004988096028f5c0012080403f003a68804408003fd28fd20808a19eea400be0813c1500027081a608007558ffd2c81ea085e300014d0635800040800989160380803c1b580800446fef80009c10bda8001606a554001e35b56000120f12b401a00d53c4037602b4d000201860b0001c,
  0xa6e140001c08030950179b8806608009fd0033cc80084718840016026e800014080080f1d34b8804e9760b40178052e6c0206209bc000d8081422700151080240887665000068804c057d50003c0352c8015e080038f006784836a08fce8000e03e5540066080090557e5408028080016f0cbd90800216d644006a0800c07001d58803c080002991e720800e08007b514ce3c8066080a913000238804c080a1c50001e08012ae9c240002080166d0031d8801c1c4c400342051864012c19848c001208afc000b60310b400306d3db400300808fe100162480180d0c6c005a26beb001fe0e7cdc01b41904ac01860805f1101c74080560801607051f4c8018080548f014ef4802e080032901cab8804203654c000208001b101a480801008003b9317460803c0559f800145e994001742703f800480357b80078,
  0x804594000806d694000c0e7d24000a0803f5900b298802a4cd8d400202abca40472ce0c10006c943c98003e080f5b10007ac8012559bc800185ec498006a080464504266c80180800e4b001f748044080024bb5c67c80c07f41ac01a20802f2700e02880240b34300014080518f00dbe880061df05c0018057a84000cc1dcd4005208006cd023f708014040028002e06672c00200800161a4b3ac8064080037108019c80540802b6900597c80c858fb8c00280e763c0014087c8c004201bfd0000c08055390006c8818608005d100523c801c080c14900099c80482b5d7400060804f81020268806608131c500380481740801d69000bc484861f15080084080013906e25080620800fd305df3480b207d148007a08010f1056f548058819e04001a0800b11001570800a0809ff5006ef480500801d7109751480184505d40066,
  0x1029f400cc03367c001c0801aa7022614802030df84007603de000078081895500069081b05bec90009e0803f67020d64802a16342000280800a6f235c50801a080034700f3148054080083f007564810e0800aab001f78800c08037a304ea408004080411501a7d88006080796900023480780824c7900014480500800d8b00499c804205b108028e0800fad0406e4804008011c53099848066aff9b00048080233500066080b61ca6840078080033b05065c801e02b97801c8425d8800460800e9b1c212c80080803aa504490c802801c65c00720278b801d64d725c009c6d051c000c080144500100480400800b2965193c8050c7843c002e08139c90000f080a2c071ac015208040f7000b68803410c62000801a8a6001240ee788024c197d00002a2913e4003025013400080802d1f0026bc801e7e70000088080023b00c27080f6,
  0x31d0340012021f000012083d4b700003c80501dd044001e080007f080055d0410010048065650000a0800a7ba3bad480020ad768005e1f1fdc003608001af066150800c0800cc7006fa880260804819002e6c84304db0a4009008a12c01820824e0b000908801001a748002a080e58b00024c802a0b9b80000ed6d4ec0010080a3fd004b9c8032138ca00006080555b00508c80cc0802051000fd4805e08014e3234780825e08003fd34e42c804ac083f0006624cc14001e08006fd41ffc88016080c1bd00063c808a0800b651697e8802a0805071019bb4826c0905feb00002c80fc3bb814030c2ae5e400281617fc004e0801e710075c0805008002f90121a0804807dc900018022be0000403b68800500802a83005e28801625bc6c0060080cd57008c6480260e73800082080366d000a44801a0809b5100035880b80806ebf001548805a71f6640014,
  0x8007c301f44c80360800be14c88888012702894001e08005510e46d8802c080152527422080600800dc7001360814404f6e8004e090a2a900002c801608004a905157080080800b8d012d008028323910008a1a64cc0020080002f053cd4800c10957401c6316b48005005966800040800dab0214b0806e08003290073c4800a38f16000325f366c00780e3c0c005a08005930217a880ac08bbc000780804e6700729080260801e0117106482bc0800cb900f1d4802012a9ac0208343c740044023b9c000c0800d690f3dc4801c1004c400080808d230010cc803a0803bff000420802a0800b473f447c803c0800053080042702f7250186080011908a6d88080080075753bb68800c0c35f00048081f3a900016084bc084dfb3000068805808002a108003df00b71900440803f8b000410801608024f7000bac8024085b08d0000fc8038080c93d005d4c80640800bdd004d4c80720892e00122027bcc031c,
  0x8090e9001dc48014080059301b56c8004080861700ffe480725934f000360af94400320820695000340808208018eb008cc4806c080021d08004d50123cd030201fea001ae0800d8700326480f80676ac0018a90ff400ac08000d327b4b480e408001612d1e8480f232dbe0003a0801b41084da4805c0807e9d00ad2c80120dcf9000240f6ff8001004ca28001808006fd004b18800e02490400160322b000ae04299c00a240551000207e5e1000840bf528004c413f700048080008b01a16080260a20bb3000014803c080179b01a6bc801210b21800c40800e8f305490814a4ca6c400ba08001dfc6982880b6081d5210003748226091fb002d8080085366e2c0c0400802fcf000540801e0827661000114801e2991a80008867e68003a13d90402481346fc003a08000470a47c0802004d900003c0815fd7001fe8800609f89bf000014801c,
  0x800fd92561a0801208034810277a4800e080146b0025a0807c08004a900d068800208269d100008c801c080a91b00d8e480a40800c830aeb2c80480fbce4001e4038980006080050300fbcc808413e94c003a0804e9b03831080185aeca0004208012cd02691c81340800af10b222c80ae084595f000098834e3632b40142085afc5000168809808039230187d880340800977005ee0805a0f852c00146800a400b296b460017008767e700014080fc03c27800121a7a840004080103f001adc804e6dc800001408003a1008918801c041be0006c898f08003c0808ad700081081dcd213a8029270f50c01866ced1800b608087a100043480a80b5454006c5a364c01ec080134301aa7480b208068bd000258802c090ac00010042720001e080062b5424b4807208000590900008078080616f000b10801a0806ef9001004806408074b900245480080801b25004c248070,
  0x8012530078188042080f605000a1480500804a39000514802a0808b07000800801214c954024621245001020857b8f00006481c2631ca8035a08002ab06bedc80042f201400240802c6900f51c806008003d1013e2480541503e400360800853a23210807a08003590800409006fc5006a08010f101add880b40808db50003c08062081ea6f00013c802e0804f3f00ace08062081b77500052c802408004eb012b2c80220cc93000480800b89012240808c0801b050090c880222e92b400842504040018036f6c001e08000e30107d0801e08020c51252a4803c6479dc0006080060d0a1c7080081290a0000c081138900390880280800cb900142881d608003df03b68c83cc3852dc01b411eac400060800071ae0c0080180800397063f90802a06f50400900afb84006c094cec00120ddd6000c801bc10006c082ee790006e8809608005170065b4805e35e770004e08000f153d57c802a,
  0xa6e7001cc080f3730001c8815001f3380426080043f003edc806c08003a902dbf4800e0800c9d049f58803636b044007208013ed001f58801008002f5051168800608348c70000e480080802a89007fdc80301f2304008a3fde68005e080195100530480022a92380024082b1890001908004991158001808003b972b8f880202c60c800960800c6d006f2c800acead38000802e7180156080458f013d6c80dc022b3c03a408042d304bfac82b81f13540172080122906b388803e081465100283c80280c60fc001e04f38000540428580038a28b18001829903800100a5618001e08001f70151bc8014701d2c008e0800da3012498800802b048005e080052703e8d48044213ecc00521208a000620800509219bcc804c080167502dc84800c08031c700bd9c802a044da8004408003b9005e10802a0800e87041ac4813e080c56b000c808004,
  0x59c800002e08000ad030b4c801e0f9b2800121299fc002408007cfa9023c80261a5df0008e0888ca5000024801a3332e00018080246b0029b0800408069d300715880180800409006ca88006080ec4d0001bc80321027a8001608018d700120c801e0831ce7000960803c0804a4100142880120805917000cb4802a0800283172b9080800e5f9001ba08043a500ec0481fe08002c5080030100a8c100f0080127303a3e080306a8a800042081bd25000084847a08005ad2cab2880021c93f40012bea5a0007c8d0288000e0808d8500078480880ed75c001222e618000808004e1008908800c080fb7d000590800a08012af00b6dc801a2e63a800340801f51001a408054023a48001408021e9009ef0807808007f70196008018166d3001ce08091bb001ff480aec02db8002e080166d0086c48008080a349000bec8054080adf300119c806008002813cb9ec80aeb16cf801d83481f80014,
  0x7f3bc00681a1e0c00c41346f4001e031ab80018084f585000048807204e1a4006208001250800277027b51011a080076d0024dc80d208c7a05000038800a0c8a24003c08000536dd2bc803e51ded000424870c40046080006107eea0813888d4f0065c080018d08004630101a9002a1e1b640006078698001008000a30e4df8806e6969ec00be0800269067920802c08486830000888046780da4000e081f55500026080c4080457d01be58800c080003506cc00802c01b8d800900804061005b288024b6adc00018080f03500169080521b2d6c0072080e02700532880260f9e440060080026b00b6fc808e0801efd071ca080a41abd08009408005ab027b10801a0ac9dc004c85ece400060801e6d001248801e05e614001804965c006e0cb0f00046080006508223c82900817add000b5483ae08000710d433880600b25ee5000008802a080da3f00556481da,
  0x8089390002108056d44c5c00400800593003a8c8044082b033000b1480580800ad9003cb480120801c2702704880420808f7100e16c80560b41b8000a08026290cb73c80440809ba70034548046d4d9f0003c08009f500cd68803e0c709c0070080586f000dec80960950f8900003081fa0b167c050a081758d0000988052080017f12b9ac822a0800fd100f8b0801208001fd0100e48012082ca670001b8805a08006fd01430c801e080199300fa78800c080038f01e560801c08123eb001158800e231cec00040801a7d002f7c800e0f7d6800520800edb00a1c4806c0800599005bec80960803e3300090080121e7bfc007208080e1000a088030082d2050003a880bc080a6f1001720801c050238002408001390809a0801808011ab001650805a708b94004208003a903dae8830208ae21700002c8240d0e10c010c0807d5900336c80a40800fe901509480120802f6f0a39308036050b3400460827e8000e71cb940010,
  0x800371081410802208007db0040bc80964f31a0000c0c8c5800504c646800340960c0002615881c00400800d8100117c80120809301001110801408011d13facd880d8080eb0700180880040800815038910806c0800d3d002b98808c0800e750055008064080019100ade883fe2c10d4047e080010f6b7fc0801a0803941008014801e0801e710aff7080042fdc78008c0802d1f008770803408002817346b8800e080010102f414801601ef00001e04124400120800a6f1027e08002724c3c009408000c108002a503198d002a1f4be000143f2cf8001802fba8003c048070000a2d0e94001417920400400800bcf001d34806e048d18003c08016f900124081240800199086bc88110089ac80030061cd8041408b0f0007609b61d900000c80da3326b00036b7f01c0010080088300e6dc806c1277dc003c08016ed015b04801402cc5c002e,
  0x2fd4cc0010093ce8500000c80140bd8e17000004803c8f3d0400184f5f440046080a76b0004f8801a0803e650021c4801216ca80000c08015370c6a88807690bbbc002a7a6b080054022980006803ba700058080000da0c80080a8021b70002c033b4801baabc23400141c9b1c0154080240b006bdc82f4080089b003bc4831a50add800a8039658004208ddb40022031fe000140803e870005f8802a32500c00221ba6e00020080026904b0a0801ca837680006080085307d0f4804a05bfd800340800827016da08062a6870c0006131db0001c563aa80006c021cc015608187610001e08026080139d0589cc8024086bb270000448036052820016801ab7002f20800ed1242724804808009ef09b6dc80500801a051f7f9c80300c0b14013215558802140800805a82370801e08000ad037c4480c2,
  0x9394e800180976180018080092b10314880060eb33c000c080620901d3bc80040ccbc4026c080f2090034b480120825d810004d08012080091d1b704c801608013490beda080020806fcd0022ac80068ab6f000960804b1f00044c804694fae800660802e01084474815e080387d021670824c08703f30000288282100714002408000c70800151011cfd004008000c5be07f480120800a8101df88802c520bd0001cc8e51800840816ab10002708056026944007c16a2bc001a0800af1c7878880700fb958003c18d680001a08d3f1b00002c806002342c0238081f2ef000174800608254150006f08048080006108a480802a080eb850003cc800c55c2e4007808003710262d48030097f8c004e0b7d6800123dc0bc007e080085f0055f8808a15e64c000c7920e400aa0363b8017ad0bee401a26c381000620800acf07f1e481b42dc0840068,
  0x26abc000a08022870168308030050550005c834e480016080006b0df4c480368a6540016e08004b108169c82100801537046d04803e030f0801968cb194003e0800ae56c0aa084fc0807e9d0033d880540979800020080013301a44080065464240016080028d01f2d880140809ce30012a0806a08314fb0002dc800e0800a75003490802808041e7000de080442544c8000a08008f50035ac800e6663580072080500300cde4802408208850004048006a2c0b00036080a723008bf48012080005304fae080100806d2b005100800e09713c0048090518b00004c80220800f4d006330805c08169b1000398801e0800551002bfc803c0801a210239ec80580800223014a6c803808001750b5fe4800a01f0500222081c5850005dc8048080003d151614806e08009553c7240801c08001f70081d8803e0804903002bb48046080314b0409808050022ea00078080045d0032b0802408010b10010d8803c080201d018350809c,
  0x8000ad9b7c68808e20846400368c8260009608000ad0195248048080031d00c864821c0800a970038f4800e01ec5000363b8c3c00b4a6aa14003408149c500198c80140800f29011d64801e0232d000be01ac3402a00dd76c02ae01da08004613e57c000c086047f0000b4803608015c5004f9880620dc9ac00960aae18006c0801c2709bf008040ca0980003c08004eb035b08801401f420001201e764000a091e780032022804002808016d300912c805c5a091c00127401c8003002654800fa0809917007b0c80c80746e401ae08001c13d19b8813a080ab9d0001ac83840804e4f0004348100aebba40062083556f000188803c08700a9000020800a08013d511f7fc8014beb21400220800503028920803808015410196f0803c1ecd880078736a4800460802b1300069c80560e3c90008208d388b0000248044,
  0x81b65f001a5880180800095017f28803c081545d0026d0802a03fc6c00183fc5c4000608007c3053640806e0803dab0010b480060810f79003778801c01d5200020080363b042860804e0800971035f1480062d9838002808008db024cd880500803f670302388022029a24002a0800b4702a210814002c8d000b40807a27000208800a08005bf0c01d4800c080a9c1006ec48006272430018c1724e8006008000b504c8d8823a08026b3000b7c8264087ba7b0000e482b8080619101332c800c0804f8700038480080383a4001e080045d2fc068804203ee9c000408361630000fc800c0283d400c2875a80001233ff44001e0520a0002408bb98002a190eec006c6fe314000c08067e5000244803008007c300e2b48066080591b00b8d88012857d2c000a35b9b0006833b4a000b208006fd00fa8c806e080013d1f7660801c08000a7080038b017e99003e5e00c400a2,
  0x89bee100003c816a116240002e0d7784000e13c988000c08003cb009d708040080015b0335108020163e100034068ec8007408026ad0009a0801e080213500088c80540bc834000a08025310006a88084053a6000860802221002344803c2d4a6c00b808021af00252c8014080224b0d6ffc817401f5140276028e500024863be801269c02a4000408c9eb700002480480800fbb036ccc80a202c040008a08085d500099c80a8845f64001802034c001a03b7e80016d7c09400628eb20800061090ac013ca13f4c0008080dfc700506c805e080e2d300031880440f07d00058bed280001852cb9000142d0358004611154c002a0800f6b001818800621b1b401b8080bd9b003f34837e0800a673cc730803c0800481027f2881d40800dc7007a5082c20800cf1002a3c800c08097430034bc80200800a630023bc802e,
  0x4ad68002808007373c8d4880380801f0d0b2c288004082fb1f00009080240b0ec8000808051a1009b98800a0bd9240024080005902fb2c808c93ebcc001c5140ec000602f100003c239838006e025b140010090df1b000024804e080051727a050804810fce000a808047cb010710800808036cd000500801805e4b00022080824300b2a480540800445007cbc80560801a050188388340080026511cad8804e08001af0d8f3c805608006110ee270801010cc5000080458c00010080022d0325e08006080010d0102fc800c080085900336c801e0dca40003807a0500088049bc0034202c454007a081d8a90002a880540808bdb003260804e0275e4000a0969f0001403dcd80010309f780002172dfc0058080abd700183c80180800a130052a48164082482f00025c800c06811400720801079120680801c08009050a2d38801208000c108001a51330bd0348,
  0x81147f0040d4806e23adb8001e0804e85003f648016080000d08006cd13fec1003e0828d2d0001e481e00801af3001ba481380c99940054737f3c0042098e58002e080062b00396c805a083191f0005288036080909b00108c80620806593001258803424e4c0006027ba0000c21590a404d40a51f400180802bcd0006c4803c0557840022080005908000e577632900a208f0ac00800812641001a1480c408013bb002fac802c080286100e2fc80160800a5703b628800ca0d88000840800b030ccaf8801a2ad564007c080092b06c9fc81f2080d5c700022880380b0048000408000890324f0804e08000a369e574801422cb4400340efe2c0008080009d01870480ee30ac3800500d14c8046004f1b8002a3f87fc004e080676f0005888014093ce00034080071f11c6288014190af000783b0ce00036025cfc015008003475ca3648072081e7790006b0830c,
  0x800097080013301a34100240800af103f4988036413bbc0006080083f3ccd808086217bbc00160801fd30181c8801403bce000460322bc002084feb4003a0802c090a06e0802c13ed580042080047f007bd480400805df100081c801e080252700079880060802c9f0183e48036025470004a080059502239c80420801b730445d8804605b92c0072081b0dd0005b8800cd1475000480353a0008a0285b4012e080065b1cd05080c608020b9149c2c801c59d324004808000c50800133054985014407959c014a0802f2900b940826a080122b07cdc4810e0801bd70083708080054b5000364c9f2400c40815a4b0008ac8020080188506595c80420a6b1c90000088070063fd80020d9a3f8005894ba380066089bda30000548056025250001e08002a5006fc48088080035900aee4803808069e300143c804608001fd0e9fe8806608022b700213c80320800265012488803c0d86e0002e,
  0xda11400220800425277188800808006d3004ee8802a08311b30004f48010252d5c000208005570043d08058080fda90019e08078152c70001e9b700c01b00800cb9073e9c800e080047f0368188006080554f00076c803023350401b40258fc012c0860e8300006c81fa08001670966b8844e0801ec100561c8098764d2c000401c0bc000e01a138000604454c0042185468001c0800bfb0019208020080955d001e20803c0800ab501e338801c080207d044a90801e0800529009a1480120ded500036092915100000c8014081df7700079c8078080eb61000f7c8022080cea5003c1880860bbcac000c432d5400f00818c0700059c804658ace8000e081aa2f000634806a08024190306a8808c032fb0002408178af00020880040814e8b0008a0804a080082768891c80040803a1501371c863e08038dd000b1881b009f7a2b000008806a080d1ff001bcc80d861422c0026033aa8004c,
  0x8007b51890b480360801345006990801e080008b080023b07734d00960800f0d5aa72880d41eed80000c0fe398003a0837ee500021c803008029f308b14c8002081ceb90018b0800402713800240800c2f00bf4080f20365a40102ca7948011808077810002588044080059f00dea0802208083dd0013d4804808002ab015c9c806807df84008808067cd009b34808c0844825000364801821d5ac00242a42a400b20fd84800140ecc300030082daf700091080e41be1c8031c080154325f9b0803601f164001e0756d8003c08004270194708018080692f0002a0806208058ff0002bc813806d1fc00640802807001044844c03832c001208034ff00453880283c43f80012080041b009384800e019d68000626c5f400400800e596db5f4809e080441702e27080160803f6700042c803212cb80006430bfe800560804ad5000df4806666f1c000040804555000f48800e,
  0x802965002dc8800a080cdc1003ffc80680807507000784800608118ed0002f8801608065ff001e9c8066080003b1882208092055ba4005208000c10cdc6880ec0e03c0000c08b9443000028801e1ed034000498e974003c080336706182480142cfb24002206c78000fc0800a311dbcf8808c08013af03df90812c0803a6300f578800a11b2b4006e18eae80016087afef00006c801e080cfa9000540802008001fd00ae80806008014b71183c080e8081515100021080f002aff000440805b190020a8831e080013900c604807e111d70004ca48008002c11c26000880802d4300e5b0803c08437801d020ff680004280770008c080d06f00047880ae03ce84000a0801f91003858802a089e44001208006853e18d0807a079bd400460813ea100219081b81c9ac0009c829cb801f60801e490166ec808c3f913c02b808008332cb864800406a3a40048,
  0xf35980228019cb80012079b9400180802afb000aac8012080040700aea0803c080051b004b38807008071e101a95880300807c690074888024080526d012f60804808004430b17b0804e0800295006d1480a4438544011a081adc70015288196080011b08001df0114550098082ee0700005c801005fa84001410d7bc006409bfac0066082177f00078080181d2c50008c0818c7d0007288006080081500678480cc06d594001c09b22c0012048828000e4904a400fa3e3bc8003c17ebf0003208004a901783c80b80801e13041c4c8048080205f00102c80d20283980054080008b084000803c5483580018080058f0b806880183d0128000203cfbc009a0800061049170807e08002390b99dc801a080006b170840800c0838a0b0000f8807608010513cadac81c40db3ec0228a479a40292080006d0fe640802a080020b0e9bbc801e0ea870000e080f8dd001d6c8066,
  0x2b958003a08d2a9f0000548054571b0c0014080009d1228b4805208002ab015a20800631f0ec005408001eb0076ec808013d96c01600800e350040a486260b402000e809b7300030080358d0010b0801401f6880036a05584004e080189b16bd40802a08078dd0023e4805a039518002e0846d2300005480b40806a9301b2048014027f8c00c00800cf136cacc80040801cc900eacc803008007cd3f741c802607929800340801433007bf08012080120d0069b4804a0800d01002018805edab1f4007e088cf750000c080781f1af00162094d0df000024801808002ab097d1c80068ca5700018087159700012080080801459000b90801e0800281026354805a7347e000520800fd9037d4c80420800ce31bd00880565c28f400180850f1100031c807e0993d6f000020803017d3400016080015103c86480320983d7b000010803a08da8c015e08000ef03008080de02c8f4034e,
  0xb2c20005a1fdd0c00142c1af4006a04c830000e0322fc000c831d2400dc044ea4009c080028700b964818010e0fc0008249c74001e0800269006d00838e081d4e900008480f0080b6a5001bfc808c3b6abc00300e8a6c0066080204703d240802a0800265305d5c806c6fff1c00a2085c4d70000d080220ed83400960826621000060802003ff2002160288c4001077d60c0026080605f000f688004080025f00e700806c813be8009e0c034c002a01bd2800120808b4002831488c005423160c008a18a5d800500801b3b00b3d8801c0804577049cb080d2081880b0002dc80c80801b0512f85c827a08083e90003a881220acd54004608054c5005c88801a1f4734005a0804c670007108010080031d0100b08006080260500ed6c8044081aec1000afc805a05fff8006a080161b00225c803229ec900024,
  0x800a6302b35080420648240030081f3fd00108c8026080017b017d40800a089274005a0360d8004e02247c0086030c7001aa0aa71402e808021e500147480ee03ec100018510f6000120319140030084e7670000b48086080004f03d0f08030634e70002e027ef400420800d8700a590805408005d51911d8804a023954000a081e1af00030080389919f000042edc2801680828c7f000948806c0cdaa0004aaa767c013206e8e8000a76e33c003008005d10031d4802a08012470b90a08014cf7f8801fe0802b9901ed8483886982a40068059e0400240803fdd00ad4480f4355074002a2a58c8001e138c9c0032192b480048080f06b0022a8811a0809bb7002e94812608000c5016e088024224320004008001a30b8b6080960800ad900588c80a208018c1022650801e080025f01d22c800c08075b5000bdc801e,
  0x2c14a0008e08007ed029cac804e31a41800d40800fa30a1e0081da0803611009284814a1d94b8027c01f540031e02fd7400640801c090012b4804a080036d00cc588052080552b000bdc802c080668b017dbc801808005d101e12480285a4224003001980c00180800ce302427c806c0f570c003093a224000808239590000a4800a6f7140000608001151a3bec80360800d8524a5d8800668fafc002408003df00632480ae023298003608001df0f8b2c8048c5c3940036080025101e6f080600cb610001408007371f4c0880340801741032b20803e28ac0c0040080058101db74800c1c9cec000e0800d0f008c30803a02210400500204c402a6110710005e05c8ec002c4a9774002208018f50021a8802ace619c00369bab580038029228006c08211a9000310801c081fae9000348808408103990006f08024080035b2f2cf8803c,
  0x8002a5031fd4800608002833b7948803e0806b89011134800412846c00740961c1d000014802a0d0388000c0a1de0001808034f10330b080d2080161b23b0ac802a3c4448001c0606c0000e080d7450011fc801e08004fd224c6880c61a5414002a026038000c3cdaf0000606bb84000c0811fc900124c805296574800dab349ec002a084e0bf0002e0804007e1e0003608004c7052a34806e045f58003a080134f069294804e0800b2303b11880d2028dc400060802a8303e4a88032080101f001444800a080007f08000ef022261012217a67c006008a7e1500008c850406823401b4081eb51000e4c80aa08011c30ac5588018081c8af001198804c0800a97135c908044078298000a0816c7b0002ac802c080715f00038c800c08f97400d60802db300b32880680815af3001b38800a080103903e0348048080222b006114800e080cd25001e3880221e5f040012080079d0e4de08080,
  0xc261005f008003c73c407080060f2a1c000c080177b000c14803a0850980002c07bbc0006cc5c4800d6080247908dc2480c001a5ec00ea3cf31800540802f51002460801a50641c002e4799d000620336dc004e0804b4301103080a008003adaa8a7080540dec7800ce080040f06fbbc8034080a05b000804803205d260004879ef70003c4bfff8041a080095501bd2480ae0803c5b000a18820810a028000208003d100b57c807608045f5003948800217ba240022080068300ed008078034410006001cc5000361fbf0c002c08011c52f663c8006080c173003680804e79a434010c23e86c00660800acf0039008026080002531b884808408001fda9ebb4808208000d301b048801214f9c4000e080b821000188809c08003b3a49b108034308808003c57dfb000f004dcd002d20809ea10004ac82080d2594015c,
  0x82f19b0000d0819808003a19670408034080015b00b3e8800e088506f0000bc800408003351f6614805a84bd00009e0801021013f2480b808abf2b00009c80860a0a680090081e6800fc09cf4810000108076080135d2c79cc803208319a50008e0802e0800b6f023b44800cdad93c008004ed34000408003f1007824801e0801db703ae4880840223200078081c735000270803208253630000c4802e080050b014cd082f64cb25c04bca4d45400220815cb50012d8801a0b6684008e080035b07fc98801a0801ff3061fcc80dc08000e901cfa48074080017b009e8c801c095a6c00620e25b800467992e4003e08002e70c9a60803c08004272ebcf8802e080098f02d7ec805611ab6000060800b030020bc8022080e4f5004b908030080648d0003908006081fef700015c801a08007cf0150708010080019109c9f080b6db1c24003408adcc5000024803659145000420801c190017648012082df1d00013881ec,
  0x806781000fec80be075a5000ce0803f3702e534811408038d700203c801e080015b120650800408658bb0000d880601717f8000e0740b4002808001c908001f309344500aa0800b9900419880ba889a7402e002f10c019a08001d32a076080703231c0008cd0c23800283936a8000c080002bb86d408006080028d080038b00f83500182b5324001808003d10118bc8038080033b00482c818c59a04c022ec6f470005208003d701cee4806e528b90012a080006d051654803808027ef0514948004a99dac005c080393d0038cc80a06d00740018080289f00584480180803c29038f64805002ae3c00520800eb1053688803008001610800397053479000e0e975c006a080005304d98880920809f7700eb84808808001fd00aadc8176080af7f0027b88262a1cacc024e5ff8180030080004f301598801c083dbf70001e0801e30c5dc0066080013302c7488006080096b0046d480360c2be00098,
  0x80bb9d00347080540a283e900000880400808413002e988060227628002a08001af0107ac80328040d000e40815f2b0000e880f013344800ac08003592096d081bc080e3c5000af880440806a8d000a708088371460002a938a3c000ecd51700012126f8c02100800bb70d9c9c82880883d2b0000448004050a840012080013301a31080720837ffd0000cc815e08043b50004f0805a09d324001c09e0d2700000c801e01bee8003008013ed002148800c08003a970d0d0800c0800e2f27db78803808000610cc3f880d608003f18a57248008080065300a73c80ac4262f400e017a074031c081a2310000cc81e63ade50000209ed8c002a08001a5037a18807e08000e90126c4800a031c6800680802f6f00072880d008007db31ef18801e08067e5010674809e1f2e800142ae8ebc000c54f774006807fec40064089a2d30000e4802c080f65300426480660411f8004e,
  0x32358004401d740001208007c36c29b480186c3fec003008dd6ab00001480460800083254b8080020806713000304806a0ea2e802fa868f4401e83a872402f2192f00028a135884008a0829c530005c88028084119100052880260806bdb0019fc8036320650001002e650003608038650026c480122800005330360c00e0fc86c0022698940006608001c15f049c80140800e2100dd5480185345d4001c0801c33000894800208000253743e0806c11f0c8009c080016708003d701e3b100060807c730009dc805e066948003c0800a570023d0802c379d38019608098f500147c83d415540400340800b15001734833601c41000082698000004036408004e0801b83003a74800808006650046b4801e08320b7000230802a180bbc001c080009708001a525236d000208002cf0cc28080880227100002080033b04973c8022080188503e8988054415f800038,
  0xcf8a000149690380016251e2c00aa12e368007e030b5400e20244380152a44cbc01660800517003e588012080055d0cf47480c20ed5e00010136d40022201ef0c01fe1b3600002619cf4c005a08007ed1d9300802a08084f1000ebc80400804bb30211bc8014080e2d300154c807e052888002e080a1ab0030fc8032080011b04bfc880040804045000540801a02ceac00121341c8001e0801319017a7480340800565025a1c802a025a70000209ba3400240bd6140054062eac000410b324003808004a922e17c81320801ef703a6608054d69cb800280801ad7011a18817a0989ac03f20def7003940811b0d0002888036080036d00e8748008192cc400220269b800320948c4003c55a224003c08003c70a5fac802208009f56b15d08018a886a0008a0c8a3c00360805c510008a0806c,
  0x8628cc004407dc6c0004080cd3f00696c80503a3eec01de080015b0148f880966e8dc400624a97c8006c0800ab50047b08006034dbc0036024d1800820244a4002a0800071080008b324d81004e08022b704434c8060088fb1900002480aa80a830001e5a60340006484d3803ae0802b8d005e3c80f00815d69001f3c8070084564300015c80440b9d74001e02bec801980846f3f0001188126071f9c00100779ac003c0800e9b1437b480300800281029184800608750bb0000488024080aa35008ca0803c157f980066083344300053480062f727000f2107c8c00f00800e6b3d7d04801e01f130000469fe28009e0805f35000fa48010080524300d29c803c1f3b84001a08003cb07208080dcd81938000602376c008a222408001408b4800004082f90b0005e880420811f89002874805467143c00f62993a000c0,
  0x1b1c1c001003bd24006208026dd0161f080820820b4f00015c80240801145003bf4800e4afaf8006a0816853000534802a0800115274020803e0800a390084dc80300800d2b016db4800a01ec30000c03afc80012080a3ff004ac4808c08019970584bc80786d22840016083c2a70000c0815c55e9480008456e48002a8aa9e4003c05efc4005802154c005a080085d07696880020800c6d3ed26c80840829f4b00043c801c08016d3006d74800c080004f03c2c4807e06a5f000d4046258025c6e151000920801a05001234803a1c62a8001a080090702648c80280d5d14000e02516802080801b65000b588036472ecc0020080083f00502c804608001eb0ef73080260866859000044800a080157d003b708368080470f00086080400dde200002117574004e08031990311c0808e0d857c01a6081048d00285880be099c84004803576c00e4,
  0x800b8d064848802a080006518dbb482760800971109f08802408005e70027f0802c085f6330001788012080035b0f41148012153cd00018080312d005420803c08000830392988052080492b013cec8150080157f2580b4842208000b5165c20818004a26000a80802a8909e93080660230e40010807204001407d94400160836e1d0000f0802c02ca28002808032d10023e8802cd0ec70004cbcd858002410e2d001203b1bd000920804f3f001d0c805e08038350005d0801a365bac006419adb4001a0800241046d20801808036e9011b3080be0800e1d0296ac80140338a4004c08016550843b480360801fa500ab488150080009d967008800ebb5d6c00041dbaf4001a0839feb0000b0803a07953c01640803e1d00286c8612080011908001990257910030035a70000a080122929313c805a08072e30007f880300803d75001db8803c0800bb9001e30800e02053c002e08000610800577055f990032,
  0x67931c0004048e4c00240802e5b005bbc80060801915000ca8806608008f900d464805a082d5990004f88008080027707fbe8803408033b9013cb0802a0802db300108c8038080148d31ae84801c3f084c009c35c07c006899fa0400060800043080017f101201001e081dbbb0002cc806a080017b719df0800c080008b3ee4b88030080073702abe8801877e518016408f980006c084ccdf0002d880fa08001b701e51c802a08000fb048c6080860624f4006008009ef00786480ee0de228014c9fbd2000b80800dbd0048f08038080025917a5c08036080c4eb007754805e0800f1700cb5880d295232c00a2034710004408062a50003f88040080006d0800265067969006207dcbc00340801871204774804e0234600036083f11b0001748012458af00320020b10002408009a39ec0d880ac080813b00663080e420c6e8000c01ae5000080323000066080079f27b6a480720800107033650804c,
  0x87966d000190803a0800a85001e9c802403e5d403200800d012041848676081340900031880600800f2500c5e880a8cfee08002608001a500c09480660800115080033d03fe2100600800083029ba0800408d7c80008038a68001608071f50011ac802620e27000180801dd7004d2080108ff7000002056494001e025cc0005208017630c783c80121fee5800300800013080023b0ca0f9402c08029c301bac0803c2ffe28000608013570c676480120801529008378805402bf1000880d6da0019e08125db00129c800208a08fb00002080042f22480090080017b00a218806e0802a4f003adc80060804a5d000e5080ae05a574009c0800dc7216d5480e20800427942018811c01b700029854f4b000020801025289bd4802409cf7c000a01ea500020080a76b001e7080161974e4000608000d3a455d8806e7fb1c400340800071080009503407500ce08013bb0064a881aa08004c705f3a484b0,
  0x39ef400020442b800100858cf1000228801a02854c004e032158004617339400020a1531100000880ae080f7a5000584801602841000440800125080028701f35900060f82240004327f0c003808010691fb8cc8004491c1c0018080671f00e67c8024080021d00b034813810001a300d8cc848c08003e500c39c801a72bde8001808011050062a8800610c0840022029898000e77d62c002a11aff8000c08000e5026c8080a002004000380a4ed0000a2386d4000e0804f09003760800c076948001e236894003c1f406c00120801ca301b37080c0084ff2d0000b08004403db8002005f0c8003a910bfc0020080031d005bcc801608023270f3fa8801e080487900633c8066080015d080017b136801000e080085f004e64802e189ac80006080059f01ffa480020800ae5025b8880480806dc10015f880180806fcd00111880060802351005414807e,
  0x8005ad017f3480120800c411012208014084d9210003c88010080258d00af38806c03eb80002008013af0171408046080043f01766480180801df50a44b480560214b8004edb2c3c00240abc7c0420061f3400065b5ab8003a0805c750127a4800607e4f8003208028bd0012ec809a08000fb0800347037dd10048080ac39002d008048080006d9f2f70815e0801147017d14837801f52c00401c9d3400080812b8700115c802a08002e701142080600800755256520803a08066310219fc801408003b9008d5c80460b8ea8002a0804be5000384802605e59800340800047080013d331e91001808001cf08003f5010d4100060805efd00111c801e08002c52ed8f88026080adf50035a4802271c38800484812a8002408001010627f0800c091e0b100004880a203123c004203831006381648c0015480311802a60800a1f0046148020083511700038c80060806785002c8080040e42e8003c0f60000012,
  0x5a2e0000d20803d7b02fb5480fc080029500bb24801c111054008402b4640024080085d07af1c804402587400101a4594008c09baca300001c8046c1c0b0001e158b440036080406704f3388072050e2c0134042d9c003408013eb00720c835a08040bd0214808020083935b00004080ac08000a30418c8801208004fd00a65c801a08001a525bd70800603fea4000a080046903f690802c1a9608000c24c70000040833e5d000408800e02dcd4007208002ab2fb41881140d235002b26d213400d608024d70015c08030080050909c720801e20e7ac02be054a680170240388004e144b840006096bca90000208006080563900ae4c8028080149900120c803607def8007408026c90a1d108064080cde7000258801808033c1017568800e02753c001079c8840056054290038e02f88c00c2085f30017808000b305be00801e,
  0x80148d1d79388018080539500b6d880360803925039f2c801c080b52d0001a4801808089ef00033c800e101528003c08001fd88def08088084c2d70000c0805408151db001038801e080055708008db0035dd001a87d0d8009033dec800040810b7d00060080063e5fd4003808128e100038c828e02f81800040894bb90000608012080077300af8c8054080051700708c809c0801a4d0319d4801214227800320800281042f8c800a0803b59000e40802a03d5cc000208075d9003d488028080788b0037688074024490072c080024bdba7d8800a08019db0cc444800e0807a1b001e98804c91a790002408000d308f868801e01bc9c003008002c5009b7c8038080616f0083bc808ab185e80274080136d0ff3c0801206ac74001401c4a40024b046c400060801ea1001720801e080135d15985c80583bb7c4000e080408700ee28800a719424003808034e102d34c80700801b4102a8dc816804545c00f2,
  0x1a7e4003c080321502a3fc810a081131d003998800c08de5d7000050800a06e6f400180802a55001efc801808004fd560a9c800c08e796500003c80020801c33000a608012080010f018254804e0802c9f02f960800a1bbcf4000c080001f1e08ac80c23e5150006a08005cb00dfd4803e08007b559ca208120cde56000dc038ce80368080fbb10005688028080b5df00028880240807027000240802a0807703000744836e08001cd059870800a05def400b002266c003a0d3b7800203271180060ba0d88003c080e789005050803681cba4001c107d0c00380800fb50267f4802405150c001031a8bc004a0403a0008209a2b40054080103d0044dc804a0830c77000520811a080ae9d0007f480040801e1701d3f4804a0802479009770804edaf62400529e709002a841ea000210180920027a080313900ba9c8024037adc019a0ffb900144,
  0x801625018c60800e081619f0007fc808408029d50c1c6480a008174fb00111c800203df280042056704002e08018eb004248808c08001b70d414080580fd7d0001e0816bcb0025d4808a058d40000808018d700521080d8552880002408053150002a8807c080c149000240807e0800139058d048014080536300044c8066069fb00490080095f002850801408005519ed0b880d0080121f00a0f8801844c3580104081bb3b0000b0805808000130c918080480aa1f000f0080094f23421080561f6ab4000421011400927316380006080066500a3c48028355f8c00724a50f800360801d09000d2c80e4080463d00459c800848ee6c00100801525008094804429828c011e08016e1002010805a0974040002080154300de08808220f72400260e08880042080108701f7148078cf02a403dc0ebf2c02420aac08000a080892d00c8dc80da083d90d0000b0805e,
  0x801997001ab8804407fde0002a0b5d74004e08091c100191080060804459000a348022080009d05d120802c81570800880801693002bf8802a0800d0f00675c811008040f7041aa480be080001f08000e9130b49003808006074ada48852e059d04000a0800059080011b079cc90060080157d000e88802a080013300e64c800808276350000dc8012028ae002b808057af011450809408000f1080017b041f8900448aa340000a080026b754fa480440e76ec00460803ebf000948802a080335b0103ec801e41caa800023f3904006041fca40004701f94000606a7d0004808010f12fbf20802c0894a770000388004080f1e7004bc080a4080007f0800107034e59006c080315d05aaa0803a087621d00002483bc47b2d403c008041cb00cf6481a408011e700101c800408001eb1a853c803c080226302abc48006887ee00006080015bc1ffd4801e08761800486ee45800fc32d270006c082216300019880082a3ed80004,
  0x805bfd004e008066080035f0c669c804a739ee00072080259702165c802a080e76100066880d01a33e800780810180056080022d0ffc7c801e03c350001803d640000c365e48004608003c70300fc81d60a64f000ca0805b250071948114080143b01812c811c080247f0022fc8120976184011a0800761005be882880815e39000a78801606803400300801a3502027480481c3a64000c080094f00629480245df3cc000808004bd019bec802226d528001a1e04b40016080004908001d3076ea9005a080023b05346c800e0800b57849f3880a87b11a8008e06326400860978800016080535d00b43c802a0801c0903d500803e52f58c010c080585b00059480483ac22400ce080ca750035c084960800b89064e3c804e080c46f0014b8802408001b10247b0800628ebac00303f9a5c007408002bd0096d4800a08023c5006ca880fc0800517332d90803e1bd51c0256,
  0x6c4e4c00820801dd7045b7080020801b9d01231480060ba680000c0802149006aa88028080008b08000a3035b09000208004cf01a7448162d7f530050208101ab0001a4804a0809f370053a8809a08002a500e82c801e08003d704c278800608069f700570c8006080085f0c52b080360802d61001e5480ec080568f006cd481980801c991a4404806408d81c0068084347500007c801602c1d80038085f789000028807608ad8c0032080008912ffc880340800e35074e50803617b1040014080065b021074807c080116f0109ec80240809e2d00ac8c8056a8ceb000120d4f8400469d0920007a08004e103baec8076082f4a7000240819408000710800199080ca90034c9df500006085b24000e0852d39000068804c0801c4f062bb080484b5220003e080043f0237ac82da080b119000450817008002ef0a5950801c080089f00d27880ea0502740044080521300b0ec80a001f8e400140d7d7c000a08004c17acf408060,
  0x8006231c885880420851ef900008480181223dc00020800265a46500811a08003df011a64835a08018b90020a88048080009708000a7362d9900d0080022d022038802a08006ad002b44800630ed4800740801aab007060801c09671e30000188008080241703284880041eb430006c080245f000f18803e08482b100012480600800cc700508c8126094146700001081cc0802b3f010c088012080156b009ad4804ea4b75800180802e9d01a2f880060819840050083160300017c80cc080543b000764804c0800a75928434804a080033700d6e8804e047d7c0012033568002202cfac000808004ff1da5a4801c08171f50001a4800c0962040098087ab7b00004c818a089c4e700003082dc080078d0711d881bc0991e000060805d19005c1c801402680400ae086441b0001f080c60808b91001f348064c4eaec008408002e70079d4818208072c70032f08066080a9eb001cb48006020e7800040804ce700a770800808011ab00c9408156,
  0x80be15001cec800c0801fff0065f4802a1960800002247094002e01bc60002c042ae8009a0ffaec002a0839f310003c08014036d58000a0801c8107dd0c80a4090132f00004c8012080bd61000968800c08003fda0c880801e093f34008808009f500d0d480122dc9f0005a08014b700884480e69ac07000704ddc300008080019904d1a0806608005ad00489480660803379001768806005cd08005405fae0006a104afc00ec03ea2c0024080136900e4ac80b808039bb0245c480e003d6f4025c01b92401a608131a10040b881dabae53400160801d7b004218806c08002dd0494408006080467f00d89c80a808005d50380ac8014912d7c004c6dc41c003e0805d550003988078080e39f001a68803a08055a900093c802a080177b0c21f08036082df79000204801e080015b2a5fb88092ba287c003403d2240002080082300a40880280c95880018,
  0x80024b1a50d8800a4c08cc0014080096b02878480a20aa548001208023ef02921c8006172bf800360800b5d0014d4804601d0d0002a080149907d0ac808a046008000214f3e4006c0804639001b748034080157d003894823067f414043c08002bd00612c80180e9634007e08000ef08004d5028bc1002a5efca400aa0800101024068806410c4d00002021d9c004608005510a5240801a08001e709326c8046145b0002a8080387102d430800654c3bc002e080076d0029b8800804d578002a08906c000a113730002c0800fe900132880b408001fd1c5cb08012966b54000c0851cd100005c802e0804a5d00b748802a080052fc831cc80023dcc600010049200001830b31000180802653000720801e04fb6c00206499ac000a0800d5514e470800c08042610015d8803033d6c800b69c387404fc080059509381c81880936157000014801c,
  0x3bc2c00a808078ad0002fc80360806037002f508010080ceb7005d90804a5f4f8c0006112af0005208000950f945c804471a62c001e08040bd004558800608099fb0005e48006080d3fd0025d080460c2d6c00480801bd7001d3480120800a1f02d69083b6083f685000064812403f054000c375b34000e0d634800281aa258000e0c0e1c100000480b23cbec8000e0800c73008dc480d608003f53433b0800e40ea24003008000bf436624809a08021970e4c6080440814aef00081880660800f5305d8fc80ea1916480070180000d1f6a5880500800c07003bd880be0818b9f00210c80180800b2364130480961f602000901f1c4006062c93f400262fe0a8007e02c284001c080599900060c80480e19b400620806d3f00cbe0801c08000ef080010f0109c9002c5a4a900012080d87300010c8012c37be8007220e0ac0006081452100066880840812983000d30803c,
  0xf32b0000a4a7924004a080f6eb0010d880480acdc800704309f800028a25fc002808002570c294c82c40801de10a340484e28719e80012080159701f4b480220800f6b635f70803c08021c7008bc8801210d2ec001a02162000242c1e98000a082444500060c8030368a24004805aaa400181360d4001408004a303431c805e080002b0b01c08024733c38001408c0b00004046d88001e0807d3b00ff0c800c08005ab01b57c802c1f3b4c002201e4680020822218004608006cd00f90c80368163600024082e1510000d880680801f01000a18809008041b7018a28805208000b501c86c8014088f00500002c80760800a574ff5f080560abd940022bdfcc000383f851001960b9d6c03780810519004584810e081a7d70004088282080dd7d00525c800e0800b29011528805a080307106e91480281db7c4009801a824003c,
  0x802be700e268800e080010d080033b0653850126067d30034c0845c7f000048803208006650514f4801008523bb000054803c080014b17f67c8014153bec0042080097100b0f080040807e290022088006081e1510000cc8044080060d009a54800a2d02a0002424a1e800605debc80054080033b0252f08038b53a80007208006df08e36c8186832150021c02d638004c0800e1d1a49c0801804aaf0000608a10a500009c80a80802ce902b5b4803008f8b1900003c800e1b7f48000a08004270039cc808c0801da701663c800408013ff026c04803c033894003c0800773003f3c80b60f5438025231495c03120801a4d19d3e080580325b0001eb57a240018080007121c324804208006fdd9194080a2312d74001401b8b4000408008cb009fcc80a80800557018f54800608008f90a73d0800c080052901fab88044d1ef10000a6ae9fc001e0c630000180820fbd0005108020,
  0x9b0e4002208c4300012a83fcc00302513dc00de080c24d000a508096080055d303b948480085c07500006c801208030e506c480837253edf400145de854008830b3340002080006108000bf03f16100300802239000800801e01aa1c00600801163002d948004080150b2ebc6c805008029e303eb3c801e08037010124a0802808db7000140800313080042d01ae8900900838a0700006880a8cee3e80018083815500009880102171b8008a0809cd9001494808c4df114002a2d057800640800125035160801810083000fe0801ec10060348036080018d00f688803a086d66f00003c805c0800427025e1480121dae48001c080076d004980803e08083ed001054803008269c00660670e8009001ccb8003c07384000f60815ee9000424801e080349d00ac58801c0800eed0103208018080822500a2f080420a7cdc008697ef20003c0800d790038d8801608043070008f48042,
  0x812ab70001a0801c08033fd004fc8801e080179b0010bc806205f168000408028d50428a0804208015170acc7480020805527001c28806c084a389000280817e0800e2f00a9448008080191b066904800a08280d90001e080684a47900330080160700c49085040382a8003a08001fda1040c8042080006508001672d2131002a083058f00029480087edb7c000a0355c800428dfbc40050404dc4001208016c303e390803c08006c501e878801c411cc000181445d0000e0802cdb007354802408024f500552480d0080042502c7fc801a020948002206669c001ac2bd6000520899f400cc080139f009a2c805408018d71d949c80060801fe70155d0800e05ae2c00480800c91575ef480461ad0d800261b19c400466739e000065b107c003c3e456400303ffc9c000202efa8006408006f701173080a408023830e502880e8080032901cf9880329e5a0c0030,
  0x80000708007272b9ad1001e0802ba906192c801e08006fda228f8803e08079f7015034808e08012b30433e0806e080803f01455480420b6080002ad9b1fc001c8ca3fc006628087800120802fdd08495480120802bcd00e8e08068608c30001c080aa8d002238805c089020001602af9c0056080202d0007a880ee08015430017f481b0086390d00003c805a08007c310a748807a049d5c003c91012400e2019998016208018f5001104801208013eb004ec0800e080028705884c801208747a30001008010284ca0001402b64800ac08008dd09d620809808023350441d082e602a63c020ca6ea1c00845a5fb401ce0800e1d038f3880520f24b400080809a40010084841900018c80200934cc00829f9390000e084b937000134804c080099b27b5148206080035b19511080042255e800260800b0370e2d4802208740e70000d880061ec6fc00840800595059e448002,
  0xb4e24002a022fc0001052b7e0007a2c68ac00040800971007efc80564038c80072080176300e41c8030080370302bc84801e029de80006080045503671c805e0801e8f0669f080a803f2a0008008008690678a0804808030b9066530831608006d9080bec80a208007c90026a080c0039960023a080189b01e3248272057b98001c0803091009f30802a0801f670106bc80082b8fc40006034d6000420bcad4006c08001b70543ecc046b9f238003c080001f080007f145201000c08001b1021048807a08001cd03eb6c806a0800595023d60800e085120f0001fc80281096d4007a080861700c340801208003c701538c8058080051b500424806eb9f0f0019e577b3404900963b4006c08005c900c9cc801e080015b1438e0800e083ab250000d4801c08003fb00906c804e08000a30285f0804e080006704e57c8060081b10f0002ac8042a758f0001208004d504809c80742d67e4006a,
  0x803e110004ac808210398000261b586c003c2299cc0268bf3a5401dc0400fc0126126278026e080958f000924803e5b5cb001240800dd30db078804e080867500239480240802f090038ac8002074ae000300800449c1b700800c0800971001838800a08003052032bc803e080f8ff000178801c080028d013560801e084fe4002a08006234b61b08012080064d23c90481ca3ebf78009a93b4cc001408005ad0558dc80820801b47078468803c080040f03db0080380805fcf0021b0804808020b902620080e808008f50036308080080031d08004c1005c3103461acd9c030c082e3ed0003b480180800c8900f3b4801a080496300ce48804275a2a4004c080041b0744b480020800cb9005018803ac04c5c0044080a0210024d48006080010d1fa000802408007e1025058807208006ad01187c8024080010708002d70131b500640321cc01bc08072c700f60c80e6080a09900158080d0792420000c9cd608001a,
  0x801f670e15a88150080de83000188800c1aafe000226cf9cc0024080076d0ee76480669efe380012b09064000810e3440022087ff2700003080a82351400018080010d02a810803608011a50090b480427eada000cc57cca8002c0800af107717080300802a6d0014508030084cce50000b08750081f1ab00023080283e7d80009e100006106cdb4802e0c6768009643e53400080339d4001e0800fa105d350808e041f9400120800ad90016b0801e77e01400b68bae180004080b311000180804a081f8c00a60800a7faadae0802a080029510dcf480020bdea8005208004d500315c804e40fd28002008037d5015a78800606791c0034080c3b5002484804e0732a8000c2a6ae000963f34d4001a0800b990540408004551fe80026080092b0028dc800c62bb3400580800a3d01dd6c807a08134510017b081540800fad0300788002,
  0x1a83c000b2080095f422f7c80081f8614004608001bb080038b01a7c1000808009a30fe7d080fc38e348000c050da0001c08001eb0163c8802c080fa0d0004d0805479f198000a0801567045e04812803c4dc00d2080c0190002e081cc08007e10277c8813465372000580800d21002df080c00800fb3002d908012080004f080005907047d0098bab584001008024af007a64808cb7cde4000a0f8b5000fe17a9ec01a2080094d08b650809e0ee94c007208010a51926508070080160f039ed0803208000c75c573c801c068d2400060800053080013d02fc29000208143290005b48034080f60d0000fc806e1204a0009408007d300f9d883980800713005b1882140800aab47f16080440800d03021b38800a082b71700012c8020080a6c1008c54801008004c7022eb480020f7120003a081c3df00009c808608016d300f260800c5ff51800580808b1300b8088060b1ba78001808026810435788024081f0f1000ea080a4,
  0x523ca4014a01af280042134484005a08010871d16308056312fd4004e05dec800586ff0180050047428001c064da00024080040928ad78801802ff88006008000c702086880367ba284002c3f3dcc001e033f8803220803a790090fc80360801ead0008b8815e0800e870014bc80de080020b025a808216080366d00131c80b20802fd10057f080840744d8003008000c501c78880308a52c800320cb3cc001c08260a1000b948006080130709408080380282d0001608015c5002ff48044080017501129c802a08006a300e54881de03c74401d0080326300055c810806accc00820800251026478818c08001f700be80808a0a284c00f60800337058680803e0800b7b001fcc80b41d7cd4001624ea3000207f2d70009008001c101b01080be08001b101a93480240802b3d004584804e08000ef02e0508044080826f005258802a0803f5f010f64820a,
  0x80a855000c94801e0856cb30002f880360802e3700334c8036080038b022ae080c4bdaea8000808027b306bdf88012080c36700051482c408f987700002c80e2089d1803980353d8015c08010f300571081140800da37130f880040800065430500800c080103f003fd8803c08007615aab308012080074b005a54c03c05df9c00060572280020494468005a0806557003e6c8082081a7af00087080b408037a30009d88050993e7800480807e350008a88190068c28007a2ab054010c080065b01d3f4806c08004450c4fa4803e08074e100024880060802027001b5c80b408024d706488c80ea100003d6cae7085ac0800e4b0047d8800a080742d01c9d4802409beec001202a048005608086c300028c804e21cfb0000a080017b05817c804edab56000840895a710000188008080132d010838801c0800b1538ceb080060800c9d5e085480560501b8001c02eda0002a0803d7b001644803e0800923005db0800a,
  0x3241bc005a15fe70006808003cb02660080760bcb7405fa08016551d1960800c1515180042081284d0000fc80147eb6a401300801c2b02beb48192080283f015bb8801a08141b9000154804e63fce800a208054df0100f4803608003130800443010a9900060d4c9c001c0800f070f5db480320277100042403504004208000ef0b27788028081c4fb00034880300800509006588800e088a67f000044800c32195c004008000ad04f05c808608017630f2618801c6b9400000e080065b0ed1c4803c0803e57000a048012080551b028b38801007411800360800223016b3c80020809c23000bf8802406b7100090046e7001c608008530028bc814a080112d000e7080680ff0e0000ca712d80036c23bdc007c181524006e0808477012808804c08025190019b081320b6f7c004408324b90004b4800a084b55900003080021367cc003a08000a725d05880600a60380002,
  0x80011b250a4080061fb864001e02fc88003c100001d0e8080800e03cd24004e083e2b7000178800c1914d0000612db1c02147c5954003808024c500e9cc807e080b6ed00043080280a8540005608f6181000064802818000110800035640885002a08001191b3ab080200823d3d0004f080e20801cf300eed480661bfea0007801ff500002c116fc0130080024b08003a901cf150182368528033a0807a27004bb48032954d900246080015b18b3e4816e0cf398001e367574008841d2ac000e080017f2071608004080ab07001368806c080dc9f0021c0801e080006b155f7c802c0a88fc004e08030710006d080100800047080005909d2310054080de4f0003a8802a0800c6d0039b4803c08010f306f6cc80080ebcf4001207ece8001277ce2400540637dc003488efe4003c08005770059dc8006085f8e10000f08030022110007208075970009cc801a878938000a,
  0x80026b074334801e08016e50f06d8801203dfbc0038080011b1394ec804c0597b400120803fd3033738800c2ab2b000e604db1c009a08007f70238b0801e0a5f0c003c080045dc796d4802c08001a3285094803408251a100044480060802239000ff080442d6958005a0356b4002e4d86f800180821b17000d6880180746e800069ac77c002a08019fd147cd8803c0800685113dc08036080031d00c09c809ec658d8024007bd8803d021eb38001208001e7080028d016765014c2af3ac01000800e35028e2480780800c2f01faf4800c03e0dc00486d4f7c002c17f08c00f608006c500296080060801727044264803c01f07c001606ea900002087074006008002bd9a5ed4800a02b728000e0802ea3002b4c801c080152500393c804812a2fc01fa080079f80840081b6036494019ed6d22800b4055070015a20a81c007e,
  0x80002b08000613e70610014394b5800120a530400de3c24b80004028dd000620c1174900000480d2177658009c08002390155308042080ef95000374806409e0a3300000c80aa08107f90007f0813006393000200800ac10f72b0800406fb8800063cb0f40050065414001605c550007a08007ed01636c822e0804a1d023a8082c204d76c00ded193400032100004372f52480220800107020dd880927790fc00702ab7fc001e06c8e8002008174010005488012080050900f7ac805814bc5c005c7d8514001617c6a000124d66f4001e0aad000080048800005accefd4004e08005950033708004065e68002a0e2164017c08577870001c4818c0950c77000014857a03f030001a080224b000fec8042081e029000088805805bd28003802a278003c09e500002a087f640040bf0c04003c,
  0x800e171fbd2c8012080556301cfc880440a8ac0020810fb30014c08077cf0056c8800ca5bb00000a0800ed12a7014801e080061701b090817a08000c54f1a2482ee0800133044760806c080003d62b6c88012b9f394003208058d3017d808022922cec001282309800c008001f74539d8801409353f50000108084080082906a16880284ec19800080824c59000088802e22a97c00d402eacc007208002a50122e080f627480402ac0b10dc00cc0ccdac011426f834006008b92a9000064804609dcb000366218c4008c0fcb14001808018b9000d9c811808002ab00d824803e0d72d00040367c5000423d5504002608325c90005608090519700006a08021fb0d14cc80d408058a300152c81122c082000ea08004c1006bc4804805312400de0273c0003214e3b402ce0800053080015114d0c1012602e14c00126f6bd00198,
  0x4553a0003006cd8000a208001a331f014813e0d5b400002080524b000e2c806a08014211b0cd8800808041f90293f8802a073d5c00ae02a39800240800959019fa083c416ae08000e03b8dc00100cd8240042081e431000f78806608000ef0426cc801e080916700021080423997440006080739f002700802608018370033bc802815bc340014a403d4001608004272301308008225a00006601a3cc00b21a57d004980806d3900b6a0802008005c91cdae0807608006550d7274800e09caa1d000008802a9266a40004080220300906c800c2b7fdc000e080ac390004788078d8e038001e080296f000de4804c080017b964d1c811c0c8e1c01de08005b396fb70812e0808015004f64802e13d9b8005c6e342000160823cfb0002648068080038f03fcd4800c093c7400460800fd348e4008170976e20007e431794002408001c1020a4480b8,
  0x8002570ac89c826a09bc89500001884520800cb502b1b480600349b40018511f4c007c08001b108001e702b02d002a08006a3116568805a08030670011c480a408b156b000074800c0da804002803b13c005409d377f00000c80321441a8001c23a8a000089514100034080009d8d6b58803c08029a10281108006043dac003203574000064a7a1c0046218cb80006080258104304481340801b6b0809b4800c080006707aabc805a0f3ea800360804a81002c8c801e0374c000d8081d04d00037080a04b19500036080726700e3dc812202f060004c08004e13243a880aa609fdc01c6b1a068025e11934c015e082b9b10005f080ea090e3c01da080195b0620788040080260f009c4880260b89ac0076080013d1467f0802408005d13d80188018daf628003836fba8000a087333f00006c80600800f532916fc80080800e950120148054557b9c008e,
  0x2d2d180006080156700486c80144db624001e08024b5027da88012088dbc004208003b3097bb0801e067fcc000408004cf003684802008000e902231c80760a158000360803fe90361ec802018d12c003a5cb6e0007a0342ac003a348288009c08001a508001eb046a4100421e444c011c09785c011208001d3045660815c093cd8000e0308ec0022d92288013208004fd6743f482100801b3116ce24826008005931eadfc80a208133cd002fc08030061760001608031a90134f4803e0d78b8001808010bb0ea368800a7767fc004204c6500014086b9e9000068800408003df03fe40802c08003590183b88034080006b08005f303a68100362fba4c00d20800eb90d6f5080380f530000060801f9900148c802808006a100e31c809e080164f0179688024ae7a2000220df6140158043cac00c405718c00600aba8c007408138cd0008fc8040,
  0x8007f704a758802e031d3400560805219014aa08028418e30002608069010048c480045038d4009e080fed7000140800a080052908005ab0058d5003605c34000120800c5b01b0548038080018d08001cd08c2b5004808d7f15000014810e080025103a70081a808002a5080068500ce110012698ba400b0080696500092c809a0e2c0800920802cff007304800a0802ccb000540800e0805e750009bc803408022870037448006080259d00393080125f20a402702f0dcc0380080160700258480060abbe00004080067904df28800e0d298c001e0ddbc0004c0200280050086b3ef000038800a055af400d4085c2c70000dc802a0800b470043d880a6084924004808017e90024cc80ae08277210006c081fa5a8ee4008a1f46a8000a080017b01e204800c081a6050000b480480802b6d019e6c80420805c1d0282d8803808173d5002c18802e08008ad025044808c08002330800359007c250532cacbf0003008058f900d5908024,
  0x414cc8002a0800dd304b5b4805439f764005e08529930000c08042048054008008061c900031c8060168e84003c124c1c005a080705101d0f0808408005d1008908815c4e599004b00800e5d0311b08022086c109000084801e0bce50000608024f701c5548006021918001ebc5a64003008371f30005c480120800e2101c36880900800fd100148880360a389c002409eb8c00aa0a9d500022020b14006e314810015ad56e6400620848f650003b8800a01aab4006c5fdda40008080929900119c802804b75c004808005b31962848014d9123c001208179450001d08010080008935ff10800610235400180801549004bcc80602653a400c20800337004d90825e416af4005a0d17e0007c08057010002e880b0080b0470034a880166d2c9c0042080161b02899880b6081cf402b074898c002a0bb1e80008,
  0x6c0f6c001a080156500a640801e081b01f0005b48004080014b06287480e66b435001d234b804010e5f253001b6080006b053d3c801402fcfc0054081097500023c80ac0902ccb0000248024023fdc0014081ee170001f4801c1d9c4c00684381c400060805b1f0123f8801e08002c508003b3005eb50042080003d080015b579729009c084a4830000a08018080202901eb50801c08010a5000f18803e080025f067fc4804c08240cd000564803c0294b4000e3b1950001202eebc0096804200011802043001b036ff30012614748c01b208018eb000c40800a0817321000174805c9d460c002401c19c00040b20bc002604f118008e080150500357c8074080df67001a2c801e085eb4900002882561b14ac00de8faed000e60959fc00940802a5f00a3148020080e6c002208040bd00673880080800fb3001e5880460808d91000edc80264c4c30006c,
  0x800e17001af4800c08516a700006c80320824cef0010a8802e08001cd6e895c800c0435e400020800199016fa080ba080a39f007ba48016080031308004bd00d20100c0082d72d0001808006035e8c004a1c32e0003cc34d380048080006b361a38801c08052c3004e60806208006411c631c802208001c1020ad8804409aca3500001080ac07ea08021c0a218001aa0800f4702b494800e606dd0002208816a7000084800e0801181038830804e0938ff1000014801208000b50995b0808873f020003808116b3002710804e08025cd006b8480900cde8c02040be3f270000048052080055d08095880540470a0001a0864e530000dc803c08875c008208011f501d79080620301b40040082164100039c8042081bf2f00010881760801e01018eec800a083feff0001c8807408001f3010d0084120800115080032b0408e5012004500c001a0800c110cf0c880220803bff017154802c0809ebd006314808a08000a702cee8c00a081762f0015cc8018,
  0x801f0f00714c8032c18ee00048163cd0001e080050904b17c803aa1b320001e08000b502dda48078799164002a08003d100b9a0806855d3f0000a0802669007bb480d2080006d080062f03118901a001a4c8044e080129721a04481b008008dd002844803207103800125a776c001e05cf98002a0805a5b01d42c807208004a90049a08084049fe8010e08005c9002c2480047481040006096168001e27f894006c08000c101c734802008c1f7b00008c803a0800f4301c9e080a2080349d02d0b4800803ea04000a0802bfd01a35880680a822bd000008800c080061101be50803a06f83400a28a4ab8001e08051cb001434815e7ea6a00082080090504fe2480180802a2f00ffe4800ebbd03000640800f6b00c9d8805a08003b91380cc8746339c9800040828c130005408014080c8dd001ee88078080033d0a26f88070c7f6c80026080089b06b3d4802a0811aef0004d8800a,
  0x800edb0012908020080227f007310804203aad4001c08007eb020124801e0a71a8002a0800119016b84808a086d94b00003082cc081e5b3000158827408016e5019dd080b0cc5390000a0800445123d8c8038080092b1dc9bc80640cf63c00120802d07011d6080840da62801b81875f8013c08000a7080018d29f8b100122f4d8c00360dc560001e08009a9aad504800c8b668c001e1719f000360ef0f4002c4f05bc00b41cb76c003408028310677048038025f6c00040802fc300063c805403cd8c0014080161513fec480ac08bae5d00003c80860800e1d006670803603153400fc02105c001608000c708008ef012e41031401d998034c08003b9033780804e09a98c0030aded64000208003f5006080802808185e10010b080b60800d2d00178c801008008e91ec59480621bbf60002808001d3019e90801e06e37c000e08005db006098811e038afc003c,
  0x37980001e122f1c001a080a76f000490804627cbac003808011a701438480ae0a5458005a8184ac039c085cf4045c080033508004a301055d00302a284c000c01a9a400121429d8000a05fe44011009e29400280838767000054803c08006f1023724802408181f100021c80d2080132d00ed3080020804261000a9c801001f6ec003608001850444008084080061f008a1880122473740002404f30001008000c508001a3034e9100b64272c4002e080067f73fe78801e0c0dec003608015d7001140801e08c90cb0000248042080047f01d58080481d50b000da08016a9104314812c021adc0052080004f9d1ac08018080157d025d7080122dc2ac007822ad3c0020080029308002d703c185005802304c0078d902cc00122e9488000217f1040006080011908001af123f290022c8d47400200809581006424804007a3f40060a3b3b4008a,
  0x800abd0620c0800a0a6a7c000c08ba64002a08001a36b43c080380800fa70019f0806619da6403280820335000654814408002873a3434800809135400c4080f961002a84802008008e1007fe48096080010f08001a3014bb9005a14d6ec000c08325750000f4801008068b10014f480360837a9500009080d817472000ce112f7c01c2080008b334c0081de08003c7006204801a08cd8a1000070800c080492b003db880221d5ecc00140d4ec400069bd9800028305250000c08020c3002c58800841a2f8007001d838008a08000c10f648c80440809ca3000374830c08081890032fc82080936e40048093e2c900003c80780d06740026080101f014e2880a208006fb1fa82481c00805c7d008f64802c1a7bb400ee080011504cfe08048024870009803c8e000103b40c0007208596350000848008b385f400340804bcb001bb480385f6eb4001e36d8c8001c,
  0x800fd30037ec802005fd8c00067e2b60000a2525c4007a0a20d4b000008801201a1bc000c056b34000608065ff00daf08028080124117bd40801808003d10baf30800c08427ab000288801402a19000a0353610004208004430968ac802671fa400064068958007e03aa94003209db280040081881b0004f8807ea952c4001a08139b50001b8806c08028f703479080340f16f800020418c4004c2b84ec001abc9b78001e086db8b00010c802408007b52ce46c80a208004270056f082440800f4d0068b8804408000b5016a8080b21edca400420886a5f0000d88060080fef5002aa8813808015b502a94880d4260140003c47e9e80004080019113a040803e08001670497148066080215900c568826e0804ed1000e64804a0800653036b688052262f1400500802c39001324801e080098584fa58803603c68c00dcd9d9ac009016a3ac0002,
  0x80d783006b58806c125b80003e14c33c004008016a90019a4800835162c00b408012790030bc804e04a8d000769504540006cbb668005408023ad05abd0807e04b66c00ec08000c5014a14808208075d9019848806c01ef600036080169702061c80062256a800c0085196700007880960802ecd01a43c815208967c900003882ac081e28700010083f4080035503da88804a080142108b82c80d2080169f000ce08042613b1400b80810823002d5480180802bf302799c8012186618006e0807a9300baf4800a080011b0fa758806e6f403c0076081485500012080240807d030005588042069654001408000b51f6c9c801c08024fb0739d4801a08498000ee05dedc00380ad234005ed4b5d80006043d9400560802345005cc08072082ce8700064c80100584f400300476ac054e2731c003dc0801885003cd8801a082cff50000f48012080028118f9108082,
  0x80033500a22c800cbce42c002a12af9000d0059d30007a0803173001a84804808015830014fc81a80800c6d0011c48048036d4400a4aae61c003601d4080070080074b0035e8805a2dfd5c00300fcc0c00b608005e70060b88054555fd0000412d818003e080ed070008d4805405044400c40801c4b0021fc81940800d3d43d6fc8136080151f00592882060805585010e4c8016080071311b410805608123bf000104807008006adcf7b5480fc08016b527b63480b40801d2100a85480ce08007eb0103d8804809c699100000880a60800359005acc8002080a24700255880a00a0cf8014c0800407030b308048019a800010080049d53e9e08008082b4c3000b50808e41d624003611f2f8000e4f1dec00520800a631034e88084080008b983100800c0804ed7000b28802c313c90008807848000fe0800061080007109e6fd02f4025894043808028db000ea48012349d080058,
  0x845a67000034800a0806037003900803c02cb98001e02253c003608006ad018360818c081c7fb0000a88038080015d08006bb00ca59002a08110690001dc80581e0f3c003e0801d75001e9880420800cb3002e3c8024080031d129694801203290800760805dc100ec04802a08fb49d00001881f401d540005208bc5f100006c812208000430a79a8803a02b47c00621f946000ee08011e7025fa480fc0814ccf001e3c813403fd2402620800a57025320818c0800125285df88012040e3c00080802ce90239748048041bdc00064c4a580018034f48005808060bf0052f8800e020e24004c08007db90423c803206c5c001200815af1000380809a03060c0150270a5c00ce01db70004008037a9060a50856a08008050091d480240800761002814803c032a3c000e0800d13009be08018029650002a080483d0084bc802202836800060800185080025904ad6d00020811ec90016488006,
  0x3f3f5400120490380048080374f0056b88012080cd09000aec800e08127c9001a48806a08020fb063bf4802a081574f0003c0801e08048cd04266c805c0800b99007c94800a0804223003618807408008bd00f1f0801e39fb74005e0859c8008a218acc0096080035f0fa398852a081bded0001ac811a29dd70003a078e7c004808020c501680c808a080052705d768805008028810826488046080009d02ef4481460800c2f02f0c08048022330007c4664e800360213e4003c10000b3054384801890b304009e6ef438009608103ed004e34805a08006a107131880340800c2500912080120800eb100210c8008168074007001da24002c0800a7b2929b4808a080035f016420839a8bec2404dc019d2c001e5c0a980004080c499000630806208009252bf354802808000d3659f648012080159b0022f8800e01bd1c001e0801f9d019120801c08001cf0789d8800e08000616f833c803c,
  0x80076d144550808808000c702df00800e1b4b340036082784d00009880040806191000f9080240d27c800740800ae79ee340802e30d4640050080550700db4c80dc557cc400500800f0d004484801c0800be101662c803e081cf2b0017988012b69b0c0004081a1a900009c806e08014b10e1a70808405c2b80118a67148072c9b4f600072081647500303c8018082ed7500009c80561c7260000408007f700682880980800af3011918800aaa580c00080803d1f04610c802a08025810027b080160800593009e94806e0abfd6b00000880580801a0300c198809e41af1c00060807b8b00fa90801c08000fb1171f88008080fa51001f188052401e2c003208061130005608048730390000605738c013e60951805a6080094f0183dc81c80814b0f00026c801c1b1bfc008c0a61d400d81260940006084598f0000a0800a080033b0048e48054080458f00e45480148f0cec0010,
  0x23130002c050ba8003a3f492c001219ef0000480802fed00375080368dfc6c01a0080170f001acc803c0812211000b2c8046080074f00474080186c8af000140800d01001e888040080009d0800239037a89001e04c97400200800ed52be56c806c0804e8b00361480240800277005a44818c025c4c03de250198030c2022e0001206297400221566d80062253e4c006c7374ec0022081154f002da88030085752d0000788020a3df38002e14f01c001808000650c4efc800687e3a0003c08002c500c0d8802c18e9f00012025a44000408021e5004ddc80300800107117d14804e90b3e8001806f348002c08003cb29eee08160069960028808019ab0879308566401b040084a016140058a9671c002c2d877c005e081b5ef00088880144f69300024080042719aa988006750a6c001c0fa92c001a,
  0x804ed7003c1c80f60801fa50013a8803a086604000808000c708001df05b6e5005a08068bd000be0804008007c90152a0801a099ce5b000014803003560c000a562d28001a41708c0006080060d0c00f880de031a3c033c0800359080046300e4d5019e080d48300389884b6080012582544c802a18555800420603bc005e0800bf502b5d8803c08003290061b080120802c41093c24806c5d7674001e080d7d10005588036243d2c003c25f76400060a5c18000c08560cb0000f0801e0805d400084cd5e4002e08c39df000048804e0aec2400020800607005c18802e080003d201804804408016550046ac804008001df00e5448092080005908000f10359c10090080087104bb6081e60831f4007e080031d2743d88414080186701627080645d3fa80104036f20009a08044ab027e4c801a07fa68006a30f15c007e08000e3080010d034e190032980b0c009a080091d0099f080120802d1d03f204807e,
  0x809185000198800816ab78000c0807ebb0002e0800ada6e8c004a0800fef00ab888084080079d011d50800a08012b31f32cc801e2de2e0000c08001bb011298802ad2257400300800c892fcea4802a0803037039fc08008080954b0066b08070080684d002af0801403f20800640800989217b608012080052f00447c8030080035f0094d48018086d16300006c804e080232900ced08096023fc400da270010004e056dbc0010080074f00222c80120fb79000ba080055139242481380801ab9000c6c80023b90380736080b5df00b40c808c08230d500068c805e19beb80044aac4e000040801b371655b880080801b830bb858801e0821071000f4c806a3c397800060805723020e44800e0802a6b008dd08004be49b8000202ee94007e0805123007be8806c081333d0019d08018080371b03dac0800a0815ae10005048042dba7e800025faf64001608085f9013398800808723a70000288012,
  0x8008e1123e508054035d380028090ea8100001880600800853007d2880082d02d800060249c400220d9ed8001a058f4c000a08029ed0a64d0802448f2880044080443f000520809a07d37c00781c440c008c080009d03d7a4803008b32bb00001485980803925068544807e05a2b801046100f000460b766c000208024d7006b80803a080098500240c8006080078d09cc00809229bbac003408006cd005d54802409c990d00000c80740837409000194806a08004c135a570805a0812f2b0041648096089a63d0000f0804e03687c001a5f4140001c0800e5d005b988002080038f080043f015605005a080138100e2f0804e0800d2d4c955c803408006fd008de4801e81f7b00158080276d0005e080360819025000574801608004fd0f02b880380828fb70005c885700800b231ade1882b80800827002338800608002699ba134800a033e88001e0abe4c005004988c000a0802ba90529f88078,
  0x79befc00065169e000120fc85c00960800b65009cb080a008005b339663080fc080f78700043880de080550d0214148020060a24007e08267e50000a08102067c8400485ae3e4001c080001788d10c800608008bf0ecf588042b04e4c00203f6d9c00160800f6b4aba58803808000a3040df8805a0807eb9002684812c0800db71f6cc4800c0944cc0010080332b02456480020800b29006d6080520815fd300069c803212c148000a080903b002e748002082b337000940816e2179c4003408006d300432c811404b594006e0b48c8002e0805c3302895c80060b42d0001408047390196b8801208002a1036d7c8018461cbc00160863c7100010880960f2334010e080b40d000ea083de080108525ec9c809c08387b300012c80020802ff90114888030093e6800ee080009701d4cc802a090c18002a27c54c00300804601000bf481ac0815295002eac80f6090784900002081c8,
  0x1f4354015073360400460801d1b001788801e4d976c0068080378d029864809cc3101c00220809e270008a080202e3ba0000c080025f08003a100d4d9008a080467b003b74805808225b90001bc80540801b4700219c80d40aeeb403be0802dc7000ee8800842f1a8007008000c502aca8800c08002ef1dccd0804208016d30858cc800c13df4c00242d68dc00562ec72001080800c730043108160080028102391082b4082141f0000e8801c080232f00177080080804a4102c26080ba08043cf0031348004058f14000e0811507004168806408056d5000d80800808028db076610801608000a35f8bb48002bf71c000180818e9b000a908082112a34008608001df02fb00804602f06401560812a4f000fd8811408002590394e0848002a660007a080042701f304801e3c2150001c080064d04129880241fb9f0001a18bca400762032500044080d54900057880a8080040f009b188006,
  0x60b380144625c90000a0819bbf00084c8002080115f0189f880420804e1900035c80220800373557070802404f3f8004a08021c1005534804cca37940026080002b0800125098ab1001e08059bd000b748006277d68004e080041b049b7c807808072110040e480100ebb2401ce080065302904081e2086972700020c80dc7c4664022433d394014208030fd00325880140801c090194508034080026b08003fd013099003c125a30001408886ed00006880240800071052a80800ac141fc002a080e4710055688014080314b0004f080a208b114f00002c803c08005810280ac821086e09c000608002a5031e888078032948007c0816543000360802a3cd044001808042d301baa480b41754640188082763d00015484720800089059f40c048080100f001b30802a0802a7300582c80263e2e70001c08001b1017e9880429322ec00420801a93001ef0801208008ef016c14802a027c1800320f43940030,
  0xc7aa0001208033fd008cdc805406314400263d791800421c924400100b90f40054080162500228c800e0785200058080029500e3d08002912e44001e26e1b00028039720083a50363400a208005cb03af9880980312e8001c082140004e1edbb4000e080b885000448809608031ff0008e4803c08414350002fc800a09a9b0002a0804f75001a1c800e080061108007eb002fe1000c01bf08001e0277cc0040447234003814684c001e085b39d0000a0803a08040b7001fbc802a497a78000e0803eb9000c6480300800ce3216e2c800a0802b69000be880260805c7d02d1cc800a0812b6b000d9880020821d33000214804204b2e0002a0fb464000412639c001e08006ad08d708809e3f033401c0080016f027f2481160804d9b00fe2085382e48b000b00800b1b0091f080340801543001ed88006082a98300009c800603f090002c,
  0x801a69000c308080080d973000df080e8037140019a08045ef0012d4816802155c040608001190c6ed0802c04db18000408001fd080030502ac31000609a5fc0032080055d0282e08028086f41f00003080300800049080006b0c5071003c51799800d40826369000110802e08901a30000b4800e1a955800040800ceb0085508032051d3c004208000df040e68801e084f6b50002a4809c080884300134c805208079ab0017d08008080980009019e7a000580817fdd00021080500829aad000070808e08d5937000024804e0595c8005c08005293a4fe081ea0a67c4000e0a54a0b000010805a01e5ec002e132a2000c608000a3080023304880500120802ae3014370805ad3caac000c0599040438083aabf0001bc827e13daf800120d38dc004c2887d4008c07f8ec003c02fb64000608004a90ef06080042978e80008069598004e0800e9b002314805e0800cc700333080a8,
  0x2259d8053c03df000034080203302848880020801253004b4c8034080003b080008b0985a5003808001994219f4803a080ed110033a8801808004ff1ce1c8801408005f30f4bb0800c9b1b38001c0852e3d0000608026082e4fb00049c8048080b5ed00442480607418ec0028080b01b000da4803e14f57800049ed6f000060800eb907c0ec8002080022d0d0be080a008044fb000360803e6a03dc0072b4dd80001e080425300b56c80160800e09002238804e080d3eb000414802a0800065689d18808cb25d90003408002410b3c58801e08033cb00345c817c80437c003060a5f40324449b7c01e601e500034c28e978001284306c0006224898000c1b9360001e080708d004bb4803614b1b8001e54ae2400080c800b300000480240800ae500220480467091e80068390598000608ab0c001e4158400070312ae0012c08023630091c8803c,
  0x1a3a0033c080021d01a50880d8039d98003809c9d2100000880061f956400580843e67000054809208044ad000c98804e08015490067cc8046731700000203529400180801d95116cbc807202954800420242a400a0080c8db0019bc80180806ca100da7c803e02f1c8000a0800a930075cc80560800373b91ba880180800a7b01d048802804a9880054080d393000c908018080101f00dce087c208028f701952481046ef1640004080158313b7a48038080223900487c80160801fd300519080183987000026080160903e4d4801e14a9e800fc0800ffd3b188080780800599038fb080100800a3102be308036080175d000abc803208003d7005de0801c0801e6d009a688030039dc800320802063000c1c800a08038530008708002037444002408064f100043c801e0800c3100cba88064767f40001a10a47c00220803c17000408802408003c7004980805471bd280056084340500034c845a,
  0x63114004e0800d87053b0880d812eda800cc080f5d10009c080ea0261fc003e0800ec3042a70801208001df130e7c8046299f40003e0d5404008a1d4350003008001330ed0d0805208003374dd9cc801a080042701b4e88028100002fcc84488072080003b0de44480200a5fd400e40801d8703130c821a09382800721589dc001a3dadb0005e0842c8f000114802c08011e717868481302ba6dc014a08024c50ad56880de08122890002dc82a808002b30800481013c8500be0802983084960806c028e4800660d809c00809136dc007e0804cf100034080247d640800063be0fc005425258c0040026b2c00140800a4900703c80183aa324006a03dea8002c08e2265000040805a0802add000814805a16ffd8026208000df01a04c8002025c900036080fa21005f6c8040080a59d0074ac80c60800337b2f18880020ae25c003ac9a8600180,
  0x2f27400120801d3f0015a8802c081bce30007908058080215f02184080120804261000d2c81586a06cc01600800d79014e4480e0139d440016080005903cb408096830f0400540465e4006c085079b0002c48006080ae8f003fd8812e08002f906dcf481ba08005570b52a883c808002690800955006f69000c08000357feb5080460807e4700039c80261029f8000a0800577012714801883aa74004a08016db2b4de080540387c80066080024100b3548094098aa2d00000c801a089b5c70000b08024766898003a080020b049d6480d203c6300074c19078002e11c5bc010808205c000e3a01c000ca08001c100b60480062914e0003c080002b08000712f1229002611d34402aa08007d30798d8802008362b100072880960816cbb00070c80246a4c2400180887b4005271538000c20802197001cdc81b41c5fb401ca094a0000760800bcb010644804a0831c1f000080802e,
  0x2e04c4008c22f534009c080c2b3008be4802e08008c305bb308014091078008204f77c000208002ab0ef1e0803a080089f0a698c802c900c940210353c2c00a808099ad002f4480184706b4005803b2740012080074b3fcd2080360809ebd00678c80068a7b1800180813f610005588024080004f08004070a61d101160ef3d402140800053119ff4820a080024b1d941880e412ed0001b20207940046080409101c1d0801a080cee30027c480180381dc00040801b4f000cb4807a0808015002530800c121b58002a623b7c003006991c0088080050bb21604801437f79c003608d44000063a90c40112324bd000a2c32a2400bc0b233c0238080bd4f000f3c823c31e92c00d82199ac000ca2e5f400180591c40004ccb1e4000e03de100012057b0c002208005270380e880543f7a40002a,
  0x19efb400567388e0001208009fd0725548066080021d39b57080ac0800ef9193e78805a0808e1f0046ec80200801f990016cc8046159f1800860ac6c4003c6e2cac00fa0822e3700036081fa0805b3d00157480c408003fd6adc7c8408080127300473483780a7b5c00201d36a400060d7c480018080010108001070332a900060802c39011564801e0815ad900152080520808e0100111c8014831bd400820800745052710800c04d2c8000639bab400020579b8001c192450005c080006706e668802814e99800141685000034391de800200f62080028080144d082218800e2363cc007c08004550446f4802608000fb5ce65880842aeba0010e08039af021634815a080025f00a2f0804a0800607032b4c8016d373700038080444b007ee0801c0809b51002028810a091b19f00001c804c08001eb080052701a78500300800a670949d4816a08002dd008cc8830407ae800222,
  0x228f0001a08002090670ac803c080a56100094c800a0b0130006c721e18005002b3d800460a4f7c021208eaa6d000038822c08001af4ddb1082480e140000a2080fff10003d4819c08000f101dbec8188022d84001c0802cb7081bf480062907900006c8379c006213066000284af1300032193334000ace70180020080348102d15880241125100018083887f0000e08004080040700b898801402d4900010081b353001d708072086a0870000fc801a4f92f800400806fa3000c18801a2d8b84006c4b7dcc0010080179b010b3c801e215eb001681559400284081181f000658822c02b0e000200808ca7000460802808007b5016710839212a5a4000a08536c5000288807208018ad01d43c80060819b9d0001388038302ac8000c08000e3695660803408008f901ff38800608000b3bb4ff480207787cc001e044a500052,
  0x805c6f0003188008080015d783778802a0826b85000b9c81980418ac022e7bb37800701d8008001401a900002a6293d4002a080013336ae88806a06bae4004ebe5228006008004cd010e488024080024b68eb6080120802b3d0006e4800208003ad206db880121037d400281cf344007831c50c00a2080138702ab708030099c3000380800089080014b05d44100c60350a4001205e0100028080187105c1c0801808029d5054ed08068080f02b000740800a026004003608005bf00e640806008001d3d5e40080180804d27000db080600800e876b1ab081d6127f5405ec080877700107480181d8584009c08003370045e48068055004002408022a3004cac801c0818f0500063c80aa080268f000e8080460fed84006e08010c1002b88803c08734e1000020800c08034910016d8803c075730001c08076b50140888006087cfa500006c800608010c90267c080560800e3b02eaa48022,
  0x25b6802ca080314b00229481fe080018d02c228802e098d54001808006c501f6d48066059a6000260801dd714b8148016048eb8006c680c70000c0809e17000168809817670800466f5c0400260800e1d008890819e082713100005c8082059a300030058d10003c07ce18006208004430058fc801805b3dc00360800ffd2c8dd880100b7678001e1e7c8c01a0512ee40208080a28b000384804a01bf68012a04f08c01ce080152b11e998801e080042508005cf007be500321bbc08005e080052f26cf0480b608002a108003d70085c100480800c25001b10804602a90c002a0800d13008370803607a19c001a080571300c010807e082655500008c800a059e2000f2080141b0051ec81aa8be38800340800281253c80808a0802c93002664803c0b1e3400a41ea05400300803637018394814a1ec878001c0802a65001f8080b496e3b80090,
  0x85eacf0000d4809008001f308f1f4800a08000bf4fb270804a030a24006a0819ecb000288806e021364000c7b3ff4006c0abbb400ae08033eb034b4080be08000b305307c807e080112d004698803e099fd40028080032b292d0480200cd5411000004800a080015d080029506aae900204ef4e8001008005d50041288068080529d031028807834d0d801720c38dc030608097eb0079f883c64796dc00080ba23c003a6ff798005c080048b0a2dd080a808007d300fa0080306831a0007201d7bc002e05d720005a08046cf01d42480560816957000100801215a274002808009fd02148c80140dfed4000c0a8ca40036afee6000040e89c800140801b91002dd080062298440064080b813000264800e0803e4105bac0802808000df080016705a09100141192d8001e1785c400286172bc0020114c44007c085034100036c815808310e10003448066,
  0x1fbeac00720e16a800b030db68016c084dda3000030802a08018fd15a16480240806901014dfc805a08001a5266e2080020fb96c00a60bec50012e08007c9063c04809408003cb003ef4800208001d300abb880281eb74800200499d80028d3fb48002008041ab035a888010c95658006808004e1a671e880100800a6f498f18808a041b44005a1072b001f40801c0900afa880fc0802861008570846c906a68000c080010d0222c08030080035f034b60801a080531500b49480340802dc5000924802c0d392400b40815c0d000d6c803c54c2cc01300d716c00200800529015fa4800a373098003010d38800564ae01c00c601a9c00034cdcd580024cb133000023f0094001233ccc8001c085e84100009080ea0800a9f01d304824c7438440066080201b05e9c8801a13aa34007e0816c37000268803a08006070072e48368,
  0x800c4122e2b4801e08010a3490cf0814219089c001abc3b28007208014450203ec8294080024106f22c80a221c9b8000a0ed6cc001a01ca2000280800049065130800818f340016008005b3021c00802a080d96d00117c8006080260500ada0805a0833ceb0001ec8038a958540094080b0e900018c805077db14007608011a1405a38815c7329f00056080154900a664815408009ef271f2c8030080063d0128c480c803afdc004e2ca5b0003c0b2e0800fc080238300cdc08010080373f000ae080de08284e1000ce4833c325644018c080421f00881480180faeb400323033400006082c921000374802e0800089a72a88800808001f7013a488016058aac0020080040940fae480b401b5d400d206cbf0000608005c93001348006089eac1000088802408059b300145080160800851004b24805001a45c026a08b17eb0000508276080002f0516bc804808001af18397480c4,
  0x8002d70f5dfc806c08000fb605ed480cc08032f908748c822219ccf800c008043b500dea883a22dea24003202594000660a9b4c00421b9530002406f2380028081285d001938804a080b2c300031c80241040cc00641ee91c005408028750010d48014077aa40040080560f0015248030039594002608007570047f8805a081a6ab0001e4804008001a305199c8134075bfc00040496a400380ca42c004e15fcb80186080028308003f5008fed00347b3dec002a08020c5047c4080261cc58c004e3d3b9801b43d59900038080068500eb0080a808051f700463080d65684f4019a081735f00175080347999080054112d4000180804fcf014b50803e06ad5c004e080028d964d38804c08383ef000120809c08003f517da0880300ab3480024080010100e4008386080563f001f0480220800a755608508092080031d00ee0c80540d4be4009c,
  0xe5380005c092a5800120801d7b062944800410000b5082a94804a0812f970010a880240e734000247947f800c60800dff1d3a0480180a0664001e08ae107000080807ea6dd14023208000b508002391b04e1002c24f688001ebc9f840028a87a1c0072b09f58009224d2c4006c082f4a7000a1c80de0801c73001ee0802422dc3803fc080285b02d6e0809603c71c007670498800600829999000108804a08056ad001a5c8034155ff4001e0800301008d9080300789f0005408025f90389b880240800061033000802a0600540080080fe9b000d0481545c112c00d806608400fe0adbb8b00000880160911f4000c080267b000774800602c208005c080153d008c50801e0802b3f0a0474805408854510000d4809608002cf30c3408054082b97f000148809614cbb4000c15aa2c0016080009703d938804208087c70036cc80480800be100b874803c,
  0x54ac803560800eb702b29480280a3be4001a09293800221a24340008052d14001812b9ec001c08021d7001bcc8030080079d69e39480184ef32400681f1b1c005289bea8000c21891000480805c87000840807e1265c40050085cca7000154807c02073c00188063dc002a08009850038b88008080d6c3002338800a08000e500f8f4808c08596110002b4804208023530009e88004107e20000e679b94004c1cd934001a06ffc8002e080004f0800347143215002608011a12659108048088761f000140849c080082706b148836008e7b80024080002908000ad05dc01008008089230013008010080151104ba2080124488fc001a08083e9000c38801e080028d06c61c80360809c2b00da6080be05ceec00bc1fec440040354504000e08003c7011cf08018080063d3204e080160c654c0012127bf0003808151610008e080340801279291468803c,
  0x1dc0c00082080085f8cee5480120800da300f348802c08089c30043c08040081e4c1000fc080180802113000ed080140d94c8001208006d34094e480de083e249000178800c08be5007081f9160003a51726c00080db934000424759c007808008e90644f480260800493005908808808012af018048800608e100100006c801e0800313041040800824cd300070188d30001a080138709610481f801e91c001c08237c500027c801e0802cad00283880740800e4b00cd10801031e5100102023274000808154b5002fe4800c068c8c001608016bd0f2ce8803c08006cd0070e0803608026f506495c800c080021dbeec54803e094ac95000020806c080010d080013701c0e900040805bd5002b8080b402365800d208001a500a9a481ca724e20029a075f74007c08019a30644048032089a100024080040f01db4880101b9a08004e080358f00900c80300af1040032080f5fb0001188058,
  0x573484002a08157800d60474cc02b26591d8000608744bb000084800617a0c0003e02b20400060801ab90b31e880600f26380006080013d75f90480360806809003a008042080d7a10002bc81ae278ee001100803307000800803a0800373051b1c80180800af1047d6c807407fb5c0018823814001208004a96c45a080600803e1d04c160800a08006b9028944803e080010108003ad06c4310040b71770011605524c002a0828c87000a70802e0800f47001554804a134120002408002590096c88064080002b08001510cb071008a2aba2400020837b9b000118806c0800a8500f4a0807e7bdafc0018083c23900007c807c080721900cce481342b5dcc01c0144fe402400336cc0060075b34008a0800595004c808140080003b083b0080345fe8a8002c0802f0509d7c0806a01aacc00c20801dd7026c3880281e97f8006e08009710071a4810c0800b23004af48032,
  0x80014b20b05080ae315084000e080c7d500108882a0080355100e7288082080327b04d94c805aaaf7000012080090700398480200903b8f00001c8006027bf0005208004d52a6ec481d60cd54001180801a4d0251d0801a8b5f04000408002395a8b1480020927e1d000010800408002c570e1c880f208558eb0002e4802208000b39e47e08044040fb800c6080ebdf00017c8534080024100922481ba08016070c0e70800e08173f30004dc8022047fd00006080005908001df05cc95002abdbaf0005a0800cb916f5e48026080015b01661080100808e790018f080360821ca10001bc801a387df0001244a83c003a085f567000168804e5559cc001408c78fb0000748024022d8c0072040b080052080308500585c819276cda000b008000b502db80814e294624004e08004690920b88036080130d363324821028f14c001a0a3b680052080071f047874800808013f304446480845026ac0048,
  0x6820d800e80c0408009c0802903001590803674d23400c601a6e8001a0806d5d00a24c801002190c001a0801f9d0118f08034302448004e3cb5a40026080492b002c0080840804d0503ac2880180801aab0965a88006081851b000424802203ba7800b058e698001c0df620003e53cadc00b80800b2d02a1148158080077300280c82ee13d9c800840235a00084034b580046089cccd00006c8044081155500080c803c080059900a7e480040806db700051c801a022d30003408019ed07b82880600801391001fc8807e08002a5047e7481460800071098da081ec0806929004b88801cc41850000c0838179000498801e01ebac001a02aa4800a0062418003603ff3c000608002f503ef708020426fd00030029c9000523a695c010851762c00e0080075514866481ba08024cb01402880081c6558004808004ff02a4b8807c,
  0x80095502aa20800e510a6c0016080115f0115f8800c080003d0a6800801e0801d09054fe4806208044510145008022080068364bec4803805468c00164c656000380800f530260308040080006d4c16d0811a080b70d0001ec8036083b09f000150800202b354000c0827cf70000c480a60222d8005c080ad5f0014f080ae08009ef330044805402970403ee03699001e0057b1000300805c29015cf0806e0801b31002c0c806008ad03b00004c80540800b2900383c80c008024f700082c8004090aa4001a295a30004217c564002205a2e8002c080cf3b0003d0800c0436e800160816b0d000174804e084b70001e0c8d0c000e080281f009b688006081673f0001f4803c3ede9c00160820add0005b88006aa20ec00420808df50022f88500a45d780042080026b12f5848034080029504ee64804e08062830011d08192081e44f00024c803e5bca300024080006704d0a88048,
  0x53f4cc0020020e34006c44e2440114083555500072483c40460a403200c165cd00000480120eb07800120f7124004208696d9000040801008046b10005a0800c080002f13ca888020085504f0002d88004021b40002c0841c470002188016080e621000594807259ec3800563a61cc0036090bc0000401ac28006068c7a800aa084cf4011e08a06a5000018818c08001b70384f080a408019db0035c8805a08909c00b43801040042022f88002aa3c63c00061cf1780034085b60006c08082090166c8805046bb48001802b288009c0878971000040801e66156400ca080004908002811a77510068d3fbe003600beb2000520461040014037744001608003d709f3188030080050b01dad880ae0801ee301b96c80740801bd705a9c4801c08007d300c5dc80184ab6ec00aa071c4801fc4e9b700018,
  0x800829001bf480940801517000cfc808c08574cf00023c800609d994b00000881180800ad906208880ce44044c012c094783500002c805472f37c01cc080031d042ccc800e076f28016e080010117f9d4808472aed4002a081a43d0002f080c6ba7dcc001c1992fc003207df98000c080018d080019901c25100281f8ba00018080037707da30801e0da6dc00d2150690006c9d1568003c080288100498080600800ffd002040804851f450008a0801d870164dc800c07aea400787025c400260b22f8000633a93400c41c508401620585f0028a4d30440454370164002a0b4420000608000a3105414801408329a500058c801e08005b3c9ef50800a3e60340044143dec002a080028d027b008004b393580012083655d00042c80d8273084003608012230067f88030080149904d2388002080094f0ad194801e7889c80082,
  0x3ff18003e08000df06e9ec802208007bb02c688802c098cc0000406685800480801c8b134f58808a0800fd307464c805a080025949fda08012080094356096480d2053e080066034f5c00080800be19e6114803c0817317000884803608000e5080025104bb39004c04efc0014a0808c890001a4818e0804e17004eb0817e080402b01a0f480a2080030511e7d083a8205380002008003b319c1c08018080023300661080420979c03000014802208023090052c880080804b2500eaf8804e08049b5037b7c805860fbac003e3dc7f0005412a148007c19f5300090080095f0023108002080050900c604803c933b0c00820809247004ad081a010103000f408002e310fdb883c0123d980018023298000c08004ff785dc080360800f6702492480720800191046950802c841768004c084c00009208093950003dc801e0800617010de080040803a67025ab880144eb2d00018051dc00066,
  0x804ac30205b8806a039c6c000806a5bc02dc902c14024019df84001c2fd84c001e080061f14f268809808000c1014bb8809608005ad0026d4803408002a108002c5030d5d009c081f523000144801a08032d1008a58803c0833d03000700805e2e44b4009237cd6000580800199073590802a080001f080029309df15001a08000b56e3408801c0815745002cd08006aaea04003001eccc0042080bdd10041408002a6106c00acdb9384005a0e78700056080048b0084f480642f89d4024808039010058f4804e080007f02aa30807c0800599004758804e08000ef7008548038377e8400824da3d80054080004f261d20801206f39c00b60802c090024708076085111500003c83e608000c5080046302b37901b0042d8800401ed578000810bbc800ba08012af00d6cc801803139c004c1814040054871ddc00200e2a7400102a248400840800a21018c3c8042,
  0x2bbd9000160832bfd0000b4803c01fcd400140377bc001e1bf5f8005202985c00c80d03840094080059320f904800c02a26400483330540042080003504fb008030257460001808002f9084630801a080021d78b80c804063cd8c008c0804bdd0111148078080bd5f00640480ca08000c528b060809c46cb48039810000112a7718801e0f7d140022080059f00e2c8808006e798006408012af002370807e08000d3080028d027edd056a0d3260001408005111976d8805808005f304d5c88032080a24d0006648006080b61b00134880640800b110189f08014081248b001b68801608099bf005c1c802acf9588000202339c0030120d64004608016a91452d8800c0800a97023e2080140800d3f223bf880900800b8d559a98815a03702c01aa0e9250003c080015b080044501501900081099a80006080d6a50023e480780914ea100001c807c431f4c00020800119029270806c,
  0x84281b0000c08050080c7310001a0805ea7a63c0024080ea4d005c0480ce080243d005380800439f7080050023c48000c08000977b0d40800a0800dfd77e32c803c08000e50399cc803204cc70004808024850016c0803a08020470427d4805016be440016080001f606c0080140a0740300000880700800b15004728800608039eb003f0c815e0801241043b70822008009d9037a70821c02335801d43cd950011408000d308001af01bb2900384e5168004608006550025a4806008580bd00003c80aa08000e9012a4880ac080004908002a508e381002008010af0261408054080262706ec68806a08001f78b4904800e08136800360c8674001008077e90009848194082a91f00010c80120807f61000370803c0803f410140c880906f6188002201a8a4001a81dcc0006c08039830008388046156b9403f81002dc01ec08098fb00148c8016080080f2704c880a8080043fa6ff6880020f9154002e0800f6b04eac88014,
  0x22791c008c08048e500c7dc8094080077300365480068672a00036080952d000a748080027efc000c0800b7b01bb448076137a9000087a87600078080a4c30017b0808e08218e300021c8212031ab000641362a8004a08000fb032f84803008015bb0079ac802e3ba07801087451e802cc1ae7f002620800907001d348038080013300d21c80046438e4000c0800bdd07731c807203bfe8001e08038a70009cc800e030c20009072c8c0001208005bf164cd4801e0f92e0001608008330096848092383b90000a080015d038544805408007f700d0bc802a08080e700ee8080720804627000a2c801440837c000a082da0002408004e101834880680367d803c608093b50003f4845004d32c001042654c0018041d6c0048080017f08002a502ac25000e080259f002ae080040615d8002408016e500225080ae32e89c00240800db700507c8036,
  0x45a98001401cc700130080025f4412d081a0080285d0385d0801e08469a90003748006080194901fbf882d008000ad025d7882c81df6e80030080189b21d1588062082c6ed0003bc8060224ca40022712950000e3550c4003c2cc58400060800035080020b180df100521aa7d40018aa4e4c00ae080025108002d7028a4100200812db7004100806408045ef002d78802a080485b00150c801e306a9800480a40b80024d397d0005c100b38000c0861813000200819e0800d791047c4814a0de2f00196080064d0434c481d6085770f0001588316082cc6500006c807e0197d0000c01cba8005c081589f0004a0800a03cffc001808049e100144c8002092ab800700800fa10195d8800c59c8200032102914009c0c45f40082080006b08000b3035e81002a081b9f700009c8002080632f026008801c04c290002622a7f40028080016709b7e48048080f06b000594800c,
  0x94a8804100b700801d205463c00027f2d10002808000a303720080660803c8900af2c806c080611300915c802a080e97b0001f8802612649c000602f15000480f7ee0027008043c704f1c0804008000c108000e516e241001827ae30000c080024b0800527006709002c051920000c080238300f848800a44505c0014080013d05da0c8046340bc000c81af090004e02dee400060402f8002e1498440012080018500a4b8808c08d1f2300007084a21139f4000e1784b000160805d05012a5c800e080050901caa8801e3b846c005e0801b2500a71080244eac08006269791c006a0ba510002a047ff4024608021f50015f08102080025105823c8036083489d0004e0802c980b88007c080844f000390801208004091fa7fc8008080a2d1002e0c804208037070010a88010084032500052880440350b000048c8d8800807b79d800b8,
  0x8021730034508092088f3c004040301400324014b8000c46b4d0003c1f24e80036080044508b1e48010059f64026a2db508002608059e30048bc802a0807151014468803c796420001e0c2e8db0000048006080f58d0002c8801e155aac00060800b8d0026308058080224f00a860814a0800d790037ec806c0800577006dec84380801511011ea4804e1b53880072c6a44c00080800469016db4804e1d8ad8002e1b2c1c006817dcdc008402bc3c0012080007108000fb15b8c1005a08003370d2af4800684dc00000a080561700897c8056073b40001208057d3006ab481e4a7c1fc00380531ac00ba1c4d1000240638a8002808006fd0252d88054080205f000f908006100001d08000651d2eb5002008009ef01d84c800c0b2244001e101770004e0b9e04001c08012df027aec806208002ab01acf8803c08024b502038080220249840192,
  0x8043f90003f0812c0802f450330488050084807d0003c8806a9b7f6c007a080586d0016f080a6080046901c074812208014d517bc0080f01388e003ba0805363020c54801c08031c7009e34800e08001bb030998804005ae2800fe08021b302e4cc825e08003d7005360807008001c90684c0801e08ceec006c08001fd21ba84807208009d90066d8800c043f50006e061aa4006408157e50003e4802601aec0000c08053150205d8800603a96c00580816cf30001ec80421aff58008a0897a290000fc80482b200c00120803a6300132080240806485015c788038441e18002e080009508005a70233ad001e399db00084cbebd8000608006170244ec80381a8c6400460354c00026080072701d9b480700809f43000c248012083f3c1000570805a080008b08002770cb1e500320a6e5f50000088010020e3800d80ce50802220812f4028802d48c0086062c4800d80c14680004,
  0x806e1500771c800608020ff005910802608000a3080029501c5ed000a0378300090081352f000630808a0800c410128f48224081124f0003c48096035e7800aca3f89000f2a32c5c00b2364908005c08779e7000170805a833bcc000a080636700ec88806030ac98001e0ab804000667f9200042080065507533c8012080299b004de880323e045c00400805683001bcc803254fc7000e222206c005c0812811002bac82d008000d3080013706449d009611eb0804d8080385f002b9880500809ef90003e88018a2f898002808006b981a6988038147d28001c236010000208176e30005148058080511700291c80360800053096090803e080090500653c8018b37c64002a2241100058080076dce6d60800608001a501a2a4801438abb40010022efc0084689c4c0006080015108002c503ac09000c080438b000960804a2188ac007c0800329077514803836f0d4000a,
  0x5eb7a8009008091d90008d880120809355005cd4814a0800d69347b308208084fcd500030080261349e4009a049680001208007130a6bcc802008020ed001e44800423dabc002a08020e70012c0805008000e50d67e08052053d3c00062168700048080ff4d0018608078080059f00f0f080302083500066043d6400de145b4800260ad14c014a080074f8d5f6882ac0800737064a9080601c4210000401eeb800140800f47001ee0800a030fcc009e08002e7080049d005a110034b64ac80014080002f075e0084ea09cbee900000c8012b80b78000e080232701012480100af1f4000c08009f500e6ac803001e6cc002a089700002008769c700004080420815dfd0006a480407cec0c0026080152b005830801e080074b01b2b48048080007f49be3c800a091830001203b1fc0044080061f00a85c82580802e3300283c82c408b6aa70000348036080178d114ec08052,
  0x8045530004308012080375d0011e480461728c0000e080377f009cec800608539c50000c8803a176d9c006041127c013e08002c50b5cc882d0495cd8000801e398000c0800aab0041608096032984007808005c900efa480287e37ec002408156fb0011ac827c081ff3900018c8234080245f0026dc80380d066c004206c548002208001fd09e5a4805047583400180681c4003c4d794c000a0801645000a98803215658c000ad67880001e45a92c00020812235000140800c084818000c08005ad027d7080040ed048000e0820d59001624800c0804ac500d504801e08011470019d8805ed129bc006008050770009fc803c08000d3028f5c80f008042f101577481a008174bb00166c80482aa394002a8f2520006c3040d80030079fb80018081c50b00081880d8081e8b90001b8801c08004a9174e1080a20802fb309810c8020ad236401f2,
  0x8002f90476b8803c0807c670086a08024132468001415949000b40851ca100018880b492ea60008a0802f45000d9c810208145ed0001b8800408041f30045008006080004f04f7f480aa1a0fe0025801b710042c6239a8001e02f53c001e080092f01f820807c099c1b7000018800608014bd00129c80183a8384004208002870aa778803c043890002408067510005e8806c0800251102b70803008004457246b0803c08c028000c43b7e0002a0802f8300072c80240800be90026ac809ea2e498000c08009490145f0800a0803b9b00d944805060214c002a664d9801848215e001b208001250360348042cc5ee803cc01d2a000100b4fc00024080b047003d088006092f7c01ca0a00423000008805e0806da5008fdc802a1accb8001e0800517009a8c801a01c7c8000c080153d0325c08034088c9f30000d880785e3db800ae0c0654000e,
  0x8194f50008fc801c080112701a4cc80180800b99003e7c80ba5798a000600800a1308af60819ac7fc4c015c07345c001c08362ff0000b48026514df00024080016f1e299880943e9c4001280802a4f05f710805208019450350348230a7b7b4012c03e56c00a005238c00cc271c8c003208583c100003880124da66400420988d00022b7eb2c000c08187210000cc8072080013912b310801408059890042f880643f3480001a0e5afc0010080235100fe4c805408022e511514c806c08009250e9c1c804e0ffa50003e40f3fc000615977800f6ada4b404f60800bdd308730835609632c0054082069b00034c80242ab0a4002803afbc004a0803001005bd0802e0800ad905451c80187a1b64004e04b34800080d6118004c080025fa10e2080d208010a303df748012080051b0161b8803c08029ed002be080084026d0001c,
  0x9461c00ee0806ae10008a081d620b31c001208006bb003a70801e107ffc001c080026505e6d4803208067c1002908806401fbf00056080002b60c07c812a0801933222cf0804408012df0e8238801e08028df0089e4808208001bb13b70880aa084583300044c80aecd1fc800880813b3d00034880180803b7104987880240800049080018507a851006e08f3a4b0000148078080095f08e814820808051df00a17c802a01f38000602226c000320800949005c8481c80803341000ae4827a0587e80018024e58001a68131c001683d678000c1fcef0006e20fa8c003a0804453000960805008026050017c0801c0589680002080480103198480340a5a2bd00000c803808011d70032ec82760202400024080042d0217a881e40801bef025590800c7b9eb8004e832044000603cb70002613399c0094080003508006f104a575020a080015d08002bd00d6c900da080411100dad480300800fa1001154800c,
  0x8ade84001e080127107e600804409ed0800a25feb7c00f60515680030142808006a0800565023274800603eb98000c0774f000960b12f400480801feb0030e480362cfb08002a08001d367247480f0999c2400c208068570030b08166080122901527c80960b6a180318075a38002616371400ac09869400aa080adf3000d30804008053ab000f308060080023903f9f080260b479c00d201c540006c08010e7004588800a0801d4b1b6bc480b608002a101dd9880061ab84c00220800d0101fc388098132e380028a672f8001208055a900035480080b15e400300726f400a2080035517a3408078080010f4599d0803008094b500f6b0806a080106900e82c81b208f4980424ca78b0001e052f8c00780edf84000e48a3a8005813fd58001e0801871016f448008080bd670003148052d171f80086,
  0x802fdb000db08018080001d080007f0e040100060221c4001410235c007e08006f17bff7080400800761030870800e08002ab08002c50060ad009c0d685c0058262374001208046790009d8808a1a1b64000c05cf940012080089b37f5488294080008308001610934510024086dded000048801208004c101c1dc80021d624000240813951001d38801806bee800060603c4000cc1075c004608009a33d585880507fc2980052080d4e70001bc800e06ada800160da7b40048080a74500621c806c032ba4033207e94000b8080a4630001b081ac08017330fca588372068d74000605a4580016093db1900003c804a08005e7094dd880780801fbb0076188022080548f000dec80180b4b94009c08001b708006410143dd006e080071f00305080060808eff000ca480960801cf90015388058a60ff8000c08079070075f080240a6ab800e40800551539c40800e085bb79000214801008020ed009ef48024,
  0x8016ed00100c804e0c47f800122f6f840094b59d6400240811659000f24800e091298001608015c5005c94805c081b0b30000ec804604ba6800f2645ea40136028818007e08036d1002d3c802c75c554002808002dd06faec8060560f7c00260817a3b001eb88084084abd50000a0821c060068031e080dda100013c822c08de69b00002480260807dbd00a2b88012174454001601edf800122f7eac001e0803469000ca880784f58580030098f88002a08a444000c0800cf7449d8480260800bb9218770804808002e300608080a245d00c0112080222b10468880920802d490014d48024080079d00e63c80520800287043758800808181db0000c8800c08138ef0001608096058dfc000c0f31840010080156516803c805a02f7d800260502ac0052027fd8003ed5322c047208000d30800119010d8901ca5c6c240126080417b0039388034,
  0x23845c006a0891c0003232a85c007094ed44003e080ac93000580806c604f180070106218006c125d3000d2025d4c002403b8d400380312c400d206ab70001c08263e100013882060800c610075bc804008014330f6b7c81d0029e24004c08008c30019bc8014044dec015c01ab9c0120080a0fd004b8c80de065d9800c4082218d000570805c080020b008818802a08068e100102480120800125080065b01b9e100300bbc00001609bf6400261c4f38002e8ee114005a1d3da800180805e0700055880960802359003b9480480800d690c3bf4803008009ef00c74480200d3a2c003a0800a8b01d83880680b2a08003007feb80256d7b44c030e0800dc70633808022196adc005a080001d1683a8804a0802867044434803408004ff12636c82be080003b088a708038412a600042080199700bf8480360800851009c508006,
  0x8000c103ff24801a080008b08000a704a0390004675c900092080022300bc84801e0424f000360802903003f2c81aa0806811000370816601ec3c00b40800529003684800e14d08000420800a5703ea7c80060803bff0026b08006080100f00696480520921c0000864019000c63dcdb4003c0966d4003c11525c001808018f5001814800a49f530000c17ee48009e3250fc0052080271900079880740808509006130808e08007cd2182bc80300806dc10087b4818e3fa108000c08001d300d660801806f9d0000a08011a100147c801a57b54800300e0fc8009606cd4c00be08003e5003c6080380800409348070807202008c0658080025f07c9748024093b4c00423f711000302dbaf0003e38b444000a08008f5006ba0803008037a9007a40806c041f2800da080062f2b95dc80061a6308003a065db400aa180000d76bc208066,
  0x41c8400848ffe6c015c01bb8c0070080d315000f3c813e4a52a8053c3298f000a051069000180f2b80003226711c001c0a8534000808005ad00315480180287a4006a08289ff000090800c25681800a411263000121a23c4009408008f936a4ac807a2e0c90001c0800dfd09d788806c0646200074262da801da080018502a4ac807e08042430409b880ea15cca4006461b39c005c2642ec007008022ed009654801208003014eac50806cd06068002c219e0001205030c00094080051713dbf8807a067f340034080a0f100a98c81d4080052706cd2c821c57a5e4004e08000650800655027b4100740803979013328801808007cd0c2ac88006080205f01aad4800a08019cf0010f88086ccd5a40006080060d061810801008009ad08ccd0808435bae8002601d3440052030018036607af6401b0,
  0x62f1c000608016f9001d588002080900700076c805a01c8e002ee080038b46786481da08004a31160b08010386df0001e080035543245c80180802c770689f4806c08007551b471c801a0801ca5002398805a0800527268c9c802807c8b4005a080088343b300800e128f0c00702bad24004208003290124808080c91b8001244698a800440803edb04aad080640ab25801ee511054015a080018d054e88823a059f94001a08627000c60313cc004809beec700001c801208012b9084790801605a54c00240997140026a7f770015a0801ec103351c81020894da5000018816a08100510001948168082887d0006dc801008008bdccc054801e391f9800181e4338001e03927c010a08005c9004fd8800c0812d6f0036a0801c0801d5d1268588012080011508007c9015a1500200800da3063efc803408027c1003e34800c707b44005a080041b558ff08024080df730024188062,
  0x8046010334f8802001e908007c08336c7000330802001d510005a17e1d4004e5daf40014e026b44027e52c9e801660668c4010a8b0fe800a608005bf1bcf9c8018080319f000ad480680800c3101801480220809f2f00e0e880080804c0d0003988012080089f0020cc8016d03f680062080074f011ad48022080064700d8f0803eafe3c40028080059f0252e4803808a45f700008c803a062fa0000c01c18800980802849001d78805a45d4fc001c69a80c00de5404b000a80f9f6001e8080006d080009702801101f80893d990000e083820800b291091f48008d8ec74001e080074b05fbf0800c18fb78007203f56c00100802eeb0004ec80020318b000c60d3234003a0805383031590803e0800101080011b1525fd007c18ba9c004a08002f504419880220801529179784807e08030fd001938801402944000ca0519b4000c08003e541ba1c8078,
  0x1c4ac0008776edc0028089894d0000cc800c09e574004202fe6800540802bcd00084080c833067002d4080004f253bd8800608528c700036c801208008ef20dc1880321424ec003a0800d1300528080020801fa50009dc80b4059f1400e4a136b400220306480044080134f001480803a09888c018603cf000180100001d1fc800809e02a26c0016046ff800142705300012197764002e08014cb1e5b50801e08000b5128fc480388f821c00600ac3b40022080029547f3408030086f3250000608080080049d28366080d6086e32100015c8026087cfd9000038806003bd280070125fe800b4080016742f360813a080a7d700069483a0080e33b00026481d6081007300038080de3673dc0082498b4000362e37dc0072059e50001201e30c003c08002dd005f648008a793b4002a0814be1002ad0800a08001df0b1e7c802a,
  0xd9fd4c00120800aab0e6be08044080723b002f688010023868010e86a084006851b77c027a0b99280426080348b01f1ac80c203ad08000c0812c2500023080181423400018b596d0000a0800bf501d3c4801a08004ff004ef8805a793ffc0082080335f000810801408000fb08008330114090004bf61600018634ad0000808a02000049abfd8001a80096c001e08f368003408079730017408074023f1800840800a7b0214d0800a0800d01093c9c8048080078d016d7c801e080098579ef90806e0801bd7072d5480480800f670149bc804208011a700b180875c08047dd0007e881aa0800a3d07321c805419dcd4004e0ce2d0001c08000e508001cd19a3e900020800e4b0046e480a0265e540026059588003a08003d1010e9c801e034068000c08071150005a080200800655004d20801c08000b50a6f6880a22a819c008c20ec54002e0b70900006,
  0x80a985009c388010081ddd30002b8801a04057c00b805b14c002a080521f001d1080141fa7e800dc080006708002a5055b91061808016af2eaf4081a401b64800080800095080059f027ef9002a080078d05f30c80120800a9704f3908006188eb4003a076b900014024cb80030080015b00c8c880403ec5f80030080e7f1001878803e08383890002ec80280837e5900063c807409271d5000014801e080085300be7880767848fc01100801e25000b54800a080151f0830b8803e0250dc003408048470004bc80da0801843131120816008013d524f660833814963000460800be106d17c804808008f5002ea4815815bf24027603d6780042080ce2100413c801c0806ff5005124809c6c4fd4000e4cf148000a2f87dc002c08af94002e0316e0000c0831e0d000528806e08114610000dc801e08009f5a09d30805a080835d0016e480be080098f4a9340806c29b4880042080438b02a81c8030,
  0x8010fd00128480360800cbb00d39881bc0800dfd06429082b407abe800be0800089068484821204337802760d690c002801b42c004e080092f02d1b0804275faec00260809aeb000400804608000a7022b6c80324c87d0000a080010d029e5c803eb699800028181ad0001e08001a355f7c48078601884002c08212270001c480660b1b20000a0eedf4002c1929c4005a019ac000120804ab100112c803a08003ad00a848807802b278019e080146b02c49c80380807d090042f480720d2fb8002e080010706ad4c8086080009d08001c1028ac100641c01e8002408009c7b47e90841c080235312bff8820e08b0bd300008480542e1f3400500cf98c008205f07000c00918277000030803808043eb043b208046080060d259af4808c37fb7c00523709c80008091584d000028801208709d900007c80b4049934002e08343570001208050080089b46c240806c,
  0x80be6f0028a8802e08a23d900009c80081296bc000a080553d01b0788050080222b0483b8801008031ff008088802a06273c007208cd90000e08001bb0148e4800c084f0b7000064801275558800180806b93011b2880d2089d99900004c803009c9140034087e2ef00005480121a0ce8003008025f9003618803c28a580001e05943c00ec080191500127c84b61f2700020a020a7400b208005571a52488048154c68001e0826b750003cc804e0800029080019909966100180800827aa9670807e0d023c007a6c82000042878bdc00240800a39002024807e080183701ba58801e7914f400300801127001ad4800a08000e941bed8805a8c85b4000c0848eb7000474805008003c73b194c802a0454d8001e4396c400a60802b6d004440802a03b2a4001e080366d050eb0800c0805209018fa8807e0800287017cf4800e0e9680002e025e24002c25e59c001c,
  0x800f4f00cae081d00dbf4000520800b5d009aec803e08002bd08002d7036c210028ca3590000c080099b002178803004b8b800140801d95001ed080a8081ab9f000be0801e0800ab500238c801e0802ce10011a880a230d72c001008001c15aa32c8048080071f02745c80b608013573a9858815408d53f7000060800203adbc00042241e4002c0802c77007b74807621fcf0028a0804783007184808208008052df348c09e08008710025b4801608004a907adf08242279c0401b039d58c0058023a8400060800b470045f08080081f8a9000130801c4c5f180078088a64300007880a80803eff00c88880243e001000900a3950000e02f20c000608009a9002c1880101951f80008243958006a2fc19c00ae0800949006cd8802a08179db000714800e09c6680070080ae4d002c8880266043e400701a5824018808072b3000814813e080187f0b4500811808002bd1d4b1084f4,
  0x8000d30363e0806009816df000020807c08001b706c52880565ebe0c02340aae6c00a202dcd000760803623038c0481aa2a4c5000140806fcd001da8804607e294001e041d6000380800281067d908082cdb93c0068182684005408001e708004eb010bd500180801997068054801202242000580a9890000c083928015c01f3e002780b7a7002d46e3b68001408110830045e08006ae662c00820811e3d0000f0812208012c101778c81261541c000101e186000140800b2d079b58800a0800175124134802c0861c390000a480f630bf6000165e7fc400060812ed10000d8800208001672d2404802808014e30014dc804403f31c003c1fd92400a008009d9020c9480ec0800af108e934808808000430800067055d3500180801c5500213c80f00a7ad2700000c800e099dc003b808008e102cf1080147e8d5800942aea0000680801139004bd080e8,
  0x8006bb0b14bc804e0804eb502c11880020801073005c5480940887e99000054802002f5fc0346080961f008eb0833e0801af30147f480a00caf1400740bd618f0000048082080291100532880500800af300312880186d9fd8000608010870010fc800601ed40005803639000380866b3f0000e08004069d68004204b33c000203791000040800ad94e06a88032097ca4f00001c8018080be27004a1480340800713007ddc8050021e44004608029e9047220808a08002e70b862c8068080da9f00054480468686500008080066523f96080580813b0b0001b080360801b6502f61c81700802a5f00062c8078080336b00a384815442fc84009803b33c01c008007cd006c0c801e080002bcab2a0801e4f0e84004e1320480018080a7e300aff880140819d0002a02cdc4004ec5dbc000dc0802987018be88326088c4df00001c80044279a4006e04a48800240998300078,
  0x23c0c000100f0ae0002a08003cb0332ac806c05d294009c0802e0700069c806e1f9d6000e203c5dc01b0080c691001e5480c65ba1300404019e5800060804efb000ac48006080017f031330800408a3d1b000018800e1f417400540806e8100196c8016b1b928001816e168000e24275c004810031c0004080de83006624802c0bdf6400de08d085f000020801c0800083080018d0375a9003c080026b0463b080120810cd300288c807208001f30832c8804e6e4a4400b008009fd02e8f481ea0800283083c8880740ea910005408062ad0002788046a6644c04d0080503f00044c807c0e979c000e0800241b0fc78800c0800529633fd0803008122ad000bb080600805a3b000970807608130d900066c800214c960001c2ce668008008027af003368813025df8800180800257b18fb880320807c31001f64802208000fb08001a5014c7100260802c2f0034e4803c03c1cc0004,
  0x808c81000d78865a0818749000184800604e3b80094385350002a081234700021c802a2feed800780800a3127a578801a08004bd1d96e480b8080637700606c808a080151100dd40802a08032a7000b3480206e6a1c0012147c28000a0804a87025974802a03b3a0000e08047cb03044c800427d944003008525af0000b480660800a970057f080383d526000040806553005ad8804805b09800080800de5001228802a0801b2f008ddc802e082be6d000078801e080004f080006b14e3450030080037100597c8036b12400005a02901c0078080397d000a5c800609525db000030801a08058f9000364804c0856b7900003c8174084eb0f0000fc801403364c005a,
]

theorem S0 : RSFrame.seg 52065116000000 52065116997056 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110414514114514504514104514104014514514555554504115051415510555450554555555515555155554555055451515455554555514055511414555555411555555551515515551550555555555555555551414515555551555445551555555555551515455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065115991808 0x0 D0 7631 = true := by decide +kernel

theorem F : RSFrame.finOK 52065116000000 52065117000000 52065116997056 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110414514114514504514104514104014514514555554504115051415510555450554555555515555155554555055451515455554555514055511414555555411555555551515515551550555555555555555551414515555551555445551555555555551515455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065116 * 1000000 ≤ n → n < 52065117 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065116000000 52065115991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065116 <= b) (hhi : b < 52065117) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065116 52065117 RSData.cov b hb hlo hhi
