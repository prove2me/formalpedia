-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065285
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:49:26.82296+00:00
-- url     : https://prove2.me/submissions/86ed5c2f-1662-4625-9eb7-0c84edc6753a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065285. Every even n in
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
  0x1fc39c000c08032d10007fc8042091333b000028800a080ac57000e4c80080800ce505a644800c08455350001cc809003526c003c0800b9b4cd42c8006080085f0231b8800c080254f0029c080420ba0bc0024080017508005090159bd001c04e12c006201fec80054924fb0007e1cd41400fa080085301de20804e0801c33002e1480060801eef0034c8804a08019ab0a8acc807c08006fd487f1481be092b291000010826e08030bf0840e48260080036d065f1480180803d85007d9c80126a9dc0005e0800e6b005f04806c08085cd00aa1c80381b12bc00241780b4003c6b638400a611e5900090080089b00831080240f84a801d00800139033a48803c08dd19d00001080108b8990000292405c002a0a7c767000008804008000bf38a7c8802a100001f7c662c800e092db5b0000388004a7acc00042cf4ca4000608054eb019f50803e03a6b400648bf79400420571081638,
  0x87bffd000030800e032a7c00540800b1b14608c805827b334003c08024bb003bc480140926cdf000014805a080055d00a258809a08045110026dc8050427564000605b108002808043a90008e880980800161064d38801c08014e70bd3308072030aec00e640078001020803923001304855c426dd4001206f7e000381186f0002815c96000b0081d243000080801c0811641000d38801e0811bc70025148044089133d00010480160217f8004408005f33bf47081020298640018080543501cdec802e080199900abc0805408bc9800b0080050b004f28802a08b4e1d00001480be080009d0536888036451fd4003c080609d028a048006cf2538002a0802e3f01d6ac80de4ab5a80024080011901392080a20b8764004e032dc0003008093010008a0820a01f20c02885304fc02dc8ca7bc002a26c7f000080899f4f0000a0800c042e48005a,
  0x474c80028080eef1001e78804e0762e400543f7cec000c085257f00033c8036080a17d00225080500812c710020908118080051b46a6a080fc03b2680044082f4710005608088b4e37001bed6c9dc0034080377f00b814808c080ac150004b48076179c8803c2080ab07000434801208001a500cd0080c008072fd00ec80804288a1c400060800ef90035908022425f1c000e59651000340802a4f0238688032260564009a08004c727bd30800208008c30247348018280ef4004676ca100006080202d15228c800208c47f9000040804c08018e50115c8805c08069710016d0803435aa08000208017d504447c809c15bfe40070080078b33d3748138483b940072af492801dac8451c0390080130d21e424808004ed6c0142275040017c08211c100015880040805789008f40807a01fcac002802da1400020805a770117988024036bb00010,
  0x5622000122f1b04000c082342b000fb4800e9d925800ee27ba84001a2d5f680082aba7f400180807cd500116480e402c93400a829865c000e080017508003fd01439100d093aad000cc26a4980008160d68003008001f30c357883522017140246084e6550001f8801408000bf0b94d0806c08009d9813b9880184bd888001008004692063b880201881580024080d7fb0001608118080fb7d00255080021cacb4001e08006a30257b0800c08018430379a8800c08c1d7d00008080c69928dc01380b3c140190046e84000e44f3c800be01a19c0006080029363f540803c08010f300946880f8081d4050013b8802e08005111ff6a48038080090703bfd4803a0950b8007a08008dd03ba1480d008003f5919fbc82a802345c004e080016100c5f8808e1cbfb400b0080224b0ef2fc80d608000652cf5508002049c1c00be01b9300074,
  0x270f000cc0c43c800e608064f1000a5481000812bd10039fc821802fe84000a08016f9001b188024080040fa60fe0801e0800b3f003da4802c05ae2c009a060ee800d83448980486080657100200481142fabdc00020514f0001e0800a9726627c803608109d5000308800608113c00e808074fb00ec1c801a0816903000368801e80b2ac001609a47000c214384c00460800cc726bbc080260e61d4002e022968005c0807cdb000320803008005950032808034208758000e0808fb90005ec808a93c928009c08000c5080029508135100160a80fc01b0ccc5ac033e080213500ecf8801e02271400bea2dad001fa08000b583284480a04f5654041008012cd0033dc80060803707016070800494dc580018331cc8001210b33c001408039bf0116fc800c0493fc003c080a58b00075480ac3bebb40030080108700366c8012,
  0x2a3c4002291f9f8000c08004278c4240805008000f1097d608016284cdc001a05f840001e1c4a0400400fe274000c092d86100000c801208f189d000018807408010f3003b20807c081efdf0000d8822e0800d790026ac81200982c81000024802c255e6c001208006cd09b5f08004092bef90000188008081423d0003b8804208402970000a4803c037a6c0096088d43d0000b0801e0800313717b24811a08006fb1414a08004027138003608065e300a4f4802c02f59c000608000594941b8803408000c7019e60808491de68001a083b7470000ec802208013eb0155a082900801a510086c080480837e2f00005080160717e403027f2b8000e46fc9f8024c0462a0000a0800c2f006e348038119b9c004e0801d5d036e00802808030c7092550801e1b486c00240800ec300c98480061bc3600032364f4c00040801d6300d404800c0807507003624809e056ce00028,
  0x8005293dd194802803566400200850eb7000034803a0800377028350805c0803497004b88801201b704002a2d5a80007c705c1800680800f7f002bd880be080024b0e6c6480060802e07000d5080141df9080040036ca8000808006f75362b880ae29806c00f404c0ec01581a9f24002408e2d2d00001c80b80811be700084c8056168da0000a4656840066080085d01fa40818e08781ed00004483e408051a10362ec8004058ecc004208031d50006f0801e406b3c003615913800064c8d8c00143d1bdc001c077b2c00080804423005dd4800a080009708001017551490044019b5000160804c070031ec80500800de700643c820a07c73000dc080166900c678801208086d1004074805a47b620004a08052c300074c800a15a3080164080340100f37080a003a89001b624a95c000e0801d230b9f3880280801d3f0014e881a6080074b00a9dc8258,
  0x289dd8001e2e4b940072082003900102881241376100024080004306ac988008081a23d000da880362c3fec00640b1e6400308671bc003ed96cd8007818da9800e4080047f006b308012058cf4004608008e113f500800c02a198000c0803b9b01053080025085bc00e408014cb2069ec8016080074f1f5558806e930d0c002203058803020802cef00226c83ea081147f000fa0801c02db28000608054a90002ac80269883d0001012855000380802fab0005c0802408023c502b6d880160813a3f000174801a02fde8006008002ab5399d881140804325012430805808002b3007380804a5b4e3c000a08b2a800600567180036507234002008006cd008164805e0819211000b7080420449dc005a10fbd80024080085f002490807a033b2401181e09fc0174080489b00b0c48402080490d00762080b48269c80002,
  0xb75a10002809864000020812a0f002c14800604d8f000400770700036080002b06bfc4803208525410002e081960803d43005f9480c20801ba7165bb0800a081070b0000fc8110080079d0add2c8016037890006e0817d97000304805230b730049aaf8574003a15c6d800206ff7b8006a080042507b77480020804c550018108018087ec3d000020811e08d57c001e080e9150054d880720809f23004d048060048fe400300800871454794803e080063d0049e8801cabd5f0005c08002bd2349e8801c0800b2300cb408002059e8400580800985002f4c8078ba5424005008042cb008c5c803c08a38c006608012cd1bf238808202e6bc000e0c2528015c05f9e0001008001b105bbc081c81fc530001a57801400640800151080030505d0850090117a8c01f401b694035808050a100120c804402b99c00040841b79000114800809bb5490000148012,
  0x80543b01740480700800d3d0c56c4801408000b3058fb486ac08137e700027c8006080d9b5005fe8804a080f2b100461c80769f67080036080077300243c805a08007d3482928800e0800a970126f48006080add100cbb0802e45f2f4002a080016f0800347046fe10014081725b000f58800603e17c001e5233d000063960440010080026b203dfc803c08ea94001e62c1900086080017f325ad480360800cfb09a70880704dabe8004801f8a8011003ce7800d208004c7233594806018eb2401f8c2d35c002878557400a452bdfc02768b9ff0019e08a62c0030081a07b000154803a0800f3133b5e0800c0801369009588803c080031d83031080ea26391c002411db040054193284004208004c74958b880180801ca50ae4f8806008007510036d8806808000714e26988010080b7350008e8807208005cf09e79c803c0da67c0042080019108001eb012e59003c08625a30000f08020,
  0x558fc002004a2fc000c08003f17af08c804cc8f7e4008c08036310098bc8084167d3400660add99d000008801c080662900f27082dc080092b005bc8818e0816bdf0000ec80de1b7c6000220ab654000e0801981152080804808001fd080033d015fb1004c1f26d800025ce76c00f0080244d00a34c80f008000df062f24802a0813e0d0029c08028027750003008000e5066570803e08025cf0010e4803a081000f0002a080260802e9700f8fc82020800119015510804e080bc1d00039c808a0802221001860805481856800140ea0d000300215900024334738002a0803fcd004fc480d0080b45b0044048306080017b08002ef016369010e08031a9027f3c80f21e87b8001e080058f8851ac800a04bd38003033a7880048083e63f000288817608a82400880800a1f0027e4802c0818ee9000e54802a0802605006040800a08001df1184c4801e08007450fdc50804a0a9dcc004208cc017000028802a,
  0x64005c002c0846b8500011c816c08000530380ac83fc459dbc00560817acd000098803c074930001e73384c00286df92c001a07dcf00132080ae4f00323c80781cea6c02460805341002c30803a080162500119480482d67a400143db2cc00120809c7f0046008004103f08005404c410003e08000c5080023914f015005808d5c4004808054c5004a4c80860470c8005808236d5000738801a56ed6c000c0374ec00ae0cba50005e08072fd013a1c801e08019fd0055f8801e02082c001e0a05c0002a0806227022d9480620609580430055b1800329e23fc0052080074f0054c08050080051701cd2080460801fb5003f54802a080120d1b804080920803daf000cbc800a080010103cac883c2287614003c080486b0011fc8052083cbfb0001f880500804f19014ff88024307000003a080008b05487c80060d84800056c4edac0028,
  0x3b21801443eb3d001860807efb0041bc842c3cbfd4008408005d10093f4811408055ed0002e48022063288005a0a41e400184777ec007e080002bbecd5880060c132c00140801ce1000cbc80160807577006b2880b40801f670d03b080140800943007538801008920290000d88068208538001c08030010088e0800c023748007a0800a7502624c806a08154b50012c08032080864d0085fc8036082a307000c10804c08819b5000078808a18e904002a06f81000620800883001eac82bc02990401d001aad40052080016101b4b0802c2203d800708982a800d40681b000ca7241dc021608274d5000150808408004ff0039a880ae3473c4003208002570404188004080711500228080503875e0000c0802d7100db3880225b7844001401f7ec00580a0634d00000c80b008000c101abfc800a08ae5b300004880020360c4002a28bca00052,
  0x809c67000220800c0496b800405b66380018a989d800240800a9f1ffcb0802c080075106caa88024080457d0007f0804608005b300482480c008d757f00003c8020082b90700083c80060846225000238801e0800ed50025c4801e4037e00042081ee4d00173c803a084336d000048839017fb98003808020c3004f8880b2080bb4f004a34810808082f900063c807a0d6390002402690800729a5f94004202a8000054083fd3f000058801c08003ad003d20801208000ad6f2a848014080038b00535c80a208002d72d1f30800a7668240044080094903d8ec800c05aa54002a080346d074fa8816e08021950585ac803c08c30c00360800d790dd6c8803c09cfe05000010800a08026830983f48032080d397001088802456aef000360804f490002d48042b460e0003a0800029d1e61480500454c4000a02f688004208011450419f48104434c74003a2412a8000c08000e508000e90b26210074,
  0x803be1004adc80542800003766a04c06e0dbe1801c2085a62500007c80ee080024102767880080806d0f009ec880060514540022080013d489c1880061249ec0054080010f080011b14c7b500326e5270002a0216ec001c0805c3900f594807e3c95b801ee080153d0039a4823e0825e1f0003f083aa08008e9449f44801e85fe80008a0800c31078d6c801e088eb000160803ebf0316148090080037704aea4801808001b108002870110c501d62115e8002aa5c5bc000a080000d0800259535021002a0800c6100c3e4801e083eb85000210803c081a05f001cf8806001e6a8002c082e1bd000080802a0809f7d000e448036245bc00108080010f08001cd0131b1001605d5dc00cc033aec0036109f8000660a1e7400e48d6f5400260b1b200084d7b85800ca081be350008f481be17f7c80048030928008e08000a708001850a674d015c6e108402be08021f5006138801408000a308002ab067a810030,
  0x801169003c84808c082c7a300007c80062eaf90009408116450003a8802408000072e8300804208a5ac003c67d70c00fc080018d080031d05afe500480809d6100cc54804e08036110007208012085fb850001a4800e08002c5021be0801c08036350290e8808c0744b001840800925004d5881440800097080011908d9c100720804d1b022adc801a08020b1001f88810208003f500500c802a08c5700040052950041c0800d8b00129880040800293013b30805a1e5e8c00ba029388006601aa9c0056b10c70000cb8058800b208000ef0800241136e0d00480893dc00905a1f5c000e0800cb90026688042193874004e081456f0011c8801208000d30278bc80ac07934400563a64e0002808129af001410800e08100b70024c480600800f31084f34825008002ef00a884828a2e928000127afe4c000409a48db00000c8084082046700126c809208011ef02a058804601a9640080337bbc0028,
  0x805b490006e0803a0801039001584802008029e9082b04803c08008e102b19c8034238e3c00563e4e200004080013308001611969090098086012d00003880360b9e497000004820807f5fc000e0804445016ab0800a050ea40012080002f062a48806e0911907000014800412e3ac003c9ff33c001814f2a400f26a2278049c08000fb080017b12f57101b8080392500fc80803408d078000234568c00100800425024414801e0800191009768802a0801079011acc801405c54c001210000290a32c8803008000b30618688096080232f00275c80b83067ec00ce0e4280017e080035530078c8014081550300044c8018080024b00694c804009c54c005a08e0c8000e0830e6900082c802e080016100a980822a080004f15d37c812c14674401380800335067ed481da08088cf001eb080ae110b9c001608009a30384a8803607e8ac00420804643000e58807451329000460dd0f40018,
  0x43c08000386b2310027c08041ef04d8788102023e0c0022080094d02be90800c080163d00130880060800083080026908e83d003608002830366c0801803b2500018162a20004e0e7cfc003604ccc8001808039790015d88056cc1234002e080033d414f6080bc08ca649000058804603e84401d003cebc01c80dcad4011e08340e7000630809e0d3b8c006c0801633006ff48028af7b5c005a081d591000f7880b4080001d0800295285ff1000c0806a91010c38800c080061f297d80804206b184005a08005bf00340880140b446000161ed1f400802d5ce40054080b2c7001b04801c08000b50405fc8056080078d0f0f3880420caa54022008017d511fcac80060804ecd015a0880b40802d49001110806023c850002c080146b000ff880a6080022d24714c842608014d504ff80819ab1dc0c0066081f51f00008080424b3d7c00a0080003b144aec8050b92a6c001e,
  0x800151080023b03f7c9001e08002e71a16fc8014080183b03ed8c804e0f0fe8004c0825a47000c0080ba080f421000384814a0802c35000ac880260829e990001dc802a140cf8017208001fd00d2b4813a0800b570662008180051b0000e8080001f09dad081fe7a04cc013a080b15b003ec080942487480024311fd0003c08040b7002a48801a08029a7000e8c80720803f7d0050c0802e21aca4004e1afc58006699a17c001a0543f8000c446ed0009608a09b1000074818c77f12c027a2ac8e801041be030000c060bd800060800b2d0018c4800a26eff8001e10000491583948096082899f000c308014080254f0376b8805445440000100801e1313722080304f518000ae097c440048029de4001808a097300005480d4081484f002bac80f008002bd00e45c828c02a09c004808185ff0000fc80ea08001bbcadb20804a15047c001e0859b610000b08088,
  0x8007c33c4610804208f7440054a2733c00782bbf0403d80800d850dd4ec800a0800b9945c870803008000a3128130803c080003b080041b0ca0f9007808214cf000258803009cb75100001881ee09b842300001c803a080bd9500070880502d14c8001e08001bb48a8dc8004024c2400cc0801ba701275c816e080296900e460809c309288006206cecc001602e428007a08020e3002d1c800c0800a9789cec4801c080124701d70c8032b1c250004c081c9f70004f880b0081fbb3000ba8813208093f700ed4480640800d0100e7cc801e9c17100002292634006003fa9c003691538002880f4ab0007008007551a3070837a1f1f0c00480802c59000c04801eaa80f0001c05920800421f131c00181bdc8c00ecb044dc007202c9680016083714b000054801e08091510114c0801e044cc40060080005369774c801896e7b4004e01aad80030,
  0x54f7c4000c1810cc002e0800c894331408036a802040024080079d053304800c081a681001a64802003886c00100804fff0010a480122eddf000065b0e9c00540800f1700159c802c08054a9035edc8058080080f00201c805a081351d0007808048ce8e90001e08000c508002b301ec85019a66778003fc080ed2f00012880ac08016750009f0803c080089b2d3198800602cb1400a20800d030016c880423174fc0006091e43f000048802c080c203000380801805d1d000340800e7d011fe880140769c0003608006530080ec80b80800175011de48098080138707a41c817208026b3015d508038081c7fb00082080a20a5f1c002e8c7fc0006008003ad004800804402fe8800240804bad0268f0809a426204007e024f000018080010d080028300db3100420805e1300260480020801115005348801c081cd6f0001b080140800dcd38274880782d5368000c02b66000a040c8600008,
  0x18a6e8005a081d08f00014c80b4370e64067e09cc2002a6080ae8f001754800c0800bcf0013248028080033d8f3cac803e080821f001330801c935508001808008cb09bd1880140324e000284c2990005408009f70077e8802c08001c10a49f0802e107eec003e4b2648003408002651799108020238790003601af0c0034080011b0286a4800ec0d7e00040087401700006080480805e57006450803c0800ad900cbe8804808000b32257088012080d483005c1c809608000a304e318800208001fd08ea8c81b0258494072c3275bc00e429786c00105c39f40024315a74001e080e585007170800207405c00340800821164724805408a92400020803761036f38808e08fe8c00240f408c000e11556800ca152454005a0d545000127d10240006081317b001c8080508d35200024080373f00045881bc1a5ba00036,
  0x80001f152fe8806c080006b08000d305c371007e01c97405ee0804897003d38809c4362c0026401f6080002080325901cc6c801e0803e87019e28800a081d3930015fc801a080170f11cd108070142e9000020807c81000674808a0b01f8002a29032c004e080023b3c4ad8800c0802807004250800606cff400340800557a74414803c0800a990b672480aa080118100c0d0804e302c8c000a08031ff01170080900804d950025208014080049d4cf44881b60803b1b018484832208001a5080052701bf7900080800175070dc8801c188c40007a0800f31000eec804008008db0074348416080c8cf000460808e1a6d24000c0816ff90000fc801202a22800060304ec0056080009d04ae90801e0800059080006bc9440d00b452cf0c00100491c40002080457f0017388010cf5358003261d27c00160413e8000824eb8800883d88b800125e75d400060800de5002dd880320805ffb0006ac8096,
  0x8000b50fc9a086821de5840012080009d08de88802c4e22a00052081b7bd00197480500803b5f033f5c80041030d40006094578000e24e854003c60754400228390d0001214e4ac00260b48800054019a380084082e96d0003d0803a01bb4c0042087caf5000048801e02838c002a46b108000c080038b02c1908020080151f02af50801c08040a30005e88006082f44005c08003cb1ccc6c80360810d3f0001a880040816efd001080804808001af009e708030b2ccb00414080108702ae288254080002b0c5240811e061df402a208034af062140800401f4e80080080448302fc38801e080465d024784802a08684800060800c83350fa48018037de400288702640006080864d0005d0803c080634f01a4488018081e5470000d8800c0885f910000308008082457d000440800c2da0b8001213471c006c139264006c0366c40016,
  0x8009711d2168800a2409540002080006b080017f02b0c1002885845000200fa390001e081fcff00023c800a08020b90058e08006080b0b100027c80060c40080008a178d8006a9ffa14003608000e3023868805a0800ceb006204801e08b40d9000018803e08001bb08005ad00a54d005a92093800040805fcf01fa10807e08000f16a331480bc08509f50000348124a51b3c010a0b0e0001ae020f1c04267d20c8001a08093b500137c80be080091d0024788068499118003a06570c00183c10ec00ae03d9f800320801337049d5c802859b0bc001e0805d95003a688014080303b0004c080420800f4300281c803a0800d2d00238880080800a670023c88022080ae610012cc80240804e3d0003fc800e080011505eeb0801e08147dd000c5c802e080085902f7d8806e0801655000ba4800c08004a3005f0c80120800503012ca0803a0f066c004a3596180024cab4f002a06b61b00018,
  0x80139f01a49c8038127d5c05fa08008210143c08052081f3fd0000cc80060800c9d006030803e08000a70779d4808206f27000c6036c2400180804531012a8c8084080015d27f474803008105cd000c3c80149e4fc40012d599e0001c0672d80024080078b3d69208042560784008008135b300179c80220934a3d00001880020eb1e400f404bc54002a08bd6b5000078800c08009a9aa8f8080300203a00036b89644000e8c1e68002205bb3c001208000ad05d390802a083297b00009c8012d8a0680090c63a080032080122301fc9480040800509111bf480b460e5ec00500800abd3e46f4830c05e3b4006008007db052dcc837e190c10008208207400c0039d14000c03b1fc007e08039a704edf8800e4b910c000a0808d9b001c08807808025ab001e18805a080101f000dec801e081ec07000fa880065fd93c007808025130f845480aa,
  0x54533800840ce450000a05481c008009c9ac001e08036cd02b8a08178080119b097ad0805499a6f80020080201105ab18807c0802cdb008670802408042190082c8805a764db400b4c40c5c0002081cdcb00023880240801d8900c560810608034f10006cc80780804b0700155483de0800bcfa90f388002068bcc002a020950003c08024790019d8801c08001eb009de080027d11dc0030080329f000d54802a086929f0000e8801208016150017bc80c40701dc00fc08000c1082884829c07067c00640804c5700ab8480fe080010d0517188012081bb9f000c1c80220801d63006960802608000ad08003290248e500245e0174008e02fc10004408000950389d8815608004ff5fafdc803c03fb7400040800259019734803001c59c00980265e400c6207be00016080069d0080f4809c0849fab00012c804e0870e29000120801409bf557000008800c06086000045ffda8005a,
  0x82a9790003e48044080026900fb74800a080495500d5d880bc3989b0002a0ff79c004808544db000044811e0800b2900177081d40801ac903ceb882f4080215b06e7c0801208449f900042c80d8080103d1764b480060258600008080066509ab108024079678006608001b111f5e48018ce9edc007808174bb0001dc80300606ac008278c1c801680856035000138823a083332b0001748008080169f0fe63c801211d940004203f85c00dc08097a50006848096080788b000b88801a0805b0f0134fc800c15f26c003c956e3400c4801bf4019e0800d1f03861080081dd1c0004877b030004e06dc04003c08309bf0001f480a001e12c002608007db0060d080060c34eb7000004802808023e300180c801e69ce2803780800191029d188048485898004e4b057c008c08089b9006724801e192fc8007e08145030008cc80420801c090068088060080269b0dfe5880a8,
  0x8044bd030d44801e33a0200048080004316f5f0801a26c3d400522620680050080166f0bb5b8820a078fd4003c08304cd00009483a608000fb080017f0e55c1000208009c70057948082578988000e08004c12219a481a804ce6c02000806dcf00062c800c0921445000044800a081e64d0007208024080c1c3004b488042245244000e0b1d1800521737fc00200800ab52faed4801c0479dc0014080195103c51480168249b8008408007eb2052c080240802c2f000bb880260801d630670648034027024000e139f1801f218c44c0088019d1c0324090d5c0092064d0800283efdd800661f656c011c0802905009a34801e96e3d800d20bc02c00fa08005cb0ac7a08006080370301dc7c809ed42a18008e13e4bc0044082766100086c802e080017f41005880680825bf5000998809a080039708b20c801e01fb78008008008710114b8818a,
  0x80070922a3bc805a7401f8004e03eedc009072b074007008003d10e92a4801807905c019e96fbd0016e04bbdc008604f6d8001e8948e40084024f5c009a0800b9302a33082544713e801d2080477d041a3c809e0a760a900000880180b13231000008815a5e40dc009020d81c00260f97b8001608009491464848014080210d13064c801608014a1007608800e080d1d7001034800c0800ae500475480a808051e3015afc801608013ed013308800c08000bf08001851030510048889020001202030400ce080015113fae080ac7ce9a801c408028df0d184081ba084fc750000fc801e080468d00aad080e4080092f599f5881740806b1100666082d026c040003808001af008cf0805a21e864003c03fc8c001608068ed00df68808c08000e5080026b106961000608039eb0009a480040805bf3000a448020277b8c0012086dab30000388028080139102416880060560340018,
  0x80024b06c9f8803c08014990069a0801c080332b02d97880720803c0102cf6480600cda7c00140a045c02f808000ef01115480183c717c0032391948000a3bdfb400d2080808d00ca20829008013690028c081b4028518002c08023d500ef80803c0800dbd0027b8800c080e14f0057d0800a9a25f400360804e1d0297f0801409d4c31000008804c19a3700084155e08000208010e701513c806c080079d02853480280743dc003e559900015c0800dab056de8815408011a700642083aa109b7c0004082069500009c801208212d50002a0800c080016708d3488030080676f000fd8805619edc40016080136d0d1970800e0568cc01300804121000e9481b8080975d00117480160804963000438807808027a70c45188068080368f0009f8803005ba78001c0ad8e0004e10839c00060801f7506d968809008040df000648800608308ad00036c803c63cfb400621946b00012,
  0x825e1100007c80d20801ab90a1c38801c0803a0300cde0803239f26c001c08021b30160bc8012b87460007a0801e4d0cbad4802808006a11aef1481d00803995000d048022a99a8800b401c71000500761900028082a185000060869c25f0080032080556701313c802a18d1300016080013d080049301af9500300c10ec00800880a950000dc801c08003cb05ecbc807e0801159002f70800e04828400247fa53400280a482c0032080078b008468803624f6740034080013308002dd04f0ed005027e7dc001208001fd00a9c0807c362088008006bcd8006c08079f30076f0805a0801ebb042c14804202f5e8015c15da0000760804c9900a80c814008496250003d4817e2e74180102085ca0700012c80da4beda0000620ba6c001c0a6ce8500000c80f20a7ee8003c0800679004f40803a1b6984006c08033a100201c80200806ee3000e14802e9ba5e80020,
  0xe2a100138080002f2565c082940809e270053e8822e632f34003608019ed024d5080921c4e3c007e080038b012a10804c08004a31565588072045bf4000e0e2178000c0800f5303e300801203ccf40016080078b14c6708002080a75700637c802a080169f0051c880360809815001d3c8018080103d007cdc8034080416501484480320820cdb000170800a080112d1d6f1c801a08a33cf000028804663f1140026080013701e61080b42fb8c8000608005038390e48042080009708000a76feac900f00da54800181ca0a8003c08000611b18708090083f7b70000d080c0133d500198080122941c380806a02fc1c00f00a90140042080132722af8880aa0801cc904022c83f40800d130063cc8056080371b00df60800a089cac002a080271702e2488026081c6a30017448046080008308002590463e1004208025e100698480500c24f4000a0800e350030d8808a08038d70008c4800203cd9000b40802cff0b3b588096,
  0x899a3c0014096f50700002c80420800bdd08ea808046081230b001eb4800c08005d508006fd00482500325902d8001005bde80098080059500af78801c45c030001a085d9410000bc815c133d44022e08008c3006dd88028027588006c026280004208023b1002de482c60801c450539b0817a082fb010000a4806ab8bd68002a08189b30000b48018080017f028ecc801e08000ef08001cd07e049000613842c00121246680018baa128001e9c095400300800029057ef480360e2f80001808012c10300908086307934005a0800ac105fb7080469a4d9c000808b17cf000014801c088276300009c8038081053d0023cc8028019b9c000808015050136fc80101684d4000c0800db70034bc80140803f5f00a3fc801e02ef90000a08001fd0578dc807a1764c8002e0807f13000d4481d63f65c000700817d190010e0809008008bf36534080920805a4d01104480220802903036af88054,
  0x801a8703c818803a0abf21d00000c804408014bd0d0b74801c08000ad1e61d4801808001f74b49bc8066080016f1d2c088038080002f085f48801666314400ba230c88000e126404001603b1300038080222b0aa32080f40800e3b0010f8802405a0f000bc0822fbb000098821c4b1a0004d40803b8101b62880b40800869001d3080a0086e41100003081be081523b000104800a08000c162e9e0800c058ba8000636f804003c42b3ac00603baa2c000604b16800020802ba902b07c802a125d2000d00252c0007a080166f00f124806008e4ebf000064802808004a9008bec802c04d80c005e0ae708002a7b422400d41c5ff4018c14230c00660e33c8061c085a6c5000030803008006d309a170801e90b79c001a08001af01b5c0806a07f464001808043af0037a4807a0d5ea8008402ee400042370bc4005203a3680036,
  0x80b345000178801008012b33770b880060b4c54000ebb1810003c08021a104529880840800f0d00fcd08036080026902ca8c8006029ba8003608087c5010114805e0392d003240890311000048834408030fd01a960800c080033b052c8880040800dcd005f40800e398b2401080800abd4b26ec8094080037300945c803e2119d000580804b2501914080326a1774002a026bb80082d2bae40060043af400c008005570690b4800208000b30691c0801208018b31655bc802a08016f7000ad88006080387d0192a4802e05c0a000189638100068ad8f600016087038100009c801408020e30222ec801003663c00142801a40016081694900235880b06c894801a83101b8006e58e58c00ee066f300332029ac4034005b194001e1a955000440804d950039e8800c56eff00012195cd4000c1b76dc0004080b7ef00018c80aa,
  0x65a2001e063a2a000c0b1aca0008a0807c3100055c80340804c4b009b1c80305e04dc001e08009fd0470e880240e3e80013a0b49ac00f0080ce47001bc481b6354bc000ac186eb800260802c3501fb1c800a080031308004cd00ccd9010e08560ed00030c804a56f198005808033a3027318802408005fb002fa0800225d6cc002208018ad072ca880501be0c8013c1e4b00012c26f868027e20bdfc000a0e3358000e0646fc002a026d58000a0800bc300528c801a080bfe100046080ee2ee32400aa08018710e9410807c0859b250001f883a8080006708004fd03a96900b408003cb19e000802c0e44880010080166f000c78802008002b3344ab8803408046810017a080143ce698003c2daac000166d050c0024108bdc003208000fb0bcae880121d13dc0082b52540000e080c9b50005cc803a0801d891754d080c2080050b145f54808a,
  0x80011b148adc80360555d800140f2ae0007006cfc00008080080549b3b080542906c8004e080251906a93c8058080065b00437481ee42e12000dc782d180092084db810000948078080061700b4048082171e1000020803e870028dc80160800665011fa0802008005b304d0e0802e080083f01c5fc8104106db4004837f91c002879c64400304f97dc002c0804031000bd4806a08003b301419080500800a3916bd90835eb7642c01be05c0c8002808026c30028088006059f04006023a99c00de56e560002a08043a5000894802c2588cc00060319b8001e0824d3f000374803c01dc3c0352080023310e1b0807403bd58001608002f50da13c802637bb3000700801091008d308066092bec00d20804ee90077a0802412a818000e08008ad00397c80240835cc00120800b2d0a0130801e0832f1100009480b49375a40126,
  0x80144505fc80807c02284800322d4874049203290000f6080065b01f2d4810e08000a708000ad018bc9000489bfb0004a5ce4ec00104b5574001208341db0000d8807408609110000b08040113df0000c8ab208001a62a8a400ea99a210008208039a702a534801212952800064faa54002a06e7a80014084742f0003208012080617900181c8010078aec000e08000710fb98080b808009eb02aff084040801f9700327884900804fd90064f88092080384b000a04800432bb84002a0651a80050222ba8001608203650000cc801a0804643014428808e6dc2840062072f98001008022f70020e8803208011a1002b6c8060080328d018bb480042a111c003c08014bd002b14804e0801d9519b5888006714324003c0800c736639fc800208699b90000a08012080e611001bf480a20c5fa800483121b800be080d42f0001bc8494080fe75002b648028,
  0x8002cf0bf0d4822c0800c2f00201c8140080758b001324808208002d701a568808c080008b08002a5120521006c037858000408000b3162000803008004090045608020080bd8f002920802a08006bb1490fc803008009f7001d44807003caa4007e0800773002850805c08001c9009db8816e01d37401260815e390000d081ea08001cf03272480260802e0d000550801c1a25780024083346f000090800619017c007802e89c000866e7f4000a9d1130001e08a02400d8080a4ef0020dc810408f87b500004482a46bf814003603c558001a0800d3d028b7c801e080037708003d1009c69008208047b103645c806c08039e5003c0c80540800e0907d484806609ed4800260803f3d024ebc80060647f0002a0800137080076100e90d001c0800647003ccc8096080108700136880c001b648009e04170400280800a8100858c80420811989000d68807402b34000d00800d3f015c6080aa9b08cc003619f8e00030,
  0x521ba40012080013903bad8803c080042501563080360805fc500647480380cb50c00721778b0031e0802467001a3c805207be7000180804045000480800e08024170010b4801c0809efb00209480f0080003d08001b12592fd0072080637f010308817c08000c708000f1082a91001e0718fc006ca4a4cc01e614e4b0000c94d888002213e09c001204adf000b4080093544605880261e7b5c001c08024a10088d480840800251045e34804e080002f0800043308581023c02c0d803ac080008308000d30220b100440820a41001558800c08004cd003610804e04503400400800dc700d62c80121db7d0000c08054eb00049880d2080009d080020901bf3d0002080006708000bf2dea710054489ef8002e1767fc001236b35800240a57e002cc0800e6b0aaba8810008026050007f880140801c0903d220802a0811a250003c4800c5fba3c004635386801984c2c18000808001670a15b8803a0802e9700242480b0,
  0x750c98004608004c70061748398a9be44005408001c9008dec8016083059b0000d8801a8f032c001e1bed3800ae081be150002a4801806c4b40022080116304bbe8801e080affd00063c802a080002507b2b88012080314300ed8480061065480024306cc0001a13af9c001c081e1bb000174804208127bb0001b0803c08005f32101f880123b589c01340214e400180802831006d94801e0b1fe0005a866c5c001e0800aed04e3108136080247d0117e481640800eed0388c484e44777d400200808f1500a9b4801208025b10008b08030080035500bef080460801df50fa5b480780329c40012155190001e0800d8d00132c800c08010bb4098cc80aa26a86801a8080042d6d79b8813e330924000616485000140ee9e80024125e600018080004f1d921080060800c5b00160c802401d90c000a090588019a080a6ab0006048012080d3750005908022,
  0x80571f01a5d0804832dca0000a08007c301ac34803e08000ad02731080281b5880000608001d314cacc803e08007bb01af18800ca03b20001208059e300fe9c803004a464001608021af000870808c0806f1100188880a80802b3d00441880342ee960033c135648003808038ff0291e885943c01d0000c080050905fd388006062d7c00120800053037bf88022081cafb0008c4801a08011592d8f50804c0565c8009e62da9c00a80800eb9010cac802208003970982c8806c089eb21000090804833bdc0000e19942c002205bf20004e2ddaac00de080065b0184c8800808005ad0079b880220804219001794801a840f80001c0800e571f765880060800b3f1b416480081702ac000a0803095005268804214046c004802b50c00080807ed3011944802a08001c9016c608004080009701b7f8803813c1f8001c10d490000e089670f0000f483fa3d57200224,
  0x80b4430019d480b0080223900067c817408044a10007648070053244009c080eb5b000924802a067ff8026406cf6003ce29155c002a080015b6c197080180803991001280801c080033b00f3a880240804a8f002a0080060864f9d00006c8026080094f002d8880600524a8004608001a35e4d24800208007134524c880466745440032080690d00039880220959197000024809c080144d0051cc805a028938013409c410027c0f23a8018c0800ac105d340805a0843a1d000154801e08000e5016d5080b20aa75400480800a93003c3c8012a61ce8000c588ae000660831edf0001d480487b4f5c000819e554003069f424000a3cec400080ba71c000c411bcf8031a08002f5080040f00be3502200804d410005c480d410696c005e01a820008c08152bf0003688082100010d06573c802c26f15c001c08002ef007f44800c08007f7002cf4801e0800a31008be08038,
  0x8005c9002e74827e080576d01607880a20808a4f00bf248360080016f416e1c80960801625004d988006080602f01134480ae0800bb9009eb08004100638003e425d6400a87fb07400ca08016450010f88060019fc8003c08002f51d9bb0800e0800a3900ad24801c110f0400122303e8008a5c11bc001a716110001808003d1009f20802e080008901fb9c8018d9077c007a08004fd02dfa0808274700c00f00800e71001cd4801e08000f101554080a8080001d08000672cb6510110080016f02189082340802717000b4881c6081bfef00011481220305d8007c180000d4cc86080383ff4f001720802ce3009c0c8020035f0c0004080163d036b7c8012085ae350002a0801a08000c7080029501b1c50022081f16f000198801e08029210992348026404a20001808052270210b080120800aed00e00c808e0bdb700038500000288f6d0c01c0811a3b000eb880ae0800029080042d08520d007e0265b000140800139010ef88196,
  0x829394002a6f7eb0006a080016f080024b03738d002cce46940076074748006e01b74c000a7f43880012080766300129c802408000c7080045d01ae45003c0800f530ba51c819e97744801bc1a4750016a084f96f00007c801806898c001e080031300c1908034080079f25c21880680e76e800b408040250380f080180800199011780825c04d7a8017c08008a504d3b0803a0821b0f001284801e080016732712080780800b51003b10804a11af2c003a08004090d2df8803c080673f00ee50805008009d900e53080a803c8c000520809dc300462c83de080000d117120800c081d6990002b8800e080175d00098c801608002bd2ad500804a080038b08004e100524d0054088b5eb00002c800408000e90eeb0c804866a1dc0056082cc05000280805e6dfeb400122d10200006080a2790003cc80060d6b180008081f2dd0017a8801e0cb90c006090b3cc00420a11b800a80809fb30006988052,
  0x68f58002a06b904003c080384b009eac8110080169700410c811e082dfbf0000c080aa0800c5b004d2c8570037fb40016351360002409fbb9f000018802008e27a500002880180e38b80022202c1400a2870d20008cc3caa8002a080091daa38c4801c080049300ae24806e0800d4f36c86080040805aa30094f8801408003df01c0f0801c080090712f5b88134080050b24ed70815c08018351aff788016081b1b50012fc8072ccf7c8009603558c007e08116ab00096080300800067051780803208011a1001624804004371c0042d1b728000603849c0012080178d002f2880621a31dc005a081dabb000550800c080195100122880840800737005f308022a42e6c01400812193003d3481960800e875c232080149f4aa8000a08c5ef10000248080052bc404fc8788d4000e0804549028d90802406e2b800220808a5f0001ec80121be5e00026114fac0048,
  0x12c108001e02def4004a08007c90089d8809a052dac0024080269b00072c80d80800281a9719c803801a7ac07081823ec01c00f611400028cf438009a08054f700d974801a03ce60000408015f7019248802608244810000a4801e024df0003a08002b31606d48018c5f07c000608004ff0097e080020807207000634801c08000c108fc648048080a033000abc805a0800f47058fe0803014af00000e0204740010080492b0017348104080035908007790054c500480801ca500be548106019860055a02a8e400c67c48600046080107b00c8f4800808515d7000154805e050f88000808bc333000088801c083314b0003c0803c080002f99c528808c08008dd003250800a03906c001408016150020e4801c08035d5008604800e0807edf000260802a0652e40024053fd400dc082c99f0006cc80366cfc60001408236150003c880047122f0002c32bf780178,
  0x32891c000a0484e00072080083f004f14801a05edf80064080001f080018d072d81008a0270b400aa8b3fb806cc06368001b008011fb02cce0802a077564002808000b309bd6c801a0237c800b40800d850018e0804001aa600024080002f080003b1f6ed9001a278fd400120806c65001340800a08090af0044c48030080094f053ebc8032658fd800480800d810507b88030080011901713880400cc16800300800d4f0c2298803078b658005a08004c707263c80180a6815f00000c8030080285b0b2f44807e0805a01009ca8806808150fd0001e880e2034194003c0aa5a6100000c868609102490000208270080463d00188081a40802077021748801c080013d1c4d00800e080020b5109ec801e08034af00dd3880100800641279b88802cc907d0000a11f004003608001e700a6b0801e08001f310c6448018b5d6040030081140b00254480020800abd0150a08058461a90000e3a35440046,
  0x814651001ce080060800301080041b00fbc5004e7af65800b4080133700129080622e96f4021a0801d7d006258806e0800a93001c248010356544006008001c91c82ac800e886ac0001801b3d000040800c0708c148801212d824000808024c5005f4480ac11f2ec0044ac183400180685dc001005906400d806b91c00080255f4001c08001cd15dc2c80260800dab001fa0807e08004bd0c283c800a08a4d65000030808a0377f400320475d800e80840e910000d884b80efa58036c08053230199c0801621cec400080808e69002a64800a08024430007508038038b0000b23610bc002a4c32d8007401d920000408044a101dc28800e2bfe7c00a2080003d06f158801e04e6c40028071ebc00800805aa9001814800c080f8770003d48022080037301071080080f1100004c0800977346a28802acafe5400440815133001604800c,
  0x5ea2c00160800aab003210803257df7c001e079bb000540b087770000088064080040f0053a08312095393700000c8032a27e28000628cea40012491f48002a08020c500076c80160491b80092080483103c934800a0805cbd0007b0807a073bf400a20fe578003c9895c0000c0364180024022e200028080036d0287d080440801183001178818a03210c0278bfb25c008203d380003c04da4800a4080049300a04080180802c770008f0802408002e30f7a38807c02a87000120800a7500ddf4802a0807597018af8802a089158b000024828eb8624800de28071c0008095d340018d4e0340010052e24001e08007d3002130800e081070b00010c801e080116f0026a8800a080cdf7000414814c08171e5001e048004080068503345c81a00800d036a2a9c8420081abe500026c80160802a8b00733880440803b53001130803c2367e8001c,
  0x6c05f8001602b7ac000804d46400060d87f000700800017242250801e08e1ac0054080013d080026b01cb55004408051a7021464803a080078d00933080540800125042fd880cc0e5d700018080386f001140806e031f34002a08006fb04d4d0803c0801c190012f8820e1a679c017c85acb4009a08001a3080029501e1b100428ef0bc002641c00000540804d2f03ad98817e095b3d500002483c82a7ba40024085bb29000254800a4b01b0003c08080ad000d088078080016709f6d8801a0a360400300801733020144803405ce140054080bdcd001e84805402133c007a080872b000478809a080006502fa9c800e080036d61f838802409e2db3000010800a3897b4000c27ea8400021000017640600800a88b8f4004e02085003180b8260026a08022bd020184800c022b54001a0808ef7000200803c68e198000c0809ef900091080120d60b40018,
  0x8012cd1801f0800408258a300058880260249ac004601d85002c40802e7f0018d881200801b7f04f87880140800a570141808028187bf0002a02358c007841105400c8026b4c04f0080195b00093c80322e8bf8003c0801c4b0886608040285f6000320cccadb000004803c080aa17000184801e629948002428f84000cc080e893000968802208046090349ec800608960d9000018800208000bf02b3cc805408b4cc500001c8036058c4000720805ced00406c804c093e6400ae2148480002080580d0005cc80283a7c64008a836b8000261b8834000c7cd30c0010080013934a2d48018080246b00171c801a086265d000038801058de680032084ced90000bc80880802b7b0cbafc805008111170008d4803a036c30002c08004c1030fb881ae094b06900002481ca08014cb00935880041660e0001a080049d045e5c808e03f630003c03b1180050,
  0xa2612c002601b620055e080927d009f1c802208010fd00b8e0805c0211d8000408d32b9000060800e5cf054003c037114003c08262d30003bc8040081ce89000174802a2fc28000a8057ab000060800805007d1c8014081b4d3000a04800a08006f10069d8803e080013d01c4bc802a089c66d000058801c25dfa0006c0801ae3002bf8807204a544000c08003fb88ca7c80420800e215bc458802a379af400061931e8005007775800b8081ba0f0000a8803008a3429000078803c080015104ac40821e20843c00e4150d24028e76ada003060800fa70464d4802e0800bf5276498803c8ea4c0001ea6068c000e5f57380042b09da4008a094490004c20cc580054080024b7d4090805c0804021002098805808002cf034b1880060815d130007a48006080017b02aed08044080022301ac1880580801ac905c6e88018080035b0325388012080023900e67c80da,
  0xaeef2c001e1f95400022082c4d10003cc803027efac002639b170004c2d64f80008080c81d000478806a4d7bf400240800115addbdc801e08356e1000090804e080011b0df284800602a1380002293ca4001c039654001a1105d800a60349a4008a08001992f6ad880aa097f1d900001c81a42a46c404200305b40022080049300e388803c0801c7302b140800c080065500ceb8805408018850829808012082265b00009c800c080052f56823c800e0828903000068804608005b33df8e4803657eeb0008c22e0b8004c080027700c180801808007516aef90802424b9880018080128f00bbc8820094f3d800040ea21000a40df1c8001208002690450c4801c080011b0800407036385000c08056230071ac80020a032eb000010801c0f2418008c81ed40005e0800281137e7480920807c49002120805a080005923887c80ee616e900006151a64006c,
  0x804483000680803ccd01380034082c76b000420801a0822cdf00035c8016088bc000300292200078545b50023c049948000a0800565099e7c8014803c8c00e24591f8002c03d820005208c31550000548092080004304116881b633e59c034e19649001a40ad8443000008801208003133d03048016d950480006026e4400268959600040080014b560760805670c4e4001637b018003c02ab70001e09036c002a0801d710024008006122de40078bb5894002caa443c02e239e518029408000b5026840803c08001c907a008800a025ecc004e08b9fe900001880780818b9300199880600811c3f001698801e08011c300579c808c0800c31981b5c80d679978800aa08012971951848084134264010e08006f1008a708028100000b08000114f5061405a24741c004e0804ecd0091b080481f3ec0000c08003f508b7e88056,
  0x854ca100009080320aec3400160803cf70027608162022584017608a3aab000070802232147400240811ff900024c805408001cf238a94802608003c700e8d080f00a1450019e0804c9300061c837e08001b7112b38813c08df0a500006080060807c31006054800c083f85f0002348032080238f001dc8800a155d5400f2080bd8b00022080e2080062b008bec800c082bd750008c48014637c7c00163abc300014024218008266eb8c00260818c9d00014880340985b000560bb68400c00230840042080077381c2e0829e0800679003b94823603d1c80262254c9400b008001df1c4b34802a0816669002900801009d020000ed02b8c001e0807f330132f8801c0800a93002a3080780c71a0001e0807fed00fbf48072daa24000ba1f764c00a85dda6400aa129b78000c08005ad0104f0800c3f3508000a09fe4c00080800f0b002d8c802a,
  0x8021e5000fb48050081c9190000dc8004039e34005a34692000da0478e401000801aad00d2fc802a0800223061d288002d70504004e086e4800b80801e89001038806e08016151e8e048018283384002a080009706e6188070080097102dc7881b8c06b48040e0806d4f000604800a08009a900a578802002ace8000a0800dab08ed1c803c07e4ec00840b13e40012088184b0000308038378500002a6d897c01801045cc002e080061703c0f080260801f490007f480520800191d034a0800c080026900bb98808408019ed00d2c08198080070900ce708084cd96680032179c5c0030080028100c4ac808e080010f45766880ce08000e508001511913ed0118020c4c01fe080c27d0010e0809005a24000c202026c00720269380132080033732cf5c81924b1130001803c160001e08004e10102ec8006339e380052503d24000c0916140036,
  0x839b590003a4801c2f450400c0080247d0009fc800808002510712b480120b31d09000008800c0801ddb03e0308048064ea000e201af1c0020d5bd1c000a5050c800c80802e0304b118803c0803d79002bc0803a9d2dec00b00801e13000fd48076080076d156000809e08008054544e481fe1090280492080161b000adc801c4ccfec000c0844d9b000294808608005ad0dded88024080003b659000800c7410c800420f6c8c000a03add0002a08000c5080013708e405003c28f1f4003609664800120801855003a8c801e0645a800ce0801fbb12b1ec823203bf8800360808233003eac800e02f390005a080cfd100217c8052263478002a08346cd0001ec80b00805701014204802e01ec180032080037721f00480420800a61298f6084605ddc2000621d6fec018c080074b003b8c8010080b2ff00b694802c0800d8700d3dc8022080031d080037700ce29004a08000c7080030502d70d001c,
  0x8006d900a498809c08001c1073c6080308d728000460803ee100feac804e080c6eb000348802a080a88f005cdc801e17d2b8000c080994100d0b08060080a6c1000a50801e080002b08000ad19170d005a080025127ba00806e08000e901b5e4804e779348047a0bf531700000480964412080090bbc318004040753800380cfcf800342011b0001e080aa810067d4803608009430061c8805a1f2fe4001808000c508001073ef8d5000208047cb0096a0808e087de75000024805c08040a30046fc811e038130001808016f900216080180844e7f00045080540375d8005c080183b0160f0804208019a91c73fc805208003cb004e18803e08018e500c46c814e1ce810000c08004cd541398805c0802e7905378086be1b216c008c0806dc10015c4800a0803e1104516880026d5d940046089f58002a08016eb0e7b4c80320a27d0000a0a2504002003426400424bedf8003c0709400066,
  0x3065cc00240807d3b0039048012081e95500015880ac080002b08000954253a10006080011b03366c803208000473d0270804e2809dc004608000b501a9e8c02a09773403020800a9f0036b080040808e69001f08804e08001a302811c801e33b73000481116c0004422ee480070080263f020c588036082e59b00027c83b005fdf4001e0800da30124f080300813f99001e50800c7ebae800305e779800ac080f413003ea0800802cfb0007008000250a32908050966b90001608000494eb82c804208007cd00906080203006e00088c6f8d0001a080b1dd00635c809a0800af300aba88056050e04001005f334002a249df8004e25a72400142107dc0166080100f010a5881a60a0fb4026a08026d5001e688172057bc402e416ca14000608002f90aa020801c2fad38001e0811a40020cfb44c0094080003d0534b48048057f3c000e,
  0x8017230acecc800e08014590017a880240804a1d008e30801c05bd5800ec08005bf0bd64080ee073fec00aa08004d51c44b084360803b4500ac44802626cb580010085308005406c0f000060801bd10018548044020e0c01900815607000144807821684c003008109570012848080030cc4011a94c1180018222548009a057324000608046c9000468802c080467b001c10800c080016f08001b107c1c90028080ff9d0016f8806253c2dc002ea4b6c8008c08001013771b0803a080020b0ce8a48030064e9c000e11e8800120080332f04d3c0812a04b654033e0800e35008570805208065110165b4800664d94000c0080003508007e10468c100fe0b8ed29000004821067abac000601a99800f00818a4f000308805e16dae4003c506f94007a08060e900065080280771c0001e0802f6f0272ac8012080015104ad60803008000b308001c11cf20101740aa088001a,
  0x80c659000c8882c85b62d80014071f20001608004a920a00c801e08063b3008b988032105214001608001254cd478808c0801dc50057108004d3cb48007214667c002602be0800b4019910001806da00001e04553c0012151ae0004608212db00071480f60bdfa8002c080059501e7f0809c0801c55000ff88004080049d0156f080f00801087001a7080f608217df00039c81946dc85c00667178f0003a0803259055e5480446b8b2c000a756fc0056c0800b1b110c488084080236b012f2080820802ddf07dfdc806c5c3b5c003e08129af001ce88004022f80003c0800c950cc19880240800a310189c0804a0800dd313ce34804c0800679004e84800e09cbbf900000880580802c170005e8801e0800c5f0192cc802608000bf29f2c080404b2ac0003c3f13c8003833669800c6100007106266c802408ccd400d8080017f01951480540e0104013c,
  0x2bc5b4007a07388000580801d7d006bd0802a08007571a06ac80240210e4000e0800cbb002a68800a087cbdd000054804810a6dc00540467ac006076af64005a09e9f91000018806c024a8000ec08000e9068af880820801db3018b7c85880800377066804800e08000ef013d48800425f950000208893290000448040080029300a92c801a08076b501101880100802f0500a93880080800259023dc880c408008332d720081a0316b40003008000d3080034701e5e1001e0803f650005fc8034080015b0570e4802a080048b0266e8807ec34c14002c0800df301fb74801eb45be801cc0803f910096c080027ad98c002406dbdc0028080025f1e945c806603700800aa0806c35004c2480fa080398b0018f0807eb4d77c001e214f3800b016205800300801fff1005088028082be790000a880565236c4003c0801acf007d5480400bbe9c001a06b47002bc7ed0c80230,
  0xe1d3000240e1268005e26b50c00d8080357b00068480380802d1f000f2c808207b1980102051bdc02cc0800d8505f5fc83880805b970013148006080015100e250803e07afe4002a086483700016080061b3ed4005201f950002c08000c702ea48808801a298000e0284bc003a05a1c8002a0800fef002ba48092080009d0d1b0080542dd08800a00800751035f88801208001a30335dc80260bda8800160a6858900000c804e0800df31e9ba0807213d37c004418cb24052e081cc7900171881e60800b110149a4839c080e8510028e480220439b000020802a6b005144800408000e30682bc807232ec20000805cd500028080026b019c80801e058e6c00267e64580024080191b003a90801e0801a6b000afc8004037f5c001e08041590008d080020809631001cfc803402eb5400060800a971f2e28800c0807a9b000d2080900800295005b808006,
  0x2406d400060665a8003c0800fe90fbe00806659ad7c0102080545500cad0802a09290c03642d551400e60892a97000028812408003fb112800806c080824f000f78805408008e9002e808092082863d00049c808208003b90c799880023016cc001607a298001408017f31cf400803a08043250046a4804408008ad00790480160801ab90073f8808c578ec0004c0e97180084080017b1852e081e2080e135003cc4804802368400180800b650b20e4800c081a0a1001d248094080015d0131948024029c6400720802beb0262b0800c08000b501cea884e2090f1cf00001481c085c74c003608002a509ac38801a080095511b7e4801e0ebeb8001601ae8c002c0476cc005411278c00c408071690027e4801e08029c307b168802cd1d9b00004080023300e4a88078081eeff0000a881140800b110087908020831670000a0800fad00c60c80320804c670003e8804e13e7940036,
  0x80eacb000540802c92df28004808083dd0017c8801e08000290cfc94806a054b280018080019108003a903fa69009c080101f0014a08048081b145000150805a0802359000d2c80ce08470000180801d21072b90804c193e78000e04abc4002a08000952c52f8800a08012b3000d7480120884547000030802ab3ae64013e0803c29000540817008d9a0005401bfe803820a28a8700000c8032080037104d6908028365b800030080009d08003a1018f61002c08019310074a880a03c1848022e0f6eac007e092b2c100003080320b990c002a05dcc8000c01e160015408002cf40ba6880660360e400720800aab004968800c0803509000a50800808007ed005de0804808006df0212f0805a1499d4001e0257600052245d6c006608069b3017a90801e0fecac0008020c84007e09dddb700000880460803e0f000f0c8068080040900694c81f008012b500c12c806608000172a4c20800e,
  0x27c1980020080006708001671b9009000a080ca25000bc4801809a52a300000c801e081a42b000cd8807802d798001e080065b45c2dc803c58fa4c002a54204000786056d0002c08001eb08002dd0337290150544408003405295000661aea4c026c080017b0322cc810208162a90010a880b20800851001c5c803c8cf49c009e01fb1001ce08000b508002950a4d9502e20a4d3730000108010080005308003e504e2710006029d9c002c0b8d96d00000480300806f1f006b5c80580816cc700012c800c0800a39003a14802a081407700015080140800623090658801c01e330003c0804a6b00cb2880128a168c003010da3c0006080dc6f001d2880b4760c800012038fdc00020a86a2f000008800aceb3a4001a08002811a171080040800977047d188416080085900abf48192c113780006030ff4004c080215b003ef4801402eae40004080b8b7009c84805a0a533000384855400040,
  0x80074b06efb88036080038f4ac9c48044080187700e1148084024bb40198555e740076a285b000c2147f0400e80802c41005db4807e08022e107b2a080186839d00164039c88050e0804fa5000f8480240800a9300fce4801408af5c0012081dab30007288004080377f05871080120800493420cfc803c080002508002cf0db54d00020a6d265000010800a13fa040006080214900f27080360800bdd00e904800c08005e70330b4805608009498ba380800c08c312d000038801c0800a7f002df080140526e80034080022d89ef20804e080619d0012fc811008040210059a4803a08000c70728d081340e76280024080019103ea4080ae1ca33c02e80802b69003724810208015051c38b0801e2f5ef4001c02ef14000c0d0fd4001208023c90502208018080e6ad000990806066b1f000ba0801a69112014803c080018508002ef01716d0042037c80002c080056502f018803c08711850001d0800428fbd80018,
  0x808c0b000e18801c3197a000300801b910076808020080146f0076c0802a0800af38b2cc4819008000f1016e9c829a94c33800020818e83000c44802808152bf0005dc8036080bd8f0003d88108025488044608852c500003480480826b3f00011c801e080254301ba10801c08115930003a8806c080016f0529e080120800281048384801808008a5002d0c801206b8c8003c080229f007ad080082a04a0007028a28000440804dd7001588800cc66e2000480800115048a90801e2f008c000673913800ea1f9894003c080059506181c801606a170000608075b9000f3c806810000439b2cf480d60800a7b05eed8833e28f9dc02e802d63400660800c5f06d69082e205df2c001c086db9d0000b480b402e89c003c08001b101e3fc800c13cdf4002a080a8a9000768801a08000a70800425025d3d001808056710313fc802408000494050c480041cb6cc0006083d823000258802608017f500340c800a,
  0x825ebf0004c88024080038b013290804e080c15b001c1480020801d09009dd08016080335b000f6c80140404140016d06d10003608000e9b9246480720f0060008416cbd800120d722c0014024fec008e02a510001a0800a850caea4807c08000bf045b4c80420800059367680830c8de4d80284020ae000241bc4480022080a64900027c805a08001fd080040902b0e100e608318b300014c8028080061700f06c805603b6c8000c08002e708007730058410024065cd800100800a6700ed188006562944000808b60c900004c80720f6848000a544cec00aa1fd590001c080003b08000c5a2efb902a203aba40126080828100122880901d5c880028080028702647880560804d2f005434800a74df1800180801f0f03fd98805c0804b31003d708022080006d4fb4a480e6696f8000280803acd005d30800c0dea080030092db5f000018805c075d0000f008008157be2608084,
  0x80128f00109880060836cf500009c801a4dd4880016023ebc00302ac7a4039c02982c002466e69404440819d2900051c812c1d71d400205edce400600ed7c4003a027cd8005014ebb8005e0801c3d0de89480485ac8c4001206067800083267e8002a0824b810001ac803c05a23c000c08000b30a1b0c80183e494c001008161fb002bec801486fb3400303edacc00240800e4b007edc800a0800397008730809208004930045f4801808016cf0740d48024080bdbb0014ec80780806817000b748010100001fc369b4804408e2d3b00002c804811e34c01b00805c29006bcc8412db6e28002608008cb001ec4801208039910009388034080c19700741080200904d95000010801011c97000441f42e802b80805aa9017c9880ea043b64002a080139f04aab0801c080083f312c18801a16281400060891bb500002881260aaf84000a,
  0x80035f05c82c800608045ef041fa08020080141b238fa08030080246b000c8080040403c80006080553d028dac8014080005302be94803015f184005e0a61e80008080207d07fe688036080020b08f524806a080247908c02880200800101080015101cb6900306ae938000a0801a6b09b154801e9b20f8004408005770ae6e0801008001b7068ac0801a081f9fd0009ec803620d86000720800f4f02c42c8048080004f02ecac813009745ab0000248026026c80008408042850091a883e40800b11912fd081b62721f4031808009431e68ec800c43756c001008356210000e4807e05052000300baa80001e04ff8c001205c760001808033f101e930801401b20800069afe5c006408074ab009d44801208b0a67000030801801e360002a08005150b730c800e0804d05003850802208016e100606c80da01ba58002a0807dfb001274800c08006cd048b2c801c18555c00960289080060,
  0x80002b080036d08862100061dac54006854858400102b5174000cd5c8dc0012080ff4d000438800e10a58400e4083997300011c80ca0bf9d000ba080123102f274805a03c348008408001510b9940806e11459c001208099f10080c0804e0800a7b005df4800c0800be902ca7480040800b5d076434802c02e7bc06c4080258d0b250c801208023f9002e80805c2485880048024d1800c408042d302ed70812208023d50f3c5c80a00802209018924801abd65480010085468b000258803208deb41000064801c08001e70087248018080094d149f648014088b51900004c802a0800083028930801e0811e93003fc480880db3e4002c04997c0028080760f011f348008080df3300041c80280800dc715783c802408001cf032214800608011a1006ac88008080066508391880849c8270008a081bc3b0007c4807e30e5c000884ecb7001ca08125d7000254829e0803aeb02c0a0817a0810da500012c8360,
  0x88218c001e08b5f000142ab58800840800c070045e080c608057c500047c80ba08b46003ee08007ed00294c815c08024f5033e7c81e2b3429800281c10b8003046f4e80026b0714c001c03696c002408003a10108cc80ce0802501003430801c0971e800322c134c001e141098005e30aadc001202aaf8003c85b9c000c039d5c0002613f0c4003608003df380c08801240885c000a080040927e490806e080059f007b64809c080017f080018d01f7e500f0d8bb9402ac0d40b400b40778b400160d9410008605e0e402d40803f7d0172a4807a2cce4800d603111c004a0644f8001c080055d08005cf002df1001e08048310006cc8012c9aa100038080008b0800095030d01000a08016390b20ec802608a12d5000020802e0a65fe500000c802008003a1003e6c800a080088301db50806c080631d004f98814a08032990004d48132,
  0x8002c50055dc8046970d88004a17d6d4000a08017a50174c0800e080d43b000674802a080387d001c7080040800a3d93769880501d5118004602cba4005a02a22800440800295065de080100811b13001740805c08028490007a880b401a4a0001e036b8c00180810e5300011c80120800b7b842690802a069b44004208003e500d958801e35dcac00de08068570149c0802420f408004c5026e000a86a647001221672fc00a2080279b0063f887f8132b48001841ff18005e08011a500633c8038083f48100023c8046080b4670005d0800c03a72800200810519004cd8801c080615b001fe0800c3157c8001e080071f00255c801408006a119c8c480343da664002609e6500016080043f00516c802609d7980076426ef4006201aa38002e02748c001e099c300080040a300016105bdc003c0244ec0120,
  0x330f7800f204400c000c54778c00061d1400004608f9085000024800c956f64001e255c600158083f27100007082a60de61c0114166db400340802fdd002a6c80303c45cc000e5766580052138a8c008a080059f56f6a08012081131d00021c800e080010d0813e0809408011ab0031c880b0641968003c44d2e000340800bb90028c8803ca5294001520802795000a1c83880800e5d0033fc8014080824f001fe4800c032534004608004ff08a3c0807e4d844c0018083574003845372400be1cccf80048aefb8800c80800b8d006cc8806608008f901174480060827013000410803a0932dc02a80810f5700013c80d6080006505dcc0800c0800c0b003678800e080642100d9fc802808015b5020d24800c08001a5188cc480a8083274001e03d96806185176680018080085303e778804804b108000e04dd44000c,
  0x28f5b40032037bb8003003f7880006080152b00278c80180800a3164b674805408006231bcc74805a080019901aed080280809b770058e080320809a0f004124800608012bf002690802a046654000a08002a10282a880360418ec001808000715c253c8006084025b00006080d20802eb1005d54800608049030022b0804e087dc0f000024803208000c501ea70807c07ce1803120800e87004e6c826608002e70c4438803a182e140026081244f0001e8802a080165506becc80040801183045dec80e69d4b6000240983c8000c0805ae5017b40801608002b300d4c480420ece5000500871549000050814212a77c0156080024b00a440809c0804133002d7880440800397004300801008006530091e080362a7f44003e733c280084080074b006d308012080076d002314800a0811ba50027d8804a1c8334004e0800119017108808408acacf000080807808064f10005b0816c020868023c08005290544c0801c,
  0x21a680042083796d00030c8008927bfc005e09027bb00004881fa080669b0057ec808e080041b7c50d8806c0800281008af080ae0802a1d0022d481ac789b8c021016b9140028080700f0038ac80600801afb0013bc804e0805dad001350801208016a90d389c80020e8c48000a080092b26efd48006973848002492bfe0001408001010bfca880760bbadc0024089b93b000084801e080127906b478805a1caba4000612493800261bcc44003c0b7e2c90000048006049b58004c8836200036080010108009a900fbad00180802bfd00075c80080800b15006f7c80640801d75033c0c809608001990800347047b81012046eb40002c0803335001408801008000df02e78880e6aa815c002410856c061e08007c9003a48801e58807c0054080079f56b8d48058080229f0bbee4808a080069d0040b0801e0801e6d00eb1480b4086e8cd00003c80a2273a680024d3ab20001a0b31a40010,
  0x805d67006aa4800c08004eb33a1c4808009905c0012041fc00016091d15100003c80304ea7ac006808098a7001f2483960803bb704daf880ca0809f3b00033c804849f044007807233c021203ce8000880800b6f002df081ce08016930358148020307a9c0010080015d13d54480080818de700104c805208003cb015cc08036080025f014ae4800608001851ec91880260800a7f066e2480f008000a701a0d48064080a5fb00b334801a0800f59646c60800a13a34c006213dd98003c8a99b0004814bb40002e080006708001016538bd00260a92e800900801085001d9880dc080307900f9c0848617f37c009008173330003b4802c08019c70058c48022080277701bc78802612023c005e046c50001a0800119080028d00f35d00180825c67000b8c801829ee4400787c589c0066080327b005e60801e0803dc102114c805a039fd0002a080161500787480788bccc4012c0804b1f0019e481f6,
  0x8008bf6be61480660800e2f4c46a08036080038f005f7c804808055ed007404801e0805a7f001c98801e24e76c0014103d4400722c30e0003602ca4401b4067ca400d8080060721cbf482fc08435d30000c482981ba08c00deb4214800140803bcb0182908058080158f1c99208014080f3770005f880040de4b00006084489900009c806e08027a700c51881082560b80082081f4bd0001bc802a08005bf0035a0801a081101d00071c803c0ac7ec0016080c665000198800c029010008c679fb80030080153d003d88805207d09400140323a4051a08007e103ed7880300800b1b34174880181708f800bc0804513000410826a08005cf07a3d4806003502c000a080125300a8a880380346e800041ac850004e08058c103090c80a80801a171258a4803c08000e3d7f33480980804d8103859480700828e7100024c801408009c704b50c804e08008050a826880c605c2c40028,
  0x820c53000604801208037c90018c8814a16c79c01f608005ab05e12881b80966fdf00002880160800955158e8c80320805b670008388006c903d4000a2c9aa800780802429041808814402de700098080028303f1c0818c080006b08fcc881c001afe80014291980000408017b9088758800cbe45e0004a080017f1c6cc480820fac98000e0b71911000004802e02d930002c0808f650004e8800c026ce0000a08004c100744c804208005f3005c588066080904f0001bc8074081a6ab000ddc805e0461e805e4083ed1f000190805808017f3030f6080ae080206300e91c8002080052f08d500801008000b30b1c60802c82b2c8000646f06400041fedec0026080629f0102f880dc0db5d00024044208002008007571eb79880288606280162080224f000eac80a4453b9c001608000e30ac26080501de0c00036b2df9c00785010340012987dc0000a,
  0x8af61500002081080856eed00011083900800e8f4d1430802808004b106d920802008000611344e08024080015113736880700816a590016f880d20801d3f008ebc802c080bd1d003134801e185c0000280a6230001e5c21c4001e080143303d578801a049b740022080a35100024080540802d3b000be880060801cc9004a1c8024080329f001fa480f00800e6b01ae8c80120800e7100d2c080420b496c000e08000590ba560801608a48010000b4809608002090c28f8809e0806cfd0008748054031e2c017e08044170299b881ac08002692e4a1080646346f803086025780126080808f00025c805250a6a801dc39f490005e065a9c00120802cff00051080389097c0003408001c17197d880320801d5d0010f4806caa4fac000ac640c8001a0801a4d0011cc803a9544e0000811ef90007608000ef00fbdc800608016d9087d08803011c2f8001e03ab0c000608025f900ce708002,
  0x8023e30007f480180802fdb07a7a4800c75e734000a0800fad141978801292460c00180800e21001b0c806e01f86800e2080094303b634803208016ed001730812405d13804140801ce10acb00827e080081507ed04808417c59c00f40bb14c003e53f4f8001e0807f5b003bec801602ae70002a041e440090080130d3db12c808c088092d00005c80960800aab0b01b88066080083f03ba748034080013d0992c48030019adc0026080088303cc38800a08079b7000f54803c221544001e0801bc50027f0803e080eea30001cc801e695e8801720803d7903b9ac8426d50b58006ccd6d1000082b19000040080008902e98080300247200014080010d970e2880400800a75181ae8806e70fa0c008a36bf9800e826c0e80342133614002cb5814c00248f2ebc000c08002690146a4801e08005ad0094c0801c08013070fd068805608017e901c1bc801e,
  0x80042d047d48823c080326b01103081de5a360c002c080035b00ced4801c0a7db4002c477454008a2e22f8001e126d84000a08001bb073a588008080037100dd68803c07ada000168261c4003818277400784b055c011e080028700b77880ce08006bb003854801c020ff400360814b79000138808a081041b001a7c801208001a3130fe080028e09f4008a269d880066080116306f8ec80be300fc000024a7e84001c080004f0800137741b350044081c5d10000a480840801a11005dd48076022cf800d22e0584005013d35c0016037fc8008a0254c400b008039a701551481320fba4006d00805eb70008a08006080077300693c802c72803c001c12fa4400660979d01000018805408370c700009080184d1ae0009e2eb724004808023c5003e24805a13b9e00030080480007688431c000e080017fbd1d08802a,
  0x801fa5053fa8800408029d506e1008012655f2c00300d5684002003562400120800dcd05c798800417a2d0003c39d5a800500aa892300000880420cbd1401ba080001108001a5d7550100180802da104c170804e40866c005a080059351ac8080206c88c00060080ce470002808036080160f00b12c809cc4f9dc001c0808cf3003d74809c08000d324a0d4809c08001df09a95c80660c68280008022ee800300822f9100012880fa0baa74002c0800cb500154480420803775002bb880e2081e75100048c82d8080021db2876c815a5d5a0001e6080002909047480e4080028700a07480d4087328300002c80281d090400144174840018080123115ea1c8024d68d6c00120801c2d02d950802a050c0c007c0801d7d0017048006080052faf3ba8802c0800eef001000802a0806c2900913c807044ced4008409fc10900000c80f6080625100afc88020080096b0027e881ba21c354019e,
  0x800d870500c080460800a9f00b19c807863e844000608017a500f468802a080058100f384802008006fb06b434801c0806f110191f4800202cac80010133de800540809a1b0004e0818217d58c0036020650000a18aa04000c76899c00804a01a400c4079b84020c1332bc006a0444f000fc080083f0252d8808401f83000120817ff9000fb481e808e50c700001c8130028bb4007e0800305006fc0804811f2b0004a08398e30000d4807c082c0bd000054804a038e100042a1aa84004608033eb001f8080ec01afc80010081174f0009d880144380a00030023c00001e089411d00001c803608001370e15f880480802a8302c9c88018081103b00495880040803e1d0052b080600801da7013d10803608008bd00237c804808018b30039248158080075702225c80f614384806cc09203070000208010080003d138a80802a080038f077fac8030080061f00ddf48062,
  0xac058400060815c73000b70803608068590133ec80aa0800f7f0330b080ae1d63e4040ea87a780348080179b0015b880040803d190016208018080a7290082b0805c092998500002880120800337014e34801e172a38001662f55c00181f6a7c001803666c0006032940007e080240502b6748072084af2f00012080ba080ce150016bc80964886400026083a8c001e99e168001e0800c7340c19c80ba14357802b80800a570048f884500800b8d0cc968807203e194007026cfdc0008080621700055c80041735ec001e0800acf1542608014080684b00030880161732ec000608006a100f7808012080210d030fb480c808213010003bc8028080159100519c809c080092b005e14800608029470008e8800e104aac00760800095019cb080060cab3c009c271224000608002f500a32080480800be11ba05080061b846c005a05f6d0000e13eb5c005a,
  0x80085d852a7080061e5c540004093bc5900000c812e3acd0000a8080035b18b030801605c1240134330eec01aa08005fb0512c880520808b09000384801832d0240006071ef8000c08012530bf2b08002089905f0000f4806c0a5344000a53436000240807507011b38807e01c614000e08003a929f08080360308fc006008012410165c4828608000c1080038f02d5e905244800002ba65c6c00c0230a800060800ae729f63c80240ad80c000a0e8380005a75e19c004a0800611008ab8802208044d7042654801e080006508002b3024f49000c080013906042080e4c93e58000201e004001c05ff04002a1ba278001e0805d5500176481160809589002960802808003010de93080ba04535400200804b310072ec8016115ef0008c082bb710007e8801002e5a8001408349010000d0808e0801c271d96c4804a0b5060004e080041b9b3b64806a497490005a,
  0x8123650013b880600f2cd8001c4daa500036292ca400ce0804dfb00072880d2080075510e9bc8004081c88300045c801e11e800001a0808d23008a14805e1c2330001e08004c7005994801e08268750001c880121a700c00140800757002e04803608008330084a08058080103f00eaf0806608010a504b24c80f601d448003c131a0000da0ce36c02140800e350012fc828a08bfd3500005080d2080040983b97c81f832890400280800aab019494801201b678009c0205b0002a08039290006548008080016f08f5b48036025f0000641372f800020835c1100041c80106c37d4003e0800239006d78804e080250701852480b82504dc00c8080c205000bfc80d6080004f23f1f080020804db10008d480340886bed0001448012080006d02db40803608009f502e92c807e08013df00a75880f208011a5001184811a087fa77000040836401ac2800381fcca8000a080052f06608480c2,
  0x800a491ea97880c60803be300172c80160800f67004680801208025f9004d0480388269fc002e080042d004d70806e08011d1009e2c824c04742c000caee164002208982030000c0800e3ddfe400ee08001cf00b9288020080e77f000b3880460fa584002a0800a99980088815e08008e901198c813c0807ba90056f4806208010a3002fb0808808031c70307e0801e0f3a1400e60800ec3003ed8810c08000290cd080802604fa2402160800c6d002a28801c02d21000020852e230000bc806acc175800180d16b8004208064030012848096080016103847881b008002ab04fb1880420851acd0000e4800608034970092e8801a08059b10002bc80540b851400b804a4b400321668c80004042330000201999400360b050000dc581d78003e4de07c00700805245000414804e08004cf071f7082f00801e4916be5080c4080f06b0003188104922ee001b00827d7f00028080cc,
  0x800c5b01e1d4826a080000d1b1200819a081a19700085c8022124d8800300803d3f0036188272080068509521c800421df44000208008ef002758807c080026b08002a5044dc1002008000c7442000802808000df132270805c0802e010015e880c608002ab1d52f4811a08051710009f8800a0a11fc00065edda8000603af1400140550cc004e12fff800100800b990da628802008016b5000a788064b659e000fc0332b8003e0a0b7404d833f90c008c0c0cf4007808059170012dc8010050b2c000c1b6024001420a6dc004e0eaf8800a208004191915ac8030080834d009074801c0800dcd001c448048080028305e704806c080031d2b224c804a080120d0111e0801c0bfbf8003c080b3a5002490806e0b460400400803fcd00f15c801208008bf29691080fc08947800a4091330001608001a308002a505cae501ca0802eeb003170821408009e3011d78815e02092c00ea,
  0xd6422c0006081b49d000138800c0812db5003ed0801e080d43300297c8036080103d003fd8810e03c51c00ea078138023c08000c506f4a08028080025101b990805a0803fad000a8c813a080149f0013a88010037de8002a08018d900ed54804e1413d800846f29100044cb8b0800725f63cc005a0acff0003a01c79400b0178994007002466c00e6034f3000520800a670451bc80de0f9cf0005009cb3430000108028080007109b52080680800a1f0181108048080e6ab0017c0805204e54c00120800cb531954880a40425b0024a0800815045d4483740bbe44007caac31c001a9b981800600801edd006478806c0a0fed900001080d60804333000cfc82a6080696b01fd8880020f8dbc00060fa0e800102a18780008025598004e063164005e0a4fa000060836eb30000b4800cb6dd44007a0802f41004648803a,
  0xadb6a000040916927000048804e4564d400f0025e9c0098059e54002408000df080018d26ee7d0034054594003e0584c000a608002bd23b20c81b00800067213ffc801e0839b290004f8803e0235fc00300c3ba010000048204080dd5f003a4c80b401fcf401ec083f79900008c8004a2c5ac004408031ed00160480a2080e585001d2080760801ecb00192c806208001fd0b0b308004080b32d0002b880140800d8101c600801c08005954663088282080006708bc5c805408056e7014b8c809608000d3021270800c029ce800080b66f80024266a80004004c200004206afbc0080ad9504006a4f17180458080b2130058e8801608002ab00e1e4800608003e508005110093c1005c0f377800120892b930000d4816e080ae61002978805a080fd970007f480ae1f74280084080047f16aad0800a100008303d2848030084552d00008480360800af10023d080f808057d100032082be669cec0028,
  0x804fd9003624801419ad3400280802285034a94800e08002dd03be188054080722500581080405402d00002080a1ed00127c801008092d7008cdc800c0802a6d0151a48062080017501603080de08037c900b18c83a0080063d2fa6fc802c318f14002817dfb400360802263021f6080d2080010102a2f4800e0800dfd061660810e08028210023a48046854928008002a058001c080042d01320080380803ee10357b0801c1a25d80012080022d0102fc801443bfac00900805c33015d54802808024d90079ec80060803f37030930800832cc80007219fd8c005233bfe800180800d0308c658810a08011ab21e11c82ec4a36f4004408006cd09955c82bc03159c02ee07da0000860800f4f422104807801c2bc000a08045ad0003908008080b71d000b20800a08038b700135c803008008e107d064803e4ea0d0006a08028ed0089dc80148703dc001e080064d05c618800a8fb2e40002,
  0x804f67002fa4803408000e54c4dfc81200830d5700093c80141bb12c00100801d090bac3c801402a0a4002e08020ff01dad8800e6c224c003008045f70331b4801e03d1c000e808001c10203108108158be001a6080bfa10001f4814a08001bb012200841e1812cc00380800a85007e04806c08071ef0007b4803608040bd00d450802431d12800220f6264000c1f7acc008c08005d11b33a480041e41c40032bbfef8001e1bc1ac0028080013d0473948038080594501826c803608ff80001698c5ec004408210f10001e480340801c0900083480664c48c8001495bb500006080267b00101c85a40800fbb06414c801e080011b0f7560801a2d0c8c000608284b70002e080040802e97092628802a08000650866dc801e1c9e18002a081b4e700018c80249104dc000e3c373000163bf0dc008631e02800820401c4030623c3e8004e,
  0x22525000520802b4f00102c80120229c801380c5b98010811fbc801580800ad9162d88818a0825e010008dc8044c6b114002806237c00500802f4d0080d4807691c68000aa056e0c027c427c8400b208060cd000450804e080616f008a8480149b8afc001c023ed4024e08002a1080032b015db900100946c8006e986abc007c0801025006f0c8038082fe3f0000d480960800a7f3992a880065bc3f4000a08033f10623b8803e0ff36400300800dff032974801e08001672ea9f080d2ab935c0076039ae0006e086804d0000348016080005367603880360a0ddc002408305cb0000b4805c3ee46c00163b1e40001a0803c89000c1c80e801f34400c67d541003200800b0309407082aa0803413001a4c8128088cba500001c80225238d8001201bf6c0002080899b0078e080122dc88c0036080062f4f8a90802808003fb184c80804a,
  0x2a4a400bc6b0e9c0516080002f5684c0c00c07d858003a084b49f00003c8032080059300893080483ba5c000240437080016941c7c003c01db14007a0804c99028a20802808006490032d08048080aa8d000a80809002b6e0000c0ca8780072080568d0003b48008021b2c00120ac5d000b233438c000c0801003002724822a1164200030080099b0b9e00801c0689e8001e0800c2f028f14800c0804b07001104806c080425b000bf4800c080067f213abc85e2080940001408223800b808001b100d9c8802a089678100006c80c808061c900c40c80120800043080018d0f87210030053fc00018daa13000409ae990007a878b4c000a0800137080017b200509001256a7bc014608001e7042a48803a0f3984009e08257f50010b880780819007000ed88022083e695000114800e074188003cc94ae000469995dc000c33f57c0026,
  0x80055d0375008054084734100031883da0805345014a14800408012cd020004807e080138b00db6080862613ac01987f642400be4ef798000606d5cc0020037b04000c080011500d4148012b8a9200022093ba1f00000c801e080118d006f6080b0080007f9dcd80804681ef340020aca25400ba05a04000c40498a80144128a30001852b9000012080406d02484c800e08003291820c080540235d8007008007d3007b48800208013ff00121c81a208000592ce11083540802dd300073882ea0346040010048dbc005016e2cc001e0800c5f003848801e9fb0a4001808349210000f48004073f4400080800fb50db664805886e2fc00381816dc00c409decc0014080002b08465c802a02f110001e32e8f4002a0211c0007c08000471971a8810a1210f401ea0800527006de0805a08198d3000bc480180a020c000c,
  0x48c3c001a245e880006081002b00017c803414c8a400320802717006ee080243db18800a001d5c800de214f4402be3bcb20025e080e66f000204807ac3d9300004604ba8003224efd400182bffc4001834c384005a0856de3000250801619e21c000811eeec000608449ed000088800408002815bf260801aadefcc00060667a0002459f0d80102080136909dd8481ba066c60019a08003a100597481980801c4b00271480603dea54003a0c595800140806c05000a60802e5d213c00681d5f3c0012db5150006424e7a800120802221000b3480200803fbf001004800408047dd00159c80900800e7113e57c80ce080429d0009e0806c0806d31008f0880160424d40038081b9fb00008c800a08037c900070881ce0809037009cfc80aa039ce8006408067df0177608006691c74000c0800aab07173c801e,
  0x802773083f14802a0805da30011b0804e070ed401380800e5d007f5481de08032b3085878840e3b0394005a2a3d98003ec4201c00240801aab16c4248010080149f00174c800e08001e700dc488028127b48010408fb00300002080d229602c00060802417008b7080820815e030010ec80260803a6d00d36080101d3e8000380814a17000770801008002c5069e108066080063d317b5c80126b940000860800955002c3c802208167270009f081e2080363b0018c481da08b6bc7000038805a3a7dec000a0800083080013302a6f1008a08006ad16e0b48062081c9d900011880de084ae0100022480ee080001308002d71bd50100a24ef99c00062eda30000c68bc08007808000959c457880ae022014005004de4c001808066410003ec808e361aa0000c4525c8006e08001bb042a848006122ae0041208016cf028c448002adc8b80034553b90001283607c004208001df496c08801e,
  0x80121d021fb4803e716a100082080f6eb00012c8012cb5128019a080511100dc34806a2353e004ca0800e590b9cbc806c7c988c002e6fcd98001208049d3009e04805ab77ec0000208018f50013fc805a08058ab002a88800a3c5f94006209b73f10000108016ab3b340042045d80004e0800a9733d10481b2080b69f005980801e08056400b408043b500b40480160ddf10000e461624002a07904000400878e750000c0806001ef00001e04e4bc004e2abc580036082aaab00096c8120053cdc007823e86c03240802e0d002574821c24e5bc00140800e9b0044a480060290680058080336b02c9288054b50c80001208004d51b8d8480140800d8d002a44803c0826ef10001cc80963213100016099204001a40cc1000060814ed50003a4804c02826c003208bf555000028808204464c00020806511017ba0801e,
  0x8003710061988042087c4db00003c80020800a8105e720801c080017559d648807a08012df02bf94803a2234400012081a25d00009c803c46110c00f61a7d0801da080032b00635480144ad0ec00a602181000a803dec00044080010d0e0b28800c0949fd70000208012084de190000648012083b0170001a8805279ffa4000e03f538006a079dc400021501c0007e12e94400341901f40026080023900a070802a2becc4006c02f0fc016e0801d5d00cad8807608021590191ac801215c04800140a22b000700801169000d5080425f52b403ea0800e09040128815270b01c01000800449037d1c800805c8e4001c08000593e259c8002080708d000328806a08012b3028e0c806e080012505652880b81000049a16e3880963dbc8401520b7638019e39bce4003a17f20800300415c8000e080172700658480182658440028,
  0x66fec80016083054700012c80780800883001e3c807208010e700e598802408000df08007db017ca100020804d330014cc80be0c6ea000780908233000030800208022030022cc80a012419400365994c00168080010f05595080ea0800b930698f48038080d6e10051bc802a0a21e800780e3d2800f4080332b076380859c080380b018e988016080c51b002d54801408000c5080011b13a4450058080b50d000b7c8014080008b08000e34c69f50018384c7c0090080124716d2ac802408004690039a480420c58000034075d98000605f45400600804771002fac801e080013d1e17d080080802e33003c8080060800283018ebc809c107d8c006004ecdc00760845f0d000090800608027c500c69c803c89712c001a1e78280016080015b08004ff00dfed001408054e901108c801001d0f4007208073ab00a980806e1a5f9c00e2403fe0004a1d8ed402a0020354020e08026d500627080c8080007108001fd112061007c,
  0x801c2d01c5c480c0125584042624f898011804cea80332080496d00035c80120800679595780800a9ecacc001e0bd03000380800d690731c080180ed5f00004d906f8000c14ef500038c1fc00000a08001c1157ee4803208009356b6548802808029a10413e880c625f7f40078080033d00b0348014080574d003fdc804008007bb354f0c801e0908869000018800c080c6b9002f4080060a143c003c080206501fa04802c1f2bb40040080085f002fc4802a08001eb9bcc1080a808175850000c08038080085d6cc4f0804215c32c04ec080236b032e2483c0091a1400120805d3d00571080220314f4000608003b30702008024080169f031b4880140800a312b9db0801c0810e47002928801a080158333c59c8064080774b010dac80140800f67516434800a62d660004202b43400061990b0001820cee0003c081052500166880129c306c006c080065b012ffc8062,
  0x8006fb3d5df8810201fc5c02c6080011b00ee4880ee08052090185dc8282080078d024b58801284db3c0002080006d08e490801c02ddc80020864ef8002a0810805001f1c801e0813f190020c8804c040ef000500964f0000a094041d000024802aa1e848002008102ad00582880ba080075101d17c80a00801f1b02a1ec8066080d631001d88803e3ddf0c00161a79c000142b0ee8000a080930101074c805015c7ac003c080112700f11c80460805453012c6080501c904004d2081189d0000fc804208018df004db8809203f58401980800b470ebb8c807e080013319eb68800a085cab30000fc80263f6458000a07b74400a80811171001e3c8084092af5100000c80440396d4004e08033c100b61880100c23e8001aa432c400160834ad7000048808a08015cd000c6c806c0801d230008c48132080085103cdc88006080b7f50012fc802601ae700040080013308001bb00fd510056,
  0x871c80042044f940054080297500165c80865014d0004c080064900415880241d00d0008a0858c0d00009c80b60800017080003b5aa5d1001c0c511800120c10d4002c05f7ec0054080823f0010648078b07f44008405cb8402160800233008fb0800a08376550000cc85b403ea2c0018080b0e10043cc80346583bc006e08013eb001360800a0808a4100030c8008139d14002a024d88001c0ebad000545c0e98007e08139d5000c248084d957ec007822239c000c080e7fb0009fc8066848fd0001a0319840004080027704b9fc8030080007f08003fd05246500300d20b4004e08000bf5105e880483c3e58000228dfcc001e08001d3009ed88016080227500069c80240819840026080187d0024888004080009510800080060803ae5011994807e0801fd300c708807408004437249d0800c01f408002409c1e6900001080347da34801b0,
  0x8017e1000b38804e080210d018e14800608013bb00f610805a0260ec004887b7ac005e0890fef000030800e080139300802c80460800305030a68805001ae58018a40e0b40084084e1c02c408d3fd90000548206080103f032ca8802208066e300069c804a0294e0003c1c956800062a47440030084a1130000bc80463b94f0005c752dc80036044ec4009a080017f2797f8806c080004f5a708080de080422901e60c801208013af1c6ce08012080c8dd000a5c8020080006714a6f4801854b52400221bc468020c084396700017080600814e0d00035080d241d29c02ee6d5c70008408000a31cc5c8807008024790037988020471958001c50ae70004e080020b01746c812c0aca9400a46235ac00a608004ff01b46880e00801e3d124358803a508f140044080035b0047a4803403a92c0030080239500e13c800c080076127885c800c07f8fc0036,
  0xafb6cc000c08005a7046d348002080dff3000650801e0802ac501b52c80c4080017b011a84800608008e10042c080cc133a8800ba5d2cf4085a08005f300428080120800355021c1480160800b5d0ef190800208015f70092748022083b2f3000558801a080020965753c80281dce5c00361f1e380020080eabb0002f880360801ddb09e894805e09ccf0000e4001ec002a08016070011e0801008008a500d200805030aca00136138f6c006208037070111b08060a3dad0000402b06800140807d1d00034080220800833005f1c80300800241027c54803008005b31b51cc803e0809941009ec080585bb6300060880bf0001e042e9403440999ed300001483ea87bb28000a62004c001201ba800032090e33b000014805a08011390220d880040800da3008b2080726939b4000c9f9f0c010855692c001a14b720003a080121f015a1480f60800821012cc08014,
  0x4abbd8006c08001010800329029eb100ce080134300db2c80be08001c90bc268805c080889300c3a0801e5b1ddc0022245520009008011c300eb8080180800d1300e910800602fdfc001e080e1bf000b28804a0801d9f03efb4801c38e2e4004408066890009d480100872c3d000024801e0805df100226880ba080006702d0b480260ea1e8000a2ab5a401440a1947b00000c806208008e90100b8800a080014b01019480d4080007107fe5c805208069a3005c888068bbdbe8000c192c1008500256500024630078000608030fd02fdb4801e080023b6516c080200c2680004c26a1f8005ca822d0002a4aea8c0012080201d002648801808008bf010078804e080109100368c803402a78c003c23f13c0006080002b08002ef1d1001003202ec34000c023a1c003402c5a400ba08071c301231880200803103000e08806c090e115000050806c03bbe8004008002bd257dd88006,
  0x273fe4005c5b3cb400345229e400da02552000300800043080032904448100d608001cf01302c8018d0da84003c126b7c004a0a36e8004c080267b04140080506db7600442cbfa6c02360637700184080089b0c3198801a90a4b400220a239000aa0299cc004804807c00a6080016f080041900d5c1003c08054110005288002a45f04001605c088001e080319100063c80382931640012080275f001738801e080229d0008cc803c03ba640082080038f1fbdb0803e34763c01540800fe90705e4802a08005bf00307880140a5e0670000108048090c6ff0000208018080337901a47080100832281000210800e21dc3c0046090dfdb00001880ba0e1624007e86008800980f80a8009ca324f0014a0802f090046fc81aa0964280288080fd19000bc88016080ecf50033e4801e080307d02a33080540800e5901b228805a0801d0900186c8006,
  0x1efb4002a080fef5000768808cd1da0000a008001fd0393c080020815f2900070480420801b2f0299c8811a084ca7b0000ec806408033830640748012080003b080018d148cc900720800b8908705480b4050484005044d6ac009a0b5b78004208007d300717c804408e724100001c84f2bcbb080156022de4003a08002512950c880182d799800020801093001a44802408c4c67000064801c0d5dec00420802e19000510803207c43c001e0803c6500fe908024a6a338008208041bd004a4c802608001d3080031302c24900f4080065500ae30807e0800a630b4cb4802a100001f17ebc080bc080c22f000d88800a080051115fc54800c087185700012c803c21564c006e0853c9f000118831608000651d7f54805c5bfe4c00de0448880310038088007208016cf0a7c64812c02397c00f6080049d00e9a08014341cd8004c6f3360005608001af0852148012135550004808085510024408046,
  0x82f86f00050480420801f1b0009d8806e0d4ddc001e022ba0004608011f502a8dc800210ca50007808bea7500002080940805273013d5880d2c80b2c006203955000e80800115080044303930101a40808bff00610884140801147057ed0800608035c30097a4800c1bcd2c00020ed7a801b4080073701a400815c08009fd01b108803613ee640002c680a8001e1a3794000608006410bce3080361e3d64001e0893b5f0000b8800a0eb224002608018e514e1f8801008191d70001f880aa02d47c00280835911000054803e08003553d8f38802a0e9ce4000652fec8009c01a9b000d8069a0002ce05ce74007e45e388000e0ee33c00d2aadb78017202625c000c0a5ce4005a080064721b3588084a28010000208019fd0013cc801202c73800840275c0031e6b4eec003c0800f95013c6c8066051c40006a,
  0x80037704a8f480100d1b2c00120800e17001dd0800808000ad037820801c08006d900646880b408002818f0f40800e088d92b0000ec80460838a47000228801e0800089080026b0e835d00f202072800220804aef0036e48068211bbc04ce04f418000a08005cf0056648012080059f10545080841ab1b80114080493701d9a081220804b6d006c74803c080307d00412c80660f6478007c841ce00024048558000c0800d3d089700809e01d7f4001e08006a31e9f88803a080183500a7dc806001eb1c000e0800f5b008f18803c090bc0000c0800419531e9880520da544007425254401ba080010f011d7882420809f7700023c82be08038e1000a28823a0801727070f94801c080043f080045500a8cd001a05522800580900a110000188002080214900545c80280800125015d2c80501151bc000a080029302e4d080300801b37001f50801e1c8774000c5b4ae40036389610009228b3a40028,
  0x800b6501efd880b608014590fad5c804e87d4600052081663f000654804e17fee000840ab0180062084dcdb000254807827602c008408002d7011d1480120800083080038b04b429000402df90002416a3e800483c8c28003c081f0e70001e0805a080028322a934808001990c0060058a8c06841cdbdc009c08001f702adf4800605eea000101f9500000e08c4a7d00001c802203de6000780b367000720804d95001e0c80780804c0700b10c8078080ea19002754808408006f10e133c80720801a87005d00804a0801b41002c0c801609d8c0004a088f54f00001c802812e67c00240800ed5019b9c803c1ae3a400560800043080008b18623100580800185023040803c08e35a9000018805008003a9005638812468be6000f208002ab014c5c8318905a64015c01c8c4006a080032b02de40810a08073f3001c94813608005153920408038080006b1bfa3080341d6358001a,
  0x8b08a900003c802c08070ed00034c8190080e8190003cc804a1876c000220809bb1000804801e0800c891488c0801a0804c99000944802e1861b000320802089002fcc80060809c5f009740801808f4f09000010810c0851f19000048806c33d56001da08001190144cc807408036610024f4801e0e7bf8007008003df03fbb8803220faf400580a72ec026c05053c002ab475e8002808017331eaf38801e0800e270df9ec80080803745049ffc8018081d201000ddc803c0414a4008203f96000d2bb2cfc028a663218001c080149f0021f08056080f9a900037c80060e36d8017a01af9c00f608012cd000ec8807c0806a67018a20803008000890b5680800c1cc7b8000c059250002c081988037008001f300a5d880aa08001510614bc80180c14203000004801e08111b3000608807008007db01864880ae082ccc900006c800c035f34002c2cd3340010032ab40012,
  0x802351000bcc800428227c0090082bc09000774802008002ef47e834805a37fa00003a08120770028a480600396e4002c03ba340420082eee9000a9480c4a96e24002008001150800511013b1d00c4168b640020083e2f9000064803ac59250000e0800acf00eddc802a0307c000540da49800160804a7d0004ec80840800a3d004f8c80780d2984007e08005811e001881140289500074096de8007c080fe9f0051f08054404ec800720800cc70073d48014058294002a0801d9f00a318800608023ad006374804082331400bc08004cd007c1c82f808005c909f0cc802414cd8400420801cc9004fc881dc96a2d0000a01e384000205fc18002806acf8001a085ec4900013480060800fbb0017188028202f98006c38bc20009e08029e9009164802a08038cf075950802808077ef001440806008c700048e0803c4f001d8c8018080042d1bb0448034,
  0x8004d5a451bc801210611800600802eb100c188804206b84c003a0800097080017f0d16d10044080adcb000a28800c0cb0f0006608003711e761c8030080020b00a43c802e080059932b2788056021e3c00726d4a5800ac0e20e000980827c250000b0810008183d900027082961e715c005e080098f009bb8800e3f043c000c448bbc00361d2988001e01b464008a0dfec801ce49f70c003a082068f0014e880600800161298848800ea0555c00280e37e4004405e84400b8190fd4008a0800b93002bb0844a080033716301480020939f8003c0802b33005480801c08e5a8003e080bbcf0015ec8028045954005a84bce8001a0b311c000a0800655021780800e26aa5400340800dcd001aac802c080103d04aa34831008030d100117c8030080006b02ec5c800e0825dbd000c68807e080079d00fd84801e083d697000050802a12f4540030,
  0x8013f9028138803a3d8384000815782c001c08006cd0054b480f20802d65002828800a0800e0911720481b00804ea1004a348204a1f9c40476019be0003401ba9800621140a4003402094c001a05d6b8003c0611e001260804243000e5c80160385c800aa171224005416b7940006999a6000240b25980058a987980014b9e18000228f9964006208006cd0fa118800a080843b001eb4800c029ebc00260834423000500806c0805803012e688040080007f04dfe8809c08104f90005d0807e0800125823ac480120af9500048080122302fdc080440802e5700173881a237b5f4006c0813a03000b9486300809b45000d8c800608048ef03ee508042056274005437a82c003ecd27d8000a0709a4000c080004f6ae2ac808003415c004816e92c004e1f33d000580a1d0000020268f40018,
  0x5dd0c002e1a7a98022801fbd800142949e0004648d374001a080276b007d6080242bfe880046082e4b1000084801e3aa1f0003801aae0002a2758240028080098f0028ec820a0800ae70140e881a00866c800e40800f53148120804240b4ac004e06aac000d208027ef00626c808ea9968000a80223b0000675adac001402d9f400060841ca10000d0803cd789b8005e080085d001bb4805a08000291da3d880240803e3302cdc0802c0808df70025788054080061102aec0804e08005ab006fa4810883fccc005e084a66f0000a8800608021c70078e480360800e950437a0849e080c8ef00272481e008002e304ac04801e0804e8b00895880aa01fd9c00360b193801180800859076d58800e08070330021f480fc12f14c0066050ae8002a174dfc0012080003b0cbae0800a0eef740012114f1800540806265001380808c,
  0x801da701a15480c8080026b09a2dc84b002bf7c007809948ff00001c80220800e2f209af0802008174d30014b080040283c80002080071f286e8c800c0803b3900b92c8058082ce6f00030c802a08001f70618a8801408004b1daedc080460aefb4004e08029110281b8803604a7e4004e1d667000301684b0003c0803c65002f58806201db340018863f54000c423b6c015c0c72d8300000480520801e2f09f81081e05062b001da08a7bfd000024807409dba4003a09210000240800a99004818802a080010d1118f48002021da0001e58405c0190080087100caec81aa752430001a0583b4002836e7cc005a060b880080080292300bdf880760800fb30047048090080889300582c801a1ba37800127da1c4002a0e5c40013002e6e0006008017a502b3e0809808848e30000b0809c02a68802440813ddb001e90818208018d908bdfc803c,
  0x95989c001e0b419810000088036081416700098c801e020c300042081434b0039c480281ca7e40066080440b0310b0800c0802669010ea88078094293900001880303dcdb8003608021e5005f7c810801d3c40128b3aea400220b0a4800b608000b3043bac806c06a4540178082e1ef000ad48176026d28015418d9b0001e0801c4b005a9c800e080d42f00092880460800ad900b19c82a00800eed47378480a40b492c001631eb8800200800fb3001c588042081e8bd0000d48090022594001c090b30700003c8102277a28003608001cd632a0c808c13341400c0026924004208003e500f5f080a0080124125ef90801208014590af9d4800208019c7019bb8809608002c5005fb481720800dc90fc55880201001180066096745500001c802e080026b080075700b6d1004e0366cc000608001cf0cc828805a5f426400120808b0900fab0809c0827c5500010881fa080c77300070c80b8,
  0x4de6d00040af39b0004a080076100b3b48004080a27d00108c8048289c5c006208018b9003400804e080060d0d30f48030080055700380c80160801327001d88800e15812c001e08009a9023080814e080a349006d44807208015c500f900805c081b3b300182880122c5dd4000c4322fc00aeb4c250000608053ab00083c8136080037301d9b8808008003c74f502880c61f16fc03ae08074dd0017f080f604de1c005408065b9009f94803436a5cc004a0809de70001c080100805f0901c320807e4d2e84000c31e4ec00300800a3105f6f4813483cf6c00360d8088022e4e46840034080227500a164805c8da45c00220806fb501b138800c080066518df80801e08003f109b5148012080008902d8a0802408011a70021d88006a8edb4000c08427d5000054802a12fae00054b034a800b608001df01b094823a01b878017208a7b9f0000b480660802f7d00acc8801a,
  0x8020b10027508004089a4800ba02982c00061434d80090bb35a8000c08027a70013b0809e0801087159a94805a08005b318dfa0802e26274c00900807e4700032481589b231c02fa080151f010000801008002f902b0208078080071f15a95080ae1637dc02180bd95c00e4563834003608009c7005ab0801c1181b8000c0811b15000420800608231530005c4800c080016700cd14800c08020e3001254802412f06c002a1c1f88007808001b72ce638803e08004090050e4804e080121f02bc00801e080211300175c80942ed73c001e080166d00576080360db7bc00120802417000690801283955c0014617cb400181e71b40016080044f0055f88026d21a0c000a08000efa2c7f8806c240630000c08005d5c38628808a0803f7903636c80d208001990583e08162173e7404d4080d369000294808c08d80430000148058080fa2500033c8006089bad90000608038,
  0x801e0704b3788024154e00007e080040f011b5c801e0800be9010248803610668c00a8082893f000b64809608025310080a08074b0a628013204f8ec00ee08016d9003a38825a86289404fc2a6da4000e0800829002ef08022030aec000e40235000163f2db4000e0a6528001e1ff67c0018080587301934c804802b9cc003a08007e10c16088030080003d0b94d8800208021950007fc8010080694f000504800c0800449778404800c08010c14b7734801208000ad019500807203909c005a0802d49049ed8804a08002a1030d0c800a0354c000e002e100003006eaa0007c08031d500217881340800097cec440849808055b1007d9081b05309300166b34384000e07377800a8080056500bc4880040672300030082b64f000c90802a08018ad07c8fc80080d07e4001c08017e901feb480b6054ef8000a0800ec309ad34801408000b508000df02354d007e,
  0x80405d000580800a080052701695c8060cfbd84001813020c001e1209c000560802c3900e914800a0837657000480800606d5fc008c0800ed500cd24840e0812239000340820408152650002c880100817321000768804e084193f00015c80120800b65009fd8801e0800a21003534807a0800c890f01e881920222740042080001f1268808040080b9d10054008014080033d006098805e02d0fc000e6a3d000016256a64007208037c90071d08002080351d001784801c080275f015b7c80ae0806e95004d2880240805219000e7080420800e0904bf548006080b3cb008e8080c89b0b90018062993000645c97180012081ac5d000b4c80da08000e9032050804808015b50262c0804c0b1d6801c41c9ee000940810b13000408821608001391a44d48044100008b0997b480b80800cbb0122ac822a0800101080011b10d801007208002e3012e24803c0800e35001eac8012080143b060b80800408012b9008e6880142ff9b00004,
  0x72e1b4006e08046e501b3e0801e080096b052f248054080637f008e64800c044a44007e08008cb3149f880480800b89007678800a080057706eed4809270cb20004c0800f670933d8818204e30402bc21f00c009e2387b00316023b8c00f0080164f008f1c80cc0888e400120800335083658802608022090286648048123964001c4b8ea4001a0346000030080e9e70005e0804802a1f0006a26e83c002608009e31e01d08042080610f00098c801c080120d000f9c803052614c001e080a30100b4788002048934001c08001cd0095c4803208165ef0002f8803c080364d08228084aa080bc770090948006165760000abd4c8c003c0800c2f22d79c803c0800593ba2a8480620231880028080099b15bd48808402490000444f4468003cab1c0000340803001057cd880b4080005312d77080aa8cda0c037c0807a9f00ca14801a081d100018,
  0x80015106798080fc658c98000c1192b000080fb2600096b017e400660804ed100b58880280d39f800600803f0b00dbd881160b589404d8080397d009f3c802046bfa400840816aff00025c800a0656a000201662e000720d5bb401ce080179f12e4e0800c0a3ebe9000008804608195bb00009c80120800cf7082fc88096080060d19dd54803c04ceb400664f97b8003e06353c0036080e7550001c080fc2567c800480803ad5005f68801c080055170f0808018080069d0956d080060801b59016bfc808408125e7000534807a2c37b800305e820801f6286bb404565eda9000ea6d82dc014a3187f8001808004c10118388012080298700a08c802608028310123288042080b38100b23c80102c658c00324315c0007c08a016500004880380800a99260d6880720a3f640006080183702b7c8800c08004a9039370801c157bd8004e,
  0x76bea403ee080004708000bf031f8100ae1ac514001e0ddf88001a080606b009e24800a0a2ba00018080024100d650800202dd64002405774c00a8087dedb000044805208005db7422f08012034b9c0020336e2c0034366d2c004408d07d100001480f057736c00dc080003b080042703e9f50018022a64003208006470034f0802857246000307c2300001a3ccd94005e06177000560d606c001e08002ef033d1880e808008a5a4ca18818e080b80f00121483f405a834000808029d502d0748010081227b00015c80380c169c001604a0e800022e414c00b80800b650983ac807a0800035080009d3480a1005e5ac144000808069650141ac803008000d308002bd035ee50070105e9400120803aeb00645080bc081154f003488802408030c700a6f08030080015b03f29081c0443e500036080035f96108c80380800653022d44807c16959c001e0800107224f408060,
  0x80274d000eb080040819a6f000138803c22f35000180800dfd51e8e080020803b0301228c800cbef054006608132f100018880100801b4f0381a8801208004810768fc80060808eaf000228805a08032cf01c5b4801e0369a8003802e5680052080771d002ff4801a376730004808283c90000a08048859db000420800c3164a20480045bbfcc000808010c12c2bbc803c080109d091eec80d008002391f233c80240800e950025ec80560800a130219f882c40805c6f004d6082ac1382c80034080107902a2a08042080010f06785480300509f40042140ce8001403311001800806d930047b080d209139c001640f38000360ee7940026081ee950002c8803008000d3897f8880a262789c001c1a859c003008000e5032afc809802b5ac001673473000300357f00078048120001e089794500003c80a20800cb3004aa0800c08018670aa778805a2be294029c,
  0x80129700f5948030080145900981c8032217780005424b428001007b408000208fb04006c38237c001c056b140284899ac4009c0800a6f005534804c0f7a6400541031f4004a080247d0011508076082afaf000744806208005db00ff20800c6a2ef8008a088d67f00007c800c0919cbf000014804e32630000b8080b2a900039080620810181000c1c812401f434022408015b50039bc806601fa50001e0855f4002a8f0960009008004c7131740808e08013af022efc805c08010030ae224802e0806b1100021080020829c400160800301a4c820805c0801f9d007858805808150f7002a788026891ee4002808029a70097a480f0084e34900003c80b6083365f0000b082c450a488001c0801b65000930806608001c90568ec802608005e7084388823e080037300786c82f0084c9b70001ac80cc080007108008db023345004011ef8c0024084d31100006c80780800107080010d018625003e,
  0x8037490090f8801697ed4400360877b1f000030801808026270022e08006038514002403b10c00924a8be800c026abf80232036d8c003208001b70728e080040800175011ec880721df52c003c080240b00072c8030080018d01a00480080800b47571fe4808808ba51500009c80560219d00052080159b00d8fc84e006219c0030080116f0f7704801e0813b2f002070802444d22800320891b0500001c8006080114709c47880120816439000d6481540800c9102de0480fc0260ac01760f6548001809aa18008402c8300016083dfaf0001bc8066080136d034b78800e080340f024f14804c085c2c001a08000d30157708012157f540046055f20000e08e264000a080625100405080e610091c002408005bf0057648046080002b0800209558db100420800b2d285eac85243e7164001808279a100009480764462f80020340ce800602ea8d80052,
  0x82aa810003b4803c0b7bf40018026d6c005c13b40c00960221a80234080d06f0040c081ae08001cf015dd4812e08003df010a188052080003b07dd9c80440800cb9004aec800435fb1400421c9530001e1d18ac004405519c0034085017300038480120800053080009d53eb0141a408605510000a8803e080877f00076c803c028c9400180800be1020efc804e06e5180256023e74002015b5040006080017f054500801602952c00fc4cb894008a080003d07ed38804e6c5064001a08047bf01afd8807e084002b00026c800a08000c10f0f7880620800b7b00182c8052080094d00528080122016cc00ba0800ef90051a8801a080258d00995c849e12e10800100800655002598803e01a84c00c61090d0002a080501d000d0c802829816400840806f40050080230b01238c802a080023906ab1080540196e8002abb3a8c002a08013af000ce0803c,
  0x2b8f9401e049060c033c01bae401300800d0f38228480240ee14c0030081357f0006b4801443621c000a080035f27f1b0800208000ad046a3c8016045ea000064eca5c00600800df3015984801412382c009a08001cd0800265010909010477ee7000064c6d84001c05052c001208003b30071e8801208007d31f2c548020074e640054080016f0b47b4824a0800c95022e48811c601b10012a196c2c008c08144850000f480b208004c7cb17e080f2080017b069fec81681ca47c000c0bfb52500000481aa080041b601a8080540a16677000008808208002330517a4805408025cd0dacc4808c08019b104bb8c802804b2ac002a255f30001447b32800640800b6f0b7480800c09cbe8001e0802c9f00e8ec80140800dc914b1b480100803119007c5c807208008e901d4008002557c5401ea0812659002a1881d6c3920c00546307ac00e80801fa50092f480a8,
  0x72e64c015c08005b30e09f4801e04adf0001a060844024c0800053080007f0d2b0d01b6080038b238fe880300695f800340622500050065590001c4746d8000c2d79e00002083601900007c807e029de000040896787000018802a080025701a7b4803045de24001e0800773003a688060080279d002ad8801e1c8084000c63e994000e2f21a80022080cee700054c80fc08028c10d049484820827857000158801810000a31a37c880160301740062080023b1586f880fa08000df080028102b79502a80820e7900079c805203b3d0000e083511100004480b20fedf00060080079d2cc070801e08008bf002afc800e080850d00e188803a080067f0b4e4c802c0812371002ec480360805e490084e0802a0aee0c0016080074b00966080c00800f2501b7208014080ae6b007e58803a08016451a11bc80960804d3300abd8808008001b70213688094086a07900003080c2080064d00ed34819c05991c0134,
  0x800b570097bc807e0805827001f38815008001a5058188801806f9a800e40800a810154808008760bb000360800449137f5c800408053ab000444804a08364fd000638801c02ab700026c38b84003c080aa3b00abdc801808029e90016dc8006bb47b000ba0801471001eac8286080354100177080b43a5138033202ce3c007807df54001808000a308000e3017f75009427d134001e080faed0001e0804855b750007a080bfd50004b481c2080204d00cbc880be044eec000808081df00162480f017e62400160800445006e40800e08039fb006ecc802e038c8800080652a8001c08000e9100e00803689997c002603b4580016080071fc120e480420800257018768802a08320830000cc80380800fa1031084801608004bd012b88800c0801f9d0706b0801216edec007a08167b300029880880801a210086b880360800ed50195fc80620801e3d00e5d8846e080e8e10005d4802e080006103b100c01e,
  0x1814a4047a091f580060080185500096880a60800af108e9a4804a2842280010080017f01fba880720804e2b0166ec80307dd4d400060801e4f005868804282a22c001a08002233c5d2080b85ccd90002c105cf80138121588003c081f9e500019080460800da30124bc800825fe7400a00803a4b0133d480020800565006e50800404ba98004245a68c013408d46ab00007c825c08ff42b000054809e05cff80018080021d0894e88006080603701474480300805d4100050c80cc1f56ac002e07132801260800bcb0287dc835a08169f100034880140846a1d000050800ca5ae58003a02f634001810205400563acf28010201b14c004012eff4008005b324016608187f7000738803c0800fef3a1d00802409198f3000048802c0803cb5000ee080480800167080017502639100901bd250006a080985100120c809e996f20003601fe1c0010,
  0x8000fb0c823c80468bed8000141c2788001c08005931124a0809e14c83c009408007ed00f68482181f457c024c3c5fe400280886059000084803c01c8e4001e0206d000f002f91000200813ba90008b081aa08011830443a480044a89bc000616e9780072cbe71c00a4080219706c5cc81380801279019ab4800408004633a6914803608001675fa5e8802c0ef200001c080005302b818800809df7800546fed5000a8080fcc50001408400444fc00218075530001c0801f39001398804208000fb010044801208011a5013e90803008015490154508066033894000672fe28001a0605140054094964009a08242e90005b8806208003710ea8bc80a208010c901fba08016082af4100020480140833cf1000574802231ad1800e07c4948005a1540f4009408001bb00972c805008001c97dd4948072080446f002578807c086e57f000150804a,
  0x8007b523be34802884cd740012080524b00ca088002043e74020e08080e700fd38822a9c9e54022e292958005a080268f0268cc801803d1d400a6080103d250ff88014082c5d5000050800408004430033d8801e04ddcc00421817580012082e9570007a480721a0520006c08001b1462cd88048114b280060080872f014628828402c4500048083b0c50003e08040080265305bda080ae030b640020bb93dc0028080001f080044f13eb050032197090001e092564001e08005c9013d4880600802bcd005cf8801c080010d08003ad0157e100d8081830b000450817a08038cf06b6c481924e59b801860800c25005e2c806e0f559000301dd610004604e0540002c6b3c0003003b1200016cbb80c0024080004708000970b3f4d002602f960001e019994002e179178002c080377f02c23080be0801b2501053c80205ab50402080800653032514802c,
  0xb490cc005c080073700349c803a08f2680032742e5c003a0800c610064508300080cfd10085b082b2b554d400140803bd1001724802e0800cf704cdb8804e080065b035484800822450c001e0800115529400800a0806dc300f21c8078b96cac0014084f085000154802a0802eb1001280808208e622d00005480b60822c55000070824a08204d9000294813a0ba2a8001808101bd00050880907e9518001c173b80000211a254004608010af023fd0803e08003c70515fc8012081c1000480451c000102a6de0004e080015da2ca2c800603841800ce098267500001480641424f4030c0fa17c02be080062b2757008032080a301000aac8012086dba1000118802801e528005c08033410021108100315d5002cc049df8002408000b3048c10801208023f300434c8006083562100022080420804ded00625c80220800eed02e878800e025cb4000a08011d701ff38800e,
  0x20ca0002c0802e1f00ab38804e0800f95362fa482d40800265080028700aa1d01260800059080010d0458b9020a08065fb012b4c8020124dfc005a080eacb00115080164b4f2c0096c5eed8001208020b90031148002080033b012170805a1ddd4c00d8080098f00b23481c204f53800783d89e8000408002a100f150800612a1c4000c081ed730000fc800203764800280801cf3006af8817a0b897400e41eb70c00fe080092f002c208006364afc00481afa44000a0509d0000606df44000c080020b0e7a2c800e080079f8f0dd0805a14bd54011408039bf033c3483ac081883300012c803610569000320800095046bac802e080001708002778da1d1000c080241702c0588056099fbc100001c80040801c2d004d4c8008aafd5c002a80e6600102494a4401f6080c24d00687080321212940016361b600026080548f00032c804608002a50108788056080137b063fa48004,
  0x80001f08000973d0459005c0801eef003430805e080003b08000e3274bfd001a08005fb1297608016a6ad6c00080fc47c0034080421f0125948014080035fae3c34800c0467fc001c08063c101dcc4806c080263f01287c80120828cbb0000a88042093e9e500000c801226376000440808785000f288070082e8cb0002e880d4080023b2b8bf084a4107a6800be02091c0042082f8bd000468801868f6b8003e02f30c004008360850000cc8072032d1801e81ce328011a080045d6ad944806c08008dd8145ac801608007cd0037b08026252b1400220805761015060802401f608002608145e700090480ca080004f0800095040039005c080008b08000c7072a4100c60804c61012a348076084b8290000d8800223017c002a0800eb71086b0812a0801fff01cc8c80800803661067f1c8040094664500000c80440809fdf001d2480942471dc00fe0804b490034f0803a080ab050079a480126a4bc8002408000a7025290800e4b4e8c000a,
  0x81342d0003e4802a08002570361b08026080337300050c801651298800422de04c002a080461303d920804208016cf00e1fc803e08001d300a46081f8100008b27679080cc03486801da080040f00cf34800a080019900d5f08012080124103825c80d2084d13100025880e60975b07000014801c93018c021868503c00a01deddc00ce374ee8002a05342c001008013ff00327c802a08020c3000a5080300800313080055100ea9100560800bf526b034801008000d310110c808415f384006eb6c4a0000a02427c007a253cd8003023fb78003a09798c001e08052e50299288036041d2400721fc878006801db18021a08013d5000d5c80320a21700028080645d006540808619d27c041403e1640060080142100682c8004080046900cdbc803c08004d501c3ec803608000595707e080440800b6f0133588244037410005a08006a3003714c0720595f80018,
  0x80092f001b2480b0c6cc440048c3d51c02d6126c1000220e9de4004208013f90017b8803e0885a8f000064802801feb40096dbe250005c0800a210196288096d8e234001008009d90019bc80b008031d50028f4815408121a500035481f46af454002ea7b7a0000c08001a3230ce8801208000c5046f14801408005930028dc81600806e4501eeac8056086797900007080101c85d00060080417b00555081921b2a3c006207cdf8035a082067100040c800604d908004208002cf005a64800c08005ab00a18c801ec3e350000c0918c27000038802e08001f73ee2fc80d408003050063bc801c0c09540018080026b25fbcc80080d7194002e0800e5903234080ea01a18401ca0815f350000c88054087e90001c08017c9023928805a0810c4b0000e480da085dedd00005080221d86ec0300080467f01d2d48038080130d03c01c801e03e42000e808002dd0132908066,
  0x8005d578670880440e8af0011808002b34446608012080487900074480ea08017e1000cd881460808cb100067c83fa080177b122ef8800c0803d1900be50804a0e14b400421c8fb801360d85f40078080135d2a78e4805c3efccc0024080169f004564802409c334007cc3f90c0042080e0f3000dc880060805f090014dc805c0fcb4400120801a6901ba30808e1a1a2c0050896f8c0138024434022c08005035d672c800c81dca4002a10ac4000120801565024d5c803e3d7060001e080560b0018ac806a0800bc31fc89080781ab6200048273ab0000203cefc00420800abd01bf588034093420028abe816c0100100002b982cd481860803c11034b00804208022b707d13c816804f0a4003208072a300c6f8800608000a707781c8058080002508003711571dd00b608005510038e0804608008711ec7ec8026080b2c7000218802a08007272f3744806608004190125c8808e,
  0x3bd9c00722c4168007a9aa4d4003608002ab033f38802465068000040969ca30000188054308070007e020a3c000809187a500004480ca1a679000cc0800b9900a458806e081a9a100037c804208003f1090968815408001a50bce50832a037ecc0030088b4e90000e4807e08055670028e08014452de80036080397d05702c8066080545f01378080581b4050004208001af1fed44809609dce0002033e6e00018994e500024083eddd0003e880b208b860d00005480ae0803215000b88829a0e4edc001a0801655003940803a08292c300044480020ad9d800180805689029b78806022a36800723d474c00160800bfb445f98807a080010f08001af10d0b5004e22c4780072080039700b90c820e080729500ab18809847933801fe050c2c001c0800e8f233afc80bc0810f690002a4802408a35c100007480063207580004080232709bd0080360808b930062dc807e,
  0x29152c014208006070181388030080d177001ea8811408473a70000c080f008000610800233026461003805f570002808000bf17d2a080600800c5b00f960805a08ada4003c03a05c002008000ef028dbc802a16d260005a2c7454000608000892ddca08036080628d00041c802235b53001d03ef6300048180000d8a4180c078080044f08fe90802e08177d30000b48014082106d00080c839c08006650627f481d208004fd00a410801e0800481006324804408014d5000b0c805a05267800180800851116288804208e8f400a008014b709c5ac80a20800761035e808084081087d00028880020d6334000402e6d4003e0820a290001908016606bc4006c080003d080015d06f7d50018080e449000864807408058d50145b481720800db75bbd50818e03f3bc023e040428004405fb90006c0e7aa8010008008cb042cd880c8080701f0026a8805e0800dfd0ed384808647c560001e0f44cc00ac,
  0x8008ad00b538802a08009230f1dc48054080a9a3000504801e08003292929e08150080281b0030c080480800d2b47bb30803008000e90228308036082774b0000cc806231fa20002808000fb047c10807e0e493c0038445eac001c170e8c0066080f4630004e0804a4b536c0010bdb2a4001e080021d071730800e1d5054002a1ea0000046080111500a26c80a408111fd0014bc8466024ae001ca08021c1002c44800c01cbc4001804d564002e128dd80002b13b8c0064709e0c0138678bc400e61a71a000c41000035183fa8802c02a2c0008a01dad400300800d81016c9c8070036b7c0026080046302bca0801610dab400060a2438000208008ad00f6a4803c03fafc0064080077900281480c808000b50800355015be5015612282800640801d7d0059a080240800fa3005628800608001c10113348080080048b0057a482bc0800edb05bf148104,
  0x31094000c080085f1677f480700801b4f0098c48042084623b000090804a610ad40006425470000a04c2cc006608043a5000a5080780d6380001208036ad000c24800c08372950000b4802a0801cf9042f308044090f3800480820635000e98801015f8b8001408007d3246ef080b4080089f001fe881cc08032d10045f0800207d47400282c3634003208007f7003f988082080028d0adcdc80fe02ccc8003c06a160028e76ddd400160800137080042500c649001e0919ec001e080001d08004191753e1000c11db28000610d6c4006e08313c90005e0800c08001bb0174f8805846528800560801da500118485940818e03001624803408004c12d1fec8026081300f000110802808002092e5000801e66131400308706cc0030080258100405c8042cf8b80001a08b91ad00001480461692c0006e48524c001e08002e7012818812c33f8b000040805fe70015a88018,
  0x819a930000f880400800e59199878803e0803e8103a334801008006b91d53bc805a08002a5034e18802cb306b000100c3a50005008004e1295c7080d22897cc025c08038050018fc804e54cb28001a0806305013f848016080eaf500052880847681500006095c1fd00000c8090156174002ac9d530001e080f2bf000eac802403000c0030080047f08005f3005fc50002080786d0020a88018080136933954880060e833c00ae08012d1032470806a0c2934023a08004a90182b882662c1ed40010333e34000216bc9800be174024001e082a7fd0002a08098080521b00a1f0805898ac00005c080792500f5f881b608004fd456c048168358bd40100cd049400180942d5300000c802a0801511003be8805008069b30005a8804ed1b46c00301e187400223a8a0800060800c8323f9c480140805dd700ebdc8054080034700e7448058082b4ab000054820a080694f00022883ce,
  0x8000ad1f251c801a193f18003c07f190007e08004a33891a48280071a0c011c03f4ac00dc080020b08003730121a5001e705048009e01ef440046080067f00d920802608000bf080013716d7bd00300801ead0600dc803c08120d70001e481420802737000ca880080800ef948d088814210566c014c080830b000914805ab3c0f8000a01ceb4002479dc94001e080005347de40800208078590002bc805826654400980e261c006c080d7b30003a481e0080166f000e448066091e38020a080e2c1000e2c8100080622700e36481b00f44ac008a1099500072446ab40030024504008c080094d07b1c48046080008b08005e70205f9003005ef08000685b96c000e1f7180003c38fa98002452d840000a080163302406c804212c168005c0801ff31477f080120800821012944805a01baa800820800133080035f018ead011601ed5804bc03ceb0006c,
  0x371358002a0a85a8b00000c80062071c800320330f4003601bb3800120808f1d0080bc8010094e48d00000c80320800f950040a080ac0804e5300034880363628d4005408008531af19c805425dbbc009e080089b080098f001bd100c60804307003b6c8006b27db800100808939000ca880801413f8003c08002b30a4f2080182400d00030080cd81002710800a0800071080036d02619d000c0800313004f148020080005908000611b647d004003afbc005a0cb4f001920800bcf003cb486741e8d140034080092b00339c80540801ecb000c5480842539740054080df2b000abc800858f6b4004608003011788a88042728bbc001408458e300020c809c08002bd0337b4805a60dd900006080161502f7ec8016d138f800082aa058003aaf3a9400020801bef00b4508016040f14003208001af2458a0804c0d723801401f5ae801300804135005e6880840804813004fe08072,
  0x155004005404e024004a0800517024b388034599bb0000c080a2c50001f8801e0803f790060fc801209bb68006ca276e000240801147057438801208c7fc002a67a2e0009c0800acf007f08804e08c5db300002480060800cb303f18080380800aa90340d081080804adb001c0080ba2d305c002a080003533ea68805a0df7a4010c08033a100326481b80808df700349480f022372402a0075e74022e0291800018080ca9d0014908028080001f0800035118801001a080f847003fac8022080055726917880722d7eb400180800043080015141d42d0006080dfb500019881100af258010208037f300d0548006080457700620880460808785004b6c80540812bbd0035048038080082702279c802208085510001b0803c081104d0044b8800c70a1c0003e028234000a03bdf000240806845002d48809ccdb1b000b003e170000401e4f805fa081714f00054c80366a6de80018,
  0x5bd64042c6af7ac004a0801e89002308801e080a2af00019c807e1206b0001c08bb631000018800641a36c00360802cdb00750080200801af30008c08046080062f34f13480ea4a9820000e031ea40016080079f00601880080800c6100149880065806cc00220800e9521bef880aa0819bb500009480060802e97008fa8801e08382d500014c80b4080031d00f38c805a22960000040800cf10b872880025c8f3c003c0801da700175c808408028f7000f7c8198082bc2b00008c801808007e103c8e4800409a7c4006e08001fd09a19080100800fb3004ad0808c080069da075188030c769180102080037105736480725d0670036a0a83e40248080483100e384800c0244040010,
]

theorem S0 : RSFrame.seg 52065285000000 52065285998062 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410414414000114510514114114104144554455515455154105145504115544555155555555545515555555555515555555555555555514555555515555555555514145155554555555515154555555555555555555155154555555555555555555555555545514555555555555555555555555555555555555555555555555554555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065284991808 0x0 D0 7535 = true := by decide +kernel

theorem F : RSFrame.finOK 52065285000000 52065286000000 52065285998062 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410414414000114510514114114104144554455515455154105145504115544555155555555545515555555555515555555555555555514555555515555555555514145155554555555515154555555555555555555155154555555555555555555555555545514555555555555555555555555555555555555555555555555554555555554555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065285 * 1000000 ≤ n → n < 52065286 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065285000000 52065284991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065285 <= b) (hhi : b < 52065286) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065285 52065286 RSData.cov b hb hlo hhi
