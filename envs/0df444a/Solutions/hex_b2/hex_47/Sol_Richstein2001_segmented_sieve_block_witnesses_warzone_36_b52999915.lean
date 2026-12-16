-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999915
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:14:54.815488+00:00
-- url     : https://prove2.me/submissions/bd081671-7dc1-41cf-a335-0f461201578a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999915. Every even n in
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
  0x152f18000608000d324c5d4801e4e4120001e0806ffd0018c4801e32520800b20bc13c002c0f1124001c080037107830c80d40806b2d0003f480307647c40004080189d0ed804801406948400400827ad500024c802a0812f4f00034880b608016af0010848010080085d066714802a5164680098aa8198002e0800dd308f2ec800e080452b0115a08010219b40008c0b168805ac08018f500307082c8029ac000480800115019e3080601925d0000c082b457000408800207aeac001e0800e17001418804e08004e1372b3c805a08c8123000088800a8a14f4001a080011b863c00802a080aaab00baa480160b7780003008dae000680861d00040b9883000060821ca300008480501175fc0060080202d00399480823e1660001e0fd7dc00080ce89a100000480067ce428001008023590028c8805c1762d000280b7f601634,
  0x4a45c005a200af8000a0801537110bd4804408001a500ed04801e080067f076990803c032e2800040821029000570800237d36c002e0801b470e5a108048080300d010d40803008002e70140a08018080006b0ea39080060803fdd001374801418784c00720490a803b41b34f0013e046eec00b832475c02f408001cd08fdcc8048080035fbda35cc0440807dbd00de94800a08000650f8070804a08004eb152eb4800408011690025a4801405b1d4001e080bb9100a3108028148e60002a08003b308a17480140800a7b04bd34806408000890d8cfc805408007d300261c801a0818251000140800c0800a6706fbd880d00800a21003318805c03451001c002dc300062080f079006064806603b240001c029ef80032ce0efc004c4320fc002c080280300061c804847da24003419944c01ce375a2000382e577002020806cf500026482ca080224b0724088038,
  0xc9692c00221352e80012084046500045c801a30bed000465f601c000e0800071b0ab38804c0800b5104ca7080140802b3f010078801008028d500b5c8805a082ae0f000084801875f57c0048080422901eb04809608000fb655248800c086d93d000030804e080031357eff4800c0802ff902085c83f80205dc011a33605800ee08001af034f8c80ea0804ac300055880b0080262900d5f8831608108c700480c802c08036e9007dbc8016c32d4800308ea028003c08000fbc75c60800c08168ad0001f880380297e8000a080010f08001b702277d000808034f101d24c80360802c2f0012b8800a02fdcc00027ca7b000060b3fec004608052ab001ab880a40800985008bf082800800a7b5c145081a4081014b0008b8853a080013901de748008080c83f000c94800a08003d101f3b080a815bbe00014031828000c0803e2f00046080667a950c000c08055510012bc800a08014e3063be880320804c0d0115fc8024,
  0x908c780066323324006c080044505a0c48378418a840022324480003c23d468003c08fbf6f000030803008002a5007b30806c0800577a0543880085d48b8005e080fe57005acc82420800f290e27988118080003b292818802c0ca280007208044db00073480283759b4012e08046d50045b081ec084f49500005880063297940022120e8800240800713029280801e05232c00cc08004ff0038c4801403453400340800dc70a4a6c809c08002ef01889480da01baf0006a18d1c4000e0802923004840814e0806d7b00249c801408005990358dc80121038f80030080e357003d58802e7aab1c0012074088014c03982001961f6b0c0032082eda70000508216081b21100010c8300232a2c0088030f3c016a0802d430134c08012080118100164c802e0d6140007803b4f00006086fc4003e08006b9033bd8801c08010b10031b08032,
  0x2ec3b400dc031cd400de09d0e010000188006080334700daac806e15bf300072080230b00614c806c0806fa300ff5c802e0800641a27ff8800208001f7133abc80480800089080028d01c8c5001c09ff24001423aa64001e0800ec3001fb8802a080206307cf7c805a0800b65002c80804c081906100079880de047ff4029408001d3143bec832a08007cf0040b0808003fd30002808183a100066080500800aa90037c08084080003b2a500880120800295077ef48042becb10001008000d30d33b08002063fa4003c039754002e081a0a7000a988086080a1ad007e44800c08001fd0eb7b4809a9f15c0002c0ae203b000008800a160ac4004218d830001e0805815018ec4800ea38f88003c08003971ba900808843df70029408006a10025688020080049d1ab418804e0c32359000004800668b3a0001c08003a901ce188024063c6000840837141000528808c081dd970001408048105dd0012c,
  0x800b03002da0800c031c48000c08009ad08a9b080420801aff003034838e9e11500156080496302d0cc807405d074000602359000580800ed5041d0080240800653012c18802008001cf00f3e8804865af9800420809b2700285480be0801e8900ef58800603ba0c00aa041f0800604c0ce8001e0e4b24000c0894140012100001d5ad9d0805416277800240258a00076057744011c08018fd014b3c81f6080044f0189f0801808001b1047b20802a080000b199704800e12fdf0005aa7938c009008005950045dc80180baa84002a0830c67000548803008012df02d158806abf553c008608004c7042598807e833414001e08022bd06bb608016080062f0121ec80720803899008910811608079910005e48460cbab04001205a3c0002a0800107080040f00e6ad004808033fd0099cc803803b63c00460ac26000180800419cccab0810a0233840138,
  0x800b6f0212dc800c0800eb76c3c248062080043f00cf80801c04e43800242b5f00002c080570b0016b880fc08020270527b08322b1197402400ed84c02000f2e7c003008022090103cc80060bf4800088080092b2733f0804a58657c0010032c94003c0818d4500038480780472d4001818168c003817c26c004008510c5000054804222e930007a5841bc008808098bf00159c803808014cb201de480100800b99007bfc8044080010108002e301439d00285445e4008c06286c007e08194570005b0823e072a8c000e08019b100209885fa0800551003a0480a008783af000024801419745c001208028ed02c7b8800a0a305c005cbd35cc002408030670070ac801005532c0012874bc0005605e0f4004c08009358a2814804208000f10d027880fc080003b1ae800800ca9a5c800ba0825bcb00012c802608004b10791c8800c08735dd0001908078,
  0x537844002e138ff001680800fef002f40818e02c80404027b36a000f62257fc01080801b6b0a196c800c08003f500698c801c080335b00621c803872848c002e50df48004808026650188b8804208006ad3de6e480ce2e2ba8001c9d2720009c08006c5018e5880148486c0007e08021d70965d4802232520000560800827008ef48022087176500003080508941f0005e10000177efd4480120804d95006810801e1f03ec002c2d3d9400041a2d940734080a7bf0006448066080d9ff0064c0808208007371e825c8014026834005a1e81e000060800f4d01744480180800185080028703867500181d12cc000a08008ef03ac20805490cfd8003003c528000c082266d000cc0804e08022910158c4801408001cd014a14802a8fdc38002e0806c3500024c8036081b4d90011a0801e04ec54008a08002f9519e10800208018c101df2c803063eaac0028,
  0x1cb92c03a208002a1017f80804c08267ef0004688038065b180010081b14900034880021d8eec01d2049d10006e6f097c0022ccacb001ce45cf2400ba080065300348080c20803d1b0027f48006020710001601c22401020eb140002c080cb09003b188018039bd800e208190330016d4803249e950001e080010d5bdf3c802202a6f0000c0800191080038b00a399001e055974000c035cc4004eca5be8002c080077902411080c40805b01000348821e6cc85400a8080077300283c800a0800be10bbb48803c06027003860800fa3000f0480160eb8a8003008003350800551009d39006e08003050acedc800a0806c19009a98803e08000a708000ad6482750094080114707196480240802b8d0005f48054080686b0013d4811008049b50223548024270bb4008e080018d52c4d0802408000c14248a8803e1a28f4000a0804165019ed88078080080f125ef8c068080526d0067a88036,
  0x802a010524c880340f04b0000e08000d303bf2c800408005bf032904807803c26400d20800239113aa8811a08001af01296c800208196d3001240801c0800647006798805a1359fc000e65c128001203289c000c17b444002208011d1002ef8800c0efa6000860c92691000004805e34cfc80038030cf8003c080753b000790801e04307c00362d85b800422a076c004e0804a57000ab880a602a624002a0806ef900c0a8815299960401420e682003200800061042d60801c0800527004488806e0800be100de5c804c0444cc0026080010d46fce880ba0820f0b0004dc802208010a5032790806e080170f0c279480e4080022301ff54812c08130910030d48030bcd74c00640801cf90016a4811a0253c8000c08000ad03fa80803c075d9800066c16ec004208152d70021a8800e353444001608000ef01d1f0801e081551b0022ec800c280000740a184c08c,
  0x8569ef0002a48088081937900164481860800337144d80810205927401b808177b50023bc802e08e2d27000030801e0501840036080028d086aa8800eb94124003c080025701abcc8066081cbe3000b0880580d330800bc0825363000280800c01f778005a0cebdc0006041998027013b1d8019208037d500e3ec804608002b301f45880360900b4000608003b9080042700d86100080800dff013090801c08029d701fd88801872a1880006093e0400440a4fbc004235d0700010081c2dd0004b0803630fd44001e0800883001cf8803c14685000240223f8010808e9ae900004880b4080071301143080a46d770800240801543003b80801c08013ff21b7a88042aa37240006040db800120829f650001bc80a2080010712e1f080380800b2306e320800ac80ba4000e0e6ab0005408019ed179ca8802a0809acf009b8c80f40a199c100000c86b6080409102ae608024,
  0x800aed01681480ae02e00001260285ac014a01b0e0004c34ff980018300348000c08001e7594840800c08002870c13388074047240000608002d706c17c802803adc4005a0804a6b00cb1080ec0269f802bc7d5aa000aac51494000a7fbb88000c18ada0010a08168e30002a4804829ab6c00d6b7f21000180825fa5000060803e1b173c00180df75c00c60280e8006466bd6002305a1d80002427e2580052080c09100074480840357240074085862b00007c8034081e0a90003fc80360eadb0007201adcc0002080007f049e08804808061f10004b8806c08015bb00398080c0080035900bc0080f00800665036da081982afa30005e080bafd0001bc80ae0801d0903d0988110080bdef00039880cc0801777004ee0801c67bb88006c095b5000480b418000420856c87000144806608213850000f0804a,
  0xb38ac000c08047bf040094804e07f958004c080018504d3d080180800c6d1280a0806e080360700a9048048080572302299c802404e58400182147e4001e0801edd001100805a45c55c000614d340007c67ee58009203cf8c001608121570001f8830e09943c00a80840fed0004e4800c0bf232d00000480c408005811daf9c80485ee0b400240819ec500009c801a080038b0597a0807e0201d4002a09f250007e14135c00fa0833cd700012083540844437000348805a0824605000294803c1f1ea400180800b9b0047948006080037300c5d08054025128003008022a3007cf8801408020c5146d20804801ddb000580801cf30a61a080122d77c4003008004d500b06480020802c5704e688801808086a5001418823830caf801406b10f8001e08002c5192e14806417606400ce0803a51036c5880820800cbb04551c80920800fe9000fb081a80800c250043e08002,
  0x4c808c000a08050fb00175880260800dab0dc094802808001f36e637c802a62fb68002c080033516d0908004216e58000808008f90ff898815408007bb002df0801202ada4037a04c2b802c808001850413e88072236c7c00540807a2d000234801e14d600001408002bd0878f8800a04af64000c03a58400680805ebb00061c804e022e40000a48bba4005c081b6010000f480ee080606b0050e8819211c4cc0014080013708001b108033d003c2f95ac001e0803d190126e8804e98e36400240b64440006369e9801660801e0b012edc80a808040b10004ec8474080538100df5c80120800d13001380802c15bd58000c0a4061300001080186a83e000340808dcb003048804e0813a9900033c8050080440900074c800c080016f01048c8052067f80002608024a10009ec808408180730012a4814802e4dc01260801dd7004950802c0d7f380082080316d00fe7c802c,
  0xadd630026c080220900d8b880180801a8900b8788060080398b06d5388084c23000004e080006b021944804e08000b508000f1078059000c081c45100019080400364b0001808003710d860080740805a0d002d08801e085b91300011c819612813001b601c5b4015e026c480066080032900e114804050ecd400f00800a61008094801a08003ad010e28806c0d04b00046080036d2a3da4800208011ef0042408016083cc4d00036c802a01ee40000804dbd0000a09bed2500000c80560800de701961080240800b11001fd88046038094003233c02800060800869002fe4804e080961f0004d08142036a740234080247d000f0c81b20d49c003d6081f7ad00012c80502df62c001e0803aeb000488806408002ef027ab080620800d793edf04800a0bef08002c7b79c0003402437800129ec4cc0026027da8001e0803cf7008c3c801c0d1154002008007790088f48054,
  0xe7fdc00120c7eb80034030a5000743f9968002808001b10b1fa880aa08e9e070000148052080008b03d3e080c80801b9d0009d0805a04bc4c0070114f6c017a0800d3f06ade8806618cda4013202ce980020d2ac78008a3cd174005808006c5057b7c825a080d3c900032081bc01d4b8010c093f50500003080300800b3f00249080b603430c011822fee400740aec6400184063b4001208004e1d883f8801e4792e400340831ddb0001d4807408913f100002c806058437400283578dc008a080cbff0001388066022cd4002608000df080016108f5f1003a0820c7d00012c801eb27820006610ca7c005608013c30024288034080001f080017f5337c1003cdd1dc8015c143910045c62aa68000608001151d70548026a8b78000100317a000680800a99006850804808034f1000500801c08006a3015d9880a208081af009b64805a,
  0xc3ba3c0038128cec00785a34ac006c04717400a233a4180040080664d00f2e88002080147104c1e4812c0803a4b010a2c802a041ae8002e04edd4002a41b518021e080116303aa6c80ee08000bf0d11f0807aac61d40124033a8c01bc01e57c00562bdc30001c0974ab100001880320800a8b003b8c804c074ae403121f126800140906613000010800a1bd2cc000e6ce5c00028080012508003fd011791005008861001360801d21000b34800e0800ce32b2f58801210ec440040080047f09f954806c0807c1b0001d483e6080665b001b80804008000a70c840080260800745001f6480122d7f30000a0800eef01a5a480fe0803f0d00c28080100800233018ba08018080169303d47080180809517000300802008081df0008c080180951d0004c48faf801ca080a64b00181481ce0b7098015c08102590007908004bf8a580044080013711dc808072,
  0x80dbb9001570801c08287ff0008888006beb714005a0248e8003208012af0047d4821c08005d511fa6480dc4af55c004a080121f0383f0801c08016d9005208803008317c5000048801416561000480800373569c80803408007db48100880420813019000ef4801402c1c40040b9bd34006c3395dc006e16550800481e5ff80226020f7c0026080062f8c05f0800c080038b03f578808802b69804560237fc000608002d7006e7080929c6d3c001c080a295005d3c801a08054110090a0806c3faaa80012080003b84b084c01808010795ae8fc803c0800ef904e47c8012bc74a800340802d4300693080f00806e3b00027081981180e0001e08018d70013bc802a0801b550238b0802602bdb400120800907c06f2080d201e4c4005e080598900090081260b9814000e080247d001f88800c080130700bf80801cb9f08800200d1fc800060801a2f0049ac801c,
  0x493290002c08009590223e8801c08000df01518080900802ba50b9220805a02715c005a0814f5d0000d880da0802f1100322481960800b29074c88827c0800e09019ce080600800223010c2080540802b8d00082880380a3c78004e4f762c002a080132d06d0d8801202f17c003608004a900d198803c080017f1369308012469934003c08011d70c17b4803c083da0300008c809a08005fb13dbf8800e080010143da2c800c080451100305c801e322be8003c0878200064080040701ccc88014085d6f50001908036453ba400121b8ba0018408006d30d73e8804e08032cf005c7c802409a677d00000c8006080669b01d8f880142bfe8000640800c91069528800c08001b1015960804e08007c3393d5c802a08042850005d082120806e81002054804608001c101710080da49712c000a84db18004eb4543c00140805147009c3483a802f16401180e1aec00ce92baa8002a083df4002a,
  0x800a2101181c80061f0b2800360800f9547ad1c80460a266000080327d00052442fbc003017604c00023b87780096081aebd000524802a08020b90254f8807608008710f609c80ec0806a3d0029248006021248002e0806c8f004344800c0803145008e74800606b71800cc080080f0386a0806208003a909237481a80800175283eb483ce071c9002702046b0000c0800e4b1dc7f8806a101a6c00727a16000030284fa0001413f2f80016080121f003d1480240801f9704680c8048080d6a5000444801410afd4019208011451ee6f8809c01c7f0000c080022d03e8a88012080132700247c801c08002f9033a5c800e0800185012620808a078794001c08074a7019434800c590484000c0800d4f0482ac805a08000f108004cd02bd71003c0da98800300fa938004803f7080008080036d01a888807c08cac0019869147001f205715c004e,
  0x10b538001e55c69c0052100002f738b28801a0808f6900097480040800b0300dc5c8054080033b08b92c80023136c0001e9469ac000a0800e75004650808a080057760d62c80421408f800240803d0d011850805408001b1437c58813e02c9040030029ff4000e1c77b0005808000ef080026905dcc1006c3d70e8002a0da31c013e1d7b5800982de54806b8b1c168008008007c951b828801c08000b308002dd069fc100060804d41003dbc8030026d840012080c137000c30800201c2340010080715900075c80200d4ef4001e2404f00082080077304e8f48018791d9c001a493658004608008f5003084800208006f7008e48802401d9500016100000dc7ca7c811c0803ae5006c7c806a03c8e8040e023d3c05342e60bc00120800cf7002cd0800e080285106ba7c800a0800125c85d408008080d0ab0014f0803c0801039001298801808006530027f88012,
  0x233ae8004e2d5a5c0004080113902049c8008080fd6700251c8012080019113ee208006025c0400303b9ecc01247eb5d4074c8756e4000a0801d5d020f4080203140000004cfa158006602cf4c00145802dc001208003df089ea0800c033fb8004e08bb2c006a080c01900592880860804c7300ddb48018029a74005a1da42800281de488001a091b415000034804801a7d4005856961c00380804adb002fd4800a04176000180800ad9089310804a0800b992ef9ac80420a08b8003408001eb01923080080c32e0000a0813c69000414808405669400024cce40004e1fec440064080006703e0948050b10bfc000a1ffba8004a08a551b000034803c0800ae52c2db4841a08065a5005c18829408420ad000040806c774a88004c0277b0002c2fdf88004e0805abb000fdc801c080011b026004800e,
  0x80038b080094f00479104e008ee939000010807c0800827004de8804e02d99c00300804d0f000a4480d20800305006c7880208a194800040800a8101089080060438b400487fc92c00301cc9ec003214a91000280837f670003c0803c027fd800c208012410010c4809c0800b1100a1548028080605f00030c802c0800de500119c8060bdad440036101ed800100800d4f0043f880120800a390acb3c80420800a1303d7d0807e060fcc004ab861600040100002907f1a080725c352c00aa0356a800de08058f9021814801e0802047000850801c0805539000dc880060ab232300000c807e080057704dd30801808013690036c0806008000476aae80808a080281b08ce2c80383d7bfc0046080020b08003ad01b931003e08003290141a4801ca22f34000c08001d388889480cc2658fc0030080120d0ba62480a86456540078080675100099c8156089d3d30000c080a80593d0017a08021f1021bac8002,
  0x1e0fa8006202fecc000a0800b0303417080023db5fc001e461a10000c08008bd51dfe8801025f008005c080012501d020800c080422300c478802e15dc2c00b6083b2670007008096080a5df001dbc801c0a90ec000e081833d000f8080586b74b0022408002d700dc78801cafabb0000e0b793e5000004806c0a0d72700001480780801387001a2c802208018eb17947880bc080096b574570838a08238330012ec801e080b23f000220823a02eabc000402a4740032990280002a08003a108004190066f50004083cd2d000444802a1fc2f000300966003000030804233b7e4004403b8fc002e08026c302c928805c08001750bb7b080466d374c008a0877dd7000030801808000c197bd80802a2ec074001a897cb8000a3f285c00360801b7f006e888024173130008a08000b308000df01f68d005a0804d81003198800643d31c01320801f1b00a75880b6094348b00001c813e,
  0x80043f008190802608246a1000dac801c27e394000c0801d7103c294802012065c004e17edc8003abe7c940108080d5c7003f248030080038f02d5dc802a080076100360080020ffebc00d80800fef00312480180817eb5001bd4803603b930003406100800020800c610036bc808208004eb86eec08116277f7c019208007d32cbd50848002aeb001c8080001f0a8020801e084cf6f00008c8070083c9e5000054802a0800b290279f0801e08063f500066c801801dbbc005a4f1df00032021c2c00040801c2b00a2fc80240703ec00020809e51004a3880480802b3d06b8e88012025ef4003007121c001608d9780026080cbd500091480b4058024001002d57c0012102f60003004308001700800509008260809a080040900aaf4813408bb8cb00008c810c065244023a2d9888025ab6c27c01120829a7100012080b408066f5024c1880a8,
  0x8001010161e4802a0800c3100b9008016092ce9300000c804456e4ec007808000c70338748046080207d0991b08176144dcc027003d6f402fa080008908903082762d592400840e4ae4002a080c211000cc88010068cb8002a08080db0066b48006080061f1ad6a88014c241a000169b2e5400120236d000481bc2400048081d15b001650800c1831f800445cc2f00058080064d06342080120c48b400e0080480b0119b480940497dc00783285fc001209c3c0001e08208e70001ec805a0809e95000330800c08f68800363e940c00548895fc002a080230300cb7080180801d7b05e860800e080811900fae4801e08057a1001598806401c380009802ef90008a0800cf7010934801e0800167012100805a082411b001184808e08236f30004b0813a01e5fc01364f791004326288cc017408000612ca4d4800808008050057748022,
  0x52bfd400180e1ddc001e08da185000068803681fe540004080033d0473ac80789e4894001e364968010a0cc2b4001008006f19e7d2c8038093544001e080139f12e558802a4fff3c001608035bf01bca8801e38c5a4007208005a70336188060083ff77000498803007c7880008080006d02636880460800065151a948036087c7b7000060801e0804133029094800e085406b000038807c06db30012e0e44c4000608004cf02433880ac1ef9f0006e080285d00691c808808008ad01623c8296080a1e30005788004080b4c70027f0809c0829e99000078808a08003050056ac80960840aff0000a8804868a498003c080f0430002d083c208018770f3e0c80424477280024030c20004c14cc8800020381a4000c0c19a370000048036081b121000a40802e082be19000054810213d9a00096080296f00183c8042384ab000320672c4002815dd040014,
  0x7e41cc0018025b04001c6beb840044080069d01cc648072080155f029da0801008000bf351d80806e35de14003073e634003608001510d54e88064080229f000ab0801e0801ee3001ca4802015b104002401a91400548e927c00300c0a7c002a051fb000120353b4002e0d32300002080e4af0006f48052a7bc38017408002a10071a0804e08261890000cc828808026050005dc868408000df0183fc800c152a8400200802e330055348006080177b001238800408070ab005340807809410dd00003080380acea000060802ab9000994800a23a6c00014439af8000608010e70c2bb48018080067900bb2480421a4938004808013430061d8804e36b8ac0058089365b000084802008003e500c224800401de2c0042d854f000f2080210d000dcc815a0800b1b46597885ea0c298fb000004816e081ba010001588016080397d056e8c800c4270bc0008,
  0x800925653400802a082136b00114c801e08101bf000b10801a080157d00715c800a0267780002080089b248c0c800608007ed003308807e08019c702201c804251da3800d00806f8501b9a881a6ba1ae400ee06ea30005c0807cf70008988048080067900ce08804c080244101d2b0801808002810974408038236a50004c0800aed00580882a870d1c800881530d8002a083091d000174801408002510082048190080a2a90003cc815008038330495e480540812b99001314801e08dc057000048800208026dd000de4804208045af00d930811a080576d00448c802416fe64000c080201b0230b48118c674c4003e1c0a3000246c2ab8011a2c5574005491327c005a034108001c080078b009360800c08223a5000be8800610dde4000e040c600082132c3c001a03243801840e6d60020408ca5f500001882d008001d3080033704e919030c01d0a000300d68c00026,
  0x8020ef001798826a080babf00029c801e224ed8000408000292d54f08014024a88000a0800515007af48002085220d00007080d003b7f00198ba6a80003e8a8b0400520208e000320800dcd2e19448010080009708004250415150012cdfdb8000e800ecc008e0801a51102a808050080298300392082f80806d0009e09b3e400e857911401f2080008908000c539ae01002a036f84004408004a30040b4807808000ef019fcc800a4654e000ce01db6c003c0800277056a1c8028c67c5c002008007bb16f6ac80a831417c00246dbd6c002e03d518004a04679c00229fd4100200050a500052a7553c00660819bb50018c0803641642400a408016f71f82bc80de08003710152f0807c1147f800b008065390005a8808a18e14401140812ab700050c828c027b6400d2cd0c80005406109800604ba848000c,
  0x8002d7005940803808024dd000af0805205267401b68b7f40002008005fb01c60080660452b401b40803d9d00585c805408010b101137c802c080280d03a27480282ca174001408029bf00403c809621de9800c001eed800e408019ab000ee0818a08001cd03c66c815e080163d01543080e824cb4001280802dd304d9908016080619300677480300800dbd479f64805c082a79d00013c80ba1a2be8000418d9b000c601bb34001e08000c5080029306a339003008002a5005658804803a45802c408083cb010050803277381c001888b1b400240829da300038c807e08000b301b8f880222268b400020801b2f0c6890804024e2b000aeab68ac01c40804c0101bd3c83660834c310000a0800a07bc3c002008013bb37c21c80760800611201a20803c08005770079688014080004f1e71c0800a1106ac00de18000074a6790803e08c0e5300007c802401a144008e0801931007e308134,
  0x43afa40028080018d0110c4810a517828009a56ca3c00d24f206000a208013811109ac804a35ff0800062cb0e4011209a2d8015608051a3000384826c080130d0034e4829208000350b82f0801808014e302cac0802001cb80001e080405d011f24808a080015b7a6530801208015670b334480309bc57c002e0802d9d00ab3080420800be901f1948066080334100120080fc0864da1000048804a08009a3005684800408000bf267ef4801a0a2f88002e5119d4018208005ad080079d00287900b43cd57000fc5325f801780450480072204e94005a08016970f90308140080002f1fb29080d00804c9302a3f0823c0802a73001528806008c4b80022341a3c0008080021d0edcec803a5fb170005608f06b500001c800a0801085002790800e080025f017f6c800a0801fe7010b60813208037c9007b6c82f61c9b10000a09c38400740f6c44003404716c0036,
  0x844bd50001cc802a0802969000ef880420803c89001b2c808202e7d00060080035501a2b080301a86b0004408000ad080018501d2b9002a0c265400640809d5500026480320804ecd01fbb8803a080094959bbcc807a08e3b45000020801611f8d40024080298301188c802c080040f00753480040f80c400b0080004f080028d0852bd00060840b110000a081a408005b307b09883be08068e101a244805a081b803000108842e2489ec00340827cf7000294802a081abe5000f3080261ea564000c0812d55001394802822eb640062080062f02e2988022036c0c0026d76b88000c080aca900c91080101f4cd00012080595700849c801a0808a800948ca270002a08010e700bcdc8006080410b004dd08044080003d3ac17880de04f0c4005208034af00457880080208780036080040761d91480d20977a80004080e653000de080360388d4000c080335b0008048012d647d8002008af58004e,
  0x8001e700e514802a0800fb3001380800603825c006608001915efab8801e826884001208000b30236b8800808d1480036080e66f005c8480821dbba8005005cc4801600800d810f6df882d00e4a08039c08086a5014d90819e0800e8f0841748002081a2f3000290803610f9cc0004050e5c001a08016550012b88048438898001808000b309b06880040827d390000608060080032b0f4aa0802492056800aa08212c005a7ca330004e080bef30001e480480804b0b0010f4800401cb3c004e0800463018c0080800ee700005408191b9000ea8801008000df08752880440806929006350800617ec540024a9c16c002a099fc8000a080230313215c8084080078b363d2c818201ef28048c0803631039550805a049e1401c008012b5123bc480420800815052278802c05c140001c0800e7d0142f8806c0805381002070805a08014cb002214808608000590394708012,
  0x8007bb18a208801e0db1c4000c08014990960dc80480809031000dc4804613cf98002a080013d0d3b8480249b29a400140800b6514ca9480760b23c80024080074f006960807e774bc40012a7ed40003c08000ad0800935015769007e08001df035acc8008080044500b7a4802e2751600380026d20024008001a508001d30d6ba102761959ec006601d7280010080adf90014e8805a080020b05e134802a080044f0f0f00800e02d82c00400800bc30750fc80020a2b20001c08000e90800295017e9900540800301080042700c781005008001cf5e50e0803c0801c8d0cd2c8804c122d30000c337458003008011a5002ce8802c0805917000d00805257c7d4003c08018f5001a9480300217bc0030456f3c00626c9220001e0823f93000134807c0804dc9004014801e08000ef702c30803c0c56580024232b90002c08447d9000038801008016b5164688802a080036d3940a4801258efc00036,
  0x82334b0000ec805a0800829011638804c0316500012080107903b43c80420526f8003c05a630004a0ecccc001008002ef092394800694cd700014080005308e558800a632bbc000e0807f610005a8802208128a1000cb4803e0801145006ce880460800fa309e3f4813a10a8b800c427213004fec3737400ae080052900754880d8022c080066080013d0689ac802c080245f01c66c80a82b64a40034c9134400260736a0001608009250050f48042113370000e08000c52de564801c080024b00ab9c813408052ab00143c80040800c0700ffcc800e0800397070db0800c046d48000c0805a3b008420802a0c6d9c022c08047c3000ce480e609918801920801b91191c9c8334080017508001a301a01d0008dbd774001c13586400c2235310003c08004a3012c88800a0e3ba400127d56e000260300dc003c081772b00289c8124021f0c0026,
  0xa0ac50000a72825c00140806ef3006934800a0800d1f02ef20800283c5dc004291101800280662880152080040f0d1954805465fccc06f078ca04002a08005d1026098801e080062b029aa4803ad278d8001e0800a630fe00480d208057d3000b88801e09429c100000c800e2308a000a601b78c006045558c003220c8100064080e9ef0067688014080022301eac080060253dc000408001af00c3e480366fe4c0000c08002651c7c5880a208005171ea7ac800c0800f0d06d5fc803c71490c002408001750b80ec800c1501d400661384f8011608034010857fc80b4080095f010c6c8250096da400b45b293c0464532904005212eee00008030d7000420803b8100b614802408011ef002a1c8052086bfcf000120801e08003cb00bab4803008004cf0a691480900842eb700042c80120800407080051500444100200804fcf035000806c2edff80066,
  0x5c45002a42984b80356098d2c02ac080008308005110499dd00060801e071976d880280bfa780054080a757001020801e0801da5001bcc806207b7a00036080fe2700589c804c08007cd001e3c809008002090094a4800608a0baf0000f0800c0825b29000318803004ec7800780c3ca8000e0802ce3001f9480c6dde660006608010bb010e1c802e581e98006e8a8cfc007c08364d30000e4808c3e1e0c006a0803a2700205880d208000e501aff48002291af0000603d624006408020fb001014802c81c95c012a5f4ab004fe1824fc016207b9f0002632bc84002208051110009c08018021bd0000e153ea400a808012df0014b4805a100003b5e7590803408af4110000a880c0080326f000a98800e47f834001e0801f4b00a9f0802401bde800060800125205634801e08005bf006d60803a50640c007e45f9f000120260c4006e,
  0x80bd9b0044d8833c08002516df100842603ff74000c03e62c0046080007f08003730eac31008a0806fbf00078c808002e23400161101f0004208018c1000ef48014080179b199afc8022258de0000608286d5000114801e08000e90800265015439010a08002f914d00481620800d03001c4080040cc4f800320829eed00016c800c0800869001ab480100b115c0018233064000601de20001808059030012308006080683f000fb4800c085338d000354801a080010d0b9b4880040800337d101908290080ccd100035085d608010f3001f0c801c0573b4001e08053830048308066080cea500237c80060afd2800f008007cf0edd08803808009a90031b8801008000673f40f8801808008330047e8803208020510cea748006081dd9b00039880168c9c64003202c1b801020800bc30785b480180800293147cdc80282a729c0008080bbb1000344802e08005110030d88018080e1fd001db88030074bf80008081bf37000238812c,
  0x80067901e420801808000493f54f0814a08001b10a91ac803c08b22400680801583001e94802e089c42b00004880a208004eb0149c480d208000df38031080f00851b1b0002d080720800be170a94c80381c4044002a0802db5014458802a08008dd0288148054080475d002be4801008006d300870c801a08000c708004430133a90072896fb400120348d0004808067cd007a2080120371ec00109232740098081ba39001234801c080b11f0005ac804208003f5008e5080920b9b7c02ac086a6b100010c8468080076100884c801208001370698c0805808000710356d08114080013d098748806c287e50008c6c53f80012083b26100008c809a0c7fe0001a358b94001e0800449396e30801cc21d38003608004e101fbcc80383fba04004608023f3007c50800c0800c9d2498e8805a082187d0003fc802605c488002a0807beb001d7480520fbe80002a08006d900a9bc807e08001852206508048c1eae00014,
  0xbdfd70000404e498005c01d6f0001c0e68f8003c080008306510080206eb040000a1397640044080063da1810c802e081744f000a08804e4c602c009e0273d0000a0804c33000384801814978400742b1f240120080067f1d110c8022080024108002e700cfc10024024c78004208008bf00ff9c80960811f3900064880e6084c6b10003dc85860801813028d108024525138001e081a165001254800e081907b001e70802a08002d7080065500709500280800dd3065a5480e00805cc3004e8c802e08000c702ffd080266a07e400420812271000340800a1bdfa400440825fc900016c808e080011b039018804e01b2dc0062319c78001808011ef100538804008005e70061c880f056e7b800200800a6105372880120e7d94000a0fc42000060800259080026b0353950030083178300015c8038307d8c000c0800eef002f448246080227f0018e082e6085fbc003808061c70007e48022,
  0x2c6380004008002d768400080200800b29006ec0810008007cf02cc40806c08005f3036378806e080058f051fbc800a080ade7005ec8807208012af033fb4804404818400040804a5d00a50c81e805d22c0094080e8510006cc862a082f1a30004688018080119b01db68805607a03c0004048e64008a0800f07008ac0800e080285b00e1ac80820800bb7021360803008000530b85c0800c08000b5038fe8803c0803c430003f080bc08042d30020d8805264cfa400260707a8001208073df00355c80520800d2b51960080621b51d4001208007e1003cf880180416f800104fce1800a409db80004646c6bc001a1e4040002a356204003603c200003c08058d50006588012a265cc0016098f4eb000018808c08011050039e081d414a0f800f00801c99001fd8851c06b12000700804859003780801e0d75a4002a080017b08001d300e311000e0800dc734c0dc80e2080038b02f9108050,
  0x11c89400828991a8005408002590800295007a1100060802f830024cc80300809de70001d4804808006d36a2f84811c12422c005e080001d080045d2370010302080d40f001b74807e0803217003100827c08028bb000668810208002c515d24c80280802cdb000dbc800e08b688000a0801ad7000b1c800c3f7ecc003008000b5c8a96c80120800c7707375880360442ec006819a96c0150b872e4007604de200006080003b268974802a4d1fc0004808011390ffd5080e6179f8400060b3278001008001afa09608802c050da001b0080051501ce80834064e9000314080132700822880480824655000328802e0caca4003c08427db00008480143e0d7c00340826c53000744805ad79790006801b22000cc1b3ad800180802c2307daf880063b4bfc003408001a308001eb07911d00083b1fac000a161d00005a04e6840032055fe800460800cf100912c806e,
  0x8166990007b880fa08009a31ab46480080302d4004c08040610025d480a4c6773c0262080429d000480800608113db004f8c8092c2333000a00800e57001bf081c809588000480800641003270800808002d700a1e0801265dfa400400802507007e3c8008080b85500625c80040806e75006084804e080619100c948805c094bedd000010803c08001612845488096affffc007e08006f70180108082080026b0a1cac80020801f750014d882860800e7d001c2c81b0132d7400c218da1800a808078dd005dc881c00806f9b0006188170c2420800340800095b0e6e080500cb980000c08c874d00005880820800ce50e5b54808a080001d2ab43080300890005000030801e01ac64002a0832b370001e0800c05e008000608046d500597c803e080058f02ddc0801801a4d000245d4d780058080036d1d5278800608113ab001f8c804e0801615001a7080503f77f00192080acf7000c2c819829aa840030,
  0x8035510026ac806c08013f9030aec80563ca9480004080040f029c408006080e54500264c809e0800a97006238804636b8a402ae0800aab04bfd0800c06b4b8002802857800148e918000b2080306700c234802a133f080012080986f001764801a0256f0002202ccdc000e080147507cf90800a0230f400f608c36190000308038080617901cbe0804e08010af0e912c801040cc4400060398e8005608008530085fc805ece71500006080290306d7f48134034a3c0376080014b250fb0805008011691b74f0800a0803a63009ad4800808095b7000d7c802e0c1f50002a08000a3022b3c800e080198100448080be0a4845900000c801a0802185000730803a0800d3f01d4cc807e04d160001a4c949c004eb16850052e06b1c4001c9527dc0030080024b006cfc803c0224ac001804e81c00b0080148d000e248016080046301c578800205c5dc001e,
  0x8019990bd58480be0804d330006a8809eb4a3fc02820804ed701f058808a31cacc007c07b98400620a45c2100000882ec0800f1700186080800800bfb013ae080060807bb30004cc804661f1280054088c5f700006080c86f223000340b5338000208025b10963ec801618d7580078084fd590000a88018080009501db9880668a3dec00a43ad1340082080be15008dc0803889d2300070781170002008001b703ac9081840803d9d051fd88030080021d02aeb881f208067030008dc820a27de900002080017f0384f480520802e0700085880540805d0b004680801a080d5b900095c801c02ca0c004408010fd36ab148058080395b02bac4813a0bfae8001c080037316c65081520800ce516810c801685b420002008006df022ca0801618de3c02123888b0001842a2a000243d3b58001269a484006c50c47c005a085ee55000028856815d1880006,
  0x8001fd1ceb2881520d14d4009a08001cf00f480800e1410bc00180800859011fa4807808e6e4b00005c802444d51400100868f710000848054091817500002480de505a28002a0800259080d9c802a080ff7f000bd080260aad4c008408002cf00596c805803120c004e08001c1080024b01f95100140802b6d0017988030081bb5d001af881440800eb155d26080060cc5a4006008d3ac00225296b0022801eb4000321bb534062e0800067100b008030080a87d001c20803208046a9002cec803a89242800023c8354003408077030035048014080553d000484800c02bcc4001e0807c6900092080240801855067228801e019fdc0048984de400600800a934889d48010080184d08fb2c801408062fb0005d480060e0128003a08193db0000fc800e096ec8002a0800a3d03741480420802543002170800a03134400c80800bcb006eb480b2087990900010880500801a050aa5188072,
  0x80194504df888018080bf5f0009488030086606b00025880020803841004474808e08014cb00166880300999af90000188014dc6d00000a09084c000c9eddd4001a4d882000180804d59000a308042160b5c00ea43db58001c1d78a0000805cb7000280ccd8000c616de8c0036084153d000138804e081222700030c81b201f4a802b645c114023472adc4026427a5b400268ecb2000120800347008c3c80660380b0001202a9f4004810da04001c16416c00361b9dc8001a08007f76de214804808008f516118c8006148f78000a01bffc000c2a3384004805cdfc0012027498013408018fd00704080820c8844042e089ecef000020800c08005d50095d880123cdaa4004c080ebc1000324801e0d0650004e08000ad08000c702b795019a2a7c0000c008008ef10c880806a5a0924002a,
  0x801e3d024b0480500800b99018c64801668c32800423018e4006c41511c00f608d8ead0000608006080b2a90006cc80260805ba3006688800c080106901ddd0804808011811056e0800aa6c2cc002408008bf002c94802a043e900020080008908000a71f67f1002a08405890005cc802ea0aa00002a022ee4034a0803517006968805455ae70006001c5500064038898002408027e30f54608036080112d00213c800608002ab02b81882f67d48ec028291a9d8001619c20c006e08341710007f0801208003b3003ee4800c2785c400940800295254bbc8018025aac0032080078b0074c880240801cf9000d7080409413100008c7cf60000a080403f00da4c80383cfd4c00340807c8b0005648014099b74000a1eeda8009035bae801800806ee3011a48819a04851402163e57a803d207dbf40052423b70005c08009ef8a5ba88040,
  0x188a88001ed884dc006a061ff8005a08001610800269086de5000e655028008a08009a383d64c800a080009d0800397095581004408021b3000758801e0800083070ea4802808099c700d58481405c885c00520803d0d0005e88038038348008817a7f801680805189008f5880140805419000710801e0802fdd04fd2c807e080004f080018d02dde9003692ab2c002201f008003e080139f001a5481ce080686b0029b0828008131950025b080de080017bc9b64c80a86c1ee40032809320005ac445c400be08009ef12d8908020080229f003490804008003e5018e10810a0312c401003e0e2c0162082d5800a4081473d0012d0803c0883a53000058804c03bdc000303d5ba000b0080020900c9808034080015100c91880149d9270007024a650005633f4540018327334004208872c30000b0802a18dc9c0076849ff001b8629000039c0df0a8000a,
  0x29ea4003283ad00007805da3000460801391005c4c803208001eb009860806a080025f0800277009c85004440e8ec006a0800a8501fd708006080b21f001bb4804403644c00061cc9d000c0080377f0023f080ae080028d30ba0480ee07372801f20815aed000b0484e005aaa400ea0805beb0008a080385143300048080084124a5e0803c0800a6f001f188054080f44b0002008058080443f0459908008aa974000360253f4002e080a3a9008778803c080010d0d5c00802608006bb0046f4806408005cb00c45c805646f9c0003c080338300900880a00801139003f78805003acb80006080cabb0008fc8052040878002601b40400460be320005c021cb8001c08007f710383081c40800a63003998806408013190e412086c25efafc00ac080012508001c908e01500560f3688003a080823f00266480480802ba5000bf4800208038d501f8d0801608078590019d480060300480068,
  0xccd784001852bcec001e08359ed000238801c3bb2300030509130001808049e1009ae0800c422028009c1167f000fe0fff9400280800089240a8c8060146e14017019c064002408470400cc528e14005e080007108000a31f54090060080184d154ab8805608003370235cc80420800f6700a7f88094bd045000020800269042f7c805471180c0004080089b06621c80ce0805135001660811208000c7072fcc825a0ab8380084387400000a082bbaf00020480620800071130cb8800408001e700d6e080240ecdd80026352c84009c086a2a1000044806408007c32fe704806e0803653005530804008006a100ea9080d808002e710ed8081d4081178b000c18803e2235ec001801f89400fc0806be10011e4800a08024af000960800c080124715202885de4a0b9400540931cc003456ff7c00020800107011b28801008008e11c0668803e02bbc4001c,
  0x802e0305cfd0817008002ab01ea3081ec0868e69000028800c20dd00002a0bcc0c002208000ef095f28800c062d900048041340000c080e8750005e8812c08002ef56c4f08104080035f4864b8810c01fad0000c08023e300b1d8803cd97220001802ddb0002a0860e770001a4807a4dcb88009c8b8470003c303028029408107ef0008f0825208024b50007648058080004314efec803008018d700f54c802a080031d526458809e3dbe3c000a040668006627d56c0018082a64f000b9480503bab2c01bc2d130c00100b189400180611f4005a08001b706b2e080961001ac0006080006b08001fd024d09001e080f03500069c80783efe5c00500df18400220830a0d000288806608000ef07c344802008008c30ff5d480be565bf0000208a8dfd00005c805a080023b0167988030081a62f000c388172443bec003047304c0528025e540008,
  0x80068501f680801808011ef00f270801a0800683358cac810cc14f640072c15ba000020800c07021cf4800a080187f00c8e8803c5eef300056081b253001aa480180e1e8400ee0f5b980044136e1000ccb1c06800e4082731d0001308318d4d7c001c8315dd00292080016f00c9b4800c08041bf002094801808070ab00086480680800dff00241c80160802659044e08801803439800a4081b5c300011080480a6cc00034080480b0067c880240800d2b004770800c080312d0556688008080bd19004a7880342fb980005a080108707d76c8044080128f02cabc8010080ede500597c819e1a638800c211699c011a080b1110003b0804208045ef004ccc80180b25bc00821c945802fc524780005e40ab5c003e0b5114f000008803007b5f8001c88eff0005401d508001401c960001003c3c00008119470003608010fd2c1cac803a,
  0x8135c500044c80940284dc00ea080819b0002a0833e08001e70149bc80341b5e740036084317b000570802a24804c001409227c7000014801808005cf0fe9e4807c08007b50027cc80140f1b8c000c0802573018e84801255c528000608008cb013274803c0bd0dbd00000480362931b8016c080a8d7000a8081500224a0007401a34800b408001f702b150803a08010510dca1c803e0801223000ca080400f35a000500800c0b00968082022c370c01e201d738018a0a6d1c008c08081b3003e0c805e1dff70002a08002d7045954800601b5d00050080d117005230809601fdec002a08019a3002230801c01f8d800aa08004c100c79c80284090d4003e08020ab04eb48837031c21800084594a800be08015bb0a3c8c805008077b9000c948004ce9ea40050055ef40010080093502376c8008080c7a5002f9c8048080044902ac4c80520800455290a608030,
  0x39d14400480818e21000094805a0801bef0039c8803a73815c022208014b70016e08020080220f02e9a0807808f6e8f00005080d6080143b01cc5c81680800a99023d6c808041e744000c0808ac7000434805a08000e9018d18801e08aa54003a08260f5000a0881ac0ccce0003a0803835000dbc81d00251b400160800c2f00b820808a08003d727bb4480ba080191b02c028803849c868003008009074658d8804e1a192c003001dfa4006a1c4b080014083b90005802c3a0007a164fd4004e128530007e08d6d0900001c8006033da8006a0800f0b00155480fc196efc014c1628b400be0803a1504d1a880c20958dc011237338001f20803e0501593c806204f6880052080013924b544800808005a70053bc80660802485000c088030080a2790013a8812408000a7092c70812c3d50180002083f6e50005bc80660b72b47000008805e08271a300075c8098,
  0x802f05000d20801e120f0c002a02277000440809bc5008228800c39533001000825bdf000090801a08000430800049642e25007e080260b0336808058aa103001561ab92c00c612b2c800f00bf6b801ec08000e91ac8e0800c0803a0303cbe8802004eb08007e0633bc01de02115000382cf2a000f6080062301723c80340802e3700195c800808009eb0045ec808a01cd38001e0800c5b06c7548072080049d0118e8805219b54c0038255e54008e0801367005328801a080020b05e0cc800c080009d25ba3480660808d8500e18080460800d010072e480b00800a8b5df1b480ac08006b92e0dc4806e080f9710006e08190080003d08000e307b841012c0829a5300061881c4080986f0006a0803419123800cc2035e00020100001761652080900800139011e0080240807bf100ee4880487c4d580136088868100008481340774ac008208004439cb2b080360809aeb0001d4800808009490f1864803c,
  0x1cbe80060c119f800340804ed7006540805c082088006608022b70d00b48028579d8c002c15dff4000c1f4cbc0016080013303f9f0806c0980580018080844f001578803215ceb400420ab9a000541be948007808045a30006c880180854bf90000588016052a94001e0803b39061170805a08000e913e17480b408116db00030c808003b88403947e162c024ccc53c40038b61c74000c08017e90b3ac4800a0822f9100007880080802ba9000808805e08003ad9d8fcc82880c35dc019267b82800020832c5f0000a48022093354300003080200800eef0029908018080023b08002ef027a01000a2b470c0026080127312e0208024089282d0000b88088080015b01bf7880081fb988007e1d9a7c0118080013d080028105d93d004a0cadd800f6084284500004483180808cc5004ed480182269fc0040080d951000324803c0801393051e34800e080006b0aacd8801c,
  0x1ad288017602aaf4002a08017f5004378805a025d0c0120196b5c00160800bc30b14f88050c673a800040f1800003608023dd0e688c8044688b34008208002d70065b88036080f107001044801a08012df051838801c09be50000e084e6cb00031c802a08019c700c14081000800043053ac0815e0800067059ca480b8080134f050f7c80aa080164f23aec085b248c794007608007db007170800e0800f4f004cfc8022060870003602ed940008080002b093f9480340807b8b00726c806608004b15593e0800e08383f50001248006081095b0000e8808a08da1c500001c80700800af1011dcc801ecdee5800800800259177d58800a08349d300024c80260801ead005ed8801e0213f400720805e27000968802e7289f4002acaace800960803aa503c3b48084021ce400060811f89000bb88084080002f080009d0f0db10026080d01500060480ee03d90805a0028998009c0b65b00044,
  0xe444800180a4098002e039ec4006e10a230005801ec60005a0801f0d14e494803e08007570eeb50801e01e134001c080a67300158480327b4d38002a080fbe900253c802408012fd06357480820801b73004f38819a083989f00008c821006a534003408008f9004efc80680806da50083e48030cf1874003a0802683000ca8800c08001a300c54080980bf0f0003a08064f7000864806c1606d4005a0800115018510835008021950010308036091c0db0000348024080062313bdb48042080059517a398800a080079d080080f00264d0062084e0970003a0803a0800107020b5c80302ce5b4006e0803acd0005308010080160f1805d080360802221001bb4803e08018f519d318808208043c702817c802a080003b08002cf059551016e0800af3003ef480208f069c00ae080010f12c1d8810e08009ef6708d480b204a6e8003c4dc520024258e01c004015db84005064f31c006408109990013bc8036,
  0x819f4f000f9c8008037e74002a08027d1009a288006080085f037f7c8042085a7810002d882d60f1bbc03ac08001c1080092b009bdd0002080144d1e7ab0801c08019cf010c9880200803e29002188806c043580000cd67ca800105f617800aa08019ab001ed48232080010701329080180800841007e60802408022b707e978804e06d20c00fe8ab180000c7af4880006080015b08003df00f3350034080563300048c80240801163002eec802008002f514026c805478c664003a08048e50005d080600827af900081080420801949067f4480140800e2702b4b4812a080038f1cb630801e083344300087c803208064c7000f1080244ed538002e087b5e7000024802608000df010300816e2f593c000a081af9b00009081740816343000ac881d6344e3c00ca080059f9653b8817403db0001f80800dab0028b08068a935400028080082100b850802a080aef500045c81140801a3f0263f4803e737a2800820225b4003e,
  0x2c58dc0006067ef8025008024a110ad48848e08010f302bb3480160496b0005a080a82900657c803604c4d00044088b807000088800c648550003c080ab4d001718804e20e6cc00780805f9900f7dc8030080f1d5000794805208196e100010880322209c4003008006b900420480e408019a900119c805e08011270d056080806cc0a00036083a9ab00005c801008004c14a2914803c034a1c004e080102b003300804a40f8c4006007ee2c001008016c3006b4c800e023e7000100800aa93f9270806e080010104051c80880809b9500099c82ee0813a69000168800e0800125020b9c806007547c002a1126d8000c211b4000720802ba3027b0c81000800e17001a648078ad088c01860801dc5004fe0808c161a08027408095f9000ba0803808185b70007f08040036810005a01aea4002408859c000eb98dd8000a08003a1057b6480140800f07013dcc8028,
  0x80079f00453c800ea2a9e8002e0800ffd0462b4801e41e770000616c8e4005c0802897069f04806a0800061157c088002080509300042480660b0e91b00000880ac085f76d0001b080bc08023bf0603b8820e086650f0001bc81ec0803a4b00102c806e08000b508000ef4e0ea9004e024a9c0048095e4b3000014809a08001b70170b880260802dd30085e480a20806ef3000248801008001cf06c5e8803c080006dc1b9c0805008a59c70000a0801c255a68003c08020470119108036084f891000054829c080078d00259480220801ad500226880a819e798001a3b9164001e080013911c428802e085abd50000cc83c00545940170213034000c98ac34001208000593e0a10801cc0a4b80138bd7b7800028902fc008208009710494a0804a080fa6d000b6c800a08007db01a08880b4080138b01e450806e0a1fe40022094ad000440c294800b4080006703250080280267f000440805cd10017088042,
  0x8001eb04b12c837a0800d4f28f348801c095dc0001e08365950000cc80060805cbd00d998800684b0ac000e081387f0003b08006080017fb9689c803aa6ba500054080cf4d0013f8801a080164f08b0e4819008002c5327b1c82f008fb9c00d20b8b500018080143b17d2e0800aaecc2400500819c250000a480180c3f2c00160b3d30000e03c644009a985ec0006008012b5002100811608075e50002fc809402b3a4020a08033ad00049880b413089000380847e63000040800c5ef58800ae8f8da40036080085100a720800a3ea96c003801df4402d008cb1c00ba086ee800b2957d2c023c08009a3169504800408140f3000aa48026a772780030aac828003429d5d0004808005810260408024022128004e1d8adc024608007c9054e70800e20c56400760d78c8002608ba9c004e02bf60002e,
  0x7d438000c422a40003c022868002401fd800006d4822c004e359b5801480f8e08001e5bf98c000c08049e5006c3c8050080b23f0045ac828608003b91003c880b4080003d080028d1484a1002c0801105012ff8802407f640005a30674c000a080089f0224b8806e08034130235f480541a04c4006411415c002004d77c0058080109103b55c817a32881803d408003054245a08036080119b00bda48022090b3cb00003080182154c000145ef6b8007e080d62d00043c80280804ea1000d148056080eed5005020800608098050009ec801808008c3645584801c03300c0014080eb9d0011fc8028080848300659482d0080b1b3002e5c801e080063d8a26e8807402cef0008ec50ea400a20800655214e3081885dbc80001c42e32800020802e9700cb8c804c080013d0ecd24800e08006df0062f0804249a0d4007c79371c004a13868000ca,
  0x80296509cbc4800208009f718ec80802e0802b55001284800e0c94d800c408006ad14f280803e21bbac005a020b9000341adac8005608002dd0ce234837069d1c400621ea97801000801327004188800e080055700d83480100e826c0018125e5c00484773cc00b6080c1c3000d3081600822e3100027080f007a730010e0802ec10009b48056023cf8000c0800cb501b7708006071114005208000c7796800800c0869823000048806008015c117f71880a408020fb0012a080120495340034082fec0038982d5c003c08014cb04e97480340801f4901ab448032080016f05f6e080a808013af1b63d080c408004a90196388018ba3dc8001e080cde700036c8014080191b005444800c080116f059bb4804808138eb000194802aae93f8003a0804229000e7c82e2080018d9b9100832a2e50cc0026080017b072860801e02aafc000c080716300053c803c0800107019ce4801e,
  0x256244004607b6780050080085f2c6e5880ba080016109d5bc82aa04fa70007a08977c006a03a45800020a18840042053ce0000c085da55000118801c080085907e3f0812208020110175dc8156082930f0000a0815c08012b50089988118080010f080018505aaf90042080109306528c806c08009591689cc80600800b2d0017c480240852a9300006c800607a7d8000e086ca6900019c80302b9d2c001608002efa8456081320803df30592a4803c080084100c7ec80080836e5f00013480880d97ac00260800067080009d301049038e0803871001b2480140807039000694805a73bce0007008162070000c080180e34f0000608d6cc008a080047f003ff08030502e90002a08003f50cbff48056087b75d0000b083e8080002b08002810c084100067737840014061f24001804f1540010c058bc00600808d7900297c805a086c14b000168805437bf60003808131b3001f90800c42ec78000a,
  0x8003d152efe080520806be1001ac4801a08002510116a88016314214001808008bd003eac8090248b4402b83fc33c0288029b74003e693230000608400e10001f480cc0813c5d00028c80180204ac000c0813a570001548018027bcc004c0800337865c2c8018daa6b4002408004cd29886c800e08019a9005cc8804e0801afb090d0480884d46fc00ba08005c9066df880ae0804dcf00587480140801c090ab8cc80c00d7a64002808519970000b480d4080259d0c5f3c803a1000017427bd8806840d7c80054038bc000dc08018c1006d0880aa08002650111a480960800293005828812408076c30003c080dac242a4031608001a515b0a0801a086467b00003480065bbee0001c04f788002cdb24b000d016233000fc0200b800444213f00058080014b01f74080428c9c4c016e08015291dd4e0804e05486400021af54000640a3728004a,
  0x801fe1010ec0804e28d6c40014080012501ed348054090ebc00460800445003618800edaab0c00225a7f38002a046bfc00e05b52a40016080009501e07883fc0827cb50008708026060dcc003c452e34000ad38048007e0999fe1000024806813537c004604b9000036081600f000954801a080c04700062080460800059080014b335c4d000208002930098308018094bfd9000020809015538000900405a000880801bbf08cbb0812601deec002005606c001c0800d69005694803208e58bf00003880d2080001776d9d4803c085cacd00003482460800b0300218081d401ba48001c3e0b200014080348104dfa88048080a349000f08803c08fd01f000010804e08001fd0098e4800a0804997008ac0806e31c004001608136430002888078080008901f1e8802408034c9000a80807a049a0c00f408002770c8b74808a08006a3003870816a1455d4015008004ff02911c801e,
  0x5c861800ac02286001e602151c01462c5f2800600829b07000118800c088670004c49e10801b20818f35000094816008000bf01407c808a0801271019b60805c0b202c9000008825208c77c5000034800a038070000c3000003999328807208008a50667a48026270cf8003c080044500a4f080460803551000c24803c08118fd0022bc801a30e4f800ea3fd124004cbddf5c01e60807835000a80804225dfdc0002149d8800243268d00022080a10b0034a481160826f650001408292245034010e080002b08000610ae901040a080029508006df00b255002405db0c0022b0a2a0000808048a10030708034056f58001a09210400061e5ab8005a0e7c4c000689a418001c080059942087080020808285012fd4804e0ebbb0000488e6a8000206047c001c0800815018b4c809218114800a00a927800387bbf78001c,
  0x23aca8013831a3b800c8115708031622d25c01f2c058c80008084cbe30000e8802a04f8bc003001e83c005e0810a750006488032dbe114000602756800360815bff00255480160efd000072111f6c001a01d978003608035990022f48024082e7c0028080082900a674801e080085900487880ea08006ad007284805a080114500216081320ae7ec005085660c00dc080017f1095e480fe021148002a080007104c9dc803008017f3050c54826208098b10001b082fa793ac401ce084f600078080078dd728308002052fb4000602eea0001808000ef080011b02f3b10024080228507442880ae08016550120bc801c0cf624003c0802fd102627480120802fc300e538805c03040000b2080263b007b0c801e854b20006e0800de7026624802a3b8d900012080d18700044c8016080024b03b0a0808c143858000c0540d0009c,
  0x801fbb00216080603c23a000443ac8b8006a08010e7042ccc80060800481193278801e0800199080044501467d00268f0990002e4c5b640054027edc01ce0800053031a1082b40803341001af88012043594001816f58c006008000ad080035504af9d001e18d46800161bafd4002a3eda98006c15648000f8411e500310ac3110000808006f1007460800c179c080030044d2800f68f9af4000608010c90178f0804e0fc0ac006a5afa80003c080b9990001988024679a400038084347b0000508078080020bae3da08054c62408002821391800729d0be40048caa2ec006e0804fdb001798809a1d84dc001a0808927004d308070080016f334dd0804208010bb0d88f4800c1000013822a44801e08002cf01aa1880bc080441702848080400800617d875008012d967dc004e205d4000320c56bc00fa4795680228,
  0x289b801020825c130007e4805a105b30002a080543501056480340fc0fc0006080089f1acef88078080015d08006bb00ceb90098081eac90002c882880801f75003bd88090028f1800a8069778002808014a105722880060801c5500ac5c801e080080f002d90807808000fb080023b01f9e1002a09f63c0054022e3c00c2bc83a000880e51d0012608001150115ec80de0801ea112c9d8826c080062bcbedf0809008007372bddd0805e0c4e0c001a0800f430c1fa0803a755994001a08004b102ad5880d81d14e800043f5dc0003c08001b7056fe88006080013d3bf45480380926f19000014807c0802ac500e19c8024080016108001e7019a6500480f02ac00984275a401f808007551e2efc80d80cfd0c0006088ffef0000a0803a08014450c261c803c218304002a08003a100db6080124bde240086c1d230024c0801bd1023578805a0803a6d004b1480b208001611a6280805608112990009dc80fa,
  0x41e6a0002a9310c4002eb3bbf0003850cd80006008006473319408022080122b0024e4805a08002cf005178800620fae400ae026820003208052ab02581c80300804c9900050c80480805d05006f1480ee03d2300024084d2f90000d88006080026500a524802c080017b04cb4c80660428d800940800d8b50abd083620c7ab4043e0800e17046370800cc707d8001005d858001a059a1c009c08052c30352b480306cae5c002208000df0753d88042b5a49c003c1db47c001e0808f710001b08024632958005a03a554006002621400120800c0b008a30803609e1cc0026081eee3000118800a0838dbb0000b48002099568f000020805217fde4006812edf4007008001cf01c764820a088728008c0a3820014815ab300078080337f0079e0804a08024df0931c480040805ea5000444807208001d3080042700b2e1002008126d70003a0824c,
  0x802cef02dba480ae08096a900f628800408004d5080095f002f410038080082700a090802e58fd0400020803b1b00ac9080300802149000d70801c0804d4103f0d8801a08032290385e48076080008339ae78801e097d5e700000c80600800d01001b2480fe0801f0f001c40818408018d90016f881f81afef801e808000a702c3188024141a30006a10221c004221e9b800080802a8b02570880420818bcb0000c4806001e6a4004ebdc2380042060584004098cf94001e0bdaf8005a0800de7011ebc802a0800185080028d015ea100721fd01c00da0587f8017209f5f1900000c801a080406d00335086d603819c003264ed600016c961d400680cc0b1d000004805a182ed000421b9914002a0820dd100168880280801ab103b1d88006025e9c00020800347004858801809b5b80064080013739480080320800b89002164801e10b5e0001808006bb032ef080100222300038,
  0x4be48003a09f5f40044080076d0047a48070025b6c01880804faf000b44812a0800a5700334880080801237021638804609088a700003c800e01d95001da02cffc01f83cfc34004225df9800ac080008b080011b0348f1006808002872e5b6080cc080f0d9000e78800a026c1c001808021b50c1d34801e0805d65000648805a0803bd7001d7c800602fc2801e624ca140074026ad4026a0838d73000100805208036590531248072da7588008c080a7930002e081fe05155c0004081d2d90000fc800e1f5440004c08ca3d3000048802a087b90100003c802a3ae900005a039f84004408013910015a4801611c6b8001a0800f7f0bb31c829e335aa8003e082c4ad000334800a0c59b801a4234e70009e046fac0250080158f032334801e151f08000c080396b01eea0804e027984001495b83400040800b51799c2c81160670280102,
  0xd7c90009089285000520860bb900003c81520800ffd148fb8800a252b7c00ba02a7800504080060d005d78801a24f2a402d49145d4002c027bec000606c7a80064086a519000030803217f294001008016450edffc805008000e30800133027f5d0024091ab4000c08016eb02d364801c01d8440014482a7400640800949002094800c08016e5003e4c808c14380c00f0080011508002870390d500281a361c001e02b9c800322238040024080074f005fec801e88ad400088080065b07e8708086083ea7f000074802a080181d0618508004080008908000f10586f900560802d070053fc802a048718002808002e30130688014030fd000480807d1d007840804e08034ff01717c802a095ef0001e08023330b5174800608029d7042658800a02d2940096080018d4afcb8802c080da770004d08004080048101825880507ebfd800840805e39001f4080be184854000e,
  0x738658000408023450020a08006080281f0076ec805605ccd8003ccc8b70000a01a0f400141d7af4003a08003470d7880801803fff0007e7f44e4000c0caecc0066081e887001290801a023f5400ea08011c300659883300805c29000d7885e808005bf7eb82880285c8de80012da6e44000e045aa8004e0800d8101d09c8004080092f004b0c8042217c80003208011f500538480120808e91000f988004029190002a082c6cf000054801e17eb6000cc083f28f0001c8803e080103901e0dc80120800cf1024cf88040d0a388003c0802eeb001e90804207e834003ca564d4000c08000e55e554c8002080bc23000a5880467827cc006029220c005402478c00240800bb9004cbc80909c7a7c002608019330889f0801608006ad164b5c805ab07e1000240ca908004208021fb1137b480421917c0000e0800fef003d9c805a,
  0x8033eb0016fc80060c95e0001c029b3800180800bf500c1f88038080078d00cea8800408009f7cb484080600802653000a808056080658f00031480100800a97c430ec80727a29b00074ac85c80594083d375000040800a08068c5000f24803e0839d7500005080040801979000c488032080ac4f004ef480100801aad0246e48048ae5694002013aa2c001e14225801260ab4f401683d4c3c00280807b010008dc800c46ac94003008001af00c99c80420800107a95bd08062080143b01aa74800a083a48001202e734002601fd980022080e6210029c480080800d03069ab480160807fb50002b8807a0cfcac005e08002a1019998800208169ff001d9c801608018a713d68881020800a85001c5c80120801231001aa08078080363b001830842808be66700002080e81853700078080085d0092a0803c2f08080012085065100006c804403e9cc00be026340001e081359b002274800e,
  0x83d3a8012c1800013928ec080266bcd34005e0802441002ad88006082035d000114803201c7f8009cd983b001f80702a002dc1570e8000a080069d015a2c800c02ba7c001e922380005a02e524003e08000e902723082ce08abc2b00006c826a173220000e08006cd005c2c802208005d15eba80800e026744003c084ccb500013480120800af306ccc8800a08000b3089b5cc02602c52800041b97e0003e08718ed00002c8028080e401002e148032225770006a28a2440020080e2c10002b4802a080a8a90015c880ba0803d9d0099ac8082080b23f000870802c27a7d8002809fd3800e026774801300805e75000dc8806cbf15d0034a0881b83000034800c08002d703471480120c5ea0007e080026500f5fc80f40b457c02645feee4001a16d500000c080228702d478801c18687000321a3ccc0078080139303dc348018,
  0x800e7d006ed080363e10cc001a16fc7000ba0801eef00080c8040080ffd90011c4839801a7bc00d808016d301bf948138080a5a70013ac80160800c9d6e298080120802027000ccc802a58d7a80036069504000257df2800220801ab1002d0c804a065440007e9b7944001c080026901f164810a144ea801680724d8000a080184d000fcc80d2081e8330000908072032304015e0800151080028d0286d100c602f60c01bc19fd74007e08019fd009f10808208168c1001824801801ca04003c08000e32a5d0c806804157c007047dccc001e06ce58001e080143303ad04801205dee8006608098810003fc80480800e7100bebc804e080018d08796080200b8ee000460a4eb7f00000c803c1843140020231f94004034491c028208001cf566b9880b60c69f4008808b7ac002004ce6400301b5ca400360800427092cf0801c,
  0x80085f051ba08078084a72f000330804208271c900006c800c0801d6908cfdc80020805a170137b08016080030100d4c4803009f60d900000c80080941b5f0000148004080098fb159ac80442b7164029a3edcb0003c0801ae3000bf8801e0800a8b00a13c80640832ecd000054801e09b663700001880de08078d900b2d4811a0806d99006378800c20295000260804d2700244c8006080062308e0d8800a0800edb00531c80140800de50023ec80540822c6100019c801c080564d03249c80260801a6b061eb0800608003b302c26480e4133dcc010e08011a51b0b0082b2080c51b0071ec801608072cb000750808ad82cac001496757c00160376c80030026f5800a243d07c010e080064700a8a882c60802c770731848042206318012a08037d50132e48018046074005008043c70071bc80100806ca100717c8002223c100012080087100209c802208037a301fcc8805c23b87000040e9bf8003e168e24005e,
  0x800d0f0da60481162c605000820800dab234e34816a0800e9500bc7880a008006490ed1f882f408027770059d0809208031a90495bc800408008db010584800608284590000d8808c08026f5006260818008003cb03ee6080a203929c004e1e220001a4084d2eb000038800ab6b704004812a9440002af9df0001e60a94c001c0804e6700201c800e050f80000a8bd484001408004fdb0ec0c8064080520900653480300872c4003e080587b01f42080b8080325d0930f082461c3af4007a02fc90051608014e7004fac804e116f18000a0803703001014801e081b6970000d8801208068e100b1e4803011a53400021597d0001e0870dc001608080d7001b7880380803983000838801008564c100013880120800d4f00cb9480260800419099688801c08001e700ee5080662ac18c003c8c3f3401b20800925106268817a08001e722e3d4824475ab3c025a080fd67000328801c,
  0x811bc7002108811e0800c2504dd6c83f808314e900047c801201acc800105cd6d800688bfc88001e085500300013480061837f00034080065302bbd8804a499ce40004cbef5c001808382e50005c4813809fbff700000c803805385400120800481004be8802a7cde7c001c973dc40018080e01d00015c80060800191080023b01e9f1000208006a3002ddc8096080010d03a840803a24351c00901e4e5400b608013931c54c082c4a9c11800580800a6f02398880bc51569001f80818ffd0003a0800611fbcc0070020d3c002a460560000c4064580054080fbb7001ce08018080010d015d5080bc0506180144212e70007610842c0074080155f0074b4802a0832a97000118805a0b4bcc001c0d2fe4001878896400480803c5b004374805a089da690000188006584f94004808000b3dc6d04800c080028708a5f480560f68380016,
  0x257b003603d41d00022048174000e08000e90913f080109d26900020088f3f50000508012080063dc18a1c802208003fb0289c88014080004fdcb38080d8097f82b000010800a03297c006008001012635d4815e08007b501d54080ee051c6c01a608005fb2b2b08800408106eb001dd0805c15ccc8007c08016f90015608042080b6b1006b1c80f208136ab00038880be66995400440802d71025774839a24ef4000500275e0001208005bf12e8648058081cb3b00053480061d5bc000740800b030184488064080136708ceb080f0260250002c179368000a0803ba502667c805008196f700172c80a8080092b00194c80480802e0100067480a63dace802a62930dc0014984a3c0006080201d0014688028080178d0fa278805008000fb118418803c0804bbb0449b0800a0801d5d04c5fc807409b35c010204d81000460801169004a64800696d57800140801ad5000950806c,
  0x800557361e60816808011d1000e1080200800481039d7080a00803653005b5083c6041874000c08003ad019884800e08016450f9ad0803608041210026bc800608005511bbb7880780802fc3045f2880300756b8011802e098021c2fd7e0000207b18400281ee304000e3e27b0000c08024f502fcd8802a08006410f9854802a0608f0003008002691a36b080de0805315002204800408187ab0018fc80ae1753b00002080295d006ddc8024b87b6c00040a9f83100000c8014080064d0896cc807e080135d005fc88004080133700dbf08008082de0000c080103d0012c88028109098002c2fb1200046022a64001a080152b0e9260801204639c001201df38001e08111670018ec814e0807d8d003b408092080109300742c83e208010c9000d68801894d2f80042049ddc00240800b230022ec800808001eb0112e480160808ab30018608002295e740082080031d004ab88044,
  0x51097c0010080a32b000c84806c0808eaf007c2c8044042be4008208015f73286b0800c08004691071188084081d30500009080320800cf104a9ec80c608047b100428080300285a0008a080c997000194807802f18c00a0111654000c01acac005c15d5dc001608040670011a080500801a7b001340801e021dfc002405b25c0328080434f00bcc4802a03c078001204c8b4003c01e8940084d9ad3c017445b46c03e008031b102cbac80220803b3901dfe8800e080275f005d948006adbde0005a080146f00b7c48046729060001e187aac0002344ae0001619e12c000c046d9400087e9a6c003022cfcc015c176e1c00340801c4506138c806e0801633000cd08064084fa800841ae920002a6a875c01441174bc00205010a400460803541019de8805c1a800000480800443009a708088,
  0x8001bb009580800a15e37c003e0be6900028080069d0122a0800201ef1c006426cf3400145f26f40012212348001c08012710027f0802c08003b9080218815a0802755004734800208004d5109b408034080b215008b08800808008f52c1118803613cbf4007632da5000246dc7b8002a67a304004e05941801400822bf70000b8818a16085400ba0801525003270803c08001df08cb3880201b2308003c080030100af0080821b222c000e0f1120000608004b103b59c805831de5c00020801327098c608048080321500923081840800ef937b108802c0800d8100ba50805808002330d578080260806bbf0002e480c6698cf8000a080113904bd1481383ef88c002608007eb0595188084080539f00127080de080011505c1f4804c081b0770003cc8002bb82a8000401dcd0005609919c00301b72c4007208acb6700008080eed6419c03c8,
  0x800c9d0330e0806c0803b71011c088028061158004808001cf011508800c081bcb3000150807a0819c390016c4804208017c90349b8800c0800fef0e2940802a080153d001ba4802203bd1800d20811cff0002dc81920805fb30010e0802608070ed00c9bc803c12b59400d80805035013e9480d008036af00203481880358e400e20802a8b06295882b408043a90155f0800608010510051dc80780fc5b400280f3654002c05938400300842bd70001f48070695574005008121c10000f4806001cf24000a0fcf1800360800185080040700d7ad001a08a0c2d00009880060868647000044803a2e7ce80032080177b00653c812008052eb00085c802a08439b500016080ca2d63fc008008000fb028144801e0801183002e308042080038f0148f4807c4e87b4006c480864003676cc500446080013d00b92480227d0f400006080393d00405c80360986ecb0000188098081d95d0008f8811e080246b0accec836e,
  0x194820002cbb2208013e03e65c003001e59c000ca5337c00820801dc50366f080f80812ec90000e080840800503002d2880361c5634003a080139d000ee88020080015d2c18d880880801273016878827e130d2400520b0dd8000208e8e4900001c8052083ca8d000120803c0fbc88002c42b690024a080096b00e25c81940800125052e6481c6080008b01ae0880080800c5f02613880589f56e80014080160700ec6080160483b4000e03fa780006082f40d000334801602b620008a08ce74000cc630fc01340c26140028081406500012c80201f117c0066080187d12d1f0803c0800815001f7880040804e5f0074d08006208c2c0060080003507b1ec808a080489b00051080fe10e78405801b321c00d404c67c017a08031d50061588034080c6b3000990801e02130c004808000e30127a4800608000b58e5af8803c0e13c00050,
  0x80327b0512b8802008018d90027b88022082134003e036f88004045e118002c08013430178c0801608004cd1275b4803c03087c0026081e4eb0001d0808877a0c0001a080223102b19c83fc080424303df048016080189b007e78808a2077a4007a08001df682ee081b00801367130d0080e408453b300005880600804be900168880220800d55519bdc803c764a0c00300800f593ed21c806e90088000ee080006b08000c71aa4bd00d40808fb700337c80120801727282c288016080044f042c0c803c316dac000c08005090040d48020103f84000a87367800ba03dc5c001831e7ec00380805c09009a2480362e6f8800882a3258013808000950667f883cc025ef001141e52f8011a081574f0015848114080285100063c801ace009800121e3e3c002a417b000012038944002a08056150009e880581407180008080064d028a788072080017f02ae6c8022,
  0x809dc3003d9c809c0813e8b000a84807e052c40004009b340001a0701ec004cca29fc00481ef0e4006e1155b800280897283000018803201bb9c0094080006708002c5031d95000c0884c400420802849001cb0817406277802d85b293802628eec3c000e5ebad800466f4e0c02640804357000b94806208002512741808006080064133ff64800c01d4ac002a0800851024458803005eda8000a156e040026130d18002a0800ed50071d48082022290005076903000480800581005240801c080006708002e71115e9001203f42c010a0802e6f00d8b0804008003f10060f082ac5aaff8044c080146f0012e080c05cc6200006080b7d1000b54801608004e15ebd08803008007610070f8803c0da7f0000208001f302a844803c0828b430001948012080028104beb080be08003370fab5480f2031570006a0ac55400380f8954003a,
  0x2ba28006e1a01ec000a09ca3800b43b1360000e081ed97000cf4801e0800b8d002258800a08001d308002dd02124d0030a9da6c0008080059f2ab90c80663423080036a2e80c0006080006708002231e820100160800c730198e4801e03b6e800120800a750015cc808a080fa51001da080ba080c34700177c808c0805a770016548346080001f2ab3888224080094d00410081d80805dfd0009908168203880001a0800cfb039a64803c3896d4009c080125f02e9cc80100801529003c3c803208000f1017818806408205000c23758e40012130a78003408003df0b13c08008084294d0000b0801c02c9e8000c0818d0900012080240800199014178800e080993100b5948076080062b382e30800c0807d77003ac8807408098810017f0810608005150325148048087082b00006c815009e247f00000c834a08000ad1a0cc080300801ca50017e080ba03e8c400fa081205f000738812608013f90075cc805008018b90053b480cc,
  0x8079390098a0800608061cd004b8480a4393d6400e208020890713e880d8080095530f34881340800e7500787082ce0809b1d0006cc802a08006f188b000800608000d30300b48002027dd00036080068501970c80460801843021798843808020b104d178801408a189f0000208042036e0c0028080049d230ba4806e2ab5700066674d1c00280833f7300023480023df7900018612d60000c0800d810edd2880180e688800f008099cb0070d8805a75112c0022615b40002070000027fb5d4c03008006d919b9208042c5c41c000a08111fb00103880c60d46640002049828001c08018770009c0801e08000c102d53480a208001330825c08014080022d019f188064037e9001647a4338015c080029500c7908546080016738b934800408039bf00192c8012bc95f8001e0802b31000f3c80a208005cf0a8e2880780a81f8002a0802069004c74805408000df0890dc802c60d1fc002e,
  0x82da680048851378000408015c519872080060800923002a84807e082db650007f880d4a614d0032208258310002c480362aec4002960386440018082635f0000c4803030a21c003008006c502399c80120816b41000b00801010ec6001fa080062b00472c808a10f7f800600b2320d00000880cc07e08000a008001cf0800617011f4100560ba6cd90000048030405a0c00160804c3302110880060864cb100003c803c08001850742d480800cb504002a8a5390001625749c005a0801247049fb080120800f07002a6c80c010e0fc0012080397d04a44880bc882bf002be08003cb0d50ac83660802c93026638804608008bf00387c80501b209c00cc0800d8500697c81080800577048b3c80fc759e1400300801e490063bc8004083f9890000fc807e08001cd3ee278802a6c04bc001e0808423000438807a080808d00cd1c804c080b71300045c806e08053e9000520801601c494002a,
  0xe8ba4001008001071e6cfc806e1288d80048080dfa30001a880781decb80046503e5c055a0800cb512a198805a1424fc00420801bef0090508028080000d330c00c050080018d0800239009761002e08018a70093cc803608009a901a8f8805c7e05e000764a367c01b008009f5003cb4812c080016f01476c801814eeb40032c48db800060800b930b318c803608048790011f0805a482e540042458558007c080004708001f30930010012a02dbc002608000d30360108096080008b08000c513f9ad00120809917001340808256a9fc034208016f9004ae8800635f4b404ca0caec800542fdc50005a022bc4000c0829dd9000064800a024db0003205bcac001c080055100327c80860818095000428801c080010d146130800208aad8f00003480100805a67003aec803e09281000e8033fc0003e02842c005e080026507a8088020080295d001ce8801ea177dc002a,
  0x1d00ac003e0801c450046f080540309280004080063d013a40801401c61800044ad510004403054800580241c8005408002e30800469004ef1008a08003fb1738ec800c080576d000a2c801e082af590005b880d20a782c0008080118d013d4482e23db3d0013c13c998008002996800280802195000c78803c1839300030019f50016208023a700303c837e3312f0001e23b92c00060800c110064088044200f20000c081b8bf000e78805401cc6000400801b4f013aa080381a75b000062bebbc0018080050b07dfbc809a080bf8900198080b008086c3005ea0841208006790aa0dc810411617400340803635073e5480240815faf000324802c083ddb700007480a6080a3fd000420800e0800b3f5e5f7c806608010a300941880040800371483f9080140800277014878806408074e1019d4080f0081c8830017a080b40800c2f101bf880060800ae706450c800ec202100006,
  0x28c0c0028073df400200808c3b0006ac802e080f45500016880301eff48007a02c9d4001c25d4b4002a0800ec30424c88050080063d00a2088004080062b03cae08090080011b080017b03eb81000e1b5504001237d0c0000a0801aab02afe48018301a7c006c0804a89000354805681b18800460811d5300017482460801f750aa0a08036080786d0017648024a0323c03960800511456480802008115a900014081a213bc24014409b9b4100000c80440829221000604805409c8b7d00001c808a0800287014d10802423937800040c996000380802335005570804003fc9000060801b5901c89c801eaed7580014174b80004208012af01054c80180925ffb00002c802a3218d80004080139f0018f08030080099b033c9080f220ea6c013e0825ea700013082fa02d31c01360825eeb00015080501a52b0010008000df4850d0800c9163c800c8080038f1fa3f8820e,
  0x8006df8c72d0800c08008e9017808803806c5980012080ca7f000124805a08001072f51b080ae3eecf40058080cc0d005e74818e7baa7802ac0809e510058308552029254001e2a1630002813a580001408000ad016bb88006568a24003a04f1e8007a0800fe9065b6c80160802467001758806c029d6000302d4980002a080550d01fc5c800e0804ac501979080060800ceb07bebc801608007ed0073388008080021d1f0c48801c062850004831dd0000660800ac100801c801208003ad0c8eb080122ec8e400062f10600018074f10000c04c15800721faf4c001808092ab00c81c801e648438009803f728014213d03400c608041ab006c488050082124d0006688064996420002a26c1fc000c0804f8500668480188d6f3c007406796400a00801159481af4834458df2c00a2080254b00193081aa0800151202fdc8054,
  0x8004ff00d8c880281fe2880024080349100b4c08006080019900dd34807808052db007ca4822e01cf68009c430fb000fc119a1803d4080179b001f9080400693f000c808029bf05c900804e07859c00a008018c7001704802608000b5053bd8801e096a6f9000014804e0802a13007400801654692400020802ccf036c10801601d63400380a8d0400180825579000254801008020b900fbf480366f9a68002408d09000ae033e940014215dc402100880e8100004481a20800f291d67a88030081dd05000138804802cf8800840815ba50030f0805c026cd8001808bf5800dcb79cf0031877da8002a008032e9089ac080020804c1500407c804208003f10cc718804e03126400060800823003fb0802e2d68c40008080010d03e794803c080d94300538c8010080092f003f3c80b4165f0c000808050ed0068448012067ed000160800b6f021c9c805a,
  0x3fae0009c081b88300199882de08138ef001294805e0b1ff0003208018f50017e4802a6ce578001032ea88005a0853c710000b48072080006708000bf319e01001808004275a25508024080388f004c0880180800ce5002448805c269260011a03bbc4004e0805c0b0086b080120cb08c000641ca2000120800d550f2324806668437000540b9678005a08fc7fd00005c80040813c1b00060c803002aa440270045a5c00c6346c8000561dc78c005409236c000608007791881a0806049ada0000608003c74cb72480a2080c457000430812c080ace1000238825e080008b0800199040085007e08002bd1ed10080d80801999001db080280800a9f260700803208002232c0c5480f0080006d0f51a4800c088311900004c804608149db00082880124ed194002c08000ef02509c801008000df07407c803208245e1000e38801c200000b1eefa080540db798008c0a402000e2081ca3b0000cc80c2,
  0xe28cc001a0801e8903bed8809a8dd98c01aa0801517009900805007a56000048bd4d80006084f9fd00006c800e0800665122570806a0819b2f00017480780801afb002c34804a01e548009c0202a0019c08001d3026958801408339850001408018080011b350bf08046499f5c001e0800067080046302caa90012080ea4d0025d4818e080a7150006b881a4080052f056cc083ac0426a80066080059305304c80aa12e0380016080b21300045c800e12e600004c0b941800241258e000020917e3300001c80120801d2100dc7880640804f6d0298b080541386d80018030288010a0802ce90074bc80a6080214910d448804412175001120800c8303749480de2fdf30006219b1c400060806ee90010c0800a076314000e1edeb000606d2490008e0852a9500003c808c0802fdb00053c82bc080229f001cd4804e080079f59098880420805f5700a2fc802408002690ee3a4804e,
  0x80464301dbe8808205514c004a05f59000600548b0002409d6a800d80823c8300020880480800a7b007c7880524a01840072080120d0207c080721b2cc401dc03aa3c009a0801b9d0023d08012080eb5b00012c80b651706000ca1d22b402180347ec025803c4240048c16ebc00d008000e5080013703af5d003c0371f4012e1530f8000c0800565004c70800408009550294d8800c0801e4d027e7080440800d3d012568809c0817fad0007f080540804ded001418802809bc8800cc08013672fb9e08044080019123edf8816c08000e5080010106138101b250f51c00340df7dc00680a259c001c0800185080062b0196d5003ed3ec5000300af030001008c2615000090801a01a05c00b2b9fdd800b6220334006402a63c03984f4aa400d8041884001e08118c90008488016080076d00261c80b40808ce900da1c80021aabf0003a,
  0x8088d3007e28803408019ed000de0811608004e1007bec808a0802e2506bc6081e00800b3f00406084623508ac00ee30cb4000a2093ec4f00000c804408000b5080014b036e85003c0800ab508762c801c08001c9008394800c08000530b7e948002a165b800840800be900e86080180802a89018e5080040802a65015ac8802a08030a9004df48078091a040018197de4003205eeb000289e72400042080fd0f000264801e135c000018080e7c5001170806808016eb000b00802408051f7001408808e08061e1006c0c8152271fe8014ec3bebc00d808008db00a4f4801e08036cd000810804a0806ceb00118480160800d6904f59080a8080018d05df6082a00bc22002ee08008cb0d6554816e08001f7038ce88002080ea4300010c800c086ee9f0000c4803c0801f4b001514804e08038e101bdd8802a135e74004e0807ded00f368801c068d3000200878acf00011080460801139001d1c803c8e0f1400500d219c0042,
  0x800119080013d22b7e1003e7c0b340090082ea40028029244000e0804307004bb880301d6c08008417baf0001008e1d8700003080560801fff0e476c80640a48a400500356d4002801dd84009208030d70011f88096086667300006480360800aab002270808883c1600032080082303d7d4800401f1dc004408000df0800251013ef5017e33c9f000ba085c6a50000b4802c0358dc005a2e6370010c08100b100118880ba0814ac10003b483bcb899fc004c080015b03cdd4803c084f88900003c80e45e3c14016a3b984000041fae38000e080094907471c800435a774001a22d4a0008418cd8800400cbdd8000875f2680094080038f037aa0805a10e834002008016f9005a7c80ac084f3ed0003248092080092338a130806408000c70172c88002557adc002a8342500036081f3fd00047c8070080134912bed480020800905010940803c,
  0x802ed3025750800c8d19d8004e08004a315199c801c080142f00c0e4803c0802cdb00cd14801834f344004242baa800120e859c001403f454008808007b500546c800808015430cf8ec8028a1bd7c0006183270008c7145c80024b513b00018080b053006740807c081081700532880380805cc3000f088052080047f59f844800803499400220511e0000208027c02e807d4bc00721d8b5800a8080243d0008988040019e48004a092dfd900001c803475957c004a039998002808018c70089b8808a5dd52400aa051d90012a0806e2900297c80080809f910008ec800401e89400600248040024080c02f003dbc809e0802cb70028608058095b5001ce2d6dbc047a2ccb200036080035f03abcc807a048740003c0f3b68000a4f197c0014083408d0006bc804623da8000140801d9f01c3d8801c,
  0xe9a2401b0087c07500003c806e08002e302b0c080660dfa74000608010790089d8802e798c84002608004810956c08076080011908001bb01584d002a0add00001e080ff7f00437480260803f3d0231b880400809e3b0006d88032080095f17845c80a8080994700055481d4069a3c0372080af8b00645880c00803c010053f8821c08000251960008012a54414000a08006fd066168805a085f58b000084803e08017bf08ee888028080045d109d88801e0824a4b00018c803001cac400060444600024cb5b1800065bffa400da2b32b8007c084a9030000608042588e4c002a08459df000078800e080280d01824480106df43400aa0801bd70f5b18810e08060f50037b480a0080064700f0b4800c0e3dfc0056039c280004d6d790005603361402525ebc400016085f51300018c85d6048b8800180801163006a3880560847e810000d480100801ac9014bbc800608729950001e08098,
  0x800d1f17e5e48012080015d0dbf488084293a6000021972e40006080326b002b30800c0b5b58003c0800137080089b010181003608005ad02a0d48060083c48b000244806c5c1d6400220806fd300b0e880480800da30c8e688342b47ee4000c08001cf13d81480621611f800063dd44401dea0f38000060eb56c002c080009502f17c827461182c00d2083357b0000f0808008032f301133080481bd00000900f5060001208059f5000a34802474d8fc000c080434f00080c80040663cc000e0c52a8000a08009a3043c14802c1b78ac004203b608009a1c3314008002a29c004608001af020d788018067218001e08a421b000054808008168d900092c80d00801a69000b7c8372191178015c6d5f60003e059d7c00420800053337fa0800c1da8a8003a087d2c00382deb4c006c080055d0163ac804c13d9c4003c,
  0x58fad0003810e380022e0d603c006c0a318b700001480223d0a2800080800ce50085b88078577fe800be082cb130000fc808440f6ec0018081fdf3001764800c0800a7b001f2c80500800c110047cc804e0804ed100c700805e03a2e40012108420001808006cd00a6b0801a08003d1021d0480b408c4837000014848a03d8c000920863140028127ddc0042086083b000198804e080009531c044803e0aa8d0001e04b96400d60841aef000048817c0800a9300233080781a0a20001e01c16c000c08015650017fc80122a524800180b8a18010c080568f000d208002083ade70003f4802e84cfc000500801e07000ca08010134b80001e0aa57400903b868c0018080707501e96c809e0800e3b01934880780806c65003458807c2e36b002d602fae401b208000e50406c08022080010f08001c90111cd00200284ec005801a4fc02a0,
  0x80010d08001c901e32d00dc08010af1f22ac80da04175800646a6440004e02310c02d60801b310c8ec8833c08264370010808008d9571000c602eef4004808003e503ed64803a08005e71193a080500c824000182bf450004608016d90024fc8014838fdc005a0483f8001252ed2400460ff528002c0807e3500ce60801002508000440c581800100804289003d988006080002b07ce0c80620800bb9155b2881d80800d2b00124881ac87fb00002a0802881010fcc803002e19c000413db74003201a1a0009c77bb2800062df20c002e08001a3845940802608000f10aa70480041fb75c001e0807f43003f3080ce324d0c043c080505301257c8044080062b52637c807815d57400040800d5501455c800ed9b400005e08065a500048c80a23b8200001a01fcfc0028080191b00b25c800c1769dc001a0800fb553d19080a0,
  0x8003cb00a1c4804a0821b4b0009e08030084a2ff000140808e08039bb00e3dc8104080a1a50001fc80ee0c15c0005a0807663018204824e02fb700028054060000e387a3c002404874c001832c114000408007bb08462480200267dc007608005930031988096081456f0001d48032082d4bb00063880460801615006e7c83bc080230303a754809008007c9b3aab480e267b1e000d208017e900f75c808a0806c9100f76880140e1e800016156dec004a08006550b3e40829a8ea6cc000601e280004612267c0072024c90003c02f17800560803fd303c3d4802256a2b80030221b98001407232000520c081c003002f82c0084080c93d0001d480060800125017ef8801e4f74b4005008045e302b034809087d0b4002408041f301b3dc802a08005cb0060b080646a7088004804e70800625b6204003a75936000b6,
  0x80608501a48c806608005090080c8807e080c27b001cdc80880805ad3000d74804a268a78001611916c004e5a5a90000608966cb00009c8024080052f100cd4804e30ee80003e0823ffb00035c80b402559400de08007e108e420814202ffdc00c6089fbd5000030803206b53c00064366a0002801b4b00032b2c70c001608024d9005280801e08006f14fc3ec805408007ed04161c813e02cbe000020a130c015a08000df02e2488156080124101875c8288051c84003e080003d080036d19789100280801253007b60806c5043a801ee08caa5900001c803004c0c400120a37c8002a08969e5000034802a08000e302f00080220806871004644808c12806c0082082a485000ba080748368b800061b23e4000408009850ea054836208000ad055fa0800c0224a8000c082a45d00007080dc02a978001e7f20e4006e0856a000b2026f4c0024,
  0x80793900b6f8803c080170f01e9b080280800059c3942080c008003fb07dd60807aaf80c400be0805fcf008af0845c080013d6ba0a880c208744f70000f4803a02568000441a80d8000c0800fd93a65a0807608065a100102c8044080165505341480060803b1100aae0802e189f0c00d2404160000208023290021ec805a0d0c480064080019968d96080120805d1900092480202f6eb4001e11bdc00078080067f013c1080969e43440046080a2af0021d880320240bc00b208000131806f0803041aab00090080d34b000330806243144400182a6b2c0036b1abd0009602866c002a080b4dd00163080300803335004f9080903073100012080a5f70051048058080011b23190c82b408014d50018c4810809326c000a080013901a7f0802608e25c001e080c0f10006e8801e56f684004608000290b0dc0818e0801633027b8c800c080057717f36c807008beb40344,
  0x801c8103f2348336080d49300177081f408009771cd2e88108089107f000038812c3de70001e008004c1250ac08042255404002203c37800360a6134000607ce0000a408062d5002c78802408bc70004c080292302c538802a21d7dc006e0800cfb001348804e0233fc002a44ca68001c080064702b98080d40febb80034044a3000080832f510005e0817222eb3400660813b1f0005d0807808000c5080030105994100960800d811fb9fc822208000c708004ff02f0d1009e3a38a4018a01fb00003c19b76801b608026270006548032068f38002a47720c001e08011590a1638803078bd3800122f1e2400600d20c4019808000bf036034806408004a3007be4801e0aef30005c019fd8006066df2800be080138b00236480260803e57000bb080ac7a60e800a80800359007458823030eca800a60803ad50349148008b254640012,
  0x80353302e558808a8cf17c00487f3e6400d2109430001008016d9023b508002080161b186d348054c3177401da024d7000900800223016e70820ad48dcc00240800e1d1bc95c808a01ccc0003459da080054080159101d6708006cf141c002a2ab97000420804337000ad48074044ccc00d00803d1b05f82c80620801ba701f180802826a1b0003008017c907c770807808001bb0485a0805403e778001e0801bbf0eaa5c8138080322908edc4806001e03c00da3168b8016c08006bb004d408092081ebbf000d4c821c08013df209d2c804608009230020b881fa089981700001c80308d3f04000608005e706a9e88048080201d01aba8800408053b9001b608006954d2c001e34de380002076094006c03a19c0016056bb000060862b2d00008480241a6cdc001a080146b002be8802a07850c004608698800f0080348b000be88006,
  0x9838c011a4911980204596080049e04955c00900272d40006080017508001a5025af9001608019cf0b25b4800c08002ab16440c80540800aab001674801e10bff0010e03ed5400602201040018087172f00015c803814e274001e0803bc3000d58803608016f70018148016028aa0005c0804735004e88800c0a2e05b00001080580dede000a2080e2fd0076bc800e080081500584080400806155009540800208265990009648088475a04034875617404f825a8a40006043b60007e082bd4d00018c8044051ae400301f95140004080210d0017f4800e06ec18001823a65800f0069fe80006080006108000c704bb6d0042d2d708006008003fd08d9c880224c83fc00c60802a4f001c0880f601b024000e0801675004fa080062d2a4c004c08096fb0061a48008080018d08a9f48028cb876400920800c610044c8800a8d23ac0086,
  0x81059d0006d4805a13a17000c0080b14d006250801e08003e50058b480420800ad90351b0818a035a3c00920b92a8000c0806265014ae0800a4969ec01e20802f7d09068881320800871004ccc8126080163902213880040a1b500018080011b08002a10274e100240802737000948800e0846a5100049480340ea93c0008488bc4004c1c467c000c08001df0662c4803e0802239024fe8805a03de74030a060450007a361f1c004c3daebc003e080061705b56880b826b698004206d1dc008605f6d8037808015b5000b08802808000970800503027be9001e024fb4001e08a2e5d0000308014080048b00c9f8800a0802ff9029514802a0800ddb020b8080420800b990cbafc801e080384b0047408054080049d0300d880180849a800020802afb0005b4801e0ed878007cd644f000a89be4a0005c71f3c8003c08211090004d08018080009d03dc00800604f66c009c,
  0x800b03007d848010080051100876c808c080337f004fdc804208000bf08001eb1ad291001c0377e8002c080059f2fc12080282f859001160a184c0348021124016260cd1000364ad40c0022c8bb6000c00845e230001208024080364f0025f8801208017f5107dfc803808024af0c2a048010080021d00b07c80440800c6d00abd4802a08001610b1f088028224d18000257e4f4001c080006504c98c800c08008f506fa74801e0443580026080990d0028648058080963d001944801a081001b000338812a09ef86f00000c80627b7fa00256080017f01152c810808253d300009c80140804549007afc8094080321700173480e408038cf05718c8312080031d01edc8802605b3f4001e0a25e0002a099d7c700001c805408004c101405c80820804a7d00a4a0804808006232850f0803208a1d0500008c80120b8c78005e082a63d0000548014080004f04f874800a087114d00009080980818c650000e0812a0800f5b1debfc8014,
  0x80008b05f7f882fa03b684011408004a31b157c8196ae198002120800af117b12c80a67c4f70003e0843fe100007c803008000e5015734801e0806493001108804689df3c005a080010f024c48803008028d500e748800e080008b0681d48046162f90000610968c00ea93b7900056afe2bc000cd2206c00a81d65ac005267f188001e080009734379480fc05601c005c58b21400424d3708012a03396c00660800209a0b1f8800e081605500038c8094080044504643485fc0b3a640064080774b0005c4800810812400b208028510112b0800c080023b08002f5009f7900020cb39c500000480a6080015dbf5338801e01cc8c000e080006d0800137021791002821b70000627280d4003a0620e8024209e72c002808000b5019d04800608001f708002d703592900260801ff311bcc480060800551091810802208020e7000b4c80f6057ea001744d23f80026,
  0x684ec002804728c003c08012730072e480e60827239000d1880100802c410010688044090f73b00001080101aaa50002607ebfc002a08000651a99908024080143300cd78804e335f8c009a40c7b800120800a1314c4cc80320800d2b00aa5080a808074390002c080340804f0900a578812607bdd4031e0800647002f7084260801b650055748044080dfd50006dc800a0800e8f003af8803e3f5e3c0036094f00001006066000780803119079350806e22771400120800617190d508010080095f008cd0800e081e4f90014ec802a0944131000020800a082bfc0032083744b0004e88030032dc80010dbf978005008045d9006e4880060807f43003f74802e0802225003de0802a080377500276c810408004cd006a34802a08036e900961080a0812df0003c4e427800900800cb9001ed8805611ad6c008a031dc8002812cc780020326a98005e9b38d40002,
  0x15c85c01d209325800180801afb005d788026080018d08001c900a56503d20800b2300512880280806c67002ef8800208031910305d480220801367000cf08008080007f06b06080280802b990046b080020810651000134806c286604004602e1880012081a5430001a4805a080ac1b000a50802a77b95c001a073c4800704b93a8014a11324401f80804bdf00543c801a04033000f40658c8001204a15401ca340f300160080010100fdb0803e0805563007a748022080dd0f00297080320cc1833000004806a0831a2f0003a880080811bdf00027880240801525224540802230ad1c00024d72d800c40805cc30048308188455fe00198908b700220036e10003c08022310044888042080004f080014b232a1d0054033d2c01e617700000187be25000140801b2f0d81e8807209139ef00001c8108080157d00482c80161c2f1800140c086000220a31aaf00000c8038,
  0x83af690000808030db4a200046255bac001e08001010152e8802a0801f85096bc48020080201d003cf480220800e9504ba80802a08136c900099c805006a7d400220800b8d0015d8800e01d83c001028c02c001a04323800b80802911006588806865e37800100800cb3053238800608000bf08003550460150194c688ac00100850f5900003c800e2e14e800302c0f7800103391c8003c0804c7900b5b0802c0abcf3d000008819008006d303a48882640801fe711c37084be2418a4005a210c20001e6e539400285ae244000608016ed01c84880300800aed0019088020080159702cdb88064085fe63000060800e089cfc001e2db0480010080f02b0010f880080cb03800823cb0c4002a0ee44000080ad150001e081c1db00086c806c7a923402700796cc0022033408002008000df1373d880660803aa9003fa480c406e9ac002c,
  0x8022310017448040080022d05b7dc818c1e087c002408035810011c480260802197001030805a0628ac002a0304b8003c0a26bdd00001080060216ec00a2080b9a70007c08010080094900312080680800ed5008ef080420800167187d44804c03e96400e0080156705699c826e0800b110017e8811a0802011000e1c800c05aeac0074080ff8500067c8168080467b0073dc802201c8f000180807f150007e080022acf4c002a080005908000c708f939000a78d2e4005c58961c00420801d3903f548801e3f023c002a638ab8001001a148002441df00001a100003573ecf4804e0801bd900293080160802e25009bdc80aa08003d11f2430800c08008bf0b2838801e081018900079c80520800a1f00af3880921035c4017408006b900a0e48012081bc91001b08800a11cf4c0014a66a6c005a080001f30c39880221c7f4c001a08305fb0000a0860c0800a31afc53881000800cfb02c2c88044,
  0x2aaf00060080025904157080282d0d8003265a75bc00a002c7cc03fe0361d8003415b8b0002628b0ec000c381c1c0072334678002e080232900080480267a9020002e0a8dbc00d208146290016e0800c8e1fe800540835521000420804208000c779e30c8026080043f037250800408002ef0c0bb8809808456290001d880240803c530302508016475bb400500803f7900749c8006080055d23a3f880400804d290095b8814c0c496001002ef860002008001fd00cbe0806008001eb239de08066080616f00242c823a081772b002620810202116c00a00802dc503588c8056409cd0003a08006a32ca78c809c0b0f4c0146082f8cf000068801208058bd0042bc803a08003b9bf8920800e94615400e203cb4000027e9fc400780806d2701a45c80ca100050b00d428803c080015178f5408012084d740078021894019808003710ea0248260,
  0x8108af000ccc8204082b7ad00012c827808024170222c4803421b34c00d201be88001408009eb00c3d0804008553b5000090801e080016f08002bd052a7d00fe082c513000188800a08041590059ac803c0833ba500078c80380301e4003603e1d0001e080fa0d0005cc802e0803d37000c18801812efb8001a193f7c00061ea3880030080064706b6f880162122ec00142973bc0024080146f1d71e4801e080d45900037080a21df96c0012125d68008a8520c40208080bc8300309c841c080017f0406b4805e22eab000f80800e270140e0800c080280301ffd88046168dbc001452bb14013c0762b4006602c6100060aa0fd00014082fb8d0000b880340800dc70189c080c84ecd70000c081338000a080222103992480140801c19022cc4800a0803c6b0005e8800c0808357003c908128080123102c920801803a2b0003c08044fb0364a8802808003fd00fc48802c,
  0x5b1c100008080020901d50080e240820400ce0800dc9050e6083240801675000c68801e080833f00040480043d41840014c6545c00360b2b80000a05e4f4000608018fd0071a0805c080045d0034a8801c024690009c0801cf900235880a808001851c4778801a08001eb080025100ff5d001002cc3400300c00b40024080062b017844801408132c0042080003508001390c64c1000a0800d2105a26480060800bcf0050a080fc080f193002748821c080051b004a7082a60809cd9008bec807208033a10291c0801a09ac0401a208016e5005c88822808004a36a36c8802602663c000408c59b9000024815c01ef3c00080657140006080959b002ff080304a5670002a01b844003c080d7210001dc80300803cb50014d4801288dba000340b6cb8003e3a90840024466d7400cc080071f17bf64801cc477fc006208013070984e08030a4da0000340f5898037e,
  0x80560b0027d8804405cc50001001ee70007e080468d000d5c808c08020b1000b5480ae100001d08000e915c761014e0ae084007408008c30130dc8012c2180800168c5734001e08001d3081a50800808012bf1ae1008030080014b080087100dde1001ca53618002a2782ec0008080045d0a4f548054074bcc005802b23c00c00533dc00c8029264034608201ad0000f080660d1964007a2525900028080474b02610080d2177f84003006054c00140802309064dcc82f80800f5302afcc815e0813e1f001258800c08004451f1bd080765c052c000c18ca14002c0800745002d04803c052a14000609b007700001080100800dcd0ed99080080800355008e00804608013bb00561c80061d06580068080050b006b98805412d030017e08006f700414c8056716a3801383ce66802fa4220ec002e0329880018765648001208023c90a5c548012,
  0x8054370010048034081a0ad0009b480ba249138003c0800685003540806008003cb5c5200806208122e70041fc80340c5c1c00502bb89c00580801feb0023c4803012f534001208002bd04e90080a418ed58002ab5f1ec005e10567801384e82980090064608003203aa6c001802f4c40066755cd8001e08196bb0000dc80700805b870058bc80320202b801cc1aeda0031408000c7080098f01268903701b2f88003c138c600014080061f0073788040080c119008d78800808086cf000e1880100800043059898800e0801625026c0c80585eda6c006c0804771001e84802a01aa90006c06d698003808003fb03a74880182fe828000c08004630b2840807808004c104a0b0803604d804005806b3c40030471d8c004e08005ab02af188014095cf0009a08179290000cc81ac084bfef00008c83f40d9ee4015e0e39200094,
  0x9d79b80024138a80003687d1dc005403ede4002a08009ef045fd883c22d4bc400a602cfb801b808008051697c8800608001df0078ec80420800b650044988076080061100428481aa08002230174d880120801b4f006c9c80200804cf10020fc80be086a48f0000d8802c08002ab181930800c2ded080054094cfdd0000108064080031304c008803862018800481e657800280294d80074d220b0005211f09400360800007080009d300001001208002bd00a8cc81be080051500e36082be08004cd0afeec80163c8118047c08051170026c080280801b91008bb08002085a4b10000bc803a08002095d7a288018a659480072080d48d00054c80240c825c00ba0b1fa80026035f2400040800fd300345c80308511b40012c91f5000248105b80042032b2c003e0bb8e80016046ca40014080377500082c80720dc7f0007c0cecb80062,
  0x80566b002084801c0815b15001df482720802c6900059882f208012af002064807a09dd04d0000108004080079d0fed78804247a4a4003008021c100215480da080018578c4908066d1bd7400a2c8ff8001da05a20c00286e3094018cd8936c0006084430f000078803222054c005e08001df00c4388044040c10001214594c000a036ee8003c86100000020224ec00160800d814d6c708090080f7a50009f0801a0800617004edc8060080b5690058ac821c080009708003f50294650372080061111d260800a0800be100bb74801e043110004208003d10054548048080d86700012c801208082090002e880420838c41000144801ed6915800320444340094022824001a0800d8564bd48803408000a7080045d026251004422a43800720800a5700c25c800a08004190043b08038080025f31ebc0800a08a414000c1ddd14001802042400b40ccf6c001acd67480040,
  0x800a3100837c80140805c7d000bcc800a08004630316c8800c03522000ba0801d9f0032ac806e0803e65001ab080280a00800020080149f0080c0801e080d48100157c809408018b900a7f48002080647500057880b80c1e780018128f580138086c077000078800e3e848c0064080d3eb00026480180800641a2dddc80ba5bc2c000260962db500001c80340958ec000e0e7530003c30632800460852cb700005480200801999001e8c804e357fd0019002f910020403796801681cdf58029c910ba00006080215903fc2c8048cedf74002a30839000c00801241003a3080223804cc006eb87a500018083137f0009a0804c08058bd0003788038080244303aac8805808309110001088012dde6a400140800e9b1c4b34802a08130af003a78803c080c6a9001510801c0800599007788801e080073702baac808008029f3019c048018559d24001208018c10184488072,
  0x56458c000a3b88f0003c080335f083dd880023268e400e22486700018080015d08003b3029ac1004408007eb1893b880043f5790009e08008f50625648046080201b00fa98808c080017f080024b033231003429149800d227087c00421d934000363b83bc003c0809c9d0037748056166bb0083e967404007803fc3c004e031818001a0800409cea5748024068c54003408025270035c4805c038884001874501c004044bd04007408012bf0026bc808e05cb98002a14a8f4004e373ae80002422cd4000c1ad5bc0064da01b4001e080a0ab006138806208013d502ffd4801c588a2c001415124c0012407d80004201eb8c001207853800120802a6d064294801e09fda8000c080259f001060802a0803ba50003bc801e0b5e1000600801d2307139080ea0887f4300001c864e08014b106dea08016,
  0x2e4d44000a13fe6000f601d4b4000e4d31880006080057700ed8c803c30322400600804a0f000344801c0e8f1400ce0822e730001c08010234ea0002608018df004fe48052080e6210047d080c8229d2001500802351002300810c02db880132080018d00d98c801a17a110002a36d8ac008a0a6bf800041d8560008c08091d9011528840c032730000c7e3b880092080096b1028fc804c02f9c4000803a844003a048738000c0801ca3003240800804baf000c608016cf1b97c484380e638c002a78d160001c08087bb000be880c802067800880800c5f595518802c0800821056cb080162cd6840036080031d0262988074080037300ee70805e01c9ec003c08115b10006e4803c1f596c0054080387d00462c80541f686c001408004cf009d24800a062178004408079ab001db08064080005908002770543a90032,
  0x143c40002c10ed78000a080eeab001164801a08009a9022960802249d424000c030f54001808ae41300006c8048080031301988480360800287298c9884a0028f8800a2080015113237480d0475584005608046010024f8809c080134f00f7d08018080039702926080d810aef0026a256ed40034080d9810033cc803208017b301031080220806ca90004a4806e08045050004d0801005fcd0002a05b74c004e0801c4f016620803c080025f007ff8805a080003b10a5a4801208013ff006ed080a4080006708001511dbc89002a377f24000a08000ad073f2080240802e37003c7880140800199080056500d0710072021e24004002af3c01800a7a57300000c84943036dc00124198c00034166d88009c08002d778d3e0801e08008db006f54802c04429c00fa1d79a8001a08028490271dc8052482ac000020c946c0024080026b08002770670ad0016065da80002080f89f00531480a8,
  0x800cb50a843c8022084bd00008080280d004880803008165bf000220801654b94c00500800e35003124807249e11000e2080026b865d1c80960815f53000780805c13d7e8000a08018d701026c80c008001f3868bb481da0800623b497808162080ae8b00423c800c080067f003144842c080102b006e1c8032080375d00042880822215ec001e17d0480026080749b00058c801207ddf80060083501d0007188042080039700e984801e0cc448000c049720000c5d936800360800e270024c4800aa35ca8001a08872c00422dd7f0001808ab8db000020809a8ab3c401b81d132c012408001d3040e848288080178d003c9c81ec080018507e7d48192080303b0028f88026aabe64003c08035d5000514803c20984c000a218658006e08006f707579c801e01f040002a0ca876300000480a8080037100f49c80187cefa4008a7ae9e8002a08082f10003dc8022,
  0x809509000664803c8d1414004608001a5cca620806c3c8778005008016ed01f65880040455a0005608007370fdd2c80c008144770009f4810c0800f0d0a341c81882cda7c00a808002ab0d4fe480ac09e17c900000c8138080485b009ad4802c05f5f400280a1b30500000c803e0832cb9000050808a080035904eacc804c083835f000414803208000e90800137035601011e31d814006c15f6fc00c808013af207a6c811403393402ce0800359130db880420865b750001148002080072742ac70802808001af074040805c080025700c7788016137ae400b0080325900521c80ac11dc0c00260f737800480800c313048e880466f105c00266b6cf0001e0804c1503b77c80126b5bb000e8082ef7f0003c083aa0816595000194816208003fb00c66880280806d930169c88020072a28002e62cf640086b77b50004c0829087000ac8802a0807bef00066c801a0800c95076150800a0800137080025100bea50014,
  0x8005090e1994800a03ed60000e082af5b00013480460810cd30005e88038080071f32b9a8807c15c030003c0841ab3000228804408000494df8f0802208008ad32ae7c80683ee46c004c30fb1c004408001f300a844802808043270006e4801208004d500c64881520896f6d00002c83a208497a1000100836c080a6990026388028080251302f86880066720b400180d4dcc004e0800139011100805a08256c10000e48042080024b02281880ec08027e308ce7080423a0444005a08ca3270000288016080011b06a3bc800263f068002e080052f100b6c8002080071301a678803408001c93f1a408036080008908000e31790c500542bc74c001a081e3a900105880880800fb5002a48801a54865c001634ff38002009dc5250000088280080159b0410b882d00a492800681c1a68016c0dc680038008006df027c8080163b5efc005c90fdfc001c06b724000c0801bd105eeb48008046eec000c,
  0x802c8700273c801405ae8c004e02efb8005a0831b3100067c800c685ab40088606e6400360800fb302901080060809feb009a44802c0800c9500662c803c0d9e3400a8080254f075814803a0801db3001fb08038080440b03c8608028bc271000d208054e900d6a4809c08001517c545c834a08f4f67000020800625f55c003601cd4800c0134d080076080026900ba24806e0802c09027460800608218e7000394803660816800340803a5b01aa0080060273e4000c02f64c004806f4a400da01b45802a4dd8a7001a608005296eb70c8004080025704359c801a08085a30003988052a660a4004e0801b2f0060188008080006108001370255c9000a080762d007bb480ea21951001a64ce5bc026a3e3ab00010080bdd1006ff0802408000b308002bd02872900188852280032080021d04adc480040801849000a5c808c08788b3000094802803d65c00742c73bc00b4,
  0x8001a500930080689c84b00006569c3c004025bc84003608002577a62f880300453a800d40803865028f10802808023c505946080c808006cd002a7081fe08018c70072a4857008049d3000d24819e0c4e88005a02bed4000c08018a70b1a94800a08015f703892880180800829009d38801e080137b0060848036083413b000180800c534648003c1000011355e3080500801b59001810800a0801e4d001284800e684fa000640446e8007414e9700016080028393c8dc80740887cbb00001c800a0803347002d1880665137a40012048fd8000e23ca8c004e0800cf7062f208004080a17d0001c8801e5cd204008a038208001e1f96740210080001f0c042c844a0800a3105128880b608061930034e480dc5a9d44018608024af0009d8800c2ea730001a081f7330001ac8018080059f02cabc803008001c901bf44800c080159b01e7ac802e0800065bb6f08805408005ad01a550805a,
  0x770738001208a1e4008e0809737000768804a081a0e7001ce4802413eeec001808000fb080010f01682d002e0a68300024389988003c0800a5717a39080a80800c83020220803c080038f0668b880604335a802d80800b65026a28815602c5ac00963e0d20001c0800095018618805c620bd0007c07a2680236080775f000b5c809c08185f500067c80340800097237144801a080b6a50003b88046080201b02d81c800e08012df000d90802e08003ad29be2480360801e17113718800c080031d6c31b0804219a3ac00d40801ca51778e480160897e3500004880ba0804e1703071481e20800161080051101192100a808000bfd25ff0816c080e1cb0002e880900800551009ac8802a080085f3693cc802a08001cd038c10801408240d9000c9880be080010d29226c802a1f1bf80026080461300089c800c02cd6400a808001b1034d5c807e02ce2800220802a550046d48006080f821000df88048081258d003e58802c0800dc9001af08028,
  0xdb13c0022037728001808023030087d8804a08012fd00268c802808005b302c1e481200869b5300003c80540815d9300057c845609fe100068080033701e080808208007cd08eaac807208005950d369880125a7c74002c0800d6921bb848042080018512f098801e024cd4001c2e6d94004208007eb0ac320801a08058550052e4802a080122928ecf8802e0800be11d961c80b6030430001e07af6c001e0800c7702e92880460801d1b003b4c800e046c10004e08c48a900005c82744c9d34005a080153d1e2328802c073ae0000a042cb4001a0800a3d09b078820a031c84007007338c029008005950078dc805e0851d030000488006080097718110480200800ad90fd01c8024087ac3f0000c4800a08005fb016aa080420801b3b002dcc8078080a4c3005994801809823b100000c805608013af003e50800408001eb02dc48823c08003b324e7d080720801f51136a74809c37ad5c01a2cde81000ec,
  0x800ad91a94fc80300d155c000618b868000c0803929022380808008001619ca4808024081da0d0018e8801803f218009c0800745739ed0817a0810a410004fc8076056c70008406d938002441dae000b00800679119b40804c2849e8008c090f03d000050801208008210bfb34824414f82c0006080211305bb488014080021d58edd0805403332800c41408800014080976f0004488042034c9c001c0b256c00c80800d7903d36480043192e4001e231fd80042057f9c0014b4fdf400880800ae500b37c815e0493300010088590005408029e90309788044610400003c082a3ad0009c880f60800a491ac81c831809eece90000148018080332f0063bc8060080d7270003d480580a73f4700000c80020801d5300737880fa0806c31010284800e08005fb7311c881140801a87002990800c080655f002638824c0800c31025120800401bfd800600803745034b48806e,
  0x73428008002eee8000c09138c10000208024086e53f00002881fc08063ef0017a080203fb92001ec080118d01f3a884bc08dc34b000070807c03e68800f008001f72278988090af19b8001e0826add00048c801a03f448004077f11800060818e29000114801e08087590013e0800c080121d0390a88062121d3c00220937800056433724002e0414a800440c8ad0000608001b100dc24805a21cb5000b8080004308000a70381c10030034da000085b5c5000840800c0700b5b880189ee8f800580856080098080cf3b000178800a0864867000054802c073f9c004008017bf12048c806208001d308002a102f4b90318943328001002ca18001408000c70800295022fd1001608011e700201c802a0c3630002a08003a90d989c80060807fc9003ed0809008001a30ec9d080780803feb013e60801804bab0005408001010f03d880120808bfd00021c804e7bc3780042,
  0x3b756000064dacac00060e067800303b2f2800100804bbb0028f8801e0a3ddf700000c8060dc71fc0018117bf400ce080091d27e200820a09014c01547ae5b400420801159010bc080140800269029188803c0817585000fe0808204d7fc006663b5500048081400b0000c080ce11e4440016081fd8004a04fa8c003608092f30010888004085b900024072288002a433f8c002c0de7fc004e22eaa0011414d7d801ea0800fd303e2a481460ccc8800963a930c028612c5a0003601f95c02402538fc000808000ad1d3cfcc0040d505400b008025d90038848024087e85f000074806420175c003608003d10168c0801e4edbb4000e081c3b5000098807801f7c8002816fd88000202905c002805025c0014080103d002aac80882d2634000cd856f40066,
  0x24304001016452c004a080042700a568802202570400667ad43800360801583003294804e0801607109620803008000a708000b304a1010138036ed003660f681c004401d68c009608054e9025b70801e08083cb00178480301af27c0036063c5800060803835006904802e080289f001260801e08027c10018e48062081b1b70002208088d7ddb000fe0820a65000524818c08136c700181480060826fd50001308030037b5001660301ec003c0802f09001be4801e08042850429f08096080002b085df480360948913000018807808000e3080055102bc99001401ef2000ae3bd23c005406a4ec01ec7b19540108080795701004c82460957c57000028800a46dafc000c1cb57c000c080042d003654803c03f60c00866579e00252080007f03e0ec81fe0808e250004008010342ea0000c0839f07000078800c0acdd0003c080045d018a6880600808d0d0030d8808c,
  0x808e1f008c8080fc080013d06a2e8800409c480014601ccb400b4273f1c0298081bbd5000084803009735c020408004810d8bf4817c080033b031b048040052a34001203adb8004a03c254001e033a2800120802d3b000fac8024080a29500020c802a0800ce500bf18803a4f7f6400320811700010040f500038080079f0105e0820a080026b0800593007f7d00fa0800b2905a6d88048080080f253728804a08287230000ac820208001f30189f08132081de1900011481a60800f7f00b1808190080074f8f322080020804f7b0009a480420802429010448804c0802c5705754080242ef06800683bd8d80064082bdc90000608060031ce0002a095f34008053a55c00540801f7b00118c81da1b4d90002208061090005c480065dc360005002a500000676054c004608a8211000048801a08032c00de080202d0008f8837011d01800a20800527035db48014,
  0x10dc0000be0803a3100132c821209352000a60803ec303c4bc800e0294b80046083203900006c804808007c3006cfc80445ee34c0010022c4400da2a9e800244daca18006c0801c55002760801408000a307a5a88036080015bb4886c801e2c779000420801af31b439c8036080038b8166a08042099f051000014804e9767c0002208470e10003b4803c06d1f4010266918000b401c09803902f533801dc08009ef005440800c0802225018e98802208083e70042e4804e087fce50000488008080127927f128809a08adc4d000024802c057c7c00180803215000f2c80841f1c3c0036180d28016065371800a40802b3f0266008006080008914c8dc80ee08018f5003c48802c080275301ae4080ba080154300af4c802202fd48006c0800d2d002a308048080001f0f2a608042080337300db0c801e08fbe000a20800e3505aa14808a05e338006e0800d0319f09c8096,
  0x80118100ed40807e10c564004209a9c000904162a000c40800cb508b4e88026083722500070c80ae0800c07045cb082d00800e4b0061f0801c0800f0701d628805a0d5804006e039e68003c0803e11020cb0803608ccd1b0000748028080026520712c808a01efc0007808007d302673080600802bcd019950800c08006f70138a8806e0805b3d0010f480ee080346d009840834e3b87dc003809bfac9000014802a0929200012080094d140834803a18e6b800067075d40006080006b024630800e080074b0a754c801e68b47800640801d1b1184d081fa507044027003fdfc00400706ec0038080169f001d84804223f61800a85ae978001008008ad30eb0880c626a8dc002496dfbc000c133d64002020d754006003a1fc00e8080132d00ecf48008080037701292c80fc08079670173548012345b3000182be4c00034030588002c,
  0x80ee730001d8823e1ac0c400080fd6c4001e2cb2d00004080c18b008aa88038080dc61000c58805208006b9061614801e080397d00880880020803db502578481020a16afd000010802a13bf5c006aba93480032080016f6ad27c803a9292b000f00800a99011070801e09a65c004ad85b40001038f76000020803be300cbfc8018080006105b08480a80802c5704706c8010080151100ac148128543a4c006c282334011808000950800337051d4500ce083f761000608849608196f70004bc812c082b5190002ac806c080035f16821c80260d0d6000183e97b000ac08007550974b8801e080ebed003e64809c0802a9703f87c8032080003d06388080180a89700042080c25d000adc800a0800d4f1f957880b67b56e4004e080010d024310800a08bd3b900003c8026081b9730001f0800a092b8e700000c80783a69140032a21a680034078780005c045ef80034080014b1d36a081d0,
  0x8f01bc0354080d2590003d4800ad1637000082a02c0000a087080d0000fc800c1c9ecc003e080cea70047c8801e080058100ca0c800a09044fd000018800c08c0700042080099b002454809e08bae93000070819608079cf0006e4801408175f300109c803001c8d4001c08000b509f54c803008005271722b48036337578000c08000970a48e080300800c5f554dc080080800133080044f01f4f1003408d445f000018805a1fd58c00443376c400520e4888003e0fe294005e080226303591081ee7a77dc010614a768012c039cf00044034f28000a0800bb90017f4801a08011d7002f60811a0806b2700580c807207308800b808003d700adb8802a0668dc00147f376c001e0808e150006e0803c08c07f300002880b2033ad4008c080038b0982ac8052080008301ed988072080954b000234804e0800c910069d8807a080df3d0049cc816601f93801380800923018e5882c0,
  0x8092ad0001f480120801ec70009f880ac084ea1f0002d0803e0800611035a04804609586b7000018801208e8ef700003c802c080393d00061c809608592510000e0801cb33088008c080040f01a8d0838e0800773016b3c800c084728100008480b00357140034cc4ddc006062ba7c00143754cc0018b72b3401de080008b08001672ad141014489b1b801b6080d0e700014481740dd9f4001a083b58500041080123ecf1400249d036c003c17786c002834d22c00262044900048080199709d8e080ee08029ab0cfc3c8056057338002a071f84003608004630f8c98809a8963640036b52fa800146dc330004605a1bc0008ad76f4007208053db000310800a01ee0400e00a1c9c004808035dd00382c821c081b2ed00010481740e9974005824d2cc000208001b701203880300813b2f0012e88004080112d1117b0804e1706f40164,
  0x800257080064100e3210010080010102cdc0805c0838779000118803a08be6c002c080038f00493c800c19d734003c0801f990bb1a480060803ec3053a20802a0800557018bcc803c080661d0044ec810c02448c002a08008230020e887bc08005db005df08002083baaf000044804c08003fd006d74800c021564002a2daff8000e27d49c000c05682400760804f7b015ca880c809e81c1000008801818d2c800060800bf5002ccc801e11cb4000421b8bc4001237c678004c2e8000000e08058df00043c80580806fbb003264805462718c0056080024b4312a0802a39ed8c001208913f300002880403d98a80006080006508000b55036c500360815835000bd083060956d15000024800208003e500c3a082880801a03009f7082bc08000b301a7d88066080042700468c80200805c75001f6c80c608004a3003ac0800c0816ab90013288028080577d0236e8801259bf1400085f402c000a2c82f00002,
  0x80efc500093081160427fc018a100001d1080f08050080018502b8b08030367850001e47aafc000a0840ba30002a080620800f4f3f4a4481021275f802b2977144001e08008ad011ed880fc271780027008001eb01b32080282310f00024080016100c6488002080017b2f305c80283c7cbc008a30e3a000120806571006954806613cd10004e080107900a5cc800c026afc001208003ad004398801e3649a400f032d8c40002080224b002af8801c08106bd000180819e080049300d44c805a080433900ced080141f04a8003a080dcbd0032dc802608037f10497a8803c08003d7004910802e0816033000354802608029a708e6b88034081473d001da08182080006bacbd0483164daf30027605579400f80800529080052f004b4d007808003f500b6fc80180820a4d0004dc8064080fa510041c48012cc85f8000c0800581078d50803e09eddc001c038154003e080007f080008b04bec10030,
  0xd280400244c6f2c009cd569fc00321000029c1a3188012b6906c0082080026b26b950802a04bc6c00540222fc008c0803f79016084804c04b4ec0054051ccc0042304e18006c080023301698080060291b40036080149f008628800c11de1000c0082bde90005d080ba08007c932066480846e9cf400085ce894004c34feb40008080002f080016f10fd8500fa0819bdd0000d8846808005092d958880c0aa8788014c72a5e000a80800713002c9080840c68d800066dd3b400ae092e69b000020802e0800f3101be7c803608e60e900004880420800347970be4803c2b2dd4000eadb0c0008a34e4e40010088bcc00320802c3900d89880369e215c006c1c352c001207f7c000240805b1f0021b88024080271704fc9080e808001151ad6608014646ca8001ccb7f00002022a0c000100800269b6cb208018,
  0x8168d1002298815e0520040018123de400460834c0001e5aff6c0008080015d00edbc80281918740026030c58001830eb2800d00802e19071d188168080428300124880200800bf53ab458801208000bf88bb5c80700801aad02d06c80420804193004d7080ba08001b708002b300840d00328b449802ee08003737cf954810805a5fc02fa08004e101556880fc07afc0002e099dec00142d2f3c00a20377080028159618003046b618001412c5e00064052a88006808010a505763880640802e7f00a4408042,
]

theorem S0 : RSFrame.seg 52999915000000 52999915998496 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500504154150045140045450455555514505114555555555055555455555515555555555555551555554545545505555545555545515555515545155555155545554155555555515555555155555554055554555515555515555555515555155554555555545155555515555555155555545555555555555515555155555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555514555555555555555555555555555554554555555115555555544555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999914991808 0x0 D0 7577 = true := by decide +kernel

theorem F : RSFrame.finOK 52999915000000 52999916000000 52999915998496 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510104500504154150045140045450455555514505114555555555055555455555515555555555555551555554545545505555545555545515555515545155555155545554155555555515555555155555554055554555515555515555555515555155554555555545155555515555555155555545555555555555515555155555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555514555555555555555555555555555554554555555115555555544555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999915 * 1000000 ≤ n → n < 52999916 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999915000000 52999914991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999915 <= b) (hhi : b < 52999916) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999915 52999916 RSData.cov b hb hlo hhi
