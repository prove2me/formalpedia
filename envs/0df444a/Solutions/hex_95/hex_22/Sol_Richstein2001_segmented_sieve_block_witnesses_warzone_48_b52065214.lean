-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065214
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:40.285647+00:00
-- url     : https://prove2.me/submissions/87e91999-596d-414c-b354-db49df85dd0c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065214. Every even n in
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
  0x8000df08000e50336f100f02cc670000cab59b8002608001614df914806c0800bf503f994802a08003550485c08006080a9c100037c804c0800035279c9c8018080018d00cc6c803808914d500001c8012080059308427880dc03cde0006c0ffe88005034c26801b6080e00500014c80109460440038083c22d0001cc80160800509024780800c05ae2800300803e1d02227880628914e4005e2cb4b801820533a405941407d4002e0800869093f008068022250001e08d45f700002c809a9b8ec0002008b180002808000430566108014055c780004171c0000020800977009f74806408000b3039864803c0807ce50004748098080064103a21c801e68f2d000b2080009508003a1026a8500660800ab507a220804edbfbdc0008080463d001a8c803495aeac00320800a8100f028803c0802e03001810805208004b109da04801e08005c903ad108060080038f041d3080560214c415f6,
  0x603b4003208046c7002a98803a2e265400305fb11c001206963000720801e0b117d14800c5dc3cc000806d01c003408002654ff194805a0800f952ac798801a081c45f00035c801c28e1bc004a194d68002e201cfc0042080096b0146288012360dd400089a1f14003a02b500006608001850a9f7480306f4ca4004a54d040002e0800c5b00536480602ed3ac004e07d838015e08008051844b481ba9486180128080008b026188833408003b956b260806e08334bd00042481fe36fa8800a80d8c880010080353b0009a88006075abc000c1e987c004230f3f0002a0809f6100201c80120801741002a488024080042d0046b080260e3c0c001e08004ff464108800c080399501b890801e0800a670021bc803a080100f0043e080380814ee50028708046080035b2aec7c80aa08007f70a873080a60800e87000f84856c2c683c00be,
  0x9c77ef00000c801e0806a750195a880060800f4300198c80720800b3f332748802408034f107977081b86f766000720800c9d01417480106df1dc003c0312cc00b40800d3d5e03448068020aa402680801d75001e3c800808797c3000034804008001b1096e64800621b640006e080169f007f7c827a08000e9014850809e080074f23620c826208009f50066308026080085f0453dc80663846b800280809b51007e18804a082ea8f000944802e08000c524f9788008080fbe9001af880464aaffc000e0806a3d000260800a080016f080029501356d007e0ce25000600873f0001e08000e5080077901d0f500140af1ec007e6feff0002a62876c000a16954801b0297eb8009e08000c11334fc8426396fe0043e08017cb010aa4804eb406f8001e1d3564007008004090a385480183b505c0008057034001036b0f4002a0800125080039700c0a9000e0800065080010102cce5001208007271e3d488016,
  0xcddc8007e0802353010dec8052054c4803bc080013306827080ae5b102401fe87f7d80060080100f001178824005bac8001c0800e1d0fdaa0803e0801b6b1f3c94807208008f53fe2008022080082705f93480380597ec0024080545f00cc5c80280570cc009606154800360804625000534801408004a3004544808e0800a7f077cb8803c696ae0001208005958a129c80720801613000eb8805c082dac9000220803a0801b9100c474801208002dd01cbd8800c04fd10003c02d55800300804c9901c54880300800a81026a18803628c014003e036590004026faf0069e0800ce5002744803a158a6000620800503023fcc805e2287e00056027fbc00460804b77002568800e11ec64004c080016f011f4c805008437a50004ac806436ab6c00420819fd5001458803658272c00b00820e4b000ca480420733e8007015433800080803fcd0138088022,
  0x8974ad000024817408013ed0fecf4832a0211380282080cc8b000114803c080682d0019ec80020afac890000088054080735b0002c0802e0f3a8c00380802627092f2c805a05ce40006610a18c002408009ad001cb48024080012508004c7030a05003a08004450092d08098a77ac00010085854f0001e080f2aa0c0c005a086f60100005880523bafcc006e0800f6b034958807c6a60b001fa03856402520808a0b005c68804cac2ae0001e0819bbf0000e480120800097cd17008044905ee8004621ef1c015e35ca50018a7bf1d401080804e0500c5dc8018b5286400209f0f8c0090384ee4000a079098006608017ff00ef4c800e08004250c62808028479790004e06003c0026d56308002a8131b40006098f7800160802af10797ac802609b7bf70000108040057cf000500403700028080006102ac00804e11a60c000e,
  0x813e01001134800c09435c0062038038003c0807105000b80806a08000472ccd0c80020800c254d00a8807008012971862e8809602559c003008002c502522480360307b0004208046d30022ec80120801b7311cef8802a08002594b9dbc80682cd41c04f6080188f0023e8803808007b5035d6880123c590c005a08000c7012eb080ae080109d00259c8024080006b08000a302bf4d0078c94a0c007001bbac008a0806df70002b880500f3cf8002e08018c114ed7c80360800ffd002160800c0800049158bc880126e6a840014235d9c00063e5a5000b2bc9c1c00aa0800115248e5880c6080305b0314fc800408046d500d9a4804a0801ab9013490802e8856fc00180787a40006062f580032070844009a080042d02d7e080ba71865c0054080015100c3e4820a080026b00e3d0802a1b2eec0002104f38003603eac400180ea1540012091708003a,
  0x8ca1ad000014830c0530fc02ca08116fb0011988022080f8470001ec8002022ba0003a78fdec00480295a400081df32c0010023a9c003c0800d03069c3c80240800829d179b480480809bcf00680480562e79b0018a08005090037ec8114080041b034ee4800c09cb1c0002cfe618001c08000b51d11e080360800aa90271a4801208015c1001170800808370f300028080a80801147004df080700d2c3000f20802291000fa4801c080247900989480e6027538000a0800581006234800e2c7e38003a08021970391bc81fe630888006208007ebcffa6c80480801807000b24801e0800d8b00933880340ac77001680800599070b008062a6575400fc0805e3100560c805a0a296a3000010827c019d4800842d5c50001c03c258001202799c00ba080025f05bbc0804e7d2c14006251716000640801ebb0c57d8817c0771a0021609710ef00002c80d0,
  0x81b2db0018f08018bff82000b00800989cbfcc0803a077e7400080226b40012080026b02957882d0080661d00023880100804d810049f88032080a1c3000f44802808002e30541ec804e0801537000be88020c8f8180042080052700940c80700801337002934803c0800c5b118b9c8012083449300007880b4080044f259fe080b40800101010d88802c084a0e90003a0800a08002bd4601dc803808117ef00071c801808064f7013a0c8088080175d00b25c800e24d1c0004e08585470001dc82b20800aed0997c0828008008590453c0808a1d7aa400361365c0000693ecac002aba6a20001aaa014c000608016f7137920813208006530bc1ec80a2080328d051c688052d1fa5400261caa58004c0eaf900054080013315508880080807d8f00197880be08128050004ec802a08003c7117c4880260814da3002224806c07c784002e021b28006c0800fa1013b9080660802d3b0871ec801e08000bf11d768801a,
  0x80007f350e14804a87abc80016bedbec002c465844003a080008b08000c50cb4910150080ce990065d083620800a93005a0480720852d39000308806a8bf58400060adfe800e408045610265e080201fc2a00030080026902c200803c0808fad0008a880540809841002560803003cc80005a08154930001cc805a0359080018080031d00e37880066465a40012080002f0a88088024058b700012615154001c080113916cbb4808c0234ec003c0332d4006c25065400460dea2000480801807008070804e0800aed00192c8032080041b016e70801e0e2624002e0800aab05fd18806c0805273000a20810208fc64008c2ef34c045a150c30001a0800355008354800a0630d800d4080c7cf0003e08016080040739a3ec800e087b9230000588040050298005c06e9e0005a08002ef03b9148036080230906bfc080fc05462800707ef558000c,
  0x3792fc01820805047000ec080f008004e103982080283bbe300026146d8c013208004691998a080640800191080029304c6990036bbc7640024080aee50002ac805c0837ea300008c806c023024008808064c700569480420800cc701a7c080120800f25006384810404226c004c08ae98f000024818eb2cca0009c1d4a88027c08049df01b7708018080033d037a80805218798c003608298e50000908090080346303d350809c080a1b7001db88182080353300b5f4812008359ff0000ec802e8056980024080475d0469b0808c08004a96834b880945519d0007208000fb08db048002080138b0026d8800a080501b00480c8074080298f0316b4808225e3d800d20802717007f4480c20800a8b02a32081967b9b34013a0800b57013ac0803c2ed0a80046080384b0155948074288b9c01201160a40052080872f000e1080082bdf2000be020514000208000470d3ea0825008001b1080020b0134410192,
  0x8006bb1a99d480280801445003a14826c08002e30fbd64800c1027c4000a6c3660001a19a71c004e08009f70056b0825270b4340142080048b03f5b88126081ec5f00015c80485f07e400a81351ec002a08160690027d880a808008e99a02488006050bec00c20da4e8005435f4e0000c04d42800420801a3f049c6480840767d40042168008007c30fa800008050b9001de08002e303b334803c0a172401ce08002dd06e8208002d291c400066fe030001e0af1fc000604eb98002e4f617c0098082459b00040c804208086f500030880648a3d5000380800101105500801e735cac00120728e0003008440a1000140812c48d4380064045f600032159dac031e082bb59000080801020b320001e08064270009cc801e080c9bf000468802408000df08003fb04c0e1009810a65000ac080358f0784c880ea,
  0x25c8400280803c65001bb48086080018d024280802e0800b6506aac480060802ec30400f8804e08003fd08006a3003b1d0012636ca8002a8f81dc00120c4860002a08b9ec002a0800acf001ff88006081c8370000b4801e08047cb000ff080c893c1a0013601ba44003608070f90086b880080800be90c1af88064a6e15000a80803cdd0009608108080531d006150804a0382f40028023cdc001a3d7c1800cc0800fb30012e081260875bc30001848084082d51500043c80780803a27001124802408001a50089bc809411334c004208305d100019880180800761064e48800625c26c00183e19fc000c1ca37c000c08026dd0126b480480604ec033836024400dc080127d00167481105a4934007c441954004e0816b77000120807e080006b02a5ac81ce52df280002081a4c100020c80300808f3f00cdb4801e3638c8003435e74000c008086c300c9c08026,
  0xb7bf2800440849c3f000040806608010f10010dc80a00803d7b000e34801e080007f030c488018311b9800721932fc005a028b3000020800c0700b26c803c082fa37000074807e08029d706bd288012080124700127c804608005bf1f1268801a0804fa500ba64801e02c8e8003a0804d4102add48008710e9400400800cc7303e1c808c080050305e714832aa54e6800e4080145903a5e082680800dfd008eb08218902d20004c0264a8003209b8c2d000014809a080016fa941f08006080017b0ace54806e0808329000c08801c0800209080059300a171001e333e6400de080704f0009d8803c0bc8e0005008002230800259012981001e166d54002a085990000a02affc001e080b1730046e08014080157d000ef8801c0b3c4000500830e0035a2ff7f4000608002830186e0827c06a1a803829db1d4002a0800565003930800838c080002a080e879003a84808a024448001e,
  0x88b48100001c805e0801bd70049f8803008000675f0d48807202472c001808009d904ec54800c08a0840002081fcdb0017d88046080832d00246c805a0800a81001bd880303c1e78002a08024c5005a6c80146f5794001c22b4740002085b500082c507cc001e513ed0001e07b6540002091a3000120c8868d00000480940800bfb002f9480120a57e000140802615000ae880160b7d2c003e0814afb00013080460b70b40042080009703600080140801669032798804008054350004688006080052705d8ac807e4b5310001208010fd001104802408001f700776480388db87c00040802ab9036bc4800e08052150004d0800a093c81900000c80420bd618000c08002510c53a08068083929b0002b0826808005e7548d00807808000fb02dff08492086d68d00003c802008020c3000b24800c12739400e4080bf7100121c808a04f628001c0808ebd004c80806e08492bf00032c802e,
  0xdd88c0036080e5210014108032080019908005d101388d002a61c2b8005a137b940084081807300061480060801b470f3b308108083fbcf0000e08006080035f018514800c0818d3100026c800c8cad54000c080997d00476c803c090afc00180800be9001b04805205154000081ee350002208212f90013d4800208002f50800301008d890006080085f009f4c80340a0daf100000c80782fca84014c08589400540803b21000634805a06137002ca924074049c0801dc501c11c806029d1bc000608019ed0008b880060800371049c14800c0800e3501503c803e08056ff01af0880580812afd000918801a053284002a0cba2000342000007a4a8e8801e46eedc00080ddeb4005e0805e210008d08038028dc0014e1b7a7c006c080c18b0012b48026982600001208003a9066d54800a0800125080016101bd09002008000a73bee0880ea080ff8b003434821c068044037e0fab800186,
  0x80ee0002c08005ad00bb88801007972800060802da9000a7480d2083a16900028880360c6e34007e085eab300009080260805bf3009f94801055bd2c00245dee7400620837847000368804c0810c0001a080179f0017bc807c04092c00cc041484005c88c22c00f40aee4c025a02e56801928d954400de82f4f80352081681100225c800e104ab8005408003fb0dc6a080780803d91005e7080284433a000240f81780020a57e68001208005bf007fb480189b5364002a0800101080040900ff11001ec3d58c005808139670018fc80120800607003a2080142428b8001808181db000518801c01b0f000786307200030080010d386d008008080016108002b30400f100041d8ae80026080040702397480160835f8d0003f0837208578c50000fc827608001f708005ad00e4610018080862f002a90804208093b300f44482220800089080009d0208c90120142ea80006,
  0x8065a100027c801201e4f8000208030910092b480727011d0005a08002f500824c8010080240b0018e4807408eb44b00001480ee080003b0800049092c89003808127bb0005f880360802e250018d4800a026f58007803e988000c08000a703fc00806c12f67801aa080118105235c820c0c469bf000004802a0a2e18003419bf00004e023fdc00c208f9e0004c080014b08003730133f90008080158f004d6881560ce2fc01ae0ea330000c080933d0008b88006664f5c003608000c745462080260821b5700076c805808000bf01b27c80c20800de5009220802e080390102bc5c801e082190b0006a8809202320c00220a31a0002c0806cc7003878800c080af33000170808a082eb43000a6c807808001e701217c805a0800175061a6880c408000d3b4189080540ff55800420abd1401080840f030004bc80620801d090007d0819e080179500b70482ca08007d3055220808e08068ef01e12c800e084d0cf0001488004,
  0x80621d01144c800426847c003808033fd030ecc817a0caba000a086c6a0000c08d2665000018802402ea4000085060b000180801357148400801c0b7c78006e0801a93027c04801c082db53000054802c032ac4004253f1f804c007ea3801fa01b74c007857493c00161b8388006c0801877116bb0805a02358c003208000e9b97968805828a8c8001e0803079066a2c8096031a400038080078d25133080120800db700c6dc80a20801247005888801808247310009c8807c08001751e80408038080160702a47080360cd5ac00e2080038f8e57e08048080582d0002d0804e0800a7565a69c8074103cdc00d804b9c404ba082b28900016880d4083bab30000408010bc5da0000c0804d2700b92880622fe99c0006082f9a500017880820844123000054804484934401e00800a8b00b1ec80160800101183fc080780800ceb00ae30801a0315740040,
  0x80c9530028c4802808423050001bc801e262e00003208004439e3ffc805e137b200024080006102c98881920800a630061448062080513501787084c60800bcb006d74802c1ba6c4000408056830002c4806008007c900270c8014080a29100881c80226535f8004808000b508000bf10d44900141d5f60001601a06401e80809043000794814808029f30187d48032080062b003cb08016469efc00681716c40022c9d590001a080254f0019fc800402ef74000c08013ff17136c802c080538f000c148018058cf400cc04b97c001c01cc8c000e0801b9d12aac88094080c3b500534080d808214a9000cf0807e0fd8e400549888cc0476028280005e030564010e08063710005b8803008003291420c88006042e7c002029b7240082d0c2a8006808166af0003c880368b4e7c0066485710009608c098300008c80b43f102400be080a0bd0001e0804a,
  0x4f11d0002e2eba44001840317c00260800fa1027388803c082793d0001c0804c0dfc9800540af680000c8e63c800300800a932a34c88038085105f000058801e030614002a082fd7f00039880e40803ed70019c08036081227500047c801003671400189c52ec0060139dc4001e480318010eb8c0d4000c0844d010001a4800c24d644002429190c0032194630001e05db2c0052080034703aa70802c049328003c16dba000400802d4d0031e08074080205f00c338804208085e100457487c80835191000044803a080add5002c10800c364f68000c08004a92f61c0803608040310032348018029de4000608000a302f808802c1093400016080008902f57480449f7b14004201fef80082080161b21c8948002020f800030080cbd50004a08028081ec07000090800c957018006e0802f4b02c164806406a89c0044,
  0x2e584005608054eb02c58880c6ab160400180800aed0025648102087afbf0000c880de528734003c06644c000c0800bcb0012bc800403839401140801df50330fc8062080033d54a9588264b2864000d0080045500dc20802408ac29d00001880060801ab9007a04800608001a306a2c080021215dc0076024f90000e04a02c00a8027aac003a53fd90002c080023913bf88805e08050fb00051c8018080397d0067ec802a02d88800360e6de4002401b2dc0060c172bc000e0ee0280054080274d06e2a0808815a7d0000608042cb00632480c60800d55028ba8803810adc800280801cc9171408809c08003adace180813819a1f000aa083f5cb00023c805a44d208000c080020b0140308018481dc001f80801639003130859808103ed00072080180800c0700f750803208c453d00001c801e08028df08d3508004161538003e08014b1000c74801e,
  0x80360700bd4080724c8d2400520803103010ab8800e08000b308004ff019fcd006c08064db00238480de0800223016ee880ae08095890001ac832208001cf0d090880120802db30117fc8006080325d05347880c80804bcb000ab8800a0348840080080e46d000314802e101bc800029f2dec001808002f910316c80460801511297198806008087dd00250880780805e570214f88032080467900fc1c83000800bfb02131480ac0800a81111a5c80fe080269b04f4b0810c0839d6100004880060801b5500171c805a08031c3057768802a084e9f700003c80180805639000ad4802607cfb80010080007f044928803e0800a1f107624808404615c006c0801aab001f7c80ee0ada3001be82f39c00ea0a544000527aa24c000ca1ebe400120f3a2000c008000e3291d20810e08064ab001944818e0489b80058080276b0011e8806809b0980016080351d0026dc8096080032b080052f00f2710032099d49d00001c80b208021dd017238802a,
  0xa5780003aaa6873c01da01c448007e10003f1028574801602de10003c080191500ade88018080055705b54880266a6fac004208001b7055e58802e8741f4001a7f0be8000a08015c12147c480a80884ead000054802a080003b080010f09de9100722585ac007e0805dd70002d0800c0809023000b2880266765c4002a0802e030b5df880102ed8c800365f9e2c002a0807c190050588042daaf84003208026f50029908004090438000601e7bc004e0800209100b00800c080021d03c438804a08110e1000f9483c6080006708000c15f444902260865a6700012c804a060f98002e0e892c000c080010d03bab4802408015b50077f480140803367001624802e0801f4900d1b8805a04dc34000607f878008c4f2d100016080062b04359c80020801af315b360805e2797a40216080206314a4f8811601d2cc0082080259d01ef7880480e3658000808e0a550000288054,
  0x80076d015024804e19dd18004499713000100805989014070802408009a9008d1880020221a4001c08000c108005290138e501b0080013700e16c80c8ade054007608c550000e1c3c3c003a080a40f00084080661d0c34002629bef800a60fed3c00860804c210008f08010a86570000c06ec58005008022b700566880d208022db039a948028b9a4ec01160807af5000b4886180a97e63000008800c0800e59403fd080360806faf00d9248012080a993009b8080700800abd0a5720801e0800bb700fa44802607e81800a60800c89241cd480d40d82fc01ec3f0e9c001008012b3010e6c800e08019cf001af0800a080055d04349480840811d350002c48006146298000c080f20900021080780800425148c208024080006d03aab880243bc070003001b0900014080cf790024e8804c080006b080011b047371000e0c27a77000004803c08018ad006094804809ee3c007e1724b00208,
  0x4db28000c08005d10470e0804632f3ac000c08000c51753bc801465bccc0010090564002a0800a9f0367e080f0045600005c0810765001378808408001fd1033c0801c099cd80032080017f0d160c803c03d6c4000c024b9c001234b730000a0b54c4009c0800c2500b91c800272fa600102081f2af00013c81ea081196b000af8800202515c001208005c90111a080244245e801c6080109d008eec814016ef64007c67fc74001260ddd00080249c700138080042d192440801208000bf22bafc80460801d3f0114f0803e080d74d0012ac8046080005906970880081b4258004c26b6e0018c0800151038748811c3e64b001780221a0000e080080f02336c804c08003b9077d6c8002065cd800280dd6280060080092f0c6be8802a080bd5f000924804408007ed0024348090088eb6d00002c8076ada75001ee0801549001c1c80d0,
  0x10fb60001e08001f30698948038025a6c00940a5e6400140802e3f000cdc80880a6764006e0805261000878801c08001af04824080442860b80004080b6b3007a10801408020690009c880ae080325d00394c815008161230024d480cc297f0400e8080033d0800377013ca5023c5fdf7c004c08017330bf88c805a0808ed300246080060573fc002408000a7105414807208053ff0002e88180080183500c348827008051a300091880b68b08640030bce99c00d0080048b10d31c801e826fe00014080123700e58880343dfe900008080049d0b6a8081300d93e000140804ccd0116688024080003d0800139124d510048080122b0060a0801e43249c000a1ce570003e05a8a4002e080071f06f2e88020240de8002a08005030eb084802e083a483000348812204f36c0084111814003a1c0638068a1d463c004a051ce000362be23c00100801e25000b4c806e,
  0xff8fc001c080067f006174811a65a1f8009608004a318441c803608016db045ed0803c08000c132cce8801e0809f230005c480e00291a4016c35e43401520c9680001e05ec04004e0806b890080d880042180a0002408018df17a25880d808001910cb62880064ad1d400141af75c0034080287500c6b4801e0674700062080013902dc44827a0807bfd000b5883623379e4000c080220f005684800c161a1c005404a04400a608032b3000db0805008000d3054e50801c080a8b50024a88008052eb800220ce01c000688e8e80020080c8a100779880ac4ba62001089838b0025208008f50d6f5c8020080881f006fac801c142a64001a0d4c0000609f9740001c0867c4300004880e60eeb5c00be02694000c6741774000e08002090134c8807e081c5790014b480ca0801e1700e2c8832c0808837000bf0801801ab000010,
  0x1d2e7800fc9806100008478d8003a0097ec000180a9ef0001e0801a2f00e0ac801a255020000608017b303202480a808292550000ac8012711a60003c0320c8001e0800f430f5924801e614d10005808020c515a3808212cfb40400c0080280300286481260809bcb0006b08150080349d028870801e0800e27214c24800459fbec005a08735650000d8800e0831b310001fc801601db50002a0217440008080c76300116c8016815160006c0f46c8004e08008270f9d1480e608011fb2a3ee0803c0800a7f005be8800a08e1c6100006c801803372c005a08005b3004cb0851202ecac01382cfcb4001c06552c00020800f6b10e9e08088083555d0005108050163a30002e06dcd400fe0812eef0002988016080684d00099c801e080ce65003b10801208004190a755c800c080afd50022ec805008006a112e774808a5e7d4000180903cc3000010804e,
  0x4185bc00240800773054cf4805408395ed00005c8024155eb4003c382804005e19b61800500800c73214e58805e2efd1c0086069b8000760817e330007448426080297500b808838408003a91e00c08026067a0c001c0839253000084800608028970434d08012a71aec008a08000612a68b8807a0446bc00ba2de3b0006a059d2400141f39cc004601a778002cb852b00090083782b0000d0802a08059210006c4803c0800e7d00c064801208001fd08002c5054fa1003a440a0c00082780b4002e08009a9059640813a0800b5700a7fc818007cf3c023216e678021c08054a900033080c22dc4e4004804020400228f1198003208431950000d480040823fc50000e4800c080c34f0004ec800ccc21b40002040fb8008a08042c501cea480a235a5e00030080300d000f80803c0d2868003a04842c004e080006b080025f2281390138,
  0x244b0000c08028670a0938806212c52c000408078bf00ea3c808a91507800120586bc005008003e508005a70041fd0516080224f0aff28801804065800f00f2a28000a0801c9900171c8006477138002a087e313000024801a0801f4b0d5cd0801e0802a830027648046362178003c0f83700006d6d6c40006080394d001518801e080083f01370480365e3dd0001418c6b800a00be8d80018080ea19002838836c0f68a0001a08174bb000974803452662c00d2080017b01faa0801a0800a9901e34480ae332990004206e764002e08009350027f080c60800977b053a4836c08066c5001404807acded58008e08100e10001bc801a32169800180b7c88007e080071f0090048006080309500515080100800071026f70801808000254620008068039b3000420804bbb004cc4802214efc8003e080006508001d30bdfc5009629be40001c08008db029d78801a,
  0x3e52400be253bf00038ab69e0001679bcfc002a159060001408013df001bb880120801d53000a24804c58952401d6027ef003d0080b7f50023d080362d078c00180806bbf009c8480300800fd90227048170aff69c00342f484c005c080013713fcac800c51f05c001c080047f03a3bc8014080090702d574802a5f924800be0808dc500aca4801259d438009e03569c000c0f255402820800f2900985080780810747000d408006baa25c001608005fb1027f8801e17cc7c00240ac62c003c10d70c007408010c90dd7a480820800b3f5527e08086080191b001e3480a2083670f00041081da08010210bc9848258c5d68c0094087456100009c80300801e71004074802a0803c97038c1080380902565000020800a081737500009c802a08029ab002c888030219798001417d190000408038a7000498805a344dfc000608015f7221928803c,
  0x805d5b002bdc81aa087d4d700004080220800be10031bc80144223740016080004f080010103b08900842a52e0008075b7a0004606c264000808007453528c480d20800269019de0801e01d624000a089e8010000308024084153d000138806c080952d0009f0811a6dd66401200e868c02b4085b10b000074803a7f6620018c02a43800560832ab50000d480220750180050080582d01d6f8801e09b39c000c02e964002884d62c003c0800493052314804aa734e8004e0800e4b14b27481a208224e900007881d4066240000c08158350017e8808008009230efb4880b8c8f868035c0800565024800800c3e43f8000a096bbb100000c804e08002778ee2b880920806d5d013094807e1c08c8023a08006fb0032fc8024d29a4c002a081cd8300158880700800de70221e8800e080035b005254801611a4e0006e0b6c74003a87027000fc08005c90438788086,
  0x53dfc000608a420005c02f4b8005408003f100a1c08036101f740054100b34001c7f568400780809c110015cc81c208000c701d88080200801d7104afc0801616791c003c0801af300a674804202e7e803c0153768037e0800f430212048008055aec0028082298b00009c80020800e09006e38807e0804ed7010acc804810e8bc002a080156b001768803c084a09900016080549149c8001e09587c5000034800487edcc0008080022d05f17c8018501a9c000a0813bbf000ae0805002860000040801069008748800236e3cc009a0800b9b3c234080120800cbb034a048060080016103b1fc800e794a40005258caac000804057c01669638400230080448f000460826408019b518b6f8807846ce5800340813b2f000540805428c8480042082c7f50004bc8024164acc004e08000e3a2bb50800c0b1918018e080005336018480b4,
  0x8577d400960800c310014c080ae0800359080079d0043550042080637700922081080802333050cf080be080f9cd0002048116080122b0293d8818a019d9400a403fd6c004004c13400120800935005f28808a08041e700051c804a0b8b800042d40a5c002804ae7401ec0800133aff974806e3d57e8000a03a9bc008a080021d58ebd082a259a764001602d720006808008ef95c39080520bb9a4002c0800c9d0d1e3c80600800955098c74800c0801b25003574800a08107b70000d8806003cc18003e0800b470860ec801e0803e570025d08028d407600050074cc0010801b3100348080024104e860813e83c47c0012080061f54970080785384f0005208014b101c6bc803c08001612abbbc800c08140d100075c80080800de50070dc80520d28b80042a0cddc005c64f25c001008019ed048f9c802a02a648001e0803dab04304480360822b590010508012,
  0x800233011fbc800c02bb7c004608e62ab000048808c080094f030a60813e65dac40052910e000056148dbc02220800bcb009af081c60894e4015802719c017403f874000a08041ab03f588809605b26c00300801b6b0058a480621806c8006c0411b0002e080421f0047c4804eceeb780060080043f12f2e880840801f91034ad081d008001990800371021df100540800f6b004a4880060804a0302e00c8042080007f146a6880222a7554001a2d95600004046ab8003c0800043945ae0800640b5dc009e0289780010080359b00067880906602e800660911f402c64450c000a2080043f41872c804603dc5000f0577ef000020803229001654809608004a9016420800a0800fa3006b3481f2080002b0f0a088050449e480076080b23f003354800809d2ea900001c8004d9bd7400328e6f600012080008906082480580751a40050,
  0x80040908004eb008bb1003ea82eac00be649458010405c2d00058033cc00212080035f006c5c82500800be90091d4803885e73c002e0809a610003308018080ec0b003a80805402e818006208001b101502c801666c5b80420080042d1c0b78800c0671100008080090529ea808010080085f1ca3a08042080013d056964800e0810279000940804e08473c0084080224b000ac480541e49f4002a089ffa90000a080c6080035502225c804c080148d02a69c845008016bd1c15d4800235b538000c08018e5004840800a0244a400383e3b6c004c0673d40038082d4df00010480400889ec900006c801a08000530800599044c010082080082787657c806836990400180876ec000c039634003a08e9be500003080321b5644008e1fa4f0001e08002d725029c804a08035650113e08060080036ddaa020802a080689f00052c80d00800db7001be4803e08051970032b0806c080013d08004ff026ae9001e,
  0x8006bb19239480420a505000460802773013fec8014136fb401cc080072703681c824813910c018c080051703262c813e08003cb432d408132346eec00d801b6ac003a1e47880014080439301bd30801621b93400da0c2b70000a0810da5001df480e605bf100016371acc007201fbc0003208037df0008ec801808013af1dfe54804008fc5cf0000248048081340900045c801e080043fd45e60801a0439040078080775900134c80585f8f74014a01db98021c082c23d000240829008136210007a0803a01d724000c1960ec0024080332b00a9ec808008002e76f50fc801637a0a00054080489b00439880fe019984025c0a5d2c000808005db005b04801e080002f08000a7174c39002202dbac0024080004307c95c802c083cb0b0003dc801005afb4001e08009eb0017e8800e51a18c00120800853006868810c08002410295e080320cd6f40046,
  0x800a7b15f1c08078b63a7002500819fc1001770848608036370011ac80360801639014418814c0800c610134e0801c080368b044358804208118c70001ec8020080197900f244800c081ad5f0002fc802a080fd0f000598802802e7b800260802fd10041fc80fc08008f9001e2c807e100025102cee88022083e9890004d4800e28947800460801a210161f4805a0804b1f0013f880185c7cd800500800bcf33d4688010080035b00724880020800bcb163064802a08116590001c0804651d2840026237788003a08a1fdd00009c80e0080285b00145480a6080008908f47880a20dfb9c067e08007cf0ea918803810d28800040801e710049508042080d32b000444807401e64c000a3d0170003808007ed0071c08054295988006c2a4e40001c080035f01849880c0080048b08005270048790030080264b0dc2a8803e08332210006bc8006080023b00ad60800408008050863e8802608013ed00562c80660800017080017f119c010064080aac50011888002,
  0x800c072b69a0801690324c00a20800a7f0489308032080de410072f480de6db07000760801ff311ed1c8024081832f0009e4805a022d8801fa0f6794012c087b3d300014c80a608005cb004dd0804808002e7484b008044080052793113880160829c27000084801e08066b9005f108074982af8004808ff5030000288012478cac0034092ac5d00003c800e0376f0002208004450c43bc80ea08099e5009b88803c0840417000060808a08042c5008a8480c8080746b005dac81420806c7d004458838c08023ad03e62081de13aebc004a08005f3025af08010080283f0039f08006616b3c002402655c00a80802f0b0004bc803c08008338468ac80c20801c4b004910803a080103910b3b480661b63f0001403db98001608033b9006dd48170d66cb4001c08003a90074048062080dd7d003a608024117148002408019a905d9d0804008003c70fc09080080800595a5e180802a080122b06d37c80180801b65001afc801e,
  0x800047041a0080ea081978300093c80d20925173000018804e0844e8d000324801a020bd800640808d9b0005d080d829b74001b6594054022e138468001e4169dc003e080e279002d40803c02a908000a499b54000821157401020800b9b00902080c4042b28001808003fd00c88880d21f527c001ea4e398005008005cb049d78803408005810f7080808038198000240804831000d28806a49cbcc01ee6e4d1800400d9a88000e0800cc700b1d4808a0804f85001018804061a8f80132737904038c7683340046080009d080027709cc3100c002823000082fc840001808030590008508042bc203400ba183098005e3828e400181cb384003c1e492c004808005bf0139ec801401befc00d20803eff000998805408000c102edf080360ab59c00106b51f4006e081f7ff00024880fc06ca700198,
  0x80fb3f000af084f80802f090022c0800608004cf1abf04800a36852000360a17e5500000c80201679bc003c36dd5400400800fa10a9fd4806e0ede20003caebdc8000c3263b000ca0801cc916fe9c809202b508004c0800a8500d4408006046e240012080193102e0508014080058f003ba881f80801ae30015e880dc08009eb002c40800ca5bc88003c0803d750075f0800e1a8e7c012c04807400100800c310b3f648024080146f001374806e080038b1ee3a882447903b000aa081631f00049c83fc080025106e5b480220817c95000a2080366b0ff400560806713003bf8806a0f783c00182e887c00364ccc38000c5445c00008080930100fef08022080096b017b44801a03f578002e7531ec0018080349703e67c81380805b79000474807a05760800dc080026901af10808c0812373002ea880c63be3040102aeaa68002408001f77dbee08010,
  0x8036af00255480ae09f758002ada50ac01cc080004928367481f237eb88007e1cd8d40006080002f27303080e0080189d070eb0814e0b766c0098080041900571c82dc1491f4003c25ffc4002a1d7980000a0803ebd00075c800808005290f6d3c801208001cf017b88802208005d100bd3c80360801229004548802a080431f00f99c802a0806ca100a1a0806208005ad005f3c808a08004690e3cc8803c080228500ecf0824608000bf046c9480540801d870b74048028142eb40078686844007e080001708000590f10e1003208004a3063e8480305487440082080079fc9232880960800859001ac4802a080025f50b0688030080132d01357881380cb4a8001e08002dd013d94800cc9cf5400ec080222500fe1481d21c3d2800960caa34000e0803037044ef0802a587b04000c06ca54005a70b550011808001610800377057661001401e7b8004607b2040050026c6c004e,
  0x8079010037e080e60baa6400240eebdc0040332b5c03e608004a900514081020800cb50212d48034082c347000474805c0801877269bcc805a04a0a80052080102106474c801410df84001c02e4ac00120819ecd0021c0800e08019fd008a2c80040800c410240fc803c080e653002d9c800602ba280032080259d04c6b4806c088c81900007c80a8474f1400ca084408f000318806c08001d3018f60810ecec994014408006b92d636c80620800f590e7f98800a08026d500b0348092144e8000c0080013908005fb01db01002a642f34001c080089f0f452483e608052450003888060080028301a8a8808820000057be29880440831d8d000130804808004091a6bc080340802c8101edf8802aa0d25c006808010e715be0c807e02d538001c080864100ed008020a24c400022023e2c0020262d5c00040800347080061f006c2500380800e57001edc80180800dd319c65480360803bad000818802e2167d40104,
  0x29d1c01c002457c00cc0808fab000bc481e608006170c6570800c081af8f0001f8800c079ce0000e0801549000ca480520800b5d04db20807a08004a9003bcc802a080f1930023d8802808006f7016368800e105614000c834b540072019c70001e094ccc00060800581778be8804e08e7f5300002c80fa0800a7f0046f8802c037f4000a00800b15004680808c097d48001259502401b00803c3500197c806408006cd32eb84807887237c02000455bc007c377c1c020008008bd34862c801208016972d3df081bc08c4dad00008880ee02718c0014095e365000014803408024f700af2c803825d41c004c0c2c94007e080049d008c28815c080045d08004c700aa7100fc06853800480800f4f033a08803e0819e6700057480880800b9345c2ac8026298df000ba080096b00416c8028170c4c02ae08ae300096080018503d48c801808986650000bc8010080035b00a44c802a,
  0x800ef90432d880800bb0e80024081d15b0016c080a0080019100e280801a3431a40034080009541c70c808014f35c00340801f8500d68c8032082715d00006880340952500024080020b00b748803c0a2d50002a0800761776db480c00802b8d039a74802c08032d10297f48006081466900017880fa08003a90104f480320800dcd006a60806a08063050038f4808608000a7035a80818c0809ebd0034a882da080003d080019132c97d01e80816a810000f4803c0ce8b40040b042c4001e08015970333308024080037100505880d808038e3060768803608002f90ec06482be3ba8d0000e0800185052d5c803a080025109f8408014080045503e5d8804c080043f322680802c0801dd70655488052080049d0058bc8026762608004e12ffac00340800ce500131480080827df900053c800a080e9b90015908030762ab0001a0bc81c003a541038007415d760010826c210008a66637c029208013af04573881b2,
  0x800dbd0024988004080f8210001808024080243d004c98801e0800b572cda2c8036031ad000482d1200006c091d88001e07d6ac000608001c108002ef017d6100480800017146c70803c0800b3f0a6248802608080e700458c8394080032901a3dc822a02e9700028050340004208005c9007f8c800e0800bcb0039a080b4080ed790039e880521601ac01a60cc9380048080010f07a5b88004cbb9500168080092f021d20800c0800161080026b02f50900180ff138003c080162504f260800678486c00260808357001e9880240800647003100805a08be7400420f4da8001e9795dc003008008ad001d54800a080092301cc9880200801c27000938800a0272f4007a0800125014ad08048080986b0007408064080b8cd00031880540a2f90001808127f70034e080621800005080007193d12d009625e8b001a46206d8066008002930deab880240812e270000e0802802c430001e045aa40066,
  0x817761001018802208013570268bc8032080762d00025080100800305762e10803e0800b3f003a9c80104d912400060269b800120231b40012d9d820003e08005d5016654807608008bd0ab01880b605831c0102030ea800be080001f080006733e7e500c608033fd02808080741d03d8007601c29c00144b2af400a8075ea4004608005270e46d8804a08000e308002b301f1d500a008014b7053a9c80062d034800300802947005da88018082d49300010880322f401c00460238f80140080385300236882763a99ac00e408058d30062d4815c0800ce501639480ba09c12802e2081717700047c80060f2e7800f408005ab017a90802a080042d10fc1480080832191000394804e0800af300785080040f7998001874ec380014081f51f0000d0805208003f17cdea480a20737b800121a0e140018080393d000a5c8006d31b980032ce831c001608047cb0003a88038,
  0x871ed0008a5331bc00cc04385c0120081368500023c80127c0c4000040800053080007126d439003c08024190dbe40803008000fb023a6080140800f0700231884c24024b4003a08002230531c0803608000d302af3c805601a91800160800097080013912339d0066080048b06ec108020080167500f350800a08e4af900002480242aab0c00080800a97057cdc8022080008b041c4081ce0801d7b005004828808115250012b4808a08010510052808002576fec0042080474d007358801008000e908000fb035b69005408c0d3f0000908054aa53c8004e080112708bb3c804a028a4800060806bbf00125c801808012df00241c801e08019cf0169608096080a02100e66c805808016690021cc82ea08046a900115080fa090d1a900002480500469940006080082700665080069130fc003c18d33c00464fc68002120811aef0011bc8232080010f269928801e080250100f024800805242c0084b78d1c00b4081a1b90010848012,
  0x8052930005dc802a0801999000af8804e08022e50033cc803c080295d02e554800ebdae28008208000bf045e0480860800b110851f8804608001a50a64c4800278db38000a21f96c004822431c0026278788003c080426100230081360808a79012ffc813e0b509800e008125ad000328804e081f33f00024480400c0eac003c08056ff0004bc801a08446a5000050819008167810000f0802a03699c0254d28d44002a03796001245375e8021e0801867007f7c8022160a88000227130c002a357b00000c0800cc7004c78800a0369240042080043fa875f0802c082335f000178819e0633c400780806d930025f4809c080448f00d1bc81ea0b04c0004a0c521c00161ffe00002a0801849006804803c0804eb50185348032080b303000610808e080045500993c809c02100c002a08064f9004bd8800c0801639030f9080420801b31001dc481920807121000318808c,
  0x9131240022080363b043f20803c080a28b000a98800e10f3dc000c48f274002a183a60003a025cec002a0803b11001368801a23314400520654000072050e8c00fe122120026ed28e44018608002e3087348805402b5f000262b9cb4004c25664401c80345fc02d6080103d00a7d08030080090513b09080200805da3013010801249066400180800af10ebff4800c0809cf1003a54801e080025f0c5d888006086f2ab0000648058082508d00009c8018117f54000608028030718b0802008007e12477f080700800685004b308008203f00005411e0d800040418b0001a0f7c1c00300375ac022e0801a93006220824c0b1478013c080069d00225081280800aed240400800408007db1d377880086538b800a03a22e80008080b2a900282880c041df8802c20427a4002c0800dd564e734802e1c8120002a,
  0x80046905e0cc800614850800060800b2d0f289c8036035290000c0fe3a800181d50480022219d44001a2e87d000d808012730dab60803c08005116bc12880d20dae94010608e0ad100004880ec47c920022008030e500d0e080b60805975006cf48012080110b003290800a080004708004450630fd000c08001c10720b480303be3d40030573bf4005c02b664001202c1c8002208005d507746c800e082192f000388800cc25f1000905f0510005e01b174001e08000ef065628801802e2a8006e0858a3b0000448150327b3c00340347c4003c0800ce5014fdc821608002d7005b8081d602e2c403de0802d1d003c3880041a50b0001a08010e700128c806408005b301aa6c80060800a670090d880300f8118002a08028510012fc802c63657400b2080076d016cf8804e08003770321cc802c589d9c001208b6de3000080804208003cb080055d00bddd000c,
  0x652b80058128ce80008080e0270027c88022097854004e08007cf31a808800c373e90005008080db000c10804e0832f3b000064820a1366600408080549d007ab0803668102c00220800fb3004320806679c044001e08072a30004f8801e072264004201a748005a0223bc005c3bf39c000608007cd0078208066033d240048080228709d28c810208000950c5080800a080028106d34480301a8d7c0006080025f644400804a0cb6983000004803408043e10369fc802a080051558023082b20801c3d00255c801e0800f6b0067508062025d3c001c0312e400780802e5700aa94805c07a15c000408070ff003654801208003b9027b4080b602a754014e080091d391f08834e080e053000264801e6e0ca000300801e6d020700808010ae000018399bf000581f4e20006606927c0008081e83300007c80601ed39c00162b18f80002,
  0x130fe0009c08005950b5ab88054212d0000900800c910982e0811c02fd9803ac0244b00368080150b01088080360be2ec00040820029000b3480929cb60800100e57e8001432c360000608002f9d77e54803c08007550033f4801ccc72e4007a0801b25025670802241ecec004211d34800540800fa30013808030080043f0cdfe0800208b49e500005c802408005d53adf5480587717d40038286c3c006a08009072c60a08102867aec01dc08280b700010c81ea02025000266bf144000c21d9c4019012a74c006208012471720a88058082c509000078801808004ebb87b3880080c15580006082a3c1000124807c06c3fc0006067de8004a04fdd400420800a7f003830812c0802c9f0005a8823e047274003208002ab00f9f8800601a8cc00360800dd302f5c0804809c8d6d000010803a3be974007e0cfcc0002c,
  0x8000e30379b0801e07989c0120080be27004974802c434f0c005a0404f8003408436000180800445499a10803e6dd40400a22ef570001608019791424648006080127902a468801e0800a8b0228e480680337c400461402e000300800071059dc0802408008f565db88804a01c4a4003ac133b001580801c3d0034c0851a0800d870a82dc801402a224003a08001cf5a25508002080d60f00292c80840800557d9f34c83300803b5300d324806608aa48002808014a1010f68804408001eb0a71a0800403d3080008080064d009178802208005990028d4801a080ab0b002cb0801c08013690054788014578890003c0819871000ea8801e299b1c002e081d2190001208018077e500032080039735e664801608011c30d0020800c0808225001908804e68847c00180dbb9400423ef6e800aa0806b5f000c1c80720800515020c0080600805c750035c0810608201ad0000fc802a,
  0x800b5d067fb08006080504701b3b4801407d654020a08081c7000ab880109fb71800780800a75a1aee880507a39f8016c023940002a32e5b40036080ca01004080802a0240cc004e2a6330001a08d9bcb00002c80ba080d687000118808a08593630001ac80520800185295770802ac6fe7c0006063f900002080002f064fdc801e08165ef00131080160800a97007bb4803004949400960801e1700e448800e1bca04002e08004251c692080a208002690106d480ba0800665029958800e73c04c0016aa72a0009c080201d0109c88012081d8bd0005c480ae3289980056080051501ecc4803c02ab2c017808001df015ad48272080175d002210839c08001f700d19880540a90d000e20809faf0028a48032080548f003cb88004080002f07a46080021084ac0058080c24b000894807e9d731000120c5f04007e0846ce70000908054049ed800504efcf8001c,
  0x805cd1006fec800a6392e8000c08003051ce2a0801837daf0000e020b3c002aa5058000042096e8001a12ef5c00d6080b49d005f588048116e080068080006d068ba8806408000e3019cb0836603648c005008012370a42948004084a45300039c8006959f1000360800fb30037a4800202eb80001c08ba421000018803e569c6c00e8080134510bfb481163d5e5001664ccb8400320802a4f003620813c0805a7f000738800e0c829c002802f7e400140c948400221fa2b00020080003b469ed080180800f070081a0802a08020770007e4801e08007c9983b90800c1c92e800b20805a8500fc6c80860320680324085b8003360800af1001f7c801e49d5b8005e08007730a0d7c803622df10000c47e2a8003c0fbd60000c35adc8004e080148d01002c801802388c007e04e0c0000e0810a71000a54800a,
  0xb7be8003c01fb0000485545b0001e3b9ebc00840c2bbc0030400d94005c0804be90015dc804608012532cb9f8818c0b6250005011d65000ac080023308003a1015b5905fcb34280001e0803b7100103c80341c7214003895905c001c2d9474009009b11b700000c808a554100000e454f1c007c0800f7f02913c8060082d59300060c801e08002a109a77080600748b000080aa020003616a8ac0028afb534016e0770e80014152560003c6881c8008408001df0486208040080214f010e60804a0917ce300002c802a080052f073f2880343c1530003808001f30121a0810e2a875c03b208003c707686082240800ceb022708837039b6b8003c08010690811808044080018508001fd06e669001e084fcaf0001048004070b54003c08003df0bb64480382833cc001e0800ce50ac850807008007cf003210800608021d7004464802c,
  0x12db140028027bf400300807b35001fec80840803a270006fc801e0801169081be8801a0800e6b005f148054087417700002c80360808fe100e3f081da08049ab045d0486ca02f5f800120f306c0014080026902df7c80060be7b0003c1848e8001c08001674a232080c80388f00006151d540034107ebc00140800bc314b964803a0802d1d0009008024080bb2d0005e880380800089080015125f199001e08000ef0500b4806408008bd00288c800c080a80b000264800c132bc400e0020b24002e0802b4b031cf880180e401800980800a1f26d838809a44628c00b002e9dc02a095ba5403fc8a34e4015008003b90234bc800608001bb2c7be0800a0441e40086080737f001c00802e0806b0500e58c8008080a6f700059c802e0801d350076088002080658d01354c80940801a5101ac648056080017f0800287077b61001e01b82400400800c830024e4803c180000b1a892c80362c7fc00024,
  0x8595910000d485760ae070013e080ee810020e4800a01d2e000900800cc7080400803c0faab8004208002e71487dc800c0bad14002a08614ff0000488030041598001208000c50d80cc801e080043f080055100ab19002603ef5c001608001f389d96080200800925002c208042080314b000a84801608002d760ecd080620804d0f000c5c809a2e5ee800449c3b5000520800d8d5fae948084099ef2b000024808c083632500007c8012081db210000e88094080004705ffa0808c080222b032618812c080006b080023322d7b1004e085fe7b0000c4800a080472f000e40806605dd2c00c6080139d0068e886fe080abaf000214801808022a300142c801c6d2d74000e019aa8007602a924001208000df59adf8800e080205f026744801c0801e01032cf4802023b5bc001802bccc0004045144002008314d1000754801c080109304d2bc80d80800c310049bc8006080120d001b4880440834b31000290815a76b2640038,
  0x8001cf009294805408005e70450e4807825eeac004e0800c8303a72880aa8f3c0c008a0801d21097a608240038ba00018080c301001970801008009f5024570803c4fd5c80030080a5fb006138803c0800d4f030e40805a0808f4b000624804e0800059448590800208031450013ac801c08521e100003c80f208015291e6af080be080121d06c81c82228e90b0010a089a37300001c805e0197400002081c54900015481020802e0d00ca7880100800dfd2b30f8807403a3900328ca06e0014a7240bc00060806f83013140801a08005d10452cc8054a94704001011781c002008009770a9b9480480c1b2c00244db5340016044400000c0800fb31e68b8806e1b377c004c0800c25001d4c8012080f0a9001bf08068080055d1b8680803c0800d810014a8800c08001a550eeb0801c0800713064728809859aa5800240800191009ec08040079bc00092023b54003008002510102ec8150,
  0x80b6a500a49482240896b29000104803655b968000608005170d735c801208056230013e880220a244ef00000c801acbf350000a080ec7b0023c4800e0800397b75380801008003730419a080de53550c003605ffb800300807a2d001878803e08004cd018eb4809608032750035308162081a5c3001bec81620800a6f00440881b40800c2f433bc0821e084904001c134814002408148d30002ac80240801e2b002c4c8012080031316dfe880060806f3d000354801408002f508005650073c5001e1e4c88003a4fb6b4001a080023305f800808e0800f250f30848200080073700cdf482560800dcd02d8e8812e080016108001670102950046039e70007808067e50179a08008d565b00076061164001e080060d0043988038080006b08000c10308c90082c47d9c002c08021f1058bd4803c08084650002ec833008000a30179748150080112d003854800c0802135005944802e08055ed015c9080a41d34c800600a32f8008e081089d00038480a8,
  0x28464003e4e8ae0007ca64538004e0804eaf03921c8014080142f000ca48066080d279002488811e081c2310000b480b4131fdc01b21877500088080001d22a880806808029f300521080600802867004f108052080058103a52480d201ac5800a20ce5bc0062080008908001c12afaa100422c3f8c008201f63800cc080045537c380800832ba9000480940a000fa0801e1700107481dc08023ef002efc82146ee77c01380806e93001cbc8026afa5f000523ae6cc002a080189d150c1880620800c7300a5048012080085102b57080720848c050000f48028080068300231c8014041d04004e4a7a78003a08000fb08001a305d4bd000e08007130020d880040800e09079da0801a083164003a8d6e88001a0817ff90008b480601002dc029416631c0046080051502f5b0801e080065b01781480620803a1304ea90802e22d0c40068080062b008c6c81421036e0026a,
  0x97e16002da080013901cb3c80d8a0d994000807224400249c37c40090097fe40118080061705a08480485df17400120800a570086a08006081b34001e16dcb8003208003cb0ef3fc8022080083f0021f0805c0800191080047f00c0f9004e0800ac1016b64802e6fc3c0003c080013d24c9d8804296d8cc002a081f5e30004508080401690003c020738003405781000bc080ce8f0002a8801c34ad60003e09101ad000014816208001070888e081681efbf001a808000c5078c00803e322f6c00040377f4002408014b1021e948018080008908002690252e5001e04450800aa246e3c0076080178d0031f88104080118d0f9080813608033470005348038dc1dd401f8080106900317c815c5324240016080002f0afb30801a0838c7b000314804c49b17400383cc7c4000c08001330632b4806609e981d000010807c5f041800b42afab0005a,
  0x3ac3c00528c4138007e7d6e2c000c084a73500003c802002cb24001608170ff001458808008000c7080010f014519002e15918c001a080021d022c288094080222b06fde0800608015c100afbc806884c224001c01de5c004808334ed0001748080080130723f9ec80ca712998003c0800d793726f080420801b4f000f9c8176081b4fd00020080dc080bd8f002cb8805c08008f5004250834c0321d8018c08001d305916080262cc174003c061b14007e08132b5000b60802e0689040036080457f037908805cc70420000a08003cb65b1ac8020850004002404720400285d51b4004a080591b00cfe08034095570d000018802408000f16621f0801404058801200816897002de8801e3a21840022080358d00c708803044ae580062227dac0018c077d4000abec92000aa0803aa500106480f038b12400420606b800b4021b000330,
  0x24850001608001e7029fc48042b21e20000c289548003202e21400b40800cb919023485640800cb301aa14801c9cdfec001e08000674a4fc0804e080148d006024800238f860000c08087dd000d5880280831d2300013880060803565002b14801a08007450690088060080008308001a505bce9001c08000351ccb00800208060f501d18c805e081c1db0000c0803c08044170039488060141c480014080071f031a60804608020ff07bb4c80500803263004d4480044372d4005408002dd013fbc800c36f09c008c080098f0127648054238d9c001008002a105b6bc801801db44007277efc800240821c3100075080121bfa7400089f4034019201dff8006c080a7ab00758081da04c13c010c080164f005fc4803c0800ab5001efc8024084fc01000054801808000c106c27c80320a8be0000608529d500019c80820804f490003f0800204ec6404f80803d9d001b748012080649f007a08801e,
  0xb65b99000008833a0a45e4300000c800e0800d850d4e78803a080048100371480840963bf7000024802403a74c005606603800220a95cc021608000ad03826881aa15086400320bd0e0002e04263c000801a77c00061918a80034080059f2b5fc0804408ab983000068801e0812bd1000214803c3fdc3c001808002ef029bf4800609dfb8000c080c289003bb0801c0552d800aa1fd644000408128dd0000e4803008008e1146e8c802081847400463f1ad006380800dc73c6580801008002ab08002dd022ce1004408011e7004c88802a0837ffd0000dc80460800e7100859880c243e7f400c608ae8a70000588010027a080018080009708002a1044c89004410bad0000c722218022211e45c002e2253d800743d8b5000162cd174001e0200880012080051708006490070bd00a803f654007231f770004408004fd8b7158800a080c8810008348002,
  0x805df10004b080de0800a490165b4801a08000490800463045ac101a401da08004c41016000120802bcd00944481ca080044500f668805e081436900252c802c08002ab080033b01cfb500a60800623003018801808086d1000d68806027e808002408000650800083027511001e080259d000b04802602a728005220e554000203dee000161fda5400ae2c4bb8001a0831cc30001348012080ea19001580801608077ad000b94804e080f02f0020e880a20802bfd001a948288080015d08002090e8a3502f0082b93700036480363f548800480800c9d477db8812c7bbbf000de206be40034080042d0e47a480fe188b90018a0800acfb70d44803e190e8000220c9c54002a0332e800260800dc90019048004040914000c05a6b4003608082cf0003308014080635f000418807808003970f3218802808006830800755002629000e33c59c002e0801e950035d0800609d7dc00081231f400340e4a740332,
  0x805803019d048030189984003e081248011808aaf8002401fc2000b6080947b000734805208585e9000030804202ad8c001e080007f01d1f0806c0802429011a48803c78f4800090082d15d000120802a0314dc00a40de304018c1016ec00b208008e1021438816801b5880102081653d000e4c802608021f5000808804c088712100009080360abda400420804451003420804a01d2e400ba0803b9b04f898806a64b9b4000c6a9fec001a0801da50e87488016080071f0337d4806c08000ef01862480200e2dec001e08045130013d880be0808f59000b7c8014082181700017c828e10c3e80060080351d069578800a080018508001cd01e56500961640b800660d57d4002a028a88009c03dfe00098024f500012081733300071c818002ff74024c0809575000ae4803c080149f0016c480588f3a54004801cf74000c09474c00ba,
  0x84351100024080021293dc00300803ca7002dec80060812b6b0001d080060800c89006f7c800a028f500008080008b51d1e0804c2b0518001408101f90005608060081cde90000a0820a03289402500255cc001e677a9000ba0800115068cf480026cbf4800be08003b309c684811608001bb008390800a0800d13006504803c0800c070099fc803e08003f1030f38803411d06000080803ad500d9f080be78bfac00600b9fac019e5319d8000608001a313bf0c805610000132d616080820800b5d00dfbc81e6080045d00d890802608063410084c48022037f80000820000055f3630801208000ad08003cb06d9650022a67a78002608041350056a4804e08007b50031a0805a08560b900007c8498081857b00011c818c0800a976bcc2c801c086fa3d0001148060085681300006c804e18b5b000800800af100253080960800463003a0c801e0800cb90016588016109524002a080267b009288800605f58c0054,
  0x800529005830800a100002bdb0cb480120801aad0084d8814c03dfc0003c0cb948000a0801fbb07bb0480720f0750005c08001c90160a8810c1d7d8001920809ce9003534801e08005e79edea0800c4ba4e8002601d2f400dc0810895000744806e082ed9f0007a88054080121d045580807c1eeaa8003e0800167064dfc836a080033b007398802c080018508004a900f4a1003cad72d8015a0803173001614819408018b9046a0c80069b5d80003a50d05400060800b89004500806828c1b0003c45c8f800120800a3d007c4c80181232ec0046024858006855c5c800520e921401ac084db8b0000bc805e1668f0005a08005bf01c65c807808027e30986f480920800ffd0017f880460805ea500075c802009a2a8300001480580833421000054805a08064c100517880ea0a2ce4009c08010f30011dc846e0897f0002608011ef03140c803c080042d01714c80180800373008554805e,
  0x802ce9000fe8801219c594040608023e303cf788008080684500185880240806209012af080304ec83000ba080028d158a14805e08dd44d00006080200806b390002e0803608020770420748022372090005ac19f14000817e8dc001c091408500002480cc0800dff001ddc81f40805d67001804804c0807b2b00117c80028b3058001639e6f4003e08073570002908076080044f003ec480023314c000100823095000d20800c080d39700355880620801a1709b26c80300800c7722204481060d1cb800180802f1108deb8802c092470002840368000383dbf1003ba080e7f10000f48078088a08b000094807e08010030ae7f0802801bea00072080033d080042d005c4d002408aa74001a26b600002a08271d900019c843803acf4001e3a8700000a0815d850005f480080804e1d03253c8058080022d0915fc80060704a00018078b700006080082702481c80600807b1d013d1c804a,
  0x8015b50015b080ee56d2f4015e080010709512881ba084e265000114806608001eb007f68829408005db00f9f082400801c2d086f1080540e6a180042188634007a087c10002408006a307ec08801e083457f000094800c63f3bc001208040f901781080721caadc000a021b28004408000430bb2b0802208006559702548008a6a83c004c5f4d8c0038022e2c017808204d900099c8008847604007c080063d14f9f48174080119b00794481f401b91c00e20988c8007a0800ec30033d4801215ed70001604827c02240807a9300049c801204cbb8006008017230143f88118082f90b0001f8801267b42c000613285800140e00f0009a3610bc00800800ce50045ec80288010240020cf5584000607e8e00064080013d08007f7011599000e0802ac007e2e99c0002808082fd0064b0803c5f1fd801e6c88bb400da,
  0x210e4002a021d800038080125f0154f0817a38ebbc006089ff240082080023b006df8805407c4d0012c080332b0010c8805615dbc40004618e1c001e0802777070218803e0848dab00044c8004160ac40026214dd8000a08083e900513c804e04fc68005402d9c0003815379000ee0802ecd000f6c80020336d000780800a63350200822608003cb003ffc801862c5d400060800be900ddb88012080038f6c11c4800c26343c008c0e33b400be08000c5683c88800c3ad370014c188e28038e08069bb010d1c805a52edc80008080875b00afe8800608006bb0478fc808203e538002a080042d02385c808a08004ff00afe08096084c5a100008480143c95bc000a0ece3800060802e3908aa2c80320814fab001a3880060803d1900862480cc04db6400300803d330011a4803a1aed70005a0800da30187a480320ee3180084,
  0x8028130259d4801e080413f000660800608003b309036c802608193090023d8800c080018500b3b08072080159720e384800603df40001c1f4bc8002c0800265ce1770801e081f62500019480340804e5f00048c804e080485900099081a010aff0056808001f3a2b2e080300802ee701e78080260800b8d06176c800ac47a60000e080079f4e0f7c800610ecb80024080221b04da50800602876c00782dbdec01da08026c300200080b208000d3146334800c0a40afd00000c8026d85f38002808051490010c88188618088002818994800060810d8900021c80360b94f00018261a2000024b81ec005808024af06a50c806601c7a0007808010bb1295d0801208008ad02f51480380cfe140072b69b2800040639f00038259d8000f05d30a0004662052c002c080033703f914801c084fe40266080007f080ca883f680858c001e080afab000610805e,
  0x12f0240086028b9800341a4fc0001408044d70090c88036080194500743c80220804bdf00d4288048080008308004a9036349002408000a308002090946b10054081e39b000e2880263a0c1c00480804ac5001514800a169e1800aa0ce4ec0088080044f003bc4802008068710025cc804209bbd00004046068000c102f900062025f2400520278e8000e0806073017a14804803f32c00702855c4000608006cd088f50820a07ac4c01ce080c1730003008002040f040082080170f057018802c0dd5a0001004848000740800427008db8807008007cf06c64883e6198f5c000c332044003a08017950027608096080010f26aa5c801e2b3428001408013ff008ed08018080036d5911a080a80805e2100317080127f088c00640808b130002948036080122b007bd88026080124746e8a4800607b220004608011ab0a0df4819202409000f04f83f001da,
  0x80091d002960803a3356c4003008012bf0e3634806608001cf3e040080a808000a708003050df89100f80802a55019fc08276080f0d9000484801e080004908001393a958900be080293f004f44812e0800101013240801c696858002a0b4924000e08006cd02f7b880120801ab9001f24803ada95800068081a9c90013d0800408000673b0d78807a08cebbb00001480d2080001f080043f1189114220080280700fbd08120080070907d130812e02b574002208001e70bae108042080006b03147c80a8080007108006a301f85500d20800025094c3880020825f3d0000d4801c0214a4005c2ae9fc004c0801f3901485c80084e6d3c005a2dcd8800463a0af40078080d855000c3c80387c183c002e51432002ca0800241b9331c80e61b06800058809cd0000808016e5036ec0801e080044900bfa4803c080495500053c801c08007d3003f6c80e027895c00121cab1000340795a8000853f7c800bedbc6e404a4,
  0x3c360000607941c0014080097101ef74802e0636f00018080026b00daa0802c080f7bd0002688066cf9acc012612b050009a08d5b4b000084801e117cc000781755300006481704001a08004c7007670802808019450945c08026dac57c001e0800223098668812c053d20016c093e2450000188372606dec01fe08127330000d8800836a01800463d47cc002608001a5029cc0800a08316450000b4802036aba4004e0c8b900058081e58f0017a080020805d5b001c0c807808009497a2e348070080038b0051fc82225a88380018080bdeb006678801a080595700052c8018a4bf54000c23b5c400065388b0004804bec0003008002870ba860809a242c7c00322893d8003025ad08001c080269f0015908134087545d000148809a080ceb70023f480800810e1f0006048028076764037a454b10001201d5940006,
  0x80116f00286c803008021850083a4801e4783a8005a08007e1a38964802a0800edb0f3e908076080029512fcb4802c081fcd30002548046080099b252c0080bc080179f001808801ebf2c7c00280e8c5c006601fe90008016e3d002460807a9f0002b4816808fb447000034820e080253d0031388012080047f0136ec8024080b91d00a61480600803ee100a794807818101400c6089d40b00009080900800db71c7f1081d60c951400102f3a84003e0800f7f00188880520d6014005004c97c003414f004000e0807b9b00bce0801e148e740006080083fb9ccf88010da7528002c08000ef0c42a0801008001f30f870080120807d8f0107c480360800281c856b0801e08010bb04992c806e0800dfd0234c8801e028414005808002877426ec83980800bb7042f7c83be0eeec0002a08bd1c000808007c30419a480040856fa5000264802004a92c0018080812f001334804c080319f008dfc8036,
  0x2cab5801160804f09002e548018a8b15c005e0811f0b00090080480800a7f02c1f08002074d7c00162210400006080007104167c80f20801d9f006cd080120ca60c001808384fd00014c80a0249d2c053c0800b239695bc801e0cd568002208008c397ea74800c0eb80c002a08008512edec8806004270800b608005650be6f4833c0800bfb00690480460801f5101e2b88036060b7c00320946b800102c88a8000c0830b870005a0802008017f3000b608012272b1c000c03bbcc003454aa340086080090502ed5080280805aa1000360805a69aefc001e08000a308000a70f5f710006080006b3eb704806e085046d00005880c4123180002608041210058e483061258e8006a080015d03a08c806608079b100520880a40806641000340800608010c93bff9c80160822b83000108806c080057701e2d0800cb52ee8023a080035f8adc148192080f93700048081f2080ff4d000edc8014,
  0x1558b4008812cabc00380800eef014404801808018f50095b4802e072c6000063198540048c7aebc022e1e64c80168080005307c038802c080055d05df4080180801d53193af0803c08004070096b88006334b34004208029bf0674088072080cdd90001fc8036449d5800400800043100004705b7590092080b50100050c800ad91d00002c07eea80006044b94013c4851240126095aa803ae37b0cc0014086fe890001548022080016102c6d0800e080fadf002914801e0760b8001808024290dc918800601ad04004c110a0c001a0801327001630801608004eb56480480140838c410000bc801040548c005c14565400ea0803b03045cd0802808002652b4820800e08010c1015f34801804a0b4000601bc9800780503f800900210b8000cd365a0009037f34000ba072c940082095c925000018804a08102f50007c4814e,
  0x801ec50bb4dc80c60800449016338816a43c2ec01a20819dff0001508002028b5c0046080017f62fc408080080015100e140800616c43c001e08021b303449880163496440020080118103fe5c801608109b70007208024080469d0035e8802c080015d018640801208067bd002f5480100801733108594800c0809725002bd480180800119080019105d93d0044080915100933480160800971233580809606af5c012811600c0364086064000606d23000b008000c5326270800c0801db7002308800a140e4400240b865c00e01a116400ac08130cf0007a4803008017b301dae4801a0208300072ae15ac00fa0800a9f0327d8802a08cf3402c6021698006a5198ac0026080010f080031301247900d62e9d64002608025810159a08012091264001816d89c0012021598006414d66000e63339d4019c215a54000c052d0400cc0800ac1002b7482c0,
  0x4c1340048080008957abfc800c080634f0175a4809c0800b93009f6c8006080d16b005fe88054080d4f90010208036080147100f2f480669e7b5801b8080abc500aa0880582b45680020084cf2b000188801c080036d18f690805a17abf401b02a519c01340dc82c037c08000fb010434822490c0ac00120e64100012084d55100025c8016080bf0b0001e0802c517bb80024080003ba55c80802802a5d000080804fd90063a08040080001f0a8d2080441aef7800040804339008550803cccbbf8013aa03334001e0800b230085a8809c0bbbd000c61108c400d808013d9040bec800a08001bb00a620800c080008b1f38a8800e08233c006c080202704d32c8010080042500582c8168080247f012fe4809c08003e5007c5c8416074e0000a00800ef900a140806210775c0046300c30001808012b32640c0801e9ad1e400380800a670209d48006186008000a,
  0x9a41d800a40800cf10eb5d0801e05e3b4007c08006cd8152ec800608009ad002f10802c0b40775000008804802ece8001c026df000240800269080026b026ad9000e3c782c001e4a1cb000360338cc004c081cba700107480740909b8500002c80428fd6800012080259f00118c80720834bd70003c8801c08004cf06054080bc0801655019ce8808e0803feb011a6c80140800425084a9480120c1f60002e0804a8700a1948012080667d0235e0803e01ee3c003652101800280800047045ac88060192d68018c08006d300627080a40ed60800b818ae1800aa1420c401da09f8f001320801d3f019bc480f0bbbf1c01da034c58025e248854000608007451b1fd08028080010f080015b042601001e08009ef134e748018080090500720c801e01a538001a080075117392480100800e9b33183c8032080065b102b60801c083ea1d000138804a05c674000c5234840004,
  0x492ee8019408002f502fa20800a0800a31026e8c805a5a4578005c0800c890a2da0817e08018f5000c24822808002dd00afec81fe227118004a0c481c001608411cd000528800e0ca94c00300877a2f00003480480804c4b01b5b480100800e2702e89c816a0b8e58006008000e9080024b0be40900fa0800f4f09d3bc802c0801511002234802e080da3f000c90807e0d5a8c00080802653018464810208074fb0056e0814e0802615000a5c801808000c708001f301635d00380349340046b3bf98002c0e824000460801aff0014c480c23914f0001008002cf0088b0800e080187f001d2c8010085312500008480500800e57019184800a080016100dce0801e0807393000e0480e06dabe4009408011ef00119480ae080b7cb0004e08140304f60000a04e48c00180802395019284800c0817e430004ec808a080303b0722108144023268003e7183fc01662800003180000bd597a1010e080ac8b003744802608082df000c088460,
  0xa09f3300000c8012094ccd5000030804e08012cd3915fc80783f84b4000c08027d1047e7481d608005296ee36080c60801aab000e2480300802c170013dc8028c2ca0c0024bf388c004a0803ae10102c880600800e27006a58802808c23800800800287031d6881f2080050b017b4c82020fdef000120800ef9037a9480061ea3e0003808196ed000650801c08024a100a3f8800623f12400a4338bc401060eeb18019e08022db0124a480367fc5f0001a78532c003c0f66c4000c08010851c8004801c167b5c002c6113d400be5075a000fc08073610114788194080463d01424081563458b400480480f400b208003d1080040700906100aa22c7840048081272500023c804cbbde2c002009554c000c03574c0064064d6400c65696b80120171af800140818df10000b080180800b9b009160800c081230d00030880940804d9b01b1e0800c,
  0x3c2a8000c0802bf303b7a080120f86240072080eb5b0028588036080312d01ab54802a05dfe80018080425300e248802e08001bb00e0c4810e0804c61002c10808a026ed4013208005170087d880440800a6f0a9f90801e08014590639ec802a08002a108004cf01172100b20800ce304ae1480382a247c0022ca0c08004e1912d400cc08a9b4024c9e736c03200541e4002e0842b050001208020080f7cf000460803a080317f01ffbc801a0e8fb8006008010af00ef38807203b2dc0058473904003008025f906ee74801808987df000024808608001c93397788108100628004c4033e0003e15110c00120803b2102f780803608031610014848030593f4400764a563800fe0828007000a24800608010a30110c0804c0463c8002c083c2ff0000d0800c080346d0005c8806408002832085f080e672fb140126041eb8021608043f1004cfc802e028590001e,
  0x80262700a018802a080d99f003e0c8030080772d00068c803a08006fb07bfc0803e0802d49000b8c80880805d05014fc4801866210c00380b23fc003ca5ec840078080178d00349c80041ed95c001a080590010001e030002626f44c00666e850800ae080074b36a9b4802a0803d33000c58802203dbcc0104047fec016c0804d6b001f14813808000c1015e648002080243d006670803017269000e8084a785000120800c110a4805a60369fc0066080267b000f90807408035b702e55880720eacdc003a080005908000e9045ab1000c0829209000a38800804c6a8007008006d90020e880200800185080062301a58900060ec66c000c08019790015d4805208b3200008080038b01f1f080d20806cfd00050c80be080b52d002010800c6bc5f8019a468f4c00a608003a90227b8822a0801d9f04f8f4809a08000df121b90810403c9080190709b180048037ed80050,
  0x80009d0700fc800a1b9390000e32a184001608584090000788072086974b000024801408041650034fc80a051ce4c008a16e4380044298ba0007c0806fd70009a881280806785004da881ce20d55c05be080640300674080420809a550010dc80400800347021b7c8048043a3400121bce88007a049a44001c080017f02598c8026081514f0001908016050184001408f894003c09fe8c00760839ee700043880080a6e33f00000880a008001af08001cd0676f900320800c950079ac804001c08c001233f90000440800eb905b168801082cb7800420803fdd0004ec80120358b0000205fb7c001c0801a7d00800480320805a3b002a70802819f5c000ba080580f000f0c81860833ae1000540812c08000f12284c880e408008590a9aa084e008008cb004ce080a8080099b038df080140800c0b8ea518800c10c9d0004e80e9b4009c080782500dfdc8024706afc0066,
  0x8000e301324881e20824fbb00076c8112080358d0006c08074080e8190007a880129cc7c40054080056500734c804202d4b80018080063d0024e8800a08002ef4c0ac4805c080004f08000bf08203500120805917000d18800a080098f001fd4802a131d0000144a3938004269049c020a08001f780aa4081f20800fa302f224818608508f1000190802808000952c7900802a029214001208002c508003f10072d9008a08000b339e184801410946c00f03b015c002408045a3001d6c8004080065b046b24801a08008590026c8812a08043eb00042c800812ebac000408066eb0002348018080020b303bac802a08028d9001d88808408003c79b0e50806e0548ec006a08022a30bfc40836208046030004e4802e2ee96003005309a0021242293c000408027550655ec805008000f10e40bc802e08076730069a8802c0806c31004760800c8c2258000409468000720809b1700330c8014b0ee9400301180b40018,
  0x5c3ac00b0083eeff000044802e08002e78971c880200801999001dc880dc04d4f0002408012b32a54d8803c0800161010530800c080e71f006978800e080635f000544801e082de00004080336b000be880368a4adc004e081152700249080020808fab00166480f008037df02afa4804c044c0401220800b47038c3080a2080047f00332c805e08038990106b080900803bad00fed080a409c4a802c208004453335dc8006080064104d478801aa15d9c00640805723008e44807810e03c00900800c9500360c801e080152504d1908038080a907006c2080540498e80024274610002a08012c13c298c801c9a7acc008409be8c015208005cb005078814e391cbc0006527b5000e402c41801fe077ba4000c080005908002d721807d0032080010708001cf03b291001216094c0018555274001e723700000a080078b017db4807e08005030068d0804808009ef00ee208102080a63d001f5c805a,
  0xe5320008c01bcb800dc03951001a002dbb0018018e9b0000c08015bb011eb8800a0427d40036080214901d83881400e412802a408111290000f081e808159c10012e08054080a6ff000278800a4d1cfc00140802c2f03f8ec804e194f6000180800d2d001a5080400801ab90eaf30801808036070093008030080044507242080300800db703ef40801e0800b6f01b75c80e00800e2f58472c801c080b1d30001a4801e08003b920823080c6080105102c6048032024be0027c08057ef0013488036085049100011c8016080067f03039080127c60440072068aa8002008020510058d88004080130d0e6700805a144c6c000c076d7c0018081f373000bdc803c14ebfc0062319a38004c0c7350005c162b78015c0802c000363b0b1c04c6080c8a10001f88030080bfad005238801a13b82400700835a010005dc802a080014b08002c506d50100240807f6d0049c8805a,
  0x8026dd005944801808005b303a7ec801e100e08000c08001d307a5d08034b1ca0802460802d8906d41c827c1cd16c00aeb1ffd800125686d40174081423d003774801a8ae0f8003c08016cf05659080360800709388cc480180800a57430fb4803c080652100040c80724d81a800f080c1280028080109d06a938802a82581c00c6080205f00f018804423de80001208011fb0d243c80341d18340002097c2f7000010802409ff58003c08001250237b0809008034190286f08006081516300173c80240801e0101231c800a036e280038088dacf000028803c08002690341c0824408043bd01c098804a08020fb00133c813e0800a7500dfa882c808003970471d880f6bfc4e400d408000e502564c80ee039eb8005401d28000080800ae702f390801e07f2f4000a019b6000240802a8903664880140800e21002410801e084266d00016c803c080119b01fb5c805e080e3290005408150,
  0x72ccc006811791400242ae0cc0066080157f035f50804e080064156babc82e208012711734d080420c3b80300000480f41d35ec005c11de7400c6080010f08001fd04fc01006a2626ec003657f0c0005a04edec00b60dcfa0003a080020902dccc80200801af3002b0c80040800e59001dac80064ad64803ce080116903e6cc80460856cf5000030802408021130699d8801e01ad9c00625f5f4800180858f870002c880100803ee10366d88072080006108000c504cc15000c0800a6702076c804a0fba5800540279a0001e080af5d005abc8046080080f19be8880200801f0d0de9388058080472f008298813e08004630189848264705bf400141b839c0012080010f0323488058027f18003208059450017bc802ec3172800380826293000a7880de05110c01a20800925133d2882dc080059901e600805008000ad080019104d7e100300800cbb086b008004082ee2f0001388008080f8590005a8802a,
  0x4adcf00020295690007868eb80006a0803eff0475a4809e0ab83000429748dc004c9f46ec00c2081c7b1000110806a9889ec00020ea548026213b09c00320c89f0028851694001c20dc2bc00ac83940c000608000c506e478808c026140000c0801583033bf882980809c49001d58801808000e902b428800c08009233b655080200808b09001b70809c080d387001408800421cb1000420800b654d6244802002923402aa1f0458007402fdd001720804b7700249c81b20800955007088801c0a311000360803299000a2c800e080214f000d58800408015290089a08008080052f00f9b0806408155f5002aa880622f06cc000a080f9cd0009f080a20801105026f3480b408010bb27900c802c01bf14000a080036d01bc48806001c9f800d43fd510027408009432333b880720800fa1003b64800e03341800526a773c0078,
  0x17a60c003c0816abf00231c801e3f57c0000c080079d023658800608004430f8f34806201c0b80016061b8400200be39c0016081cb230000c0806008000f108001d3049201008008161b30029008064080d661001308803c0ad640004808019811a1d508018080045568310080380800b510045b0803668780c00ae08201670000b88004081cce70000c08006041dcc00180800371080061f004af5001a0805fc500a1b0806402f17800360838aeb00006c8006a6b4b0006008001c13ad250808a081aaf70002dc802a0800d3d199ab88024021de0004a42355c003a080018d614358821808001d3072f9880dc08012af09c7b08144080067901351884400801d7d004df8800a0803191000924806608001c908001cd02d6a9002008000b30341a8801808009a90251a88016080011b086de4805a0a84f8000834b008004608134d7000e9480240bf9f4001e0802add070d58808c0315400036080013d05df448078080134f3ffea4809a,
  0x19b9c003c0802ce900894c80120922305000030802008002f9035c908022088520b0000248006033240001e08000c1070c5c80360800287041c288056080177b231244803a083a48014c38b1e000cc650ed800244a21000478080040706fff08006080653f0035c4804a0800a8154d0108034085368006c08056890024f0804808000470800709063421008c6db2080142080804b00039c80de080014b08785880680845b51000338801e1603e400360800167017210800608007c302315c800a08418f90000908018081ba51000180808a2d3d2c006e0a6c700118080002f08001e71478a1003c0810bd7000438801208007792e1c34801a08004c101ff1080100801aab008070805c08074b9012e1880b408071fb0008b08094080138101f42885fc08008db00b71080e408250b1000898803c08009ad0061d08040a02690005a08017d50068dc803608e11e7000030801809ab60001a0869c5900004c80040801369007c1480744be9740004,
  0x10c28400240800d8504cfec801e0582c000080571f00076066864004e064f68000c080009508000ad144511008c08002a1005d98803a071e5c01260535c8014a116d8400b667d648006457beb002763ea534006036360c02fa05c130009208082d500d09c80220803cf1001488805c4cd09000061df1140018085782f00016c802201b6f0003c204918000e08004c101d314807804a144004228ec28001008008db006588801a0cd85c001c202464006e0800301a5ddc0800408058f9000a08801a1533140090889e1c04081c6bf4000a27f3c0004e1a66940008080036d0eae5c8012208f70010e0801997002ee4827608004eb0772e8810809b8b1f00000880d229b384003a4ecb40001808002bd0152d080500800ec3421eb08058080986f0075c0800c4022b8000e0800db700af1c8010,
  0x63e9800780971ae5000028803a08204110000cc800e080b1b9000db8801029e3c800021e9344002a2c14400010080006702646080380802d49003a10804040c710000ed9d8dc00160805e750147188126058fec002a080667301c27880c808076f10002a880e40804d51000a10802a080085d0ece64803c0815b150001f48046099b8800682358580004400bc00020081794b000280801c081224d0015488002080518f001f04802a0807835003850800608e54510000748004080fa0d0037a4805617c3b000d80f8c8000ba654c440606080004f0800281041e0100640800665003618800c0805f27000ae0804a08003d116c3848126cd04c0011407aa980024a299d000241867a8004015bf2800120738e400620815af1000be0800a12e544001213624800423997ec001e0802b8d000dc880062d7fbc00087fd74c00460813843000a80801e,
  0x804a1d0007bc801e08004a3148980808c3f879800180819655002248801c55b000001e093aa400140800611009d0c801608f850000e080184909763c800a08005112aec4080560815aed0015dc803601b938005e4c1f3400300800407457464800e08003ad03641080182c7640027c02552800d8080739f00642881360800355afc74c8036080092f0114c0804a080009708d58c800a241f98002a25218c00260800463038c6881060526d4000e0800f074052f080820806ddb0012e480440802b27000b3c801608060850041e8803008074a7001a58802408035c302a570801a081fdd1000074808205b6c804ce080269b032ff4801408008e100577c80308eeed4000608030910049a8801007f9c8002608015b52ef54c80061072d0001808001070488e080f06a07800016156714035a170d60000c086ab910001f8806816ee080016080002f0800151160d65003e08014cb004f70806c,
  0x2e374008616411000ae3d71f401f62b6a88006608003731e62dc800c080143322484480140c24153000004807608013ff03a8f0803c6181c8000c08018430fe700827e08008ad31312c8058080073700fdd48002080019108002bd008e7100460a2bf40002080016708005930182c10004a731d8004804bf7800960800bfb0069b4802c019f6c00060802da906579880780804b7700039880fc0800e5d028e5080c0080132d016ab084fc115968000801ee180022081ec0b0001d4802062b34c000a01c650001e0823a3100006c80240bcbec002004bbbc000a08006a3006c1880127540a40012080078d076e9080200e2630003008057d3000890801008032e90007b0804e2237ac00440826a9500017c801e06ed7000300800f17001eb0847e0803f37002e8c802a080013d03c960800808011ef0015708064347658001a081b803001a5c80c6080024b0b9978813802043803ee,
  0x8006fb00823c803a0a8378002a08007b508111480180c65f400680812173002eac801639ebf8023a0801bd1001194828a080d9330001908328080b56900630080142f21d80010cd330800380802f11000a28800a03adf40002095bd3b000010804e1d27840066080c917000128803c0803cb502f9f080060d2fec0004080079d1ebfac802409fc41500000c807449351400b80802069042894803603fe70006e0bf6cc016608065fb0007f8801808001b1047d4880500805afb00cb1880040800665004c50801a292b440028080009d16884c801e08003f5796950818e081757300031c810e0ab488001c435a8000082cde5000a208010fd03099482da143d1802b405d3d00034080076d0d5c18803c08210eb0001b080320800517422cfc8004082bcfd00006c803608000670850c8807408007c943e41080240913849000038803a112dac001a5ed78000040801cb501c9c8804e,
  0x810181000104806c049594008403988c0232744eb8000c080004303cc008198100000d4b2d30828203510c00720dabc800960805761000fe4805608008ef7b349080e2080079f2330ac8168080204d09bfdc809008002d700a7ac801a080ce7d0053988012081d80f0007ac8024080027701528c803c06c5ec0012639e600010034e000020080fbe30001408018221390000601acd40030063db400780a70140004080063d00b85c80204e75740036085c72f000080805a0f12bc000a08132d9000378801a0801aa70033dc81120a81e003560b8b7403cc2182f400063149300046199bb4001877fff4000808002f90653848030080043f0b99248030080059f0bda848028133584000e0801c330058d8804e3d8cf4002221fd08001e0805fa100e8d48120081b1790005f4800c080476f01374c8042080001f08c460808c2000007b18f78801e,
  0x8006fd12f10c8042226088021651c04403961581a001ec0217d8003a08000e93625a4802cc260d4008a08d7e13000038801008005c902c0e880420b71bc00060808663008ef880860800da30031e4810e353b1000101b3c3000840805f47000a0880242dfc60001a051fec006008016e5001acc801c08213e30004448018080b683005fc480840802f8300b28c802487495c0080080078b4eea14814404da640136080142f01e6c08024080676f000df88066051504005a4954f8001425b4d0005808002ef0533a080fe112334047a2c1a1000460def3c00908ad014002008009ad63cebc80400889605000084801a0a3d1df000010808a4ea0640106099ab000120803091001c8c801208006233b84b8802c082adf10000b080060803b1105fa14801608073e50016c880123baccc002c080037303d01c801c08006838b92fc802008461f300038c8024,
  0x8004d512cff0806e08046cf00535c80340805227014c7c800608002811ef48080060ebc5c004e080d5c70012a8801e773fc400380800463136124802e08001fd01bbd080360800c1101c8e48048080018549c3d4801408003050e9c8c80127d0518002e083a6f30000848006a45560002aac6f44000208005f37bdc2881260806475004e94807208007091b15b8804c080f863002700805063aae00016051c840002080094300cd90801608000890c342c801a0419b000ee031044004808509350000b4800c09efef900000c801a08006a3d29548809c78dfa000a6b60634027e5921680118116e9801e20800e8702ebbc80be0800283080036d007b4900a2080060700426c804e0802e3306673880543176a0000608039410005dc80e67c2248004830c328004e08084f7003764802203d848003cdb4620000e420e2c00180af4a400480d3714005808002ef044a24808c,
  0x16c444000c09057030000148070081952b0002048020082261b000374806408000b35c89d4802408000c502c13c802c0c3cd4001e567158006c3de340004808031f7086030800a0a8b08900000c833e0814a170000e0801808004c1024bf0804008013eb042f308002be831c000608000c70800101264ee10022c4224c0008742b44002adb65a800600805b250005c882022030ac01f2080d99f000930826a080094304491c800c6fd92c00d80848cb90001ec8006080708d000228802c129250003c08001610690e8801e35bda4000a283f68005c69a0f00096080028300bf54816c35b9ec004408139d50005ec81060802b3f054738800e08ce06900001c8066080078d0412308022080064d198aa480140865ec70000ec817a0818d1f00011080520cac2c03d434b65c001c10f56c006208006d900c3c8809a080cde700024c80261c71980046080116901c11c8020080b79500820c80a6,
  0x821b75000704804c103aac001a0800089033bc0800a0ac089d00000c805403257400420802f2900288080900856e01000120801e82395c0254080098f0030f480be080048116b900852408000ef08001df0e34b900c008003df22b478801c16cb0000180802033001170800e080364d02f27c80dc0801d71012e7c80380920fc002808002f5080055700b76d007426785c00486fab640066080017502c9f880400800c772106a8807e0800b89003f24800608001f3390b70802a12ea540012cac8a800720871c0900006c804a0808e75004580806605d2140004080085901fcec801e19e5d000c20808c9f010a8c803c05875c0172086708d00003080780235e00282080100f01629c83d2080265300742880740e2f70003a47b89c006c0800713006504801207bba0001461439800d22ddbdc000c08bd917000064802a080efdb000388801e01f9fc000c0da3e400120880fab000070807e,
  0x8010a500bbc88020080bdcd000698804244c5dc00820801a4d023cd080d4047de80148080e9830045d881680805c4b00034881402944d800364c984400120804d810008f88010080033b175578801811bd88006005899800b6019b2c017e296fa0021e77bcdc000608057010036388054144490002404c2e80004184fe0008a0317dc00600e8dc4000e08278a50000d080060806dcf0003a4802e0801b9d000af88012036a440066581aa8008a7c1bec010208003e55eb00080780812dbb001590829666f3a40016080303b004ed880c60800565020e4480803ce7f4005208000a39d747884220360c4002808034bb05b02c8002026a100030086794b0000508040d16c1000080801933093700801208003290d181c805451d84c004ec3d4c8001208017b9002fbc8052b293b000d40833463000628804608005fb8acd448008,
  0xc4c5c002018edbc030c378a6c0276083bf110001c082f4080010703c248812c08a2b450000808040080049d0a9500801208018d923cd3c802cb181dc007e65510800165d7fbc005a08007c3293f28802408005fb4ae26080360813b2f00093c80128ad770000c029cb8003002c628000c080031d02de40802ac4b714001808003e54e185480060304b0002604dffc002a022b10000a0802ee7001434800e0805efd022a208016080036d08a69c801805a6e400123a7ee0003008006f7c65700800c032508001e043c5c0012119dd8004e0543fc007408afd4500001c800a0800bc30eb530800634eb9400200801a2d0008b48016080028d02071880300800dd309fc78805a08139b50038948006d05c48008408000fb528ff0809604cd4c00e63b2f1802bc0772e00080080062b29882080880801bd7048a50803804f7e00034,
  0x43494004408029230122548064a3cb6c002001d8ac002408034f104cf7c804885a314008219cce000840d792800380804831031c18802a074b5401d4080033b0604b480accb850c000608006b900748880ba53496c006008004e1002f94802c0c64d9b000004801201fb3800120b6404002208000a733dc50800e08001c1010d848052280000749af70c00c5426280044b1f530001608082f100162c81103e09d4026208004a904d880828408005ad1213b880f4166e90007a080007108000c71efa2500b29789780152080a45700035c8076089c24b0000d880140a64800016080103d00533481105b3e4c0016080015d08002e300c2290006080035918d0bc8044c0a12400100406440026745be800285441e8006208005f32b0a8480a80803fdd0099ec80160800ab5008598803004a5080042063ce400440c8942b00000480c4020f7c00c0,
  0x6d71c016e080006508003d1058051006008018df002fd080200805d550003d080dc0667680006551a6c000c0809f7d00297c804e0800281006b8880540801f01000ab0804e0800065069d5c80ea0806d930070e0813a080244d007a0c807c0a77d0500000c80069320b8002c076af0003008001f70091f0802808009f700582080a8182370002a08004d507cc2c800c3c05c400d41b575c0112080e25b0001c8802c22ca80004e080312d00161c802a0ef4d0056208007c300f30c800c08000f10384fc8038080db170002ec804601c878000e082a97900025c80300803b7b00588480460800a8110d970802a4cd6f400f2080032b0317988088080e90b000bb8828831ee28005c0800773013f60800458c4b800242fa5d0008c103ad8005804aa18002a08006070026ac8008200b9c00100e17ec001a019af00004080fbb70001f8801e0921cc011c3be5bc0484,
  0x4ec5ec03840839e403dc08003d1049cd480503cdd74007e0802543005860800c0804ce70003e8822808080ad0088a8800608143290001b48018063d9c001205ceb800761baa4c000cd2e754000c06c864000c49944c00120391800030670b60003e081b21700068c802e08272a70001c8803c0803c8501f0b0803203f0c400a6021d2000360802bf305988c807807820400860face80412063fe4003208d790009a06fc2400600606b40090080132d002eec804808006497c3314802608002872c39c0804c04b768001a04e55c013808002d708003cb00a15d0204080055161712c80720804625007f48800c0804cf3032e00806a08415c00140a9fc400220800e592c10c0803002c82000c00837f25000060807e0808eff00b69480f208000a725c00080de242edc001e0e1838001008004a3a5a578800808f34090000688046,
  0x8a0540104083d5a100005c806a080259d0032a0800208001f35447a480d8115d740040040f2c000c123444000e6a6678000c08aa4a30000a0803c0c258800040802ea306f420800606903c002612b428006a087bb6b0000548044291c1c00e82734740008cf0c8c0010080019900c9fc802a03f3180048080020b7528c8805008145d90001888046080585d00044480f00802dc500075c801a12267806be08005d15ddc2c800601a7c0003207259c0072db776800ae5fb4d40006080139300ddb0811408004c7004948801808023f9002ba8800449fa100018080259702988080200561400030080891b0034a0800a08046f9000864800846b43c003052c0dc0028450684008408000a7080020b01cee5003002abdc003808007570032848060c652b4000408000492b0b6c804412e80c004e0800449003908804e08040b700533c80d8,
  0x145adc0582080018502cf108036348774000808002ab00770c80243b368c00281d5bfc002a0801f390091c8801401a360001c0800fd30654d8805a080121f23903480aa49382000fa55895402340e5e6c002a2a0810005008008bd058af0801e9025640018080125f07a5b4802a0800a7f019910803008013ff1a9290801805a440001e10847c004808056ad00b59480ba05b90000960800dab00510481300800185080028700f5f5045e0877f4b00003880421deab4002208113e30005d08024080067f00ae488024055c20001a5f779c002846d28c00808c8edc002801b0cc00200806227001e64807608000950463e0807a09d95400301baa14004008003fb0800445008d9d004e661a700026080008308002bd021a25000a08026810007508006232074000e080e4c7001358806024c808012c080275f023650850a080055d0035cc8094030114000c,
  0x800f95001290806208fa38500005c8006182140001e08001bb016204801001d6040014db4d9c003a08003b90800623004249000274b07c004e08018df0018688012343744008208001e7d90f80806208107e70045948010080033d00dfa4808c34936c008808013f3003354805416f6bc00260800bcb02fc8080ac099eba7000018800ec21674002401cf9c021c110b9c009c0b2264000c0857440052cc8fe800620800c2500419c80b408001eb0174348070d574f4004a080004305817880be6da34c000202f828055e0c54dc0012080059f28e7e8804608001010273cc80121887d8003c080009d026250802a08006bb00863480300800c410038f4802608023590008b08010086430009601aed400360eabe8000208008f5004114807c10509c000e08001753d02a0801e080080500c3ac802e080085d0023e8802c05281000540805a7f001d48812a,
  0x80006b0abeb8827092ff5800560c53b6500000480105daee4001e0800cf7036c90814c453f380064a40fd0002434cde8002c54da50000c0dc768004c1fa400000801b770005208004fdc679ec800e0801a87001d90802e267bf4002608025bd000e088048219aa8004038000038f19c8c2ba0801471000e3c802a0553900046080026b092934827c088f4a700003c817a30cbe8011c757f00001203b7f4000a08005570186788044080002f05fe40802a080408700aba4803a080079f84ca6880900813919000ee88044579950001808036bb00052080824d685c0032081b0890002988078080043fbbaa9880405172d8002c30a1f001785d1f80010e0515640048a45efc004408a0ed700004480180809de7000dc480ee0800bb90021c0817c20b4a800a038b4b801a40800167017ac08336089417b00006c8026142af8007c,
  0x8011ef05b5a0806c0802903009818817a0861a9f00006482f8080076d007224805a02823001700800d8d00c0b0804c1ff848008cbbdc2000900801bd703a6c0806a02175c002c0803c11007934807064431c000e08518c50000f8803608006790157048022572838000c080064712df508140081fbeb00125080d608018df16d13c802a0800ceb43a490803c08003e503cac8814019ac0800fa080016708006f700adad01221b67a000a008028d50005a080863980bc0022b2d070010a2d1d1401e615e69000183dac00003008fd777000020801e084b6c003067ab24000a1a0c700084080124100af0880e6080096b03fadc808a09cba8006c080899500043080f0080144d24b510805e0800209080050900c415001e08075b500efe8806e61502c0016080283f03acb080300833a2b0001b080a8080006b08006d3025da1004e08008ef002e5c834405845c00c40800295238c8c800e08003b308003d7006d2900a0,
  0xab2ac003e047fb000126b696c01de08050fb00c330825432a2980088080819b0043088014be2a300040080154909bbb08086081737d000e5480ac080743900030c80a20802f0b000a38801a031dd4038808012df0017c480063306780002096a3d5000014802a08003f501150080be7fc884006c080045507e75c8018082b93100023480080f6364000c0811ccf001e34806c0800e5d6d9774801228836800288771e8002aa0473c002412d614004a08007ed16db5880580800c9503fd68808008030b9000d288310080150b019158818c01be100014080041b00396880100810aff0024d88276080f2ef00273c81320802a9701f338802a01b624005616bb4800485f23780094085bf070002a080420804e0b014304807201efa8000208005a71f97bc800c080253d0007f480060800685003490800a01cfa4000e081a6930010a0808e20a48c001a01f0900018,
  0x80343701c41c800c08047a502b11c802a1d8a4001a04cd60001445bc2f801ae080044f19e84c80ec06bcec001cbd30b4004a2345c800124a0e34003008061ff0006648006080245f02c278801c08001671fa970804266bab400900800acf01dc4c800808edaf900006480c01536bc01fe06418001560804fcf019da48022080062f1046d08072080ea5f000e648012029838000808002230fd1f8800aaded7c000c808644001e0800f53001ef0801204bc0c024826b454052808016071289ec802a08002f907cf5880100802345004d58805a08001eb08005f301101d00080ad43400040801697010aac807808010bb54d58480480814a2b000cfc802408169490002948008080206302d7ac802e10000477713a8c04e1485b400440817fa50003348106080006720aa6880da082289500008c808a06f16000064864340010be93bc001208007270311d080680800481008780803a,
  0x30174007208000e5080013d1d7571009c08fef80002126e3c0012088630003a08004cd7beb2c8270082464000804f31c001e080d783000190804608001cdd04b5c804a080009504c2b0c0180a25c000242c7cf80054080092f0a43f08016179cc400260809fc10003b8806008459c10000588276c73474002404540c003c06e9740082c0d668001e55e2f40008080083f09a87480061221d000040688380050039da8003408005fb155b80805a0808df70015cc814008005275fbc0c82b60801a23004860801408086c3013d7880100800e1d4a800880481fb3180138080083300253881020881c9b0001448074080069d02bb7c8196080010739c780815c08008f9cfca0880b008008dd0981088048331c880054082be6b0005b08022080058f071a3c80b00372c4003c080015d4914c4808a080035b0124008042081830b00103480280306cc0006b35da000ba,
  0x806ef30106248006021ab8001004ada8000208010032d7dcc80100800829002b8c8018080e58b00039c801a62a500002a642ea4001e12a750000c08038a70007e880840800d5500b8f080d801d7e0002a0800e6b117dcc81e608000d308001bb052181027c08004430340288300080016f015b3881c80e3338005208019ed00191480c60800ce3002118804208001e702634c80060adfe80018080087100265880320bdcb2f00000480220800209c8bb60801e03279c0042043c20001a995f5c00281297ec004e0c2280002a893d0c000e0830c290002b0800a87e76c00d20800239007818804a0f8f440042080ce150001c080b408133730036b88022081a4650000cc801a03f820001008015370021c080181000025c9e25080720800805d01ae4804202a168006e0800d0100a2c48030087d3c006a08000290800097906d6900fc08011450f2ee0801206240c03f638f190004e,
  0x800097080025f14e94100a81676f001300d63b001ac094bf80034080463900a6b0809c79b648002a0df3d40096041ec80006b0d354000c08007097dccc4803601eb8800260803cf1000694801e0800593186100840e24f694003408002dd017a6c8008082d9890003348064082bded00021c800c22f944000601e180001e0d05e4004808018b90060cc80de51bd48001410dcb000100803a63000510807403ec68003044d1d80096140024006408004cf07143c80260803c2902bef8805e09a17c00360b8200009c2a3948000e08007510626bc803c084d0650000d4814a0633e001780956793000030818c08000c508000ef1a4d99006e08c6e09000014811808005cf724b24836008091c10055a4806c08003d7ca398c803c8f1444000c31c1f400083f2e1c00600522f400100800db7027804804208190210000f0805c0750880042,
  0x800dd500add4802209fde0006e25255c001e061e88001c08018c700c6f080060897895000024800e0800ad900b52880060818c9b000cf480400ecd3c0044082768300033480040fa23c00080803037006c2c802e08089f50008a0802a0808483000bf48002088be800f60832e730007fc803c3adf240444493aa400343e23d404b0080006d08000ad0322750002127070004008050ed000cf0806619b0cc0018b3f01c000808017332b7eb4800c1eec0c00040f744c00a408000c1015814804808006070024dc801c080112728f29c803808003d7006b84802e08000d308000e3022b190042054ccc00202c137c00280801693095694802a08010bb1b582080600a4e200002aa140400280238a400aa0b1bd800424fec2c001e080149f36ef38805a82cf540156412be800ae0800d3d008ce4804c4beb14008c085e47d00006480041315740062,
  0x8bf60003c080348b000578805408003057dba00806c0802987013bb8801610e3e4005a088c633000108801e0804a0f001b2480600804333004efc805008005ad002fbc80160803ec3005e808026082461d0001cc801e696608008e080006b02582481c463edec00e208000ad080015d043cb1013a081e84b00055481620bb5e80186080006d04c80480e20810345000198803201eddc027a15ae90001808003b902400080122dc6fc009604a97000080800de50096e08010080010f0ae48080b008008dd05d3e080720218d40028080166900e364808a06cd98005604231400f40800bb93f43a4800c22ae2c004e240750009c034218009808054a9000a28802a19522400300807e6b0012d4807c0800b2d2698bc8132057fa80084045bd0011608000a3080042506703500180804b2500040c8010082d1fd00021c80360800755494c288312080253d00288c835004aa1400ac229d040014,
  0x8036370514c480280313d4001e0c211800780827b8001e08061cd0029dc805c08012fd001fcc808a0802a8b0022f0804601be1c005608023830cd558804c0801d5d022b00803e080337902a164819c0804d8d0020ac818e01c730015a080114700192c82fc038224000c047804000a0800649aa8668803c080276d0586208038080b435000190803008008150028108048029180001c7105f8000c065c700048097f20005608044db0113bc804c08149e10002648006080010f21db30804808035810024c0801a083997d00011c800408003f1005b4480080600f4002a08140dd002f608042080089f003ddc80160800c0b01d1f08168080098902ac60835a8011ec01460801a3500146080a00800053080044503042101f8019bf00002082334003008016db005a1c80484dbe1c000a04a53800500230c8000c080052f0a02b0806c0820f93000398800a0800ec36c564c8020080e837001f848012,
  0x2ee1401da080a1750001788396080109d003044804c0c48b4000c0fca4400180801c45001e6c801208002830d0ed880020395ec00106429cc00a80800529037cec81760804aef01679881d20b56d4003208000c7080010701975100100984300024d11e88000e12504400060814a13000dc0807008001e70319e08044080001f0962f88070080116901c968807e08001610db7ec800208010f301da38801c08006b92418c08090081120d000120800c08005cb1aba2885a8087acdb0000688034a09e30001a041924009608031c30401f0801e086fa670000dc8034052b3c006686f7000036080046901b0248020662f240028080125f0068c4800808011590127f4805a0fcdc000100746a0001a58314400120254380018058aa8006c86b6400070081b7db00042080600801fb5003d208002080062f069adc8036080505300fcb08072028084000c08475df0000648030,
  0xb74e90001e080014b06569480c20807439000670807e08004c10030d484c812905c011408008210aa0b4802a08000c1080026b117a190064081b4af000300807e080007108003f5023cdd0002d214000084d015480064080077904c170800608025f700afec807a8ff4d00046080017b02880c8036a3516800721c2c84005a998ee000600800c8331c560806e12fe8c0166083ee79000108809c0800a6304d100800208007bb0027ec800c301d24003c0801faf000ae4816001ca1c0102089cee700004884860803c110003fc8098092014002a0806e750003f880a807e988001008002410f1c3880066254ac004e08000b308000bf1be10100780801d7b174810806207ced4000a085f3b300007881441d1450001a0800e35006004804ed06360000c0800fe9587ac8803608009ad008b04805408001c108005bf00a0ad00220315f00096089e3c500002480f2382ea0002408006c5079568810808020b105225880f6,
  0x8006f700d8308018080080f003cc0801a05bffc003a08056150006488030542b08000c08009ef013c20806c08013d911a918800808037f706d56881740819a6f001c70824c0a571800060803ae100259c820401ed3401187bad7c00140810933001cac805e08014b10567f0802408190bb000348800e08007270070c48018532a5c002e0239a00090080433701ad0080d82a47d00072085a8710000848092084090f0000f880f40818a7b00246082780800c950014508040038b500024021d6800800819e7d0005f880782b100800ae07906c013208b55190000388100080107305014880140809469000ef0805808009f50431a0801e12908400b0080050900485c81300801f7b02132480202e1a64015a2a6b10003604896c000e0231980046080187f2466248002073b68001608002930286bc8006c5dc60006809da25f000010803c7eaef8010008005ad9d5d988084,
  0x8012713e567080581bf66000a4195e180034086add70001b080a4051f2800a208f764001ed05958001603fbac0024080001d080046308d71501a4125b14008c0800fa110b58c809a21e8e00026d5a55c01120810b25000ab081400801c5501b950817a1bd3cc00e40800a21006914800a1e41a000aa0807be9012d7c80ca70e828001e0807d3f002f7c8006080064700891080180381c000b62465fc022e08116ab000ba88066d616ec001005841c003e0801e2f087110801e49012c00280810a8f0016148006053928002c1b7c6001cc081205b00010880420800049080032b0e60050060720ffc003c0800eef25ceb4808c080655700277c803c081e5bf000db48046080015b7bf270802402c268000202b244005201ca4000f6080008b3eb0d48260116284001007fbe4002c1c2c2c00d608001df080023b0544510032081bb5d00032c808e,
  0x1c0e80001605ea0400083c4f24005e080007f02f9e8810e04f71c001408f7c2500004c8058962ebc000c02ce8c000605db10000c08298cd000228809c080cd49005a60807a92629c00ca080135d09ecb88354089855b00003082ca0805f7b015ef481800401f40006080594b00867080380887287000020801e080704f000434802427bb040030024ed4000c08005d13cb3ec804e4f2b4800ac0e6190002a080071f5d5904809e095ba00048037d90000a032b5c005cbebb74003c081d89100021480100802cb3000654817009e55401c608009f7011400800242a1cc001e04bf40001e080098f074fb4801e0a38f80012d3ab4c001c06d7f4004e0800e0900ec7085f6034f84006c117db4001c08003fd0c8424802c310dec000a080006d4fd2c880060c957c0054080102b001dac80248122d4006e,
  0x80257300253c80f61d4d3000829ea81c005618c0400028c20b5000f008002950199b0809808007610044e0842a080042d08c964800e034e1000840800119017d08800a0580a40074095a439000014832e080d8a100783081940328d8004808019ed01ab588040080083f019e188012080e2790005ac800608010f310504880840804aed0311a0800208000670224ec804c080014b05bca480020808c17000c80804ecb04ac0016080032981a5d8802a27a73400d208000b535cac0807ecc37d400aa033f1000180807ce5003c4080e808004a336b250801408002d711ec788144aea6c00052080252700495c81340808cf3000cf4827c1daba402a64bb7b000f6320284001082bbac003609bec8006e08151cd000664800a080048100d9688054080183500f7208024062448002a08006b908aa5c8050080a5d900080c80280407f4004a09cac0005a08041330004e48006,
  0x1b12fc007405c2ac004c080206902e4dc81ec034a340116028a7800042e1f4000262598d4004208236d50008f0802e0801e0b01e6248032902a50000a63b28c0060080a7ab00614480121c8648001a0800b2d705aac80ba08024290009b0800a143ebc00980800edb01ae34807e30bef0024620c3e402200393e40122932bc0003a0846e4f0003e4801a0801127398e58809001b988018408007270cf21080480800cb902f8208002080a4ed002494806a0235c8000e08172330005a480a60800035073e6080ae0800ce50eb77c802c0800713021a4c802808003a9080051700870d00200809d6100076c8034082823d000084801a081858900284080102489a0006c080127d2dc7c88006082af402cc07390400b21116c000ec30a298008408832030000a0805808000b5044cd08078042fc00006080010d27a0d48012080082701dc7080140800d8502ffc88006,
  0x839f4300024c800c08014bd009da4800807e6c4010008020e700090c803e042e0000a8080006db4a990802e08018d11adc6c805041485c009a081ef6b00048080ec27e8480204085ec0f0000a080760874e2b00008480720801867052650804208075d9005f4c80c00808065005c1c802c01d89c00b20800a575fb890805a938de4001225e4c80008080044505e598801008160a900010880c81d4c380012c16dfc00841a1ba403600841c2700005c814a08b9a2f00009880365db02c000a080a74d0005e880308010d8000808000b30291c8807c1b7350000c08051070169388012080c39d001404803c08014b100e00480c60800c253750f08008086e75b0001c0800a11e5fc000e31cb100046093e34000647e8a8010a0800d1f0e6d2c805e0800c838f152880061e08dc005ab3185800ba080028701818c8188081d23f00016c8322032220006e0800223031ab4807c,
  0x808bfd006fb4800810d35c0042022658000a27e13c000e29175800100800b8d221e68805413a6400032c64ff4001008004eb00c1ec80c002801400a87fb84c00200806d4f00143c808a779948003c080501d0002e080420800bcb0295248022292848006808021f1000c88806c08011ef0216b08018080011501780080640805fbd004f9880420c7d94021e175f8800100c4a280704172670000a080db910058bc801a590c6800040803263005400803c03ade8008a09ed27700000c8038080151f10196c804208002dd004e8080040801b9d04f608807208000c1148cec807e0805f090003a8800ccb68800026055b64005a03998000f0acaa20007008043e10003c0801808051d30003308038105860000a080244d02c7cc808408023c500ef648042080075706ee80807a08030fb00afdc804608000a3232800809e0d6b5c01b0082dd40160,
  0x8003b3004d308078100001130f98080ea082bd400061370e000160800955005b748006080314508bab8804808008ef8284f8803c0fb5e000a40800f074f0478803622907c03a80244f4001008000df17d0cc8030d25e44000c27ae84002a0803235023130801e080030100ae6c805075073c001c08020a1019bcc8054519b640018026514012e0800061082618806c08210050011f080600b67d0018c08004c70e96d88304080357b050070804e080227f0342248032080074f02b250800a038ff4002c0198440022080011b0653408018080002539b5b0802408001850c74b880500805083004b38803c0800049459cb0805e0801fd3003324813803908400120800469bde6a084a6082934d0002d4801e08013d9009b988016080148d01284c801417ed6c00040810a410027fc801e96a740002c079a38005208000f101c77c8008080023b0101d4801208002650076708016080009d01d76c800c,
  0x8034bb00afe88018153c9800700800059080011b66e929000e08008db0349dc80041e4dac003e17e918001e294adc001208011c3005fa88028080739f002fe88042097445b00000c800e874bb800e2080099b0037a48038076a0c00cc081a5af00022c8478080032b025efc801a0813d2f0025d880fa71abac00060822b8f00052880320816145000a3c807208000c7016ff080900803a51010b7080340800551024b58801408151e50002808016080082102913c801a0737e0006408003fd008928803e6a417c001204059800247166900220080009708004c1033f31002408065c5002658801804e94800500800a1f01d558803c1892e0023e0847d7d00015c82a00800d0f001e9c827208027b3007300802a02fa1400100800f432bcf2c800e080142f00fbb0804c0246480048109a280032182f5400164e3588003c080169f08c7c080380852faf0001f08042792104006c080071f0064948102,
  0x800463046224800e057ed804c60800185343cbc8084080c037001b5480622490a0000c0440a8011a01f5bc000413bb94005c0a409c01f8cebbbc00a0080013929d534800e080044301a308801e0be602700000480a006eea4002c0804d410064cc801601c578000e1dec840004099aced00000c807e02260800320864ce500004c80522812200104080017541f348808a080015b01b5b4800c0c23e4004801d83c005208020650025688090080130d20e2a8802a080146b144eac803603556800ba7f08b4038c08149401cc0801de10fef0480029df030006c08014e712b3c8800c080015b07634080360e818c001c08016130027cc80200800ffb01ca9c80100801615000b04801e080002b10fe00800c08020ff002688807808024410e50c8841a058e24005c5713dc001e080072720fbf0809008007cf8820b08010080c27d0014708006020634000e,
  0xaa5740012080001f261150803008000494fe69080140806ff7000ba880641803c000d408051e3000488815c060be0000c2ed8a800a208006471055e4807ec20558006608001eb0ddd4c801608399f50000908050080121f00ff10802a08079ab000efc82161617d001e6080002908000b317fa7d00244310fc0004035a24009c08e63a100003c802c0800e3b0023fc800a72db30010208005cb6f9804804208001a302e5d8800608007e10624cc8006080088300a5f08062af0b34002e080c0b30052b0803c0800581002fb880e60c2e20900000480ee08003732be570804e141c84002c1cfc04006a08114f5001d88805008008330831f8806c266cb000c007eef001ec080094d34aa68814a457fc4002409884c0004199824006c558534000c0803ca7000aec800c0800ad9002a3c809c0805f770014648018c4f1640072080002f44058080020802e0d001c848022080077902179880d2,
  0x800f4f2d0db0803241eea40070080007f080019113455d00b6081aa2900038080c410a3b80014d15d50002208009f50224c4804808082d500039c82c6c5647000f60802beb095f9c816008019b102291482c6082b591000308803a0a6e3c00840800fef01515c8002337628002408000c71d5ab08028419e200008051010002a081ab8d0003ac800c0800a3d00425c801c08007bb3cbcac808c0967177000014802a08003b303da0080160d2bdc001a06e5a00112050a6c001808022850009cc803c08003cb086d5480060808a49002a4880c8080042d0566d88088080083fb1e568803c0dfa700018b9e0800050022ae001c0080ddcf00132080c812a0d0057a030ce4004e081e5150000c0804e24bf94001208026c9044280805c08000c10956c88018024538001266d714005a080011502e940800608043e7001b5c800402b08c000601b5a000061ee10c0030,
  0x7149c000d87b6a50007e08ee8d300003c800208022b7018950807613f2cc019e46a6e803e41168e00090080045db33880805004c8a0005e08bd1e500006c82cc181364008a03e67800a008026650012188008068b78000c70a6300030a77f1000349213d800322b9c0c008203bfa0001421ca18000aaf8b940038081fa11000304801e3f85a8000a08388af00045c802a3468900270080134f119b5080320321940024080033d03c15480280800f5b02bd04809806b63c009c08007db74d3ec84660211800078724fb00036052c2c019208002f513ec00805c08001eb080033b00ab0900120801eef015be4803a08016690025b0806e713f8c0016080f209001e78800292285c002a0f7eb0006c08005d1027b9880100800a13004ab8805c080392300082080ee0800aab00177c80ae0805213000648806e023c3c002e,
  0xc29d9f000004804e75b450004e08001c91122f480941e045c003c08006d9004f2c800623dd38009c08020e700357080720804adb00063c8018081f8a900117c80022020d800047acc70007475b458000c08005bf07c85080060800acf01eb24801e0814b190000e880667c5fec0036b6cc50002806b820002408019a915d308807a045afc00580213cc008a097920004802a990009e32c8c40016080094f2ad398801e01b06c0054087a74010408001070800137013995032a08017090020d88300080010724bdf8804cb7e43000f20550dc00d2080cb99001ce88028068e98003e891e840012084f585000118805202d27c00060803c11065f2880e0052b5800160806305006f2480904528bc003208043a901adf880400c79c800020800d2b00500c802e151788003cb36460000c0801dd701453880060802a4f00075c801e,
  0x1a8b40010b5863c0050af918c00660800a750453e880b4019f30004c04c488000c6a0a40000c080016708002a500b419001e0803a2705e2fc802608009ad0f65e0800a08207fd0000b48002037d38006a08002872acbf4805a1c5180011cd35788008e08003a901f32c805008008234c883c80e4080031331465c84ec080141b18e0a48010082926f000954805cbc00d4002802c84400207a9abc006a080364f00315080180800bcf00318080241a95f8002c0802383000da08034cc6288001e0800a13005f7c807e02c4c0001e080052f42084c801e6fd1280014124c600142098bbc002a0801e1704d868813e4545b4005c08001e70264d480060e0d0801121260540042080028700d3e0800808000ef0273b0801e0202fc00340800313080051b010cd5013408045f50049e4862e0608880012034554004ac0a7900030261f100072,
  0x8321f10000748012a2cc4000a80800b8d00539080d2080017501103c806601f400000a08009ebdc1e8c81fe1f9410003c059da801bc0806efb000c0080142ec56800300eedd800344f90b00036081f38100060c800208004cd011c6080522476bc03fc0442a4015e0802d4d0149c8800604a08c001e0816ab1000b0080484a91b00022030a44001a080166925c768804008052c3001b788044646a5002880804f0700032080120ac5d4002e0800a57023ee0803c42f408001e0800529a7976c804208474fb000078812202051c0016062aa800124d709c00320816849002d5080b4041ed800340803383000ae0800219870c003608124870029508090080224b049fd080341224a800060bd024030014c94c002a0441d801ee0804f8100466c8018054cd400c009491c0142091968023601b5ec0114,
  0x8093550117b48062052990000a080039700af1480a203da58002633ac0c005e08213610007b080600803ad500609080c234d164013e08009fd163d50816001983000bc32c8d8003c080a937002b60801cd8bb98028e0800f530082bc803208634a9000038801887f7180040602d78003e084de4001c080036d0524648012024ea0008c0807e35000e388052080b4b500ad7c80c80802cff005eb4806608004cf6e6c7880420781cc0058080040f07770c805a2411a000b008011ab04310080300807d4d00026080d01f59000252080f7f100023480c80ed86c00126b1b08000abe2f24001aca082000b83e5c50014611d46c03b2084480d000300804e0800b65078e0480081b655c00400b9bd400060801d890361c880200b0d721000008802e0804e79002d9c800608000a705d960805a087e30700006c801a0800c5b00b5b8801e3609ac000c,
  0x80481d000e10800808051f7000e20804608093a70002348086080109d1ccc488060025d18000c0800dd302fb70801e1bdba401da07834001b40800b8d0106f8802014d308003404f770002c1a46f8001e08000c108002dd015b8d000a08000ef03ac98800253aaac000a5949300050081223500361080465e743c011a0804705001cb081b808003ad0a3b208096062ec4023208268ed0000908158051260001601c764006c08008270cae24807a0800e6b005708801809c659b0000088006080009d08002a510da75006402da14001898949c00960801145003d98800e08012471a302c8066080191b0cc2e080340800a611b72a8818e08000b51a271482b0080076101be94801e08004a95bec008078429f90002a080082301278c801e08000430afc808014080607300f028800c0805afb0218c0806405d1f8001a3ba7e400dc08016bd000e34825a080064d002378802a0a7f84002402df5c0004,
  0x2e163000043cdc9800020800509034bdc80400b57c4002408697870000fc801202404800020809301005174807c16872c00540800af111685c800c0f086400242719ec0078080006b2e593c8072080006d08002870682810468080154309bc7083ae444804001482c444001201f528000c0204d0005a060f94006a080003b0499088030080c509001d28802c0ba41000580800283005a0080148be68801740807f63000350801608004ff0100148024080051502da8c800c080314b00048c802a3ad730005008012790ee2d08024080039700b6a88048082e3a3000a1880420800f07002804800cae0d940046080597b0004b0803c0802bbd0444a8806808030950172a8803008027530021288082188a3c007a0800c11122ed0803c080550700125880580800557005e6885fc08015050837b080280801d4b00cba0803008031ed052e00802a5077bc00120800511160fc8802a08018ad034d7c8042,
  0x6e5cec0050080494500f1948006143d70000c080358f039f58802808000f10a02a8802c1a6410007e08013430235b48066084e535000178801c3e69d0003012baf0002030e0300016072d7401f2084e9370003c080b60801b4f09a54480be08a5b5d00004881400e2b3802e008011a50cd218829a20a4d40006080098901d178800805b148001617a62400780800029080017fa6b24d00aa04d788001e084cec003608039bb00107080601a4230005e72e54400320d93d000360826aeb00046480a608017770054a88062080044f42617c803a0800233080049300ee21002a08006d300984c80660800d8d00114080080800f29006890802e3d7b1400600396b4016e08114b90034f882f6100001f8c51d483420800233086a08801008148af000468800208011390142e4800a0800139018330800e080040f649db480040b1a14007a080016f017728803c08001df63f88081689aca900030,
  0x66e890003602071c00be0800fd9002ce88002080346d002abc80040804aed042834804e080fcfb000120801e1a433c00500800f7f002534801201d060003008051470007c080ba12cf2c031e08049b500083083f002d1900142c4f1f4006e08002d701363080b401ca380052080136734893c80060803c53054c18801e153bdc00080433fc004808000c10126c4802a04523800120800eb90010cc8072080006705b100800a096fe400120805675002da8804e722f04008a385c38007e030324002c080003d2307c4804c08001c100d56c8024080b2130025bc803621bf5801323ab09c019e08008e900517881e608003010a8ad481bc080017f0b847c82b208006bb03cf30802604f3dc000608a398006649fc6400220800061080033b0598c9001410001af0c60e0806c1f8ab8004208001bb00fd1c809c0cd29f10000048010080103d015a2c8014080010f06926c8034,
  0xde03c001e0800313004cc88006080008308000972c5a95005a0800ab50044b8801408024a10ca57080103ca9b0002a183474003c080004908000530434c50168940dac005a059ee0031e0814ce7000f3c8162080172700cde0801a080333504004c801c080055d02bbe480360800eb92f67a8801e5f2f8c017008440e100026c801808064f10009f4801e0491c0001c04d6b800789c9558002a081d9b30003248054080832901517480923a4978001ea56a1c002808005d500a8cc800808003551287c4802e0801633001500806e0bbdead00000480ac08000650800257053e4500020dd618003408003fd9529e080a80802141000930819a01f754019c0803d8500a92c8312022380004401edd800f608006d9003a0480beb111700044039358001c03e0d0003c08005ad67315880264166d400462ffb800018080025900b0d0802008000a708001d30536f1001c08026050048488096333324003e,
  0x800455084b4c801a1c6868002e0801981004f2c803c5446bc00380802b33018614800a8062e00044026608003c9676a000f647f9bc00d6070398008605efdc00483f5d5c027c0a20cc300001484ba080006708000efc300010020080024106db4080060807879000b3c800a7fed20000c08033b900bb08805a3c71ac000cade79400240804c1500aa34801a085ae59000040801c10ae08001e0c125400aa0801b65002b188010080f26500013880cc01df4000842b68180036080002b080003b1ccf45000208022a3003bd880c69205e400de080010d080016f0136010048080b1e5000f70805ac63934003035a9bc022021fa4400440522140024cf195400280a0f8c100000c8104080acab000e848186080371b020578820a08003a903c76c800408005db00e82c80180803167063e4c802001ca5c00160800107080010d0e67f1003e08007ed025c0c80100801bbf025e548030,
  0x439d3800a008069b30002588018080006b21fa6880120808923001314804208043c7001ad0802c10003cb0075e880c60807c1900044c817e080958f0015f0808c0285680268080103d035a18801ac633440196080580f000438803e45f1f4020e0800fd3015390801408083b90077f8801e44ff7400900bd2097000004808861b63c00a20800de7308838800c0805da9004620806c13e7c8003c4f38f000320806fd700d55c804e0dae10004c7942c8003811f828001e0f689c005e02d930001408a35b3000058802433b120001266bfb4002208001af1b31f8803208014a1001b0480e408012711a695483be08002950076b08024080015b080019901c1b90158d7f4c800240829f930001108060357af0000c08000f16f0178800a02a9fc024c0700bc00f0076a340138148434001a01b728002401d08000821e77dc0056080100f0133308052,
  0x100004f1be04080661728e4005a080207d1410c0806608424ed00027c801414851400122d90e8017a082ee2f00017c8034037b0c00c603444003901de86002b29a46dc001208004070c5148802c591ac0001e08046df006fd4802801f5e4004208044f9000c3080321300c400360800277035ba0800a08001071142dc805a0860391000048801826b728002c0a328fb0000108006026164011e0801613070cc88038081340500093880cc3f8ec0004608017e1007d34800e0daab80006080098fbf7c4c803c4ea4d4004c08002ab0800581006b9500440807aa1003ab4805a080594d00a6c08162081437b0026ec817e22a280022a04546c009608012970341008108080316d01853081f234033c00280347c4000c080035509f174801ebd6eb8003208013d50e393c80c60800a810070a880ee1260fc003e08018490146e08018080230b00d130800a077e44001a,
  0x5912c009002d6d4009a01b52800de05a024008a08011472a4218800208000fb0164e480960804801038b7880a0b1bce800621e999401661f27c8006208018ad016bc480242c828c004e062260001e0b0b04002802dbac00240800d0100177c80542f040c004e080032b09ba78805010f4c8005e1391f4004e1470f0001a080017f080048b00c7f50622080139d0290e880544ea7100038080ae9b000380800cbad4480072069914000608000e3021728803408083350010b0800c065988001a08005e701b81480460808851000d98800808030e50017088082021b7c000201bee0008e3b5a7c000c08000e30d3704808006d2d4005aafefe8004e08050710103c4801c08000492239ec806808005b3be7dac8024d9739c000608007c90c0c408012ac20bc000a739ab8008a03a41c00309d16f4002a,
  0x80095f1bd03880e4080283f0046e0815008002c5057480800c367338000e0f4e440010032c1c008c0800445080045d00c4550012080032901d450802a080374f01e0dc802a080adff001238801e08427d5000094803408043eb009d5c82ba080059f3bd7f0800c04cb880036080d96f00478480fc04f2a400b808022ed0007ec8086201658003ccceec00010080061100a4a0800e080144500214c809007868c00e40b557c003c080775f0027c4801e3a98280036c2d55c001208002f50a0858806008021a1007bc880280807a9b000378804208003d701461c801204abe000487c41f0001214781c01dca8f5ec007808006071330fc808e0809d270017e88048080017b08001f7058f69001a080aa1500029c806a0801acf1521308032080074f07b81483de4596700040080010d08002b301a731000c08b998000c0801b7f1cdac080480800a21014130804e0801aab1adda4803010000110800025686c1d009076a7240014,
  0x802ecd000ecc804208002e7046e88801213316c00043c5844018e01d560000408000951a07188012080166900528c802008027ef00672480d2033df0004c08036d1006b5880f26b65e4001e23ab0800580804639000528802c7fcc10004c02dd98003e08006d90b0ca48028243bc4012c08009ad033594823c0c2584001e4ef4a0009a08042910201cc8024080052900b6c4803c08a652b0000248042100006d0423d880d49d3c4000a6080a62500024c82dc027bdc01040391340004a2d0d400320802405000ba880127a2da4001e0800b1b00dbb880281d8368005692eaa4009608013af042340805a080049d00304c806006b3cc00361880e0016c0800bfb042bb8804808067850003d88024080010f614c70802c74df58002407ee50006c082fb6300029880c40801dd70104d0804e0f6e940096208cc8041a080015b00ca8c8066,
  0x1c0a70029c06291801b408005f30f16b0811408e2d75000078802a0809bc50096fc800802687c00520cbdc000f00810cd5001e60808a575d3c005014b34c0036115640001c0800239015438803201eb44000c339164001c0805ca700036c80260804bbb000b18809a03579c0030080017f07908c803808042c500194c8006c74fc8027c5663000192080487901acbc819881824c0082022038000c08019ab002d3080128ff82c004e1f3d10007464e668000a0860f400680207140054271034003c353d34002e0800527067e48809cb88ab00104033448009007abb800dc077a9000ea1a2ac40038970e0400162000003d7550080121b8de4005408084110001bc81a40803db5006bdc80620def08005e08018a7008e1482ae0800119029b3081fc0800a75003eb88032c6892c0024,
]

theorem S0 : RSFrame.seg 52065214000000 52065214997644 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100414104004101505001150005541504514144110144105455040100101104050514155040405050450100055500504004154511104055000514514505115544114101115110544555514114455504105545505114114054145504410504114554515555114554545555554555555411515554515545555155110514555115514515545515555115554555555555114505554454555554544514554554551114514555555515555554554555555514555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555515555555515555555555555555555555555555555555555555554555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065213991808 0x0 D0 7595 = true := by decide +kernel

theorem F : RSFrame.finOK 52065214000000 52065215000000 52065214997644 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100414104004101505001150005541504514144110144105455040100101104050514155040405050450100055500504004154511104055000514514505115544114101115110544555514114455504105545505114114054145504410504114554515555114554545555554555555411515554515545555155110514555115514515545515555115554555555555114505554454555554544514554554551114514555555515555554554555555514555555555555555555554555555555555555555555555555555555555555555555555555515555555555555555555515555555515555555555555555555555555555555555555555554555555555554515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065214 * 1000000 ≤ n → n < 52065215 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065214000000 52065213991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065214 <= b) (hhi : b < 52065215) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065214 52065215 RSData.cov b hb hlo hhi
