-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065121
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:20.016986+00:00
-- url     : https://prove2.me/submissions/9e22775d-9777-4ef7-9be3-beab3ab48605

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065121. Every even n in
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
  0x425ec007c0803469000e34801ac48ea8003a0801fd30068dc801a06d54000180492d00024080b311000188801008001c90da62880080bfc08000a08083d50105e4800c105bac006801db7c00046f0fb4007408028030ea634809c08014b10441dc801829fd5c00de080568f0005788012080aa4700443c87f8099222100001c808408077ef001b44804608007c906a4a080300800515003a808054080029302c0e8805a08008adcced3c80060214680056083ac4300043c802475c31c001601b708000c08001a51913a0809009c0c0005c08006a30701988004852300002c08016eb001808800405022000120330cc00183ed32400140bc06af0000048010080002f0800067553aad00020800d87031400801c0800419009b2880180805003006738801e796a4c009e0806d4f001a20800a081cc9d0000fc803e0800c7701dd108036019e440010085bfe100015c80123272a01634,
  0x4df70001ac004fc000a01bbb8001208005ab545814802008002693e110c802e6aace8001e04ec3c004ea0aa30003e4cd434005a0836163000320809408004c70d3788804a27c54400700800b290021b4804e03088800260423c40036080ec1b00083080362ce5a400d6241518017015ae28012a08050e30006e4800e0802c69000b98814205e1c4004a0800ce300b1708096160a5401b008003df02416c83540800e9519b6ac801c0800bdd01ba44807a026290002407ec080052080077300477c801208000e5023f408038086a0eb0000b0801e122b3c001e08001cd795278804c08000491836c0800c4567c80006081e461000dec801e08121f7000f60800c0710e800080e26880010d765f801aa04707c05460800db700499881a4080d74d0011d080e4080008321f2b8802015bb48009a08058ff0028d4804ed99e480002,
  0x808a6d0051e480262ecfc00070080060d02f5208102624c9c002a3d5a38003808011c30017a8800697b164002e08001750820508014dbf1780030079f58012c2f6db002aa080008b080015b043fbd02f00ebbc402e00804f91010224803e0800bb70163a0803c086ed13000118803a08003a10bc8bc800e395fc8003408077cf00c2708014049d48002808002519fe148805608019450145dc803458e084000205a560005808001af468870800c0d4268002c29abc0007008011ef0014a080303ba1800090cdb2a0005c0944d80022080c541000f84807208007455f62808048085930f0000308008087220000c086f59b000098802e083f16d00003c805c0cc70c0118053544003e4fbd7801000801acf00895881b20801b7300ff94802414a58c044459050c0082069090001a0802065000ae4806408016330044f48072080006d0407108060,
  0x514a400380803b5904099480280dc344009c03da34005a080201102d1b080500800d0f033e3080420295cc02140804fd9001e6c826c0243f40028022944003205772800166f37d400260480400012080076d0407cc80182e844c047ea137f000b00802597006e50801c08303df000798802a36decc002008006c50050a4801e2087c800424e6784004c465d44004e02a15000a8080006708002570f2d0100300800b5702772080860804465042a4c803007f36400a8080033d0b2d748042080a0b5004220806c25e628011a0806b95017ac481d208018b3042810814008d4285000050806c0827e17000088801e080538101811c8070080002f060b1c808c2bf0ac0012081413d00010080220326c4003c0800d2b06ffe48014115b2c027608009590ed83082aa0802141002bec803818293c0016080018d1104c08038080112d003b90800a037a1c0018,
  0x60d8d80062084021900006480363b1928003a0fbfc40062080011b1127908250027b70012807ba40000c080026503a3b880d208033a3003764801c082f0470003cc802c08000df0164bc804e0eb2f800120e32b40034286554009e2000f0002e0800097125fc48182080b663000230800a08001750ca74c8032081bc3b0011a8800c080115903faa0802ec00c54001a080264b02a3b081a257eafc000c08039cd002d9c8056092e9a50000288246c36f640094084d50900003c800e080033b0065788040571788001e01fc44001408052c900052c80040205ec00660800335009300807e08029a100a5b480620461c0021401add800186e72e8007e94ae44005a06ac980044080e279003bf080340803bb7022d58805a5380a4000e3252c8005405975000160800161066abc8026080146b000bd880520800e57046f8c80c00a12bc003c,
  0x801163117fec83600a59d4002e080001f08001610e9161006208035d50043dc8024080169f002e4c804c79c76400d208016e100331880b410a6d0000e080016708001c905029d0012080091d264c50807608abe4500003c803c08000a354d404802c8981840006080b60900bab8803a08254bf00072c806608001a31bcc18800c08026c30178b080264dd80c003a35a870002008108eb0007d08058080015d08003a904b421038604c43c00400800827243354801a081979b0000a08046bcea1c002a080089f09030080140943d800460801f9712a91480121cc66804380800f7f00115881340d0c300036080074507063c804c49b06c0006547140000608032e9013524800822e004001008249d30000fc802c052c7c00660800e0903f7a0800c80b6d800a00802da90010c88008080006708001192bf4090022287d0c0038214184003008021c70006d4831c22cb9c001e0800083021ab08060021390000c,
  0x80823f0016d8801c080007f0b42d080d46bb5b8026e0640d4001e0444f0001449df48002e080146f03e274804e08000ef017f1080720cd2cc0006080013900cc0080aa278a2c0096062f80017808003f5080049300b3d1014608a28c0030080500300089c800a0800d1f027cf08038080161501436080220b670c002c08018fd05455c80a60801ad700bbc8823c18e840001606f2f4001e08014b7006d68803e2286a4001e08001250d92a0801808002d70552508118080016f1ce3c080d808005d1018ed082e2080d21f00096c812054aca4004a145798001e080395b000764803a08011ab000dc8806008779b7000108801a1592fc001c080085d001f8c8092024fe8000c0826047000460803408009a30047288020080059900d4d8804c081752b001c20806e08006fd047d4c80220808351000d808008401710001e15976400060a3768002aabe3d400a20800283006cb0808a,
  0x97290000206911c007806d25c0012087868002408051e3000590801801a2000006caf9b40010ac46f4001a0807d8d00f460811802d2d0017c0890f801480804223036a08841608051110009a48046092ecf3000030800e080121d020444800c080009708000a730ce7500300810c19000a348040080031300579c80260800c830054b080402f7f30000808004a900694080480800f29008810809a0aaafc001405890c0070080089f00821480320800053080022d18911140c0595850000a08060730003cc801a0d2868001e0800a67011a8c80a03447240462080008b080021d104a7900180800517005cb881d4be989001ec3cac98008616949c00be080010701131080380813ba90003e08018189af00018080065b315700800c04e488001c0802c57045930801227db0c00209833ec00c61de0c0000a08017d50729fc800e03e6f0007e08004bd489b448246,
  0x6d800042e0212ec001c08009ef15558c80d21349b8008c04fc10000a080119b01b6b4803c080013701c38c800c01b5dc00120a2e28004e08002a108004cd00c9cd0012a2fb28000e080559702e78c800608045d902890080460bb5fc0024080022308002830070a5001a08001af00c5a8801c0801aab0a41c0801e2272ec000208001251c0e80808203f69c001e088a40002a080a475005f3480da5491d80022cf0ccc002408006ad0026ac805a01afb8000c2521e0001208099cb0001a4802631dab00018080068520df40806c02c4e800780803b7b004e988166080759d000f2480a208011d700304880fe4f4b3c00360800f251ba40080162f99dc00180801ec7004f8c80900c3354000c01cf5c003602e20001500800d0f17cfa0840e02154c004806d25400180a0611d00000c8026081a8850004b88076080f925005fdc8044080b48b006454809a,
  0x80005308002590ae1e100900812739000840801a08000b50729148048080154326c5b4803c24e884002253b2c00042035124003208008bd00656880160800a490bdb7c810a0365f8009c51dde00184743b98003203158c00060801a210012588028126bb800500bcab8001808b0a800700800167248238802408000d308001c11609e100c00d8de000380813d470000d0800aaf1ea406ae284f40001a080576100f5a48018081c0c9000184809a4e7d8800248c6520002029e820000a9924240020205234002e7c0950005408553f30001f880a80801faf0016f8801402b93000340fde7801be081be3500197c800cabb5e4003c080973900472c800c037094002a37c4f0001008003a917c91080200800e590017b080be0800035156aa4805633ed580064080009708002bd02c52100e6080090500c7cc80fc08025e1010ff482dc14c03c0052,
  0x6f1f0000a041ae4001408098bf00914c80100ee4c40006033018002c0801855001030804212c1cc001e412a30007071cd30003808001190352c0800c128ba8003003ef68005e1cf1f401be10c3f00280058d1000f208009250353a480963e91800250080ba610019e0804802f91000c60802113000ad4810a8c07700006077e3c010e0302d80046081ccd500080480420800d2111f5f8803608106eb00093c80260820665001340804802911000900ce21000220800233063e1c80200800f170047fc806a080c27d0026e8803c080100f008340806e54aaec0012a21b40007c622098032c08004073f9b50829e08003fb26a68482d8075c1c00520d19a0000e07256c001e0800fd31af5788004080078d143a008012080775d005f64800e080be6f003dc0801c037638009808086d7000f38801c0800a7f021d208060,
  0x83327d00008880cc080003b08000a70c7c01005208054130293648018080023b11dd1480600802bbd00b6348144088051f000054800c0819b7d002454800e0810ba900049080100800b5d079d10808c08000f105cc388066149794001c080187d206c648080049a2c00a60800fef009408832408026530064208176081412b00149c812c084c40b0000a48024080452b00064c800405030400302d43440032080102501b1e880dc080087100b31080540813ea10000d880960804db300642c806e0363200210080247d0052008082046524001221f9a800140800647437a108018082bca90000808076087a84500002480064ad1c8001e080bbdb009ad48006630cc0002c4a9758001eb6b60c0168297cbc00820bde2803ea2c624403c208024df0aa480804c0800a1f0231a8804a0ceb04003499945c0054aad9b4007408018c701a29c802e029400003603d34400a4080075703904c801e,
  0x49ebc0005408001f300c86880603149f8000a6bac24006e08004192c0e4880221f778400421112a000620801ec70007fc80360801f7b1555d0817a02473400900800427097dcc818c080014b11329483d8082f22100043c83d83ecc0c009008009a901510c800a0800a9910641080200801b830038b0801003b970000c0800b7b0031688080080006508000ad1c3b59000a04f8e40096080d95100499880540800d2b006e70800e4d516c00107d3c1c000e080128f00f998805432c4d0000a4c9a4c006c080026900605480360800449036f7880060ad37c00182e71e400ae0804541000420806e020b04000436245401e6081ad07000b70805c0804c8d003fe88442083072700029481940807aed002eb4805a08003ad08006ad0090c9000a080059f01412480260a227800240813b3d001370808208704410000cc803e1800005080009dd90f31001e8e033c0016080652f000b8880200423f80018,
  0x8039fb00093080e63ba7e400b21850a000261398a40064080003d05c2ec80260806cb30091c08034024018008608032d103e80482ce08000c7034c50810a080021d41174c800a080002b080060708d8b90054080001f089520804208000e3cce94c80e00800551214cb4800a634c68031808032b70198d880f8080187d174598801004abf800240315000014080015118e678811808007610fe2988032089ebc300005c800661230800640802f2906207080501166b000220803029002bbc80260338c000940f9ee800c0080188f0156d880026c15ac005408003051aaf4c805208004eb23cb98801eba318c008c24c28c002a07fe20006c08000e90295b880f4b8fc2006e408005e704591881320807ef700132c8014080c76700580480180953b40004023e4400a80800167080051101ae8d000e080dfab00648880a8021f08001e1db45400280800b155045dc800608006ad0036008020,
  0x8026ad003e88800e08bd24002e02bb300024036dc8001208187ab0000fc801409eb3c007e098920005208039b300111c800c0e76fc00025154e000420800eb900238c803c080b3030006f480a80806ae1006fbc80ea0800119390a00803419708800240a4f10000e8ca13c006a080049d1762e0801e0800af323db4c803620ce68004a0801d2102b6fc80700ac9a400aa08021af08089080220804273033e94803201fbe80006b37a7c001608004a9720ed0806c0800fd3061d28820c08003a100616083e8885ed0002408019a9000ac8805c080bd9b006eb080a8153100001807f370002e080156b002c4c805408006fb24f03c808a0800095203bf88140036ed8000a08003d11c23e48060055aac0018080312700b57481dc08009a300ac0c801846ddc40012034d78003c06b8f000340c27480042080e045005e5c808601a9a80034,
  0x93bb000be4b7a7c00986fa7fc0012529ca00024179318004c080003bbbff8080140800265006b088054263f30001201eddc00120357280052655e0c001a080386f00ea708018080023b2944a080480809949002450800ad8e57400f8057cac008236d038007e8ea0340050525ff4003c01b96401bc1feae4004605a63000b62dff4401c8081fb7f00008c82587246c4001c8760b400680cc40cf00000480a2080f2ed00227880220800ec301b14480180800a1302d42c80062a63d80036080157f09f354811608350510000a081cc080004324844880a80801f4b056418801a08008690451cc80280e18f4003c080016f079e0c80422d4b7800c60800fe9009234808c0800e350020a4801e08014b1005978804201d4a4005e186e2800200f0938000a080d15d007bfc804e08003a100cd68823c08945d10000508364,
  0x801a7b00438c80023ac1e0001c08010f32733d880cc080457f00e8b0806e244e1400240ce864001e0369b000180843547000040804c3c31c8010411bae000ac08050ef01dbc880023ff5b400126000e0001808002a1394930802e080035f0b6a6c80300800fd9016cd4803e08047350011f883ea0534c4022e0867003000028800414c100003c029538003602ffac0158021cac01d208017ff0015a8805601f7a400b201b22800060236dc002408032b30018e4804e0801f750241c8800822d558004612ae6c002c0364240012144130002808003f10800727005ca1004408000c1080037302b409000a02a77400320bf0e00058adf1f000322ae5b400160800239080037701ad610030080035b15a5c0802c08001bb01070880880800923a8f0a881ce0801ce1012b4c806c06dcbc04b608001674e84488060057cd8003009f5e590000188014,
  0x108d3800560844f7100008c80041e3114002608000f10800191011e59002e0800bdd0022bc80b40c893400020800061096500804e080025700d2a48064080558500285c800e08017630137808292080007f0e4f8480440234bc00461c43b800200d086800040801327030f0080b008002cf0da7a080845386880006084a2c900004c808e080061700f2d0803c0800dcd0027d8834a4dd82c00423a466000340390a800b61a0fbc008208000a7015e58812e080ee090008ec8018bb2bd4002808004cd106cbc800208023e3027218804609702c0050082d4bb0002e4807c08052eb0002f4804a0805441009430801015e9d000a403a0b801ba08005e70466a4802a0800b1b04a1c08032037a2c00160800013152a908024080134f02bdb884a6080685d011b34801608005d10721b080140800301009368806626bf9400a0060e1c003614907000540801a5119b048801e01ce240024,
  0x80077987082880a204aed4006e053ae801c008006f71c0788800c0818abb0001e0808a17d0e401bcaa35a40012080201d14127080260f32ec0034089b2af0000b48026d680b000180803701002cc080160800a6700894c801a0801bc500faa080d20802b6d014b54811250de8800860800665082544800a3504d8002a080976f0006cc804a217ed0001c080006108003a1053b09005a08345c500045c8014acf2bc004e064d200430134880015c08021e5060d38800e07be5400ea9b21d800061835a40018046814006a2df4c8000608523f700021c80500800eed00afdc803a0800ad9118ff88164369d600004206bc800140805da30003d08048080ddcb0006e08028ca82d0000c998f5800020800a6301f30c800a08385490000608008899e70029e0ac02c01160808189010f1880820843b3100003c804e080073700cac8804a69e80c0016,
  0x80143b007614810a0c5b180004080091d209e808066080122b009dd4802c0816a3300278c8042080669b0008088006037514000a080017b01b4688050081f2fb0004d880700803f370289f8801e02849400c6080002f15a950808c0581d8001c08001af3376e0801804cd700006080510701f8e48048080136704f1dc80ae02e84800080806b5700045880f60c04f5300000482080805297007a64802a0800047080013328bf190264080035b0fb37080d80232e0007e082d62f0006fc8012024f00003e129e9c00060804c6701f978803008028bb01e83880420804f7b00608c802808006a35fc0348056080025f013fd880540239f000460804c79006aec80d2080016708001c1011dc1014aa0dea400e60ed7a0008278b85c000e01a6c000240800d87001ee8804c0809ef50001e080080811bc900089080720804723001c9c801c188544005002c114001846c3fc01b6024c8803c00286780010,
  0x875e2f00004480100b7dec001a08ac68001e08035650004ac804c08a350b00003c80a8353fc4000c0800abd07a2ec803208000893ab628804e0c105d30000048244200b1400060800301044fb8802607873c007611dff000800801159007e7080c008000bf050e1080d608011d73e8a348440082fe5b00013c806a83e65000f608001a300bd0c80720800239187c80802c1100c8001e08672350000f48016080157f0647408060080001f5c2b008080080074501160080240a8998004208018ad0014b480345b536c008409633c004e080179f003378807e03ab3c003e080026b4d14d080464bfc6c004e08016090110e8800c080031d012ed0817608714d9000044810208001f7007280804602f3f40008080803f00026c802812eea40062133e1000c008000591303308012080074b001eac801008003fd0800a1300393d0006080044f003c008170135760046208006410583f4814e0800277011ac08012,
  0x8001fd08002b30251610042c98c3c000a0800ddb263b388038084fdd7000208805802d678000e08023ad00e834803a080b49d000168804442e27000342db65800500807d75000cf88058c07cf8002c02ca40003a5572740002080094f4d29b8801e08405a7000124804e080025700a37080a2082d39b00020c815a08000351031588038047908000434bd8000243395b8019a08140e90019948118064a34001408002f500a0cc803a3b287800140805d0001e0372ec002e04fc3800aa41077400b808004d500303c8020095dac0006080038f006838804eaa8594000c7a4d9c00960b6e18008249a82c0050080004708000590cec5d007c27329402c4258f6c000c08038b702a00c80fe03469002e608002d7027ccc81fe08001a50d82e88012081f1bf00039c80140904dc00060804d6500de508078087fd35000040800609b80c0084,
  0x3d3140001a08017e9056194801e866870003a47676c003606669000960800fef06783c808c04b9f4001e080004708000ad05a89100f0bd4e70005208b1967000054801a15f8d800a2086174d000034809608029bf0071c880b20800083022074802c0801e9503978480721e3e18002a39eaa4040008005db009f6c802608010fd028c88804808007cf0107c881981436c8021c05ae30005a0a8e84004cd7214c00180a2d5ed00000c80780800a3158d0c480483a8984001a080262703b560802808000ef080045d02eef100140800db700c058801808014bd0cd2c88022080d5fb000eac803803fca4000a1bc0f0007e080001f1bf51c805408003d70b21f4806c0809e5100a7648014080f1930001848136080c8390020a08014076a38012a09c9b4029c080003505d254825c156d4401b60807a2700223880325feed400120800c0b08bd0080540802773000d8880349b0f100068,
  0x81c0d5000adc8052237408000604fc4400fc10da9c001e080083f00c2888002260ecc003008009f5051914801203dd800022740cdc0044080049d006bbc800a0385e0008436b598002a0800b934296fc80189e0544006044ecd400323574d0006abc325c004e06f780000e01aa440070080114508e794810405d434045487dcd4006c14cc4c00ae083f983000420812203935c001c1dba3400140356a400520ebc38002c08050b700980080181f22900046080337f00762c80420801bbf01dac0803c08000a3655d2880020809e3b0035d4804808c3341000044803c1590ac00300800985001edc8034080061f09ccb481c808004fd018a5c8042048d2000600800527430260850a0cad6400480800a21b8f53c801a0363e800047098c000384ffc700018180320004e1f453c0022,
  0x9eaff900001080120805975000764806a08011a1001308807a08033fd0102d480b80e66dc000613cc98008a081d34b00009c80d2080023b146eb080cc1c6ea8006c08001a5bafea0827e03033404783fc84c0006080522700de48800cc03c300014080051703b6c8803c099c500040187a100026d00934002a02f390009ad13784003c088044001a1b01f000788657c00094021618004408006f1005b9080460f7ecc007a75dc9000fc08009eb00294880d608030fb04217481dc03da4400940cc0e40026b219c000700800a75001f20802a0800fd91f52f4804e0800107032f1080200b3b7000103288900008080018d08002a1022901002e08004c12a25a4804229c8e0002601bc14006a0802419059d008194367be805043e0b30010e08354c00828831d000080801f850366a0804808f104b0000108012,
  0x74268c003c0800269021eac805c080f499004604800a0800cb3001b188032080172300af54801e080254b002ba880460800a617f27748042228828003001b7f8038023b07800100801337330978804ac7417c004e112f180034081400900015080267671bc004e057d2800c0080015b0622d8806625aeac002211446800180800527102a38808c091ef0100001083c6080436900106480240805e690025848010080109d251c64803c081fd3f00021c8020080629f00900480dcda295c005a080011b032a48c0020800a6f098f0c800a08052e50003008024a19988002608024a100595c8052080004f02d078841c17a5b0002e0331d400e624639800040816f6f0002a0801a06fab4000428d1b4001e02bab80006103e24004a10dfa800d80e0c98000424b4f000780800a1f009ea080561cd4ec00160803871001d8880020801d7d005024802a,
  0x3a5914001815ca4c003424c354004e08035d5001ec08032082f1eb0003f480160800047063e708036080392505d774800e0bdde80064080458f047e20802408002ef080035900da29001206c09c001e0800107064c9880080a1c98000c042190001c032898007a41eb9400963856b800304715f8003a8dfa5c00360ffe28001e0800d8700ae0c80960800061515970802602a74c0022080006505f100803658815c02ea08006f705e1c08010080033d00ea6080c80802ce3049ed082289e1d400060080076104fa0082d408082f10003d881dc0a7560002a08001df04147480640801b3100e5ec802a2acf90003034f1700008c8194000160801d9500099c80123f0c3000380800943016a00801c080276d00be38800812fea8000c0802d890015a0803a02d474000208005e70345c880520805c0500a29c80b0080032b0495d4820807533c000c,
  0x80008b20c304803254ded0002a080042d00dffc802208d2c5b000048808a0c9bac0008080472f01435c807c511a0400d208001fd3e860880180816c2d0020e88002026624001276e500007024bee000c60a8c42d00000c8032383db000ac14c8c804683aab68005c0801ce1049bb083a0da3f70005c01b9b8002808bf38004808004eb05fa18801e0800199b6469c80200800e2703b92c8012583fd8000c08000df0d61c080240801da5146888800a0800d55474dd480320a2d00004808065c50071f0801219b46400340248f4004e080010d17a8b880080826029000268801e0800fd1003d6480ac0801a03048e04800e085de23000068804c114f90005c080029508007b5007bb90046028d040030080244d015e64804a05d1a80040080017f3cd2488084081005d0000f08008080031d6f21e0813c0802cff020dd8809201a75c011803b48406f82535340078,
  0x80007102aae880a808005c9002968807008173750003188012081002d00021c800c10f3bc008c01c544006c080026b027f4c808a0802b6d010b9885ec0800a8105f400821008009a304e3608032994c7c001c30c3fc0012299160002a08006d30dce248026097a8000280800fad3a63b08002139fac0004080159b1a2a64804e19b558000608009fd003b04805610471000040809199009a08802c0801e8903f710807809208000d20802c3500397c806a0482b800240dadc0005608011470b42448016080018d08005510177d900300801979000ca8804401f100003c0800301008168804209d03c01080802e8500092c812c080ec6f00029c805406c4f400780815e39000b5c865e082fa83000288803202636c00280903bbf000024802408026650017c480c0a9fd94003e08005d5c556108024a2534800060808a410097ac805e08012fd0363c080540807e2f0006a88024080bc23000b70801e,
  0x80062301647c802aca09c801f40800c5f9c57e0800c0211b800100825efb000078802c080098942d6308036b4410c0028122f94007208018f5000c908024080363b0176288074080090731b5c080ae24a46c014408057070004cc82c807f524006e94fcd0007608d954002408082df0012b4800c080044908006070037150002cf892000a89fddf0006c08005170ebdc8802e0a155c001819212c004a049ec8004c13bcc00060080e753004f8080180815145000bd0805008055d900af30802296d8fc000c080010704203c80a80800ec307679480388ab7c404260412a8008e131a0c00bc1597e400820802e2d002fd08048080094f02fe208048077d90000e0801541020dc4802e5c11f8001401d9b000060802bf300067c80160800b9b05a678803c08020a11077c080660caaac0036080221b06e328804a080011905509c804607e6780050,
  0x1000047757a94807e34c2600002080060d030c64808e4f6bc0050a080028d05466c8246080cfd100246080240800281009b28803c46ef6000080803173000530802808003fd01ff80800208000a304b9c480840e362c00120810079004c9080c008006a1041d508006086b20900013c801606fb580014080073700235080360805b4b0009f4800a344f10002601e20c004c02685c001a08086410001d880be080263f000f9c814008017e1001274800a080035f08009d90042d9003208005c900c20c8006c485d800ae08009ef01026480c61049f004a408005a707b5988028080065340648880e4081e7af0005108060c85bf00122080e81b00163480180800167458944808e1494c00012564444000e0803e330125808046098356300000c8012080f5d10022b0808c82e8a8003408008ef022e90801e0802d650013148008b0a3ec005208000590a4ca080060287dc000e081012f0003c880e443d5f0000a,
  0x81a09900015080661da27c0048080164f04f0d48074080321d002c8c8106a3ee40000c1715e800b41bc84002f4085c1cb00004881da108e64006c1800005ccb15480b62c932000104b84c0010a0800a995c2fcc8064080a6c100c87c80260801a7b0010888024080032903073080400800059254df080088d19400004085770d000048805a10f77c0086080348107e8a8802e080023900752480aa01c418001c5304f0002008000df08002e703f531002e130b3c00b60805671002678810208080c90051a483ac080037308005c9006055012e0f8230022e080284902fbac81fc1309a4003808013c3002824801c0800e57003384801403818c00063cc5e0009a119ab4000c08018d7007a04800e0824bc90000f880d20800a5712b054800a080079f009f008042080189d1bb39480120801d7101738880300800511ad4cd8801e0800277017e44804a08012fd007ac880ae08001f7041b9c805a080022d08007d3008f09005e,
  0x46467800cc08013eb024ee080aebea11c00ac08000a7934d4c84287f8c7400eaa1ff7800040800071112080809e080021d0e333c80a208194e3000100806c0800133010bf88058c682c800a408000c508002ef037cf10132062024006608003fb009b00800a0846fc005c08009550868dc804206d730007c26a8e8001e5f95140002080310909fd48802801f7b8009026d70800060803b9f043dac803c08037c900051c80b4c148ec00440800617231aac801208001eb24941080e8140e200008034990008e08131a10001ec80a80802bbd0565a480bc2e878403c41735d40134080c55f000154819e40658000b4081c2c70014a8822e09350c100001c801208052b100660880280800239010068800e0800dff001ad48010080003d0e75f4805405e884004e080013313afb8801208b57ab0000b48002080277f0acf60804808001910452f0c0041f26780002080092583de5c803a,
  0x805213005d84802a243198006e08001eb029fd4802e0801279022620803808000b30186d080180ea580006008077d5000ac0801e3e8714008a0801d7b18f8b080060fc694008e020aa80002081418300073480341a2cbc001a845918000c0a025cd000010802a0804e790004f4807e08001b709ed408030080b91b0015a08006085b65700004482440800c07009bf4808610000611b1c4080400a38c0000287ce8c0028094adc0032081564d002608804608011050017c480060555f00026080483100f20c805a04b8b0051008001151909d0808a0b22ec011e08024af00090080360801273000da4800816aa94000402ceec007e080003b0800047137b8100b60918e5300001c80825f23b0000808003dfc9590080ae3aeee40022080a7d1002be08150081663f0000c0805408010a51112b8800608030a9001524801a080081546cc8880580800dff082188800c08386a70000f080320870f870000dc805a,
  0x80121f016308805a08038e30292a480d808031210113dc802a0e271000023308bc00284e6a8c0060430a1c000e24de40001c080204d001ea880300806ac10008e880180845d2d0003a88062080078b01117c803008011e725b034803a08001df08002c502b321004a08004a90073ac808e83e2900068080607902236080de72b8fc00b40800119080011b0fdebd008406dd74001cbd7464005ad127e8008038e1f8037008019ed0014b880060c963c0044097fdc00b4080c99700032c818408000350800713066b350032129d00001c9acdb800240800815b8ea80800808019fd012ef080fc0b07aa10000088024080003d0800067364d910052066384004408002930d7744804e0809931007a7880480800d8577c5b8801c08006df002e20807e0542340018080150500171c803c3a6bfc006e080c31700022080880815b5700165081d4abdab8022e0802831054f9c80c604488003cc0e3148001e,
  0x804561001014800608000bf068c40805a0802c8100783c804e08007bb00dcb0800608006b904c3d4805a08030fb0007b0801e0ac05c00322a8ab00028080103d26acc08030080021d00eb2080240811e5d001a2880a2080002508000c523706d00860800755021f28801208000fb011e4c807008003d103e6c480566bf6980226080bdb300a974819e1c6f5001e6080465d0004ec836e081c4dd000158800412cba00020080222101282080b21a87dc00060802273058230803208003fb00ef6c80180800ae58baad480300800281008b24801e41c0800054081b4a500150880100800cc7001248802006891800460813e0100054c8050b07254004c08028bb0013bc8036830ef800321f3dcc001e0800095080024b01e24902b868c63801ba0855fc008c0803e810072ec809408004d50105fc815e02cd88036a54b70c000808013bb01de0c80160800a21005478800208000950c54ac800405bdf4003e2104300004,
  0x19522800da081b5c300008c83ac0803bc3001734821008021f109bafc80480487ec00540869ad90000fc801e08001b7009018800e02aaac000c184a840028080134527ae84800c2b641c0026100040000a08002512c0fc4801808264a900014480441a46bc00420800827002a10802a4ef46c002a08007511681d8803c08014450089b0802a15fe44001c080028db66a3c80020837c4b00044080244782b8009008001610bce188078080d28b004388809c0800445008b1080ca080554f0340a4808a080676f008fe8815205e78400a20800e9b00ad208270caaa40017a080a4cb00269c826a0801741008548806c080246b006a60801045d980008a02249400120804b430136c8804890fa08005620207c000a45ead8000e04a5b400520800ac1001ed880ae4618a4003205b26800100802ccf0113e8806008123df0016f88018080065350ba5880967312440078,
  0x5ac01c01a8080022d025d4c80e60398e004cc7a7f48001408046df0009e08034080127300c0488018080002508001c909d7b9003c070a100006080a987007bcc8026082beb9000098800c08511550000e0809c6f92a8001c08007e1057450800208041f9039724803408025d9007bb480062880d8000608008cb0260f4800608000b30c08a080081f3bd0001e855374001e080085f17661880786d8c9800e23917c400061b78a800800808759001348800c08000fb00fc8082620805c2f0016bc82a608007ed35d8d080b411f4a800b601b10c001e0801867259ea0801c0514f800420800dbd0cce4c807e0372a800441c5ee00016080326b000fb480200812b570003dc803c0800f4700affc801c03186c00200803b2d00e5e4801e07bd28004608023e30009e480240806da5008634806e242d980024080e0f3000650806c0a01da500000881a40841c810003d080f649421c005e,
  0x26b4c001e08331a500011880660c37ac001eb573f0000a0a580c500000c8008080015b01c4e480160a1640003008001af0184208068081b20f001fd0803608083ed002584800608002e3036b68805e8c19e4001a04b748001c081e19900015080260f975400160d70e800060801675003fb4804a081afe900018882ce08997c002c08000f1080016709a155001213f3400010084f78d000060804a080819b0035e48088a70d0c01b89ef8c4026e080e2bb00735081d608008ad05218480a008260330000b4800e080be2100a558801808127f700035880245d545000040800a7b005478807e09fc51f00000c80b40442ec00320874a00004080026b598f688068679f88009408000130800089c09ea10068084c3390000d080120840ea300039480a22c4f88002408039290280a08070081a97500018080a2093036d00000c8018173cf400369f366000020c154400540814f15000b8c82dc,
  0x8005770101a0800c0800595021d08800808136f9002e88811808bfc3500001880060a515c002a1109b8000e080944f00041c805808010af0016a4800c46c4ac00bc01fbf400281c8b6400620800b238428a8803a080026502325c81aa08017e100d7d080740800fa30039f88082bb326c070a080025706e8d0800c08002230a3c488004080263f09d7d0809008034af0332d0801449c0a80006131bc4000c2671f40048080011901b884808e080660101a0e8804a09f15400040801cf3016c8c801496e00c0006080094f0624b880040806899008d60804e080003d085df4801e032d48001287be5c003808004cd006c44809a080ca9d0033c0800e43630c00a8080c8110001548016042a9800e608003fb05e994801608b29c3000030803c06b02805dc0801d3f001b008108081d773000150816808b7aa300006081100c7600003c0801327004a3880180722a8003a0a6168b00000c8008,
  0x223434000c0853de900003c80840801597000a5c80300829bff000a14800c080004977151c80120807d77002490801e48fb3405900800ae500a4e4804208000f103179080220edeac002c3f9c44000c080023b758e4c80940801525001d7c800608002ef080042700ffa900360a113c000e08003dfa38e20800a0800043080033b04c61500781ab794005a0800755077b08803205f51c000c081f4ad0006bc80d2080631d001898816e080029300dcdc807613a7000048080317f068970800e08170ef0020ec800a080074f02dcc0801408450cb0000b8800aadb44c001e08000df033b88808c0800af100aa30803a06b0c400aa080cfcd002548811408003773c734085ca44c1a4003003115c00422e9598001e082257700034c8010080134f01845c801e0951f00050669a90000c0891ab7000038800a1300a4000618bd18004814bba800780808047000708803c08003b301a22080900803d6f0195c08030,
  0x801ec50035e880680801ebb0008688012080020b09895c800c7409740090080033d08003fd014f5d00782d10b400060801a110034a080246dd5a8001e0804283005f148016b77c50001208013f3256f5c802c080f86f000464804e0803ed700c628800a080201d01ebc4800c08006d3020964806871d85c00520802db3006f18800202764400120800b2d01261080480814a2b002740806620503c001008012fd002b5c804852fadc00082a72f4011a0800283009800806c091d6eb0000288046080051b004ac4800807a434005490dd2405a004297c0192080017b08002d702e28100180801f490294b08016023eec000e35e43800600808563002788800a087966d00003c80840a25ac00080803df3000e24801608000bf02301080060800f1700672c801a080f74f002a50800a01fd1c000e0800df30cc28080a6080f281001a3480cc080095f001d1c800608008590271b0804202673c00260802405000a40800a,
  0x39548001041a348004408029bf0017f08010080723b0030908014b97da80024080271900302080360805381000bd4819e073d3803ea082a96b0002bc800c08003350060ac8052080a29b00946880300f57780062728f6c01861975a8018608019c717dc5c80220cd0380036083c6fb0002ac800c08000830563c480660801d87026da88002141a640028080c401005d9c8026629728001e0c13fc000a080c03b000c188006081b6eb0001ec801408144670014cc80180804111002504801c08045f5000b0480b6080c7730049a0806a080022d136b6c80660800c4114be00801e0801da700099c8036080245f002b68803008cf499000018803280c374007601a9280020083648b0002d8803c19d090023801f680044422bb2801b00ae37801029ffa2c001a2b562000360800259080037300a54d0006d51a180024087bdeb00002080120811ef30001ac80100877b7f00006c802a,
  0x8008230080608034080002bad1d68803601983c00e00f7c3400460800821005b8080d20800259008fdc8006030bd0003c08003c7113aa8800272052400b2080085d0024f082d208072d70018ec83a0080074b6b47748002b1096800286ddaa80014080008308000b3170e31402a08003c702b4548028288aec0020d7a034005a1eca28001e19af5400240800c61128464800408019ab00872480240859ccf00021c8002a391e0000a083e7e9000204801e08006d3004c50801e080005309d794808a708780001e038e140036081a5f7000138801e0801bbf000c3c801263c648002095285800a02bed9801a40d9dd002483919a00136583e54001a06418002ce03549c000c02093400f808036590288ec80e20292f800a20a89e400140800935012d7c80280803a2b0356c4804a083ee800542999200022080206512dc148002,
  0x8069b3000c3c802416e174002c080863f0007c4800a080137b022230815e08039bf00466c834c081c1b70015fc801a59637800a207eff400a208127a9001340800a08009f502424c80060be3e0001a080626500a544801208000a30180f880dc220c50001408036af000538803cd35f7000480955e07000020809405803800420a0830f00000c807a08001af0bf540803008441df0001a0807008046f9000f00800e089cb4002849413c000808042e3000b848034149db4006e036640002408096350001b8806610b824003a081fe1d0007f8805a0822ab7000564837203546002dc555888026c05651000300337f000060801499002d448016080103d062868800237ccac004e0808b910001b880180d0a38008208001b101f08c80360863d090000d8800c0800e9520f3a080c25af98c000408000830280ec8002080037705d2f0808a041f6c00a608025f9000d508008,
  0x21122c0012080d4e1004468801808002cf0b1098801c08000430800101110c1101700346d000060800761195fd4801e17fee800b408005990b2ee0801c047ad800200800bcb020248802ea0c2240008080050b004f1c80b404300c009a082e5e90000608218033df000a0805770013a0800dff003cbc807808109d50000f48154393aa4023a0839f6100063080c031941000320800c9500d49c801e080396b009b908058b45d60001208005992f727c805008019b5000f8c800c04ff94003a08000e35f4510800205b51400d825adf40082083143b0000a8805608009250c0fec801013815c00fe0801bc5075dd083c61cda0401ce080472f00149880520800af104b894802416290c004a08229330000888060080017f06b8788046080de590025bc800e0605c0007629b344002a06c6000030080134f008ee080300aa6400014080089f3613e880be08000ad08001c11be7fd024c,
  0x80074b0048548008b010040006904e6800ae3ce1f4006a9f3438007e7558740006213cc00002080081500595c800c06e4340058080924100057c8008080480101282c804ec688580142064e9c00d20299a002f6094294021c202d24001808000650235fc802a0800b110030088166080051b03fa44804402af440004092ce9900002480249ebfec002a080114735b0808044080007108002b30d3019002803955800127c917c00680340dc00d80802f0500377c817e09c97801c4080083f011780801608002ab08002dd0058ed0042083118d0000f08066080025702b7f480020801505010100809409e33910000188020905468001c080025f482820802a08115a900266480120803df3002a78804e080004917d05481a4083226d00074483780ceb1400240810e490002648014a907bc004e080020900e43880520847bc300006c8068088050f00009480044b60fc0008,
  0xac9ec0134080a8b50002cc803c03aab4002408006551065a480220801fbb08e158802408000e5af1370802a08003730800425006c85000e08001852419608018080e77f000bf080ea4f3a1401f208016bd004bc880220800419059f04806010ece401da0801085001ec0801a1d787400120801c2b01ad6880062daa84002e08000135b6800802a09a3a4d00000c810e08001cd08002d7058831009c0800e592cdc4882a808025810b1d18813603e6040036080045d00aef0800802bca0001808007570c8ad0801c022698003c083c0170000c08008055eb00048080095900dd60803008002c508006a300bcc100460803bff02f2ec800c0800e95009f3c834a75b858003004d708002a080006b0800425023c15004c08433c000c18048c0128027ebc029e080023908003730295f9004203c9cc003c0887f401e608104ad000a50803e087a1cd0000d48064080e9b9005acc80501852dc0078080a06100e4bc800a08004cf002e38802a,
  0x9f58804be0831cdf00059c802205aa38000204748c006c081c96d000914817217908800c2089d7c004c08007270062dc808c0c3824000408100fd0002f480c60b103000120ba714000e10c550004608013d90a470c804402123c003408306cd0000548020019fe40006080bbf900ad48806408000a30302a08032086e1010001cc800408dd67500002480743b36d4000c0d54f40012124a30000a40b12c0084111c0c018e0813c69000398857a080485502b374803c0803e110080c4803c01d1cc00200800a93004a8c81140812083000884800c09719c700002c80060807e9d002f48800a0804d8100179480ce0801a4d0bd0b8801c0800517021d80801208213790008ac800e08009eb00f7c0800608024c5008ffc80823990900020279b90004c020dd8005c082b4e3000aa08004173cb8008c08001df71de80804c6bf238001264e1ec0420,
  0x2001c0080080332f001e4c804210000e3029b708018090d4370000208042b6191400400a44f1b00000c809208041e704fac8801802147800160801297039d8c8054080189b0033e4800e0819c8003c080017b764560805e08009e3023c4c805008001910be454801e1083b800280928d530000188008080005302b9a8807611415c00320aa850d000008801e08008f9015b7480660ceef003aeb08a5403cc152794002e0800377010a40802601c634000408027e3001f1480980800b51421a9c80100823b85000474807808004c101a7fc8020080974900021480420493e80064080510b0029a080480810d89003b10804408003e5226b8880820930e65000024801805e914000c080175d000da4800e8346a0000408002ef8c53c88012080094f034ddc80181000013994cbc806e080089b0081988010080014b31972880900801d63021918803008206800740800241c1a360800a08043f10456848146080097129954080c4,
  0x8002d73695f48152080336b001f9080940ed0d800140801835002c008016080015b069dd4802c08149a500147480b40809f6d003224806a0800fd9002940812039ff00000202f0bc004808268b500013c8016080035916fec08038080df09001130807201d35c0064046194000e080160f08d5c8800a0801f1b0bac6c848e01e278005408015c50ccc10801608979e700003c80180801147011fdc8062093f4a100001080820803b110243fc801e08016a9060210800808000c116184080120291ec010e0809bcb0003808160421bc0002c447a8800300800a6308e40880ac318ab000e008026590075b0802a0af94c00340803d2d002cac80020812eb100013080220801a4d21df448048080577d00099c819a0a3c280048b84a380016093b0400240800dfd4bdc14800208020fb00362080100801aa7025500801e191f640024082b06300005482520806ef30163f88624080062b5d6c9080122346fc000c,
  0x577c8000180801f0d010b9080420801c3d02288480320d99d80084080006d07ec208004080247d112e188024075d50007a0f981400060800b110050b0800405b21800a80802db500421880260800c5b003b8c81da08023e30bd2f881de080108501c2b480da2c2f58004c0800125080050300fbd10038082426f000140805a08001a3058714806402538c000e080289f002798800622f75400360311b000220e8eb400fe08094a5000670843008000e500fe70803004bf3000020800ed50a8fa4801cd9716c00fc08000fb446eec8012204768006c080017504ec00801426d33800220800a630026f4801e11bb48000608117370026ac808c08059f501bd3c80180801343002d1c80d00452c4019808001070e847c807a08000591edcc080a858291000040bba8800240230a00020080727f0025a0800603a6b4000c08c17d100001480360813747000f7080780800623080079d0031a10076,
  0x80062f20c4b48024182844001e0a7310002408000b324d308806e4e587c01620720680018655078008202efec000e08077e1002a2880100af5d8002c0801369020a20801c0803191001f688026093d7c00160b4870006808000e5032120820e081b3e90000b4837208017f501ede08032080166f004a84801c080043f0047f4805008009c72991a480a80820c950001dc80b808329230005ac80aa08188cf0001d080a808000e304a380800a080046300819c803623010000720800bcba4eecc804808012d11a92bc8050080062b1d4e44800c10000832b3ec4802e0800df3004f68800e2e71d4028805001401489b97840042081d50f001398800e081736f000b748024038efc0064ca07f4003809a5ec00c618829001c84c0d80011808126ad00039080f008036110146d0804a083da400c0080062f008da48028080db3b00756c80300c6d8c001e0299d00078,
  0x801f7500318c8014080059f1c4c5c800a09c67800620800eed0045c4800a0800be9003660802a0843d210001bc800804cacc00460872d00008083d66d000620805a16af2c0052080003b121128803008000fb01bb288084080107b005460805c456bf80076083ead100030c80da0800d690056788016080002f08001b72b30a500325c726800520dbd5c0128080a8290006d4823e080886100040880de087d1400f6643f2000320a60cc00040803acd001044809608059ed011ce8801a0800ce3043a6c81381e35cc02b0402c8400201936e4000c08061b50145c48010039abc003c0801c4b00fd5c80082ec4cc002208000a7019080802401d0e80032080033542353c80905cd8a4033c0818d9d000d3481fe080329f013c40801e0804d0f000e248016620a780006080075500521480b001ed0400ba030ae8001c0f684000d45d4d78005232b4040150,
  0x800be13c97cc80ac2b451400260810da70005508004080478900031880087cf778000c080083302e3a08010087000000208271f3000164805808032a700102c8032202df800debdb6740028318714001e08023b10061e080080812e230034308048043c00007e080036d0267a480460516180104a4f6b001080660a0042608025bd000d6c826a080003d080045d0c7341001e08006a178ac3c804c0804b43001ac4800627eee0006c08000c50248b8803008000291272a880300800abd0046f8800c080b5df000870803c08000c701e8e8803608f1b4001e080006709951080060a53fc00180800d4f050b448012081aa110019b080080271a00034080af330003a8802a080120d007794805a0801faf17f370802c1145d8005201d1b40032080125302afd0800a080fe7500209481580de17c004208026530819e8801c0878dc1000090805c080061105ab1881fe083e9b900017c827a0e3ec8017a,
  0x1e28bc006008001f303cc0c802401e33c001e408db00036080021d080029300c505000c17cd84003c080081544bbb480542403fc001202f658000c0860e21000030802c089c0010000e8801808010790024f8803a08fafc019e02ee4801c8082507900007882d004c24802c4080052f01cf8080141558b800245e62700036cc407c002a080c433000eb0803c58ca78001c08005fb0059a0801808006f7005d908008023e600022045444008c11ae7400180213d400705ab43c0036080021d5d058880420812f170015cc80080993de100001c8054080850d0115b480760801591038d60802092986000242a2fa800360801a890057ec8042080a855006668805a0806965006c7c80d80807991000c14810c080033d01b4ec820a080296500e9b8845608358af000174806e0802113002b10801808073f30023e080060411640060cb44f400b2081dc21001650803e,
  0x210cd800900cf9d8005401cd70001a028ed400347ae5540032194fb0008e0800e172ab6ac80080800407125174805e12a33800060800c41158e5c802609fdd5f000010800608004d5066c1c8018080055100b45c800a08027350111608164080d37b00029881d208048310005dc858208012370078f0800c0818239000c78805a0801ec105a54c808a08000c105ea10801e0824d910000b48030080051100d92c803e08016550159c8801c02dc0000600801d870447c080080800c0ba1b630801e0803653014efc80244960e4000601e9e00036b14594005408008590a1e7c80060809953001480801e080230b008654814e8eba38000814408801020a03b40054085eacf00007480de020c9004aa9df45c026408035bf04d47c81ec080067fd94b548048080b76d000f2c8078089379900004c801031572c000c0805a7f009234804e15f978001408002655c134080123e90740004,
  0x8037010083ec807e08207e90001b880785baba8000a080025f02af6c800270f2e001de0dd1e4023a48d41000020814485000304802407d14c004208031450006a0801c0a15c800380804115000868807e0633ac000abaa5d8003608001e7009a8c80ea5f5968034e0808675000f0c81bc8e6164003e0995f800180800209043d38805a163acc0016080043f015f1880666022bc0026080016f554dd0805e08016c306344480140463f4003c023c9c005a08074dd007ae0815c0801e07006c6880c08c41b801680800dd35aaeb8800aca96d400741f0c0c002808088f30001a4801e21a6b00072101ba4013a08171850004a883cc081538f001360810e08001a511ce8480be08120d3003e58801e6bab3400120800853111fd88006022b6c001a1fa5180012080013d0b2384800a080010d04e210801e0ea60c002c030db40052,
  0x818073000b6881ea077b8c0008080010d0897a48084080e1bb000eec80589d0e6c00180803a5b0031448006084064f0001b0800e1e8aec0064ba234c0006355fe0000e08008e9934cc4806a08002ef01afd080024a405c017e0858c2b0000308182080008308000e514d3ed00c00807091006acc82e80800b15001dd4800408009f5066a748038027124006a080005302a7b0806608000ad01a064814043b7fc002808104450030cc8014078cdc00247bbfa4006a1afc100024a48698004e15f564002408badc001e0800371007398801a0800be9079fcc805e083328003208000ef08005e700f01d01de0802add00c9a8825408000c1015a1080340801f5100151880aa08037df00085c8084d97dc400162660a0001e0299c4001808c9dc004204d430022e08043c70014c4801a08012bf023f6080b808bbb71000030802601ff5400b408006c5002a4481a208070ed0002e8810a,
  0x8048cd002ad880240800029080008b0800710020080004747d3b0800c08059d101f9b88004080078d051e70809c08aac81000048810408004c70045708310080503f00867080025518c4001e080e44700041080940800c412daf38805c080100347b0d0801c77f5c80002080085f11b78c80220809bb700033080d20800de500fb348012222768002605a80c003608058d300179080544151480270025438009c080de7d0002f0807c02d2b8005a0808d0100282c808044771c0072662d4000222b242c0042080128f14842880248fead000540807439000b88800e0904de500004c800408016db00579c80d805ed34009803668c00fc0c52dc00163778200012943f5c00120802581008c28802a080335b00be44802408012cd00f324806e081279f000560806a08001850683648114928524001e080073703b808804808077cf00d968803008006fb1530d880440b1770007008001fd04641081f4,
  0x9395970000288004104c70001e0355bc00180822ce70003b4800c0806943001734805408049b500075c802408001996b57c480360878d0004208035a1004bb4801e9a58d0003c08017231b889882de080235901c5dc81ae0af020002609d66401a20803001007cb0800c081d98005607d4f40048080376101daec803401e8dc006248bb100022b9bbb400060802c5900ce408398080099b0f90b080284365c00008080077938bcd0802e9d983c0026059558021c0cf9d000a21d341c007608429ad000060800c08005c90029e8801e452c1c005a1fdb08003c0721e000a4393ab8005aa65ab40064d33cbc0006067d1000121423bc006c01efb4002c01abfc0010083f4cd00003c802602ba90009c042ad8007201bfec027a0801025002b80804e0800e216c7e24820a0801f4b000990800c,
  0x3b908009608083530046fc827c63f634035e08008bf32b158800c54e7c0007e03afa40002081bb950008c080220869c40044cef3840094080006dbfcfac814002105c0058c2a804001e2d2160004a070844003008004a9698b2480de08000e30418d080660803bcb00086c8004080142104c65c805435333400a2ad62b000e408037ab000c188002a005d4005e18b058001a080153d0221bc836a081735700042081dc08018d100f8a8801006349800627326f400041c4d0c0026024950000a080009d59b1f4804e0822a1d0000c080e0864e0000701cf4a000620800295080062300784500f008146e900010c80a208040eb040d68802e0802d4305321481041dc504000a080026903cb4080b43038880008bf5088000c25ce70007c080329f003b28804204941c000e08eb70500006880460806ae70004bc80120802f80008,
  0x80036d16179080d2080016fbbc554804a08026dd0014f8802a095071300001481ae08d4c8002a044b8c00386f6ab40022080050b05256081a009bde00018080024b75179080e808003f5691b6080ba199524019a0800047037d98814e1fe054001208ac30d0000488044041c3000180800313004e80801808e3bff00001080dc08471b500040880740e1a9000d60819c5b0001d483420802659002280800233c244004e0801ecb0c5420806008bd8a5000020806a0800e870014f480080800269008474806c0802a2f0021ac803408264070002c4805a04def800e6080378d03ee1c80340800be1002e44800e0800c73699aa8802a0801945023a64800a01fb300048080013902e500808408026d5000828813a08069df009c1c80ba01db90024c08bca1700003880580800305089aa88002062f8c0084091a84003a080ed790001f8801e5ac36c00080aa12c000408044a1006fe4801e0240480080,
  0x4bb7c007201b9f0006c0cadb800449da53000580ceca0013a70381400b208115450034f880260becdc003613741000123a2974000a01f608006c041d0000ce08018b300493c800408004a3a56684809c080009527690c803c06425403060352e00230041e4000460884b330000cc8014b5a264000608000a30dad8080240801181000cf880666a97fc015a0800581032808800c08004a9100860803c08000a72c1ac880dea8c50400b008050a10073f480240800af30017bc8010080226700bbbc80c809338ef000014804633fe28003e0800a930026b4803c08038330082cc826403fb2c001c0234cc000608007130025c88024080065b1a85c0802c08001df3065c88082080f8cb0011c48002080302901432080cc024148001008006f1a474c88012836a9c002a02841000260345f40028080011b080020905199d007a56306001a8,
  0x80027700bed48038080020b00b4f480660800761014438804e08006bb007a9c827a08052e500a3088060080030562f5c8802a01a9640098080587300158c80120800871a6c39080360801e490a840480100800851017bec800c0800a3d08f40c807a0802429006cf8801227c41c00ac0b9cc400380803f8b04b62c80400800fb30bf66480065d660000a2080076d00a7ac8056071a10057accb49c002c0a22e4007608038cf00163882403a786800900800abd0da5f88060080195b0147d8801a033cf400041482cc000e0dbc2000840802b8d00f788800631badc00720809b63001d6880ae0800c070013e480547aa59c001c0819c2d001d4c80a22eb8e8001a080fc6500232c800408000c501cc74805a025e7800240283b0008c136328002a080006b026f0c844a080033b00b0f080160882a7700003c802a0800617004e30803808000e9026f80800c08012af000de880d28835740118,
  0x28b40009a0800493006ef4800608187ed002580804808005770244b080f6080abd70043ec82c008003a90068cc81366e12880042080090500273c8042204a5001080800161066c0080684c1d7001fc080035b080041b013039000e05f594007e08000290c68e08036071f54007201e770002408058c1028358802808d33e50000188024080b005003ed0800e0254bc00fa0823251000660800824e5d0000c6da2d8006a08001070337d480021b5ea001ba08004e111370c80a403386c00787cbe5c0054034ccc00d202fa280238da17680048080337300b088803c0803b2100a83080303a5cf0002a0db30c0026080076d0039d0801c0864f2500013880201e629800780800199cf33e880529a893c01520800ac107ef40814e086d9e10001448032080035f73b3408064090bb8015e080925700ad8c81d208002d7080033d0205f90008086b76b00014880100be9080012,
  0x8003d71f30208044080292100a2f884ec4caa40000a2cd1d4000e0804061000c10800403e0e8000624af8c00146c62d4009a08005d1009d20800e436b5c001208995450000a080160800977001764803ca8fef400a80801a2f008ebc8054cba6cc00120c9420008a10782c000e0a9990010c0801a6900496880ec096680002e08093970005ac80500aaa74001c0968bed00000c80120805db901de98804e08000a7080017b2ffff5000c087b7b500012c805c800024005a04bcb8006a080025100a04487160802f7d09a7a8800a080c77f005dcc806c03eb5c00180813d8d000174804e64edb000021235bc00400818431000114803e081b2db0001908012020374002a729368002a0af394000a0800f1701305080380806b4100b800803602b7cc01aa0802861000740803c0800b570230688016a09bb40054080089b0080f480060e4b880014,
  0x8013f903bdf081f20800edb5cfd54805c0800b7b00613c800408006a10036b48002088fce3000028807001ce48001415a060000c09d4113000008803c66401000360800dfd002c0c803c08028bb043394800c0801069317c5c8090780ed4008a080746b0002e0810c044fe800780b10a8003004a2f8000e0800f4301001c800c08025070051d4809087e93c013caa65ec03060c426000960801433005454802c08003373497b480126ef758005a0806b23001aa4801e08000611af248801e5a157c010e035110001208001070783bc8024806ec4000a08001d3010fb0802c4437c800c408004cfa9ad90804ea45644006c04e96c00086f550c000617068000780800503023e70801c30115800440803fe90005508022080276b00ee448158080099b04523c8004080008b1a6e14803c08002c5006204801a62384801cc0800fa303ced080fe080059f0031e480fa,
  0xf17ec00100fd95c00060827be300010880301137d800aa033254002a08018b90540a08136182fc400c8080065500787c801c08000b3080011b21798d001e560df0001a08112b1004ba480340800f472425d480320800be10122f0801e083a62b0001cc802a0809a1b0001a0801017a60000140ec45801740807ed30047908436080454900f6b4802a02af3000020801229075734800c08010f1001b64802222d5b0009208065e3007354823408849ad00009480180a421c001608004251dc71880060801f490a5294822401ddf400160803497002148801e0800617013fec80ae06e0d00024038ce8003e3b539c004e08001af083ef0805eac328400540a23fc00023dd7b8002a0262cc001002c70c00500800955236d94801008002cfd924ec807801f71c0042080138103a7a080b608006bb4f9634800c089b19d00001c802808005b300299482b208023a702ae28830c,
  0x8090df004644804802db7c0002daf288008e0805b19002a84801a0c32a8000408002812f40f0801e08004cd011334801a08006cd0212008030080276d04b9a0805a0804b0d00056c809008176e30000ac80a22cbbc80072080097731293480180830f7900004c80e408001b102416c8034a2731400141ab21c0292080024b01f338820c08000e5010c60827002bd00003424d998008a04cbfc001e08005fb007428801ad0846c0076080392f000558802408007370ea5a0804808000b510b030801447d8a8001c0868e3f000030804208059e900831c80262fc1e0002e05bfec001a0265d00010930b7000620800551491924809aa46f580060080b1b9003288802ab8dbd40068082771b0000ac81e40830cc500005480022f4748014a080051107466c82560803707023cb8803c08006fb13b39080a20800b3f38ab1c81ca08007e100d5b8802e0802a2f00168c80060802e8500ef10803e,
  0x4fdbc0022109ff80080080eb390003b8804c0c3990000e0f5824002a49414002560800a3103e8d4809e080595d002e18805a5199ec002a055bb000300800359121c9080b808207fd000480803808020ed0075d0801808006f12278a080600901a003cc0802417011d9880d88a66880070320988001e080002b091b5480840800b9b0091d4800c08118cf00066c801e080018d00cea08008080177b00571080340800c110f6ee8807208000c116f494801408188c300010c80160801e4d00d4d0803601ecb4000e08002ef00501880061ab61c003a0841dc10002b8800608003df01554c802403d13400380806d390004c4803a0801367004c5080b6080dde700035c8052080042500a0e0806e0cbeb402380801d3504d5448014080d1d700427c80b40804b6d037f3c80460809d1500034882a008001af080023301da7903cc0800e6b0130e08036080107900570c80980924489000014803604e3e80004088fb0005a,
  0x3a70801960863ce300003c8084675eac00320d3f70005805f640001408002b303a598801c08083e900e520802c2b6af800700f94f8002605ba9c003a0327a80032080457d02d9c4800a081e107000c308018080914f0114c0803608001511b717c810808002690224c4801e08006476dd8f884ee0205cc0226080058f58f3208008080004f06691080600801e07117590802e0bc364002c23a23c00600abb84004604cf50004a60343c007c0808f15001a4c8044100144008a204b3800180320a800120800a671377ac800408023e300690c803001f7f400062890e0009608026d500809480381b8894009012b5cc00e8a197e40012059fd0005a94ec0c04920804451041bf881f408016af27041080840800061080035b0c9ec90004084a2000060b205c00662a55c8000c0806f0d0028b0806e06a6f40024,
  0x5a400003c0c02a800400cec2800b402082001e206ea1401ae0bb08000200613400046080012508001850c9205006208049df022d30802a8d50d401ec0802afb022a3c80240801c81004574801c08041bf00063c80c20803e1100d54080ca021aa4013e0802cdb0b8530801204ad6c000201e0380060080055702333880280810d23002778800e0800527003a04802a05dc98002e088ac4700003c806cb5f134000e39efd800dc0c6600010eacc20c03b402900400621a5d080052080337f0057e480181318a4003c080018d023fc480ce08000c506b3f0814a080e1bf00071c8084080a6e700110c80760800233135c18810408527ef000140814a080430700215c801e0818ee90018b08046b6d03c000205bca00078080103d0079f0801e080c9cb00127c80340801d411016c48018084f3b100035480cc02d624000c080011925ebac80140800407003ab4801e,
  0x5adc0000b408001d31614f8801c1046a00174082e64b0000788264080004908000ef0798f1003c080eb01003ca880022eb61c00460824c05000d6880620811b2100455c801c8d7494001408003b3007e2c8030080026b0a8a6c808208001f7016ce0800c08239e90008e880540f43200008be387001fe08017cb002bcc824608119a700029880060805f0900970480ae080096b0043a0800a08019db0ec0648036088920000c0801bd9042978802c0688f00078042f80000611939c000c08005bf211cb4805a0802a5f00059884300800449040368804eae636c00240815d49000ffc80b41aee5400240800c9d00225c804e0800dbd02a318809c0800a3191cce080b4094fc8000c08000df026520c06c0801b7f068898807a7df3d4000a100007106d380800e030f1c003a08003d102abd0803e080103f34ac5c80b4620114000605410000903f1b20000612fa84003c088556500006480ae,
  0x8423190003fc810e3cacf8014004e458021608065a1005d0481da1741b8004c08005b3031f8080180800119412fb0800e080dd6f000254801e080771d0003c8801c0f3fc0007a02b8d4002e0c5070005c08023350f2cd8805208000fb043ee480f0020d0c025a43178000760346a4001a0beca00028081bc3b0003f0804808000e3080015109c18101ee03046403c60901a1d00002880044f89300012080009508002bd018c0d004202a2b8003c0800f9503a290803608009050018fc809e08004e1005708800a08012bf2ab46c80980800b150035bc809c0266140046080003508003d70f5941401a084c1c3000034800408ec899000054806e08017951152c880283776280050081cafb0006e8802e03b64c01580b6f3c0144080370300a7148016080018d00cac8801208000650843248006080058f00736880140800623008060807c0d56780080080062b080e58803a0804e3d0041c48204c15e340056,
  0x814917000638801608017e909e4cc8026080299b000790806a071d84005a0806ffd0095588038025fb80094080912700a47080c603825c00360800a39006c18801a03a8a400dc87918c026a08002d700a8a8805608033ad00a4bc803610ba40002a08000ad6475e4801808067cd0104d4803008014e300194c800a24cd08002040c918001c4927b0001a080009510d8c480340808461003534800202d3d0001008001af0e44b08056080023b00df6c804203e62000d60821b9b000144804a302c60008202066404ac06be94009a0b0c10008c0ed92800100800e57006d68804e14c0c400440bb2ec001608011a1036fa880020eaf7c00a0107b8c00e40800a990615fc801e08001010309c081d6081e715000074801008006df00510c801a08007270cdc40802408000d301182880a8438ef8007e13947400120faa980030080020b042298800a,
  0x4035fc005a559b60002c39cc9800420803b3900055c8084042b6c000c080095504fc6c802a158350006cdb0ef800a8080103f001b58800408028f7002820875208000650679c4800a0800859778488806608004cd00c42c801801d3c4001e0804555000bd080600fc210000c08005c90948d8804e0518c4005c036adc008208000e907944080200800089032800803008004810038608006080146b0026a4801808018e504cbf4806404fcd40062021818010609f63d900000c801208007131d6028809e08046c700310c8022149bf800203573280004080440b0020a0800c27dc3800260912e1300001c802aacf4180030d65fb8005e080040f25d27480482007b400c608067450134d081dc071b78029a08012410f8d5c801e03a1680028082d4af0000a880c208038dd0362e48156080271700575881f60479ac00f841fa6400643098dc003e,
  0x8001eb0abe00801c0f0f48003e0aa71c01260821acd000d0080c6182df401e0080119b107d74800a0800455686760801401ebd8001c08002f57eb1c0817c08000650591c881740837c430000e0805232a324008a08015370010088066086122b0000548114080024b03d0a480f0025134007208004d51bbdf0803c0b2ff8007e22626c00720807480014176ed0003c0458680058080062f01e94880620cc664003c080049315b24c80540801efd00088c80100800d8d0a574481e20801b7f02cc8080100800241016f2080320802ed3001634800a06dab8000e0802e390037cc8024c0ca6c01600812c6b000294819a086fd3f0000508414832ca8010c398130004e080016fa442dc8018080554f00123c805408011c506456c802c29ca7c001c080a283001c5c8008023dec005402c7d4000c08005b300342480101372d40054b771640062080a2790006d0802e,
  0x214d6000d20801e4902a3bc80c031306c02928b48980054090f0030000308030082187b000ff080e40800a75005da8807a3ac94c00de08003a900ed68805a08137a10003f48016082008000808021b5000bf8800a5f882400480925f3300000c8182080723b00c44080c0080122b0a5ac083640808b93001f688054022050000808002e3af21408006080012508684c80044c05b4002608011d709c4a0800a1fda240020a5038c0028129144002a080848b01393880140a8a40005a03b51c002e080101f0348f080c00800c310020708354053cb80216062ff4000202d208000c229e4000600800ad985e7008042d2992c00182a2a14004c02994c001a08002b3a8bd80801227739400dc082307b0004bc80560803e0f0064e88012080215f000e14801007a0c4001e08000c508006bb02173900681e53c8004c080021d06123080f60801d8914e3148092,
  0xe41c4007009b91c001201c0200030080035b10440080060802b990037bc800606cb88006608006f7011fc4806e0ca64001c80800f250579d0801608000e3020b5c80c008bd34020606f7480210027b68006a4b2f7c004203048000540487c801980802a73002a78805c46bfd000f66a0a5400580800ae70054b48006252dc80006377f1c004e080ae230008a0803c0803bc302c6b8800607f8cc001402e0640054080026b1d76a4800c080aed10002e48082080006508000f151e731001e7a84c40008038974006a025ef000363a0a9400a20801ca303fa2080140805077001798828e949dcc0136023d9000360803c01008a6c800208007d3002bc080228b8bc4001202bd58001e0727bc0006080e9e7000330800c434838007808000b30afde880ae080028703570c800e0800acf009310803608018f50092e48042,
  0x554dac005a88be80000c0273f80082043b840008080146f00127c8046080013d08002230ab1390006ab260400120801999002928806ccce34000900800fd900ada0803c01978800060800a215226b48036528d50001a081fc330000dc801cac1a6c004a0830c830003b0800a080050b32868c8012396e5800cc13b2a000b407f1880038177cf80052100001f902fac804e0c424800020828f310001b480420becc0013c0428b8004e1197cc0006080081558dfa08074080427d00486884ba085e6750001d4826013ad04000c239fa400060886b810000a080520f1a4c010a0801369010fe880969c247c0006093590005e08247ff00006c801e080009708001c91365d9005a486a8c00060803b1b000558801e0b655c00380800a9f00422c80c60d310000fa0466740048233bec005002d08c0030062744000c,
  0x80a82b000158801208035d500d39c80063280d800be035244026408004696b682c80e008005951ee9a480b2074fd003c00800185080094300aef100140eac0800127369dc00e80800e95001a4c80321c9c7000940800f950163c8814408002810095a0800e08007cd005bc480180804643000c2c807608000f10bfa18804804a418001a08071c90022fc805208005cb0120c0804408012af015bc880160801ab90008ac808c551be40096047888057ca02ef001c805e9c000541bf0e8002841ce080068cd3a78000c7bdd600004b9ce38004207298400800703e4004008178c30002ac801e080007f080017f0e68c900ec0452c000046a63f800389c0cf80036067844002a11e0e800043ff000001e080023946ed2c8018082fabb0000cc80380bf6a4008e073fc8001e0801145014eec80861e23c001a4080c1330028e88522,
  0x29f8c005a0809f950002608040757da00048080cd1f000270803c0807ead016db880c81434c8003cc96cd0004c0800d69606738806608023830206c4888a0a95f43000008800401e930001408007c3282838800c08004fd025690800a080008b05fa2480320b7fb8000602231c00a02caf24008001a87c000c26bd44004e1b6c8800a608008e9607e248014080002f080017f9cc7cd002e0800779054498800c080118102d81080140803457011d8880760809e5f00137480127814b8003c0810873003240802a66a74c03660f7620002608003a10119b480fc0800d8505b7d4855e0806ceb000da0806c083fac700003880640802717006f00808a0800dd306534c800c49721400380802ccf0007dc800c0805381014dd4801808334d300038c80280b2d4c002c0800d555ed5b4802208008a5014f10805a0800d2d002754802408000ad15f68480060802149000d088006080023905d4bc8122085b62d0002a88018,
  0x12bb140044087b35f0000c4803408003d70071ac819208010a3102e2880c80802221000a5881740800d3d008080813208013870123a480460801b410bbcb08036080ffa9003384801a0802dd3052990803c08001330800265072629001c080085f0023408060477d80005008004b10538a0802e08008e11d4804812cba63b4005c080ba6100013481360800cfb18394881142386e0002c3a1ac800a8330248000ac2aaec000e6ef81800d801ee3800ea0801c8b15554c817807b78c02f608004e11079c88010080076100bc58803c08010b101cb308008078e0000060801f0d000a84806a0800557011be0803c08769c3000108803654fe4c004a207508000a0800167051114c01a025520027c080917b00374881200c9308001e0cc9ec002808018a718cd5c80620816f6f0000c880460800eb10029f4802c0800c6d1e9bbc801e08016f92b18d8802e12adf40026047f30000402ab58001a,
  0x447b74002808051f70221f4818cc2325c04501733ac040808005aba92b94801408008050d13bc803c2db6e4001208001af040fb8801808029c3000c98802408008a507b6808024035338001008002f50ab3d8800c080c42d003000800c2ca5b800084c93d80046080062f1715948026080161b1cd90080300a8260000a020694003c9bf8ec00141b343400160407400066d5d92c00300802ed300164480fe21ba58008a08001850c93a483184ddbfc01f00800949b172cc8026080025f349bb8800608012df00a7fc802401a66c022e21c6c80348234cf800220c88ec004e8000e8001408031c3000e60803ab68464001e08001c9080033b042031002408007cf005dd8803c03ecd0003618fd8c003c08001eb0800269007eb5002009903f1000014803a538b1800060f861c000e080195b23d8508018067780001c0800c311ef438801e,
  0x8f6f3500005483360800cb38af738806808007090040e8829e0806179011dcc801827960c0002080215f0066c8802e080d89100666c801e3048f000363f2d6c002608306230004b880fc08001fd080068300f80100be0801567005de48038080cce900015480840809c2f00746c80120800745014ac8803a0800ab5201edc80020800a1f002710804e080404500476c805e08000e31272788156080340f02b17c802608008dd2cde60800c066fb800241e7e4000400e784000c2022f54062808046d501a97c81be0804955006c7080180362c000121286fc000a0800293035538801e569724000c053904000e01a5e8000608355e70005bc80640204e4003254a3a0003697efac003c080555b002ce4802e0800029080002b718ce100080816c2d000850800608008c30502c4800a05c4f0000e083d7350005848094080107300abcc803008008710040d480de08004a900cb70804a08007cd01024c80182c1454003c,
  0x8134ff0012e880b8080011b0179e8839c0c3b10005408001d30dc1288030080021d046ed88014081c2a3000320803a2b8c240006100003b049ce080680c23b000420804f070046c4803c080748d000ed480f60802cb300caa8803005d6f800ae28dd8c03b8080440900dd4c807808544c00500398d400120802e1f000548800c0d58500018075a000036b0959c0012049b100018046ac00030035ae001780d77f00002083109d000154801608013f90d0a4080320801feb067aa482b002f88c018877795c00dc0801ddb00087c8024080f41300051c803e08002dd86b690801eb1713c0034134d3c00205da72c0046080071322530080803dc000004e0800b89018704803408004a9b9507480060c4e90002c080421f0025e880520338340038051fa400720ea5e0005404de88008ed4169c00c20802f4100204880b2,
  0x5bf2400364095f800f08f163800520808b57000a148266081368003606ae7c0060083c487000194801e0483b0001c026c5802f409c39000a2080618b000294806608415c700012080240324180002047054000c08007c900310c801e23b940000a0805dc700080480560801ac9187a0080ea01f03c00ac1402ec01b214c0b0001e03004c0022080af430011708066800a5400500801ec50c30bc8006080074f3753e8800a080098919c83c808c0800859094084809a0800757053628804408ddf0f00001083be0804043004bb481340801b4f001fe4804cbe4acc000e0a09580024024170009a080075500354c80560801f0f067e7080f4080dc9300019881ce08010af35d48c806847a71c00420f0028007008008716fedd8808c080004708007f7034101004c08098b1000eb8805486a540001202207400140807c19001b4480120ed550000c,
  0x800c8901b5b0801c0800577006a68801e04ef84000e080630d001700802408006f70201988058080474d042ee8800e08d717900005c80103af5cc004208001cd0148c8809e05c8840028081315700014480de08005fb00a8008006080283f008cdc80542964b4008c4acc54021c0810c7900055c80e2025d28015e0802719005104807c060c6c006852d60c000a0428a0000c05098800900426d8000e08066c5000fac80c0081cf150003d480121c73a80016080ca0100012c82a00763d4018e08000a302a260803a080170f0315b48042065b9800f8307178002a0805e0702477c801216ba40002e024c9c00140b266c00604f736c00041c4f4c003c08311710000848032340f2800de08020ef00100480be100010103c960808ab22bdc01f4080160706dc0c802e027228003c0801a3f005d908008080035b6c9880802a11d994003c,
  0x8096a10007f8800c08084650036f0804e0800a63042b9480300801d7d000c9c802408017ff15e5448144060b64003e0800bcb013da88054080055d0059808024080047f00d1d880a2080195b090e44802e0814c59002c28802404659000360800eb100180c801e0803a4b01bac88096055f2c00ae08004bd0037e0802008055c90068e0802eacfa1c000e0800269034598804605ba640116913d50001e081589f001f9c861804a194017a061f3000dc1f4a78001e93f42c002a2dbc58001a01f91c000a037ec00020619180001c120af800ec0807e7d007d9080b2197ed40024080550d02a90c801402ff8c002408653590001e48010da8284007a139e4000820805567001bb48314080006508000c5614465028e0802ab90093c880220836a6100006c807e082434f000318805a080462500717c801e08dbd2d000018801a18f68c005406deec01960800287013ec08098,
  0xc4538004205c9ec004c89fdb4000e023350006c05b3a8001e080306700ea5c804e08004c744110081980808699008d50811808000bf08001b70b2aa10074029578006a080166f00db9c81342931a40024080258d0082e4801c03198c0012080020b0174a880780802ccb00e9e880a808020ef00c88881fa061aec00580892a01000024802a48f360015216fd44006a08083ed0003188054080018d0800191158e81006e3337e4002863bb7400660801d350cd4e8800e081012f00192481f890ac6c000aaacd1800260801505000e9c8016053a90009e08029650008fc802208449f9000090804e0803c970014c4802663887800043d5780002485cb180014080260f03ba1080a8a2cf40014412b798017a01a82402820870a5f000040821028cee000280d8db0000e73d66c000a0815cb50002a0812608005150d239c806008251830002048006,
  0x800ac10d43408032081ab6f00038c8022060ca8007804fea8006605906400e40806b2d0002c4801e0a76b80012092e14001e03c07800800802ea5005d68802a0802d3b00060480a80ef20c016c0800bfb448494800c08016ed0012cc80aa03743000360804fa5022abc8132081a231000a4081900800305186120824e074c54002e4b7788001e08003130189fc800c6412a400320f4030003a08000c7029f7c802a029f8800206d2ed8002e080102b001554802008084e30076f4803a0822921000078801808043a500fd6880264a237c001628a3d0001247469c00120878e8003008f5a49000048834e0813f99003594819808005bf003b648056080032904a530800c4c5608004808020c5003238801c0755d000180800017080010718c00100447066b8005a080166902479c8078084b87700004c803c08036f70252ac800613ae1000340802da902b8188080,
  0x800745d2c2948042080254f00115880d41cc6c0006a8c70cc0090b64b34009e08000710d79b0803c08000bf03e0f8801e028564010e01a2c0003408116590000d886202d174800040382b00008caf6000006080025f02bea4804608496f3000048803e080567100035c803a0800ceb31bb88803203e7dc0010dace8c00ba02238000da0800c95001eac80720800e1d569ee880600c3da800d608002ab25f5fc8060081986500044480020806fbb0002a8803c345bc00046080755f017f3480a20801cb51cdeb0803c08233210002e880421d7354000c0a862400309d8ef40006cf4230008c08150f7000a58800a084019900006c808610ab2801445201b000d2082808d00014c824c6a0cfc04b00803bad06566c80047f4dcc001e08058a301e5d08026080044305b754804802b2ac00100801a7b03d194800e080103f56e2e8804217c3fc003a,
  0x8006f1830c94800c0800359008e2c809e037b2800dea5c1f40094080016101209c80660800b290043c88018080118301acb8800202eedc001e1ce7d8000c1000035aa38c0803a080493d006b94805089f1d400fa080187f000ac8802c080038f0041e08060856a60005808064270203d08002a447dc002a08012230019b8800a08079730104948032080548f0022a0811408009ef0045688282080051b0d901c803a080042501dd00801a12c254000403bc34000209b3c00058080245f124dd0802a0800a3d0015cc802c080360700121c8004080229f002c34800208093b3000848801eaa7a6c00409c86f4049a0804a8904437880e80796680042080019117ada4801208027b3001a70807a08f7d7b00006480520805cd7004fc88060080043fad8a58806e080fe8f001ef4802208003774e5b68802a0407340014642ff40060082c9090004c48034081e8bf0013a48038083b62100061c81140691840028,
  0x8011a700bc94801ece54d0001a08230290001cc8090080287503a5bc819808a1cc015008008a500699480360801ec50ba440804c0801e0700ae78804208109930003e4806e0816f51000a48811408dc20033608002ab014f24825e024e1800040800a4900fd5080120800ac115e7e48032233cc80054848cc0001c1d5ed80030080007faf1838802c01b950000a08706c00180800b99028b2480f0080009708d864807e08001252d8850801808000e30800185015601000608002cf0b865c8024095a9c00aa1bd6b8001c0803f0d0199e080ae022a7c0080080095519a3fc805a080163321359080300800a3d0054d0802401b6f800240802a9d00c62080460908e5f00003c800c0803533011a9c804201ab38000608002f900a8cc80a80a29e400ce0278000100080052f0312008044219d48002408016d30152f080461d8c14002408288af00006c833225247801360238a401e0,
  0xdbe598002a01fb0c0080080774100788c805819cb6c0060022b84004a11f4700216080044f007304858e12a5c80004094620002c101ee8002408000b50168808004d8127800140803a130097f0804c2627b8001e080b45b0006fc80e6ab9fd0003c08008c327f028807e0293a400040807baf000aa4802a2851e0001e08093ef00030c801208005c97aa780804208001b708009480a80800bb719d544805a08a9b31000018802a3ee32c014ac2b350002408001010103388020152ed8009c080227f08aad080280800eef15d50080024a1d8403b40805c33009ddc807c0ac68c0012080018520dbb880c2036a8400281159d40036021d38000608043b502d69c801e08029bf002310802408002cf0065b880129ea9cc0126080094f006bb8804208010af003774801e09449df000018806e0801fbb000b0c805431e7fc002e08004c113c9688006,
  0x8222e90007a880fa29ee2400200805c0b000e2c81140806449001b3480040807dfb0001d481e81bea040058080051b02067c8006028c98002c080029514c2f080240805d6700068880122ee734006408009c773e714801408008ef01370c8024080064100d2ac802a080891b0060688022080025707cd3480360a8378041460be20001488ba280052080062300ca74804a2f5b4000960800de500465480ea810dc0003a08082c700021c8036601860001e2fb61400301f2dec007a03b170001c100007171d8b880ec080016f11e9c080726092cc03f0080004f080045d099fad00f008004cf57fdb480fa022a88000c080062b0230d080300800407123810805c0804561041bd8805808004a9009df88080080795d0009e880460ee9a4008408003c7014f6480864af708006a0950c400aa288980001c0800139080022d0127f9003c041970002c0811695002348801c080181304fec0803c,
  0x4f2ea400480ed53c0042103a38014e080fb930000fc802c0800ceb0026cc805e08d741100001880600917e800500802f270006f88258080922f0001a8802a0800a1f0650548022b1d71001800800c950017d0803254fc640010080163900185480061568a0006233dc1c0034084d1350001a481980800bfb00291c802c9332fc001e08016eb0053f081ae08211b7000114809e0327f80022080db67004c1480300802a8b094f448026480328007008001fd00fa0880b40808cdd012ea080120807d33000654809608006a10a497080a8077580000c01fd8800200800035241ad8807e4eb0cc00426d51d8001028b79801c2080a837004d1c800c08002230801fc81380800c9135b104802c08020ff00136c801608012b301cae880142480b000c6080031d154f54809608025130067b8803c08001fd06c820802208181d5001a4c8062088c5c1000028801ea6241c00c608001cf008d10800c,
  0x816d2f0002f480d80800257080037700f1bd00de080457d0057a8819e08003351c7d548006080102147838084264c4d54031208034f1088a108014050548000a12aa0400329a5710001e0b3e1c0034080128f034e548014080521300049c8048082becd00005c80348ec2fc00080259dc002a08018c71264a880100804f25002e68800e08000a308004bd02699d003a02e63800501bd738002a0800455005c8480a808246a7000074801208000610b63f0802a081bf13001b74802e0802a4f0175808014241f7800d208082f1002f2c80e208018070205b081ac060ff8000c0dd080001e0da18c00b20c822000081b26f0012a0f131400c20807c8100027880940801c3d1538d082b4080363b00f36880100807d4d001ed8802a0800011080010d68af9d400e08000970269188088081422700025880c80804643009e98802223ae7c0024b24bd40098081268f00055481f608006d90bed1080ce080844f00035c800c,
  0x8051c1001e8c800a08007c30025f8801e02259c00300804e950011f4800c3a4a6c00541f8174006007b87c004802859c001e0460b0004206d1340002080051b09f718802a0801633002f54804c080051701de8c80420801b55068ce88006080003d067ee48036080085f017460802c587be8000c2d4ab0001608027730b86ec80780661a4000863921400581d7bac001813c3a4002a080095503d8f08038080045550d02080a008000e3043260806e08002f9161a5c807035913c0042030720006002bfe002de01e68c022208003770052a0816c019998005008350b7000068820e09e424000e080017f080050b00e23100420800d870155848012035248005808173c9002c8880021b370c00420aaad0005e8c13fc0012032eb0000206cbcc000c080cae50034dc801c080006508000c1024d150012153df8006208372c500013c8040,
  0x8021fb0056b480cc081234d000394807c168c9c000808018fd1ac62481022b8ac000462b07040128080110509896c82a63023f800de080618700055480180803a630004f483cc08072a3005bcc801e08002ab007b98803a0803feb0358ec80200800d1f6ec0e480520804adb0075008006cbef1400240ea68400060800239a95f6080a808002c5011550803e48254c002832e0ec009009d366500000c80061c59a8001e6a34ac003008044830065c4800c0803e870157d4807a09e7b0003a080001d080002f4c58c500021ccbf8003a0c8514000c08026f500203480600800acf01debc80060809e8f000ae0801a10e44c00520806839000468808c0802d1f0057b0813e5ae7f4039001fcb403fc022b040156080006b215f9080461b09e4001839e85c002c119f74002436bc2c000a0dc740000cd1bcf8000cb4fdb0002a1f57440038,
  0x3bc5ec001a0800a57001e28801601f1dc01e80efd9403d80808c17000b4481ea05df78008a837cfc00060828687000d68802c0800dc9003b208028080015b08af90801408017cb00fb78805804ce780072052ee400f0082a2d700009c806008002ab081dbc80027a8fd0007e080c4330079dc8054271b740024087a6ab00004480520816d750023a080020805a2f0003c480280800be92c6094803e080378d003dd080121d5714001c08001cd3b874c80960822dc5000168804a0800283018b0c816208049b50040708250733a7000120803c0d002acc80140a6e34011e022608030c08005c90893708216080acf900024c8020b2c4ec001c08005d100423c80540b71bc00020802c0f003be080300857523000080801208001990800757009b15001802329c00541097740010d0826400064d3898001208000a31b2724803208001395d4cd08018081ed8d0000e0802805c25000b6,
  0x80046950553c803c08000c708001c104f68d002a0e1888000c0847c8d000240803608002e799b46c801e0804601000378803201e5540082080004f232a70802aab705c009001e4bc0014083789100007c800608000ef058c2880ac463d70002408017d5000dc88002199024006c0875faf00004480220801087000e5880261acda4009a07279800b40843c2b00006080e6080c24d004b4483ba0801327017f6081f808001bb00fdd080ac028d5800086122080132247a3c00f60830b410009b8802201ab14001e0800de5001e4880c00800b1180b99880a4695b30002208018370091ec802a076188002a08003ad14b3bc800c073ee40006080049d08005770097e10026019894000c03974c004619b630000c08027370892c8800205e69400420800167080042d016671008247e97400c8191a04000a080024bb1c3a880303a8648006803396800100426780006,
  0x8f5f89000024806637809000a80339c0035a50c274005a085bcc1000258807a11cdd400602e110400060800f59104ea8803c079a60000a080031d01ef6c80446fd6fc0010083ca9d0003e4805c08bd51b000014803011eeac00720801b830029d8803004dbe8001eaa3d7c00360252a001ea08cd9c003808010850011e4802240a3b8000ea5776c0004760dc4004436cb44027401d034004208000ad0147c0809e0c9f1a5000004805208009e3027de080380800c73012bb0803008135c50004708078084cb190000e0805210d844004e08740bf000060804a08012b901e5e4802e080009d080017b109891003804b080002e080076d003f0c80f8080150b03852480480820699000154808e08bcf80002080422f0091048036640df802700803a150087e8834e0801da705362c827004f0fc0016080654d00bb508068080008908001a307cdc100820800509006294800c,
  0x800df30020888060070c0800f008000e5047628807203338400062747e8001808836230000d880080801a170470688144181ba0016e080541300157c8136734358003c1078e0001e05eb3c0032080087100640080040800c2f07342880300783d8004e14ed1c0090c5fa8400bc080010d05b8f4820a3fa49002082bc5c000082eddb00024080327700c908800a03e58c002c09a6f4002868f94c010a08054a9001f288016080da3f00021c805c08036e30073f480280803e810237cc80e6084524b0001e882b008003a9bf3da880320802e7f09ba8c80040eaaa40008080c641000124800a25bfa80044080011b080a20804e5248cc00a60ad478001e344f64006e08005ab0045a0802209af91100000c801a676aa800300800347080042d0129c9004e080152507786c8054082e5e900013480d0083a6b700006c80f0abe5d4019206ed600102,
  0x80081500734080a20477340016080017f084270801467b3e8004608001cf080084100a2fd002408045bb002e448128080037100774481a8111c9c00e6b5892800220800377015b4c808a0800d1f0098d0801e03eb5c001e41bba801b0080037304ad78805c047080006a080800f004d9480ea06a57802e80800185012678800e0847989000454800c080addb00022c804e0812973000718804c924ea0002a08259f100099c8008084ac470003048018080060d047f6c802a0800527072f28804e8c4424005201b34800920803805000e74806408006a13320ac803c1b1c1400620800067080008b09a271009a07d31c010a0829875000088834ccd51b0001208009eb0e6c1c800e139c70001843b400000c08001e7015928800c03ba5001fe0856ab500019c825e5f4a7800042ec470004e08005571d5fec801403460c003a01ea980038ac73d80024cb9c600034,
  0x23243400021139600028027c90000e083c2a700032c805a0e03c000e40809f7d004b8884ae0909f9300003c80328eb7780012077e94001e080016f045b3880849d3eb0008e08002931e50f480c6080fe4b001d8881880f0568002816aa7800300efe980048080141b00efb880060801bf71b00fc80560800b9908776080220800f292f2ecc803e087cfdb0000a0808e08002870086dc80621b23800046d6ac04002016861c01840800949004d1c80980803f670003bc81aa080187d0352e8808e0f533401760197e0015c08053e9002db88076268734001408006bb4544bc8052080026515f870800608000bf01b90c80780801105002e8c807a0880e6f00014082a0080062b0d5280800a083c89500015c80422569c8006e080878f0132d4802e0800107b333d0806e81a0640022080079d002d90804808001fd1d2e0080a40800fd100108881681efe180028091545f000018802c,
  0x80012502c1cc803008002a106ffcc80360ba2a0001a0800565022574803646984000420460b400960801d9502279080129d4e0c003c080020908002810351f5004227a0f0004008825cb000030806808831730000208024d649c8006403c15000140800af107ff288010080008b0de588825e0802f810051cc815c081c4a100014481220a2a1000f00819b0b0012d0803603533c006452d46c00140800061061984803c43bb44003008035d5003a34800a08a4d250000788032080085900265c820a08bed001b428b1680072245f34005a0801a89003210802405c688005001b4e800960824ac30001b480c402436c010248e97000d408002e303555880060800065022f9c8096830590014e08001a5026f1c8006080033700601880a2305fc400121b4c20002c14ea68000434980000a208000c544b77c8018080040f0800821003abd0038191eb4001c,
  0x100001760c980804014f70000081c28b00010068cd0000208b19bb00006480641309d4007a0800833b27db0806c0342380022083e5970003e4804408002bd02149c803c080013908002cf01d78d00b45b44f40030080064111e2d48034080468b0082a4827c26d30c00c208147070006f8802abbc6f40088080069d00837c80260dfb28000408002f50c9870801a08001a307442c80640a07d3d00000c80ea08030cb0020408060080095511cd00845608308a700015c801a07c0a0002408001d315a56880580884b8007e1700dc001a0807b35000988801c080056516104080aa080047f00bbcc8070978894003e2162b0003c5c33a8004c0234000002080006708000c10f16e5000a10e16800120827c050002648014080031305f0fc807e08007c94b4a2080e4080033b246ae88010082a58002a0816f9f00092480200802e57000d6c802e08001c10189a8830808007bb00a5f8814e5ab27401f8,
  0xbd318004e09033d900003c800e08000df0800371019701000a0846e2f00044480120d4c5800262e80ec008408046d3001c04800622f058002808004810400f8800208046c7044c14814e0800883007098806802abd8001601e6cc0008a6a83400480987ec0022080bb1f000978804a9d9a8400f63d8ea806c0037378008a080026508002c5008c8d005a08000b310757080a008000b50478b0800e034a2400280801885004a1c8032085e3430000408102080cf550002d4803c080020b97f894800a043e30001e08059d10008c4802a02baa000300802753071640804829ab1000328664ac0010080041b5c5b84802ab126e8000c080064d0024c0803008024a1000c60801208052c70376a48008033e74000a1d0028001e080017500aaac802a080fa51000168809091cea800ba080017b21780c80fc080da150022448092c5639802d421c8d0015c08601f9000168817c,
  0x800fef01799c80125befc800040801cc902520080446ae7e8000c08c039d00002080b20f08f4005a08024cd00b35880381392680034080004f080010f030cf100020800bfb090ee4809c08023e311c234819299985001860802359000794814e080b53f00253882600802ed3000518820a08019930144dc80360807ef1000238806a05982c00780800829041034803608039b303fee880060800aab17b29c8072195888003e080062b0169f4801c06cb940054ad174400560800355259600803c0800fb301d8788006668fec0042080021d4373f8803022dca800280817add0002b8805493462000d20801b910101dc800c0c6dd400182f937c010a080011549522080460d39a401f8c6081c04ca0800e7d011b30809608009a36a28848018080028d045fd48016084814500007880720812b9900282c80180800a63097b0c802c08421f10001e480240802f090081bc80e2080e4c70003f08018083d7ff0004208054,
  0x842b8100003c80840d58dc002008079b1005b8480360ba86800060800d0f00227c803613fd60006401c60800680801357002318800c081e1f30001d0818002beb0023208004a3309fe4844006b584006008006f128f9fc80ae43121000b80802285004c808020080f3770003408024b27a28004650ad5c006e03f61000040811abf000798805a0801aad18c69c804a0803cbf018dc0800c080082101056880040b4ea0000e08000e5018eec8048080010d03a034804008080150029ac8012080ced7000210800608021c7008ae48078081f9bd0006248042275c1000300817e7f000db0806e080285d00058480fa0c1ce006860f12ec001208002a500d1b0800a04a7cc0032080377f000578804692bd6400d208001e77708f881e008002a10520088026080010d03ffdc8006081093d0005308076a0665c001a1893d00034080e455000258800c133290001e0800a75001b0c8014,
  0x87b96400da03703000dc0801a17068ec8834e08000e304ac4c813293ac380008022eb8001e0fcdc4004c04b5ac001a080142f00424080220810d890037bc8090254b5c001a15339801b402a6c0004a08dbbb300007c806a024978004e629c1c00200804205001bbc800c05b78c004c080010d0f528c812e0805a9501a1d0801c08036e906faf8800208003e5a87294806c70f894003c080076d583b7480103860c400540bbb3c003e08001cf2463a0802a08058270003ec82401a4a0c043c08024f70684b4805a27e46000240806c9101d6e8801a49d134006a077b5000bc323b1800e2080015d30669c8018080079f1065b480f23c0c800052080289f001d0480f6080013307a1908056c9515c002e080157f00d0988008083a4a7000068801eb604d4002e3dddc00038080220f0221f0800409307800300aa088004e,
  0x38e1d0000c4dd4380054080044f004410806c080079f006738801a0800f6b03710c805a0b7d300046080405d0109bc804a951290019608000b514cbec831a08000f10175f080be080051100597c80ce03eb8800040402300012081048d0001a4802008068e100679c808a083e4e90001b880c69986d4002a654a2800181ac768000a10000fb0ed81c800608000350e0538803c126ab001682e22a000866537140046060a9800180806b95001d58803e080183b0477d480520779b800420567e4023c080e40100051481de080004961aac08074080031309ea0880180484280006025ff4003002dc8c000a0800137031818801e2460cc01385f519402601acd74001e0800c0b008180803008000ad04a920803408566050001c8805c080004f070c0080580800151080019106d2f1003c08001b702872880025eb844002296ce10002c080026b009db8803a,
  0x3cde800220800fa3041f4c803c126e1c00505550440088080002508000ad159a15039837b28400ea08000c108000c71f2cf900220800989001a4c803636c6d8001a05e96c000c0954d53000014803a0801eef0022c880c80aee7ff00000880b8b19b8801e00800af1001b788240080501d002118800c9172b0001e0800b2300738c80b408008f90279fc8002043568000ca1f0f0000408128050014588014080011901ac008054132b680078087f5bb0000388012119054048a080585d01377080241cda480006080679100114c80140806c29010ef4800a0739e0000e02857c000c0802fb3001e8c80300801655008344810e0589f0001e08163f100010c801e30cb380024104d100082080110502fdcc801a034d78002229ed0400cc0800097080022d02fcdd00aa080037700af58828e0805a77004cc48052080009708002a50bc419005405c5200020080026911846080040d75080054,
  0x34c48009a365514000208601cd000190805e080010f2052548164088633300006481420800b5700268882a084dba800ba459bc402ca0804ccd03d92080140bfee800724b585400241393fc004e0c9b900030080004f1f1e90800c0802e25001e5880122ccc8400643a4ea4000c080033505646c80061fd418001a1c306400be08000595e2258804e080059f10992c8032d98d88005a08439d90000a4800c083299900004c807c3f822c006e02b298003c1268e0004808001b108003c701f271008469e7e80066089194500007c80585b4c4c02dc039eac00fe0800fb500254880160805cd7009f9c800e080060d34ae70808a0f482c0042554af800ac49d22002fc806db800c408000ef17b56080c60800481005f7c81a60363f8000a7a1c3c002a1a0ca0002408015f700d998804a55441c002408021a1000f4c802a,
  0x836373000420800e5a6ee400a008014d50aba448062080175d08d68086583562b00078028ce00050090cbcb00004080f6796634004e080102148fa78801079d2380014080063d0036d0809408004450a21f8801408007450162e0802a05c0b400105020bc004408035710804048016080344501e9d8803641253c000e25b0b00048387160002a08002f501f12c802408015bb001634805408039950553cc801008591010001d4803603b4f00060114e70001a081171d00093480042ca594009006120c027608439610000d882280801a691b8f8883d861885800060b85fc0026469070000c0802221006fc8800a7a222400420801273000f00814c0801387004c788060d1250800281b5358000208004eb00de948036086e2cd00006880540800e8f00b74080246ecc780004040b3000540805a67019ab88012083f1630001a4805010facc00ae,
  0x80097701878081580801069047e7082d0b17e10017e08080e70049bc800881d45c0010080161b018d748002080004308e300800408008dd031c3880180892e930000a88054080010f022f20804208007b50050c480568438b0004e0454540102080009508001cd05c17100cc0800827005a0881c001ea68000604d34c00360324c0000608002ef00699c801a0a3d8000180b6e30007e080136707cfdc80be15cf7800e60803d2d00ba5c845a0c6d38004808009492ffb98813a08010c102c42c801c1735440078080035f013014803208013450962188006c3de2c00340383c400085209ac000608bed69000088800401ddf0001a0805383001f1c8036080c2b3000b30805405e22800280800ceb17d918800c01a58000060800d790c858c80542039dc0056080052f0037a08034080fd7b0001088132d358dc00020a37f0004056af30000665ba1c0012,
  0x2ff90002a01d7ac00180801b73014ca4804203aa780028084d64b0002b88024070e90004e0802e330364148002080078b003f70800ccab2a800160803167000d14800608003df176a6080fca08678006240c9dc003a0804d650003f0800e08000970ff934801c08460c00360800139080016f0da79100c8080184d0021a08622099edc000eb1fa400006089885700002c800474838c003e08161a100037080300497b000ae3a1cbc00100800be901e0fc800c08ffbb700003c800c08009fd131d9c802a0c2910001a080006b25f33c801c08007bb6f105c805409b39400d8190cec008c7c05d400be080019144e0c8802a07b8f4003e0800e873e32b8803c0818103000590802a26d19c00241fd59c000a080005308001cf079681009008018c703c2a0808c35f7880028091ca07000018801a1f912c0058080082907599c800e2cfde8007807242800c4,
  0x84cafb0001d4804801faf4003c0801c4b17f4e480da876418007005d7c8000208296150008a4800a0aba500002082ffab00058480400803235000fe4801a0a07c800540812bed0000d08006d6d7d4003a080377f01113080a208008830b6c1c85f0021224035209b3137000018800608000710534e4801206d428008645b0ec000a07c5a80012080008b0800359031525000c08002c54a6e5c8030080025f0219e4800208007c3023af880060828223000ea48004080050906c5948066107418005a3094d400ec08044230017fc8012080070901acf8804825604800125c5c1c009001ff4c003a080014b37302081d60801247001b94866a06d0e0014c0f17a800400801039112c3880200940e8001e08004272894d4800c080062f4b3f64800c02c684002e01c5c0003c096708003c46d4300012730944006808009770018948082074c580014,
  0x11274c00ec051d4c003008033a100301c80220802fcf002f2880c0032ce800d802929800e4080089b03bfa0824e08057a9001a6c83cc08d25770000148054080102109efa48022b4de00007212b55c005c1e964c001c5403fc001408004d50fc05c805a080069d01e430802e080004f02cd9c802c7c8b44000aa024f800440800095037a00801c08005b300682880ea08003b90ef46c806e080149f004ec8802408001df0371f0801e6ec7bc003414a2940078214c7400a8080819b0009fc80240804e5f00033c804ecb872801740532e000ba0289ec02160800ddb0f588084320804919003d8c801a080296507fca8801215cc1c006008018550599e480960848a8d000128800608015d7005a1c80300fd15400480808a490016f48030080188f021a6c80060800a75001b50802273b084003208019cf0fc2a8803c0805347008810800c039568001208001b1016ce48088,
  0xcf9514003c0800c8900200c805e152f88001e5cbfec000606b6d0007e80700c001e080063d005b9880440805b87016a9080a20805a1f001484809c0ea2a4001c019d1c00921524980028080242901a0e880180800035080013d150c7900140d1f30002810fb600032ce40a4001008027b3015984801208003a118e448800c581820001e080019101c0448060080002b3e2fec801808017f300e7e4810a8886a000de08001cf408ab487bc080ecbf005be4801608eec0003c0800b65063b58804a4125dc0016080492b01d9e880320800e0901cc64800a3282f00080083c9890001d0809a08000ef0428ac80020800cbb79ac38800a172c5c003c037224001404006c00060598a8003a080051b3bce74802a080035b00fa50800c151158000c0803b2100042080540800493006348806008004076319f88018080022302cb0880380800d01081ce8800608001b702402c807c,
  0x80028d172e1880c8080031d01b338805e080161530f114809803add4002e08336e30000f08116100004305497480c008065a101502c806604f92801860802267035a4480520800593040818807e0806fd3006c0c80d208012af015b588278080560f01b0e8800a080300d041d54800208001510596c0809a0801357018a8c801e080085d218bb0802a080026508003710111fd002a080097738287880380779680178297258009208fb1f5000014801825a3d400960800f6713a01880180807c7300a31881d8080018d0fcaf8805402064001280802af1085bb080ea01f0ac0022080427d0003a8801a0808f4b00023c80dc081122100039c81220805539004b6880d8257f3801240800029080007f269f11000cc63a9800300800cb390211880080689480076080396b019284800c08009a30150cc805cd7c4dc001208006f74997d8801252e364006a039b10003608043c7026ae486b0080521f0003d480360ac0419000008801e08004c72eeacc8018,
  0x803457017fa0801e083c9e500024c803808f314002808002cf008d9c802420eee4000608000f10156308008080004308002a10e5481005a080011508004e101404500041394dc0002a9c4c00010080055700492080980803e2900e390801008014bd03819080a232eac4001208008e1007f38800cc0021000620804fbb00515c80720801319000f08809c033710001808006bb0958c080460806dcf00117c8152083e1cd00055081d80807f6d00bfa080020ba83c001008000b5089d3c80180ac7340006124f80005408006b90457c8837a081f8670007fc802e08008410f6e2881340831a00024030d88002815d9f800240800acf5f064080c207ff8401360800c4100e7f08044a21a080034080106908bda08036053154000e085c9c5000088803a0801cf90281f4800e0eb2c80058080071303d2d88044084f6df00023080d2080025f00bb94805808b365700006c80d202d97800b6080022d074a0481a2,
  0x80036d00f08880181d0f78000c2786c00036ad28a4001206bed0005a08035770068b48016080010f08002770139b10014083cd01000068859a1ed0dc00160813427000618803c0809b930002d08012080cd4900266480380ca804000608012df01dc90800c08333bb000278805a0ea3ec0030025abc0070080065b01d73c81280356a4011e080739f00436880ba080016f0d947c804408033ad075e3c800c4b9434003408027c1005afc804e0800313016f80801208005270d0f2c80728ff5f800420898d4000208030710304d0807606d9bc000208001f708002ef009b01006617761400580800e7101cee4800e64d82800040800e6b036d20809208059e300ec3c8018a547ec001e1b9070008208047c3020fc4801e0814b0000608001fd677f9480860806bbd00044883ae8a3eb4001c08005d566fe6480200800d010640b486300c0cd40036da828800068107e40076,
  0x7cad40000a08001bb1b4a1c801e082c8c9000270802608097a5000b84805208186d1000180817c032098038808043ed000fd8801a03edac01080802bfd002d1c800c08217e700008c80d008006d90707948078931e24001a08021e9001fe880420801475000c9480640805957013f7480360bb320001402c2d800400803cdf0005e88074080138703abd0805e080001d0de14480140c6eb6f000004807014ee84003e080ad0000c187d0800b8080468b000d6882ca080035f0484ec801a080013303b1808018083d499000470800a080017f0216fc800c08007e102ef14804a0802a6b023110802a3f49cc000a09580801bc080092f01767083de4308fc00a80813af3000534805a0800a6f006ed08038080280d00a58080780d6d50005a0816d7b0000d4804608b51c9000030803e99fd540064026d5400262219c0000c0801d4100d0e88018ad8618001e18c664002208aaf8f0000188038,
  0x82c6b7000c30800c0803263001488845805942800400803db50013c88038086bffb000088800608002a5080038f0268f5005808034af022974806eae88400042084630d0004b480e408755e1000034804c08006fb79491c81c40f7e7c00ac080070928d79c803808004450062bc806a08002a500e0b881080257b8000e0800649003fdc8024080048b0f631c8060054464003a060150003007f350004e22a094003e08688bd0000c880220800f4701e53480862940e80018a48dd801960800a7f1d68bc8410bbe1b4007091ac94014a08000c50800119229f99003254ad6c00b4039bfc006c08390770006d4819623fc88001a08006cd0037dc80940800bfb0094ec800e08cab0001e5da16c00460800d8b0098e88006705ccc004208046cf0004f8804e699504006208119050022d880480b02a8000c211d90001c08053410086588002026b54002e1d8968002c,
  0x800dd30029ac8030cfd7ac00980800e270066348030564cac00106eb35c005a0827a93000060801a0bc4ac000aa439e8006e08023e30cf04c8040087bf5f000144806808017bf233d74801208069f7001928803a3b4504004802cde401f24069e00072080692f01a64c803e08009490dc94080e40801df9000a188256080290500201c8266026380014e080092f003edc800eb0c528003a05751c0036080269b1042c8800ed150940016080146f0010e0800e080215b00e9748042080028164730080b404eef8001e032f8c0052036228000656a18c002a0242e8003e0800a8100b5b4807e5d0fe0006408017f301f638812603f6b4021009c93c0242021d780018087728001e9c7e8c002a01c988002e082457b0000b4805c08005510174348034080089b001b2480b02a2bb40034081411100039c8042080024b0413a08048,
  0x248fc00a2307ff003be01d9c40006080016f08001af0a585900600803ab7000bb8802a5d2ea4000c08002f508003df00b4cd003001b834001420914c00060805d790082e8805e0801ad504479c80060802ea50015c0800e08a3ec7000034804e7d9498032e27db3c031408198af001114800c4034bc003685b080001e1605ac005a9a955000e804254001c2080b7d30039e480a8180001f405624801408000e5074d1480289644c4001e0802c930a0f6880140807efb000e90800601cabc002403e0e4004e4bcfe000a6080050301152c8032084d3cb0000b080240821d67000208801c0bab1000060bdfb4003276dd8000060802d6102158480340806779000f6c85b4080029500a64c80a80a1176f000014801c08005ad0d1d54806e9622c00060044080001008015410032a080a4080012500d618813c0858a950001e08098685550002408025970332f880e2,
  0x80684b00e740800ca8cdb801181fa4d8019a09f0d4001c080124004808000ef05d414807403265c014e07eac8007a42d48c0022080451304af40801a069ddc0024081def30000dc8028a8ddc40054623724009e08012fd3b345082e20801cb7044fd480a03513e40012080a625000288807a458bac001c080095f002fdc80420804ce1002298824c080b41700042082120800db7008aa48012080bb6100a52880d603881400080800175044d8c804808002330230fc80220801feb017118805025cb380082076fec00680809275009b84803a0e4de000625c1074000c0800425017e1c80cc093d8403b48830cc001c0800d8b59a2048026bac680000462a3780026080015d03cdac807608062a5001740802a2cba6400181bab3c0006022650000c033138004208008a50082ec805018a9b4004c080c019000c5480a4,
  0xe3b64005477d1e400dc08001bb00825c80020817d470006b8801c08010b11cfc2080920b925bb000004801c0808cb1003d448062080017b1e3e8080780803ed700a730803cbe1018003a24837c005a13b510007a088aa40012d4f1880034ac77900096080050b03d4dc802a080297507be70802a080c2d5001a1c80b4d6cb84001a0801885001400807605ffac0542080017f0fa0908006080100f0e7694809a316a70001a080908b001f0480ac02dabc001e0806c2b000558800c01b270000e6a234400048590a4000606c24000503ae2e0004208033cb002eac80180803bf5024db4803c031694007c080037700dcd4811a058f0801b213ecc40016080e3c50029b8809e1e0d1c002208004d5003c18800808005d50ca46880306517780022804aa4001e080064d0050b88002080173300700c801c0802cef00a9d4802401d0640002,
  0x8003f50800859003e29000802d3e8001c0800259d03830807e1b837c005a081eaf3000480805408000bf01e82880020800a7b0922fc803a066ba00066787ddc00140807e71001f5480480821913000de480c0091b6400220800f0b0dbd68800c08000130800029813301001e081007900030c8044081e8870000c482e60296d0065408003591518788030080238008c03a1f000042ea4d8003e0801f4b0058cc80545dab2c00060808225008d288006131b7c008208000c704c158800c0801dd7001710800208015830025f4803a08013f3008ad880080693e8001c080017b025410808633563c000c06a42c0018080163d00529c80040802333013d64801e0801afb0c2238800208ed07d00003480360801537004ac8800671a1fc00420801fff035f988084109f3000d808474e500022081860805cbf0007ac81ba5623e00062c456ac0022563b6800320802da900091c813619387801a6,
  0x3ec1000180806d5d003f60805a27aa34006e080112d0840b08288080906d0004c080c6d5f91c0034048aa400741579b4011e081fb650004688342081356100018c802a08003fd008bb080980800455005ae080780819e7d000710802a70e77c004c086f4c003e4c9d68003463d0e00042080033505dbc4801208000fb08001510369d900545c01f000200adcb00004080051501813880ea08588f50000e4806c080006702529c80080810a7100013480ae01ab10005a0800c5f2c7b3c80780801d53002464803ccdd9ec0238080099b002184801480b13c001e080d0ff0017c0802209286cf00002480c20325b800de786f2c00309870f402ee08003d1004d00816e07084c00ba06013000223f9dec0008087fa4d00002c80ac080014b080016106ab5500060800b4700304880121e5d3c001808001151bdeb48012080015d27ee808008080083f00245080425a6adc003a,
  0x8026ad05d3cc812e1df63800ac08000c705772080540212e800b6080a4e100094c800c0802c0900651480940e031c00620800971004928804008003b91019e8802a080050955770c8030038844009e04071802100800d0f004c48804202c78c01e008078d300f994802e048468005c70d3600070080178d0108c0800604f3bc003008003d100cda4801829310c002a0800b9b006e1081b208a0c2d00004481800804d290006d4801e43e2b0008a23be8c0292039c18000c442aa000180800a7594cb30801408012b5012448803a0813f07000c84801a08001b1136520800a080051b15819c810813e12c002a7647a8015808558d70000588070080337f074ec881100800dab003f2880e408046330009b0802a0809127008384801082c7f40014076dfc000a080872f00f0c08054080810500c108808a08038a702126481342aff8c00960e67b0004c02c1180024,
  0x800089c14cdc802610cca80030026318000c080091d12ec00802e080a9c1003b1c8032080047f02b540802208051a700090c8006080125300c2d0805471c86800241bd200012608076c3003dec8006c12768006801fda80016080041901f59c803c0802a89000c24800e1e27e80022080c3c700014480ec080108500113c811208012cd00d4b880c808006d3024208808a089aecd00008c80360800ad91642b884b4080015d04dd608200080003508d9a081301b45000036080040900804c802a080295d008340801e08d7da300003c803c08004cf00963c8068021f940006080043f0679d0802208019cf01151480140808d9100cb44815c080fe75000284800a24f43800240800f071e0930808608068590122cc803c0800851022154804e0800a31041ff08018593de0013c0c997801ce06f564001a052268012c53d640002a0ef074003a0a3b48003c080348b003900804208009c703ec7c8114,
  0x8018f501e9d8812e08004c1003344806422557c013408001390adbc480700800c11001b3c801e08014b114c700805c1c7af8009c080078d353db080d0081a5000d80800821004d40804a080370100043480908e20d4002a0ab6280004080169f1de29080420860fb500009c809c020f1c004a03c56003642c01a8015c080017f2a4c208014080134500d048804e0802195002824804c06bc1c002608011a7000ef880b4080cd63000d908046ac3fbc0074080a4f3003d8482620a61880078080ecc9002bc8807e09abc8100000c8032169a9800121a6da400240e9ef4000c080440b0008fc8078097b6fd0000148022080029302fe50800e91043c001875eecc000c08008bf0028ac80a001f7c4001208003df047d188006057bc4004208000df22dd1880f608010a30034bc80fe115bd00120b726f001320ccb09b00000484a808005a715e2448084080162500afd48048,
  0x8e2714011408139eb00093c80420218a000127bb7b400200bfe9ff0000048036083667700029081cc679ae80392081d4f10006bc80d80800a9902f4bc80060c27980030080010709656880100b31a8004a0801e8916189c80c64c0a1800460800f95005eec802a0804ed701357880a27043dc001a08fa20000a3dda9c007860b01c0050080259700f62c8094089a25f0000cc823a080137b001ce080660800065023e748026185638004c02bdd0005a0817c590023ac806e05d1a0004c1e7f08030e3de4640150354ed4008e0816cf30000f0800e04ac5c000a080014b091d40808c08006fd0065f880103bbde8005408047cb0012608068080c12b0051508114084098001808011a12c36a880700533b8000c0844dcb0000c08050047c6001b0518fc00274033df8009e2e561c001c0831cf7000324806001fb0c007e,
  0x80406d00039480361ce0a0020a080317f0046b4801608004e1249360803001ba8000120800757006ad4800208009f7040588801e2eb79c002808000a70f5eec800c0800e8f190bfc8042baa11000200841273000050800a080071f54f54c807a4748f8000c0800b29673cf080100717f000080807b8b0066e08018b2c2b000ee080408700e6dc8036080111517a108807e08109f700047480800804a4504325c8838080102b2d5f0480200800b8d07d41480228fecf8000c0804d05005fa0803208077e10008d4801c080637f00027c802c08044a102ea0c806609562000220404dc008c025e8c0024080022d1b1f7c800a08554b90000a880140801ad7054e80c0b43220e8000a022adc00121bab6000840801db70044b880143b941000580800f1731e60080265223440046029568000276ba04000605b89800341b6ed00200080aa4d00adb080120804b1f0017d48160,
  0x7ed640024045164006c0801edd001e4c80d2202988001808009e301e0e8801c03ac50007208006f704a454807208008bd0383b881220800859088cdc804c080045d01eabc80444fc7440052080004309f900808a080028120facc804e0800d4f0e691080440a4c380028262c38000e0a1594008e0806713000cc080180800a93718290825a0c108402bc0dae44010e6b05f80050080241704cec8803a0800ceb0e6724800e11d12800d20c501400480738a4003c08c20c006a124a5801680815d73000ac88032023104001808021f103220c80040d3bfc000601f6e00026d776bc006a08001b10199808036090d833000024803e0805b4b029948801e6218b400040802c4101fe24802c2014ac001e03f1c00010080005393dfe080180c65d000081ea96000900803191004ac0823e08093c700072c84c479033400d8,
  0x9a86c004406b89c002a08003b9c42020800408002f903aba8801208005e70366e48254091505100001c803c7a871400340800b650050648072105ac8007e0800a7b001644802616f3c000fa925b54005c37024400de1197c803d602fc7c005008006a300a34c800608001af60e500801c087b0b5000048805a096eab1000024803629b7e80066080474d00bd548036080058f051330801e71fc7c003c5753f4008c0805347007cdc802403309400540802cdb00084480280324fc004aaf42f00082cddb8c00423495a8013a08004cf12b384800a080143b0471c08008021bb0011236189c00ce1edf700126351afc052e087564700002880400554e800060846ac500003c800e510fa0003001bd40001c08046a9006e28800835f0f800100838f170001388006081177d0023dc800c06996c003c53496c0020,
  0x8f1b30000a05d594006604989001e029b530002a04fb6c03e40800841d47abc819a0800599019f4080ac0801b250124f8803e080fc410002748058080050900614480080800c914b41a4802a63f448001c20b32000560dd2cc00f608011e70751e8803a08029c3001ee480ba0807105010f20801e65ac54004408029ed04f4e4804808004a90988ac8006080094f116d40803c567cc800040802cef001140801e2148e400448fe48c003008015d701a8248012080165504e538816008019db001ab8829602a46402561eb220006e080ac5b008a5c80280800065080015b066fe50002080063d7b8c30802e08394c002408000bf08000df116c7d002c08001df07147482f28dba90002a03eb44004a0b0368000408016db073620800c08065fb016938808696970c003c08000f18df85c807e09d6db50000088028903948001a2e205c000408005031a0064804a08001f70096388016,
  0x80020902f97080ec0800d6902eaf88004082d683000150813a0801b2f099ab48006080a2bb0003d08040080018d594030805008021af00c1908012639e440070063e9401dc312e54052808141370014ec8034097c5c00860805d3100635080360800419520c34800c081f471000a3c80220800649002358804e4157f400064fe240007e07ba2c0024080020b0a4d6c802a080c1330004f88008080a9b100444880ae030904003c42010402acd42bc4006a0813481002da88018080127d4098a88036080719500381c800203d7f80088080007f2b8d3881da4b942c0074080029571fb9c80302583bc005e8cbbf0024e3574b400b2080002f0beb9080a401c978001008000ad0639488054027c6000365a8c04002004b0640018a95a94005a0800151080016f036911006aa686b400860d2bb0014e08013d500de3c800e080521f0023f8801004a3880014,
  0x8038dd05c0c080480808b0d0041f0801285e844009c080b2f9002b7c801031ee1c01260800871004e1884500800ef90032b88164086a3eb00010080a674df240032086078b000190803a0800abd143ae4807236457800260801c4f01057c806608000711b45a0801061164000a408001e7032588801608000a308002f501b84d001808079f300054c802015ee24000a01aec8004e0f075c002c05a554002e0804c55008ce88038047548001c233490007ebcd3e4002008004c113004c804e08002e7006fc881800801c271deb0880e8515b6801e6852c6c0474080283d0006cc802c08019b5001124801c08817c00246e2a6400a2051888005408008050350d0800e4129dc000c03ee54001e08178d50001408012083d90300007c803c08114df001f9c802a081587100299080541e6218001808000650dc2988010080cfa90015d880147ae790000a080a24300078c8036,
  0x1ed0e0002c08001f3080027700c4a900180a7f48002e0819025001164804abceee800340803c0d0088808018421bf0005a084738900045c802a08000f1d27f0880020862ac700014c8016081fb0b0001c880f6340c74003201a2e8001e08005a70096148016cb4ba0004208061ff0019a4800608006c52480d0800e08014a10011b48082080e63f000990807208008ad19c0d4801ec10dd000380802afb029da08112044ed401b65d615002fa08004c10429cc82a60595b0000208e4b400300800053035a3480301943ec00640800257633b94803208198fd0002e0802a0213f4005a08008e1004498802a0d7644001e01ed280012080076109ccd480228aa1a0001e1169dc0026276188002a0985dc0006080111501e668800a01f2fc006c084cb73000174803203f33800362d577c00421d2e88001e08003c700a7d48016080008302b6b08008,
  0x2424e4022a032968000ab5478400a408020ab00a87c80c4081646500018c800e0804505005098800c08000c5292d90800c0800aab005468802e0800e8f00159c80240800a8b0043748032b8b8900010080098f301a10802a06b78400960805c0f00171080120800511049f5c805a0800233080042d00859900900802e25000a6885044c3950016a080d493004a74801612c810002408021f5001b1880aa080092516000c801e080ca7500044880284828c8020a080062b071c6480360800aa930ea188024080004f080059904b961001407b4580072080077348d9cc8010080017f08001af012175000824038c00187f1f3c002a08010a3102ee0805a08004c7074774801208016ed179068802e850fbc00180aa8ec015c033edc002c79bd4c0046080024b01f2608032080c21100028482d00804a8f0014d4825e0808dc5000be0829408007b50231b88016082880d0000cc803e0800af10554308054080062b149758805a5b5e54006a,
  0x800bdd76a980800c2c1158002e08002d702efbc802008221e300017c80640a20e400da0b2870016e1c817c018a5264a0016e08061c70041048026baae58004807e00800d8082b0cd0000c882e602f874001208001d324b238802c0809f89001010801808382bd0000808048080a387000af08028080152500f5a080145bc86800301b1bf800485679f8004e08007f70110848006080022308003f10233e10012cbe3fc00120800c6101349880460800067037f1480120716e800062a99fc00448ad5bc034606a338006615f624005c08001cf1000fc804c01bf6c001e1e8610008a08001c98048048186038af0002c020848001208005c900303480a008043f1003bc4800c0e73cc003e080b4c7004900829e2522c400260800cbb6bcab88016081353700036c801a08000d308002ef0187b900be0800b470a797c802c08134d7000db480c608402f100003881de,
  0x222d380012079df4006608003592a0dc8801e0810b8b000384804ed1e260002402800801c808001e790ffd88104080024100f28080cc051398003a08003e5033a5c80f01c944c00c6726ac800b4080824300492081d6d4c1140004080138b00143480ec14080c009a08098810007e0810a01f57c0052024d080056085f9110002848042390b680018080166d0015c8800a08004ff0084b48002080bc23000910808a0824a3d00110c807e080003b080006d03bd2101980801733003910802a082b0e500010c8042080033d004fd880ac0800a13010440804806951002128306fc006c1e347c00469f178800127e327c002c0800b891c32ec805805c334007e08001a54deb0080141315e8025c0801d631b762080de08062270098c4813205be00001208017a5002d0c8014081f5d300059c8072080074b00ac90801e0804f6700d1e4801204a470001c080096b002b08805c,
  0xb64900002731d2c00160b2260004a0814dc700340c8066688580006c0f3e6800180285e80012080074b135bb4801808009ef00da9c80dc0801183019ac4804208244e70000788014bdac400028055f5000083081a0008408069e50016588036080022d0d6ce480580801b4f011e44802a080588d0221e8800e1756e400de08001af5962d0803a08031ff0527f4801860bc9400565aae400034087e6b900007882d201bd84043e080016f00ce488132027afc003608242cb000c98800608014b100ba1c802e080004f080025910c20100126b35bc00020838a070002a8801c08001fd05052080d408000a3039c38800c081354d0004a080280e40f0007e080035b0800815005a25007202f070007e0e1edc00600800b511036bc8030041e14001239ec70005c29dcc800340a9710000e0bdbe35000004809a0800871488100803c1000049031188801e080481901adb48012,
  0xc95840042080013d020fd880060830c0700061c800603a16000cc0802dd30005f88018446e88003c080085998a4608016080f87b00434480260800eed000fe880460787740018080a1750004148008080a63d0027ec801e252ce000480800d21001d308262034d04001e08024d7019ad080020a7c8c029a0f77d8055e02372c00120800b6f1aafe8800a081ad190001ec807843a844000c08037f300f174800608077ad001b30803c080015b080035f012a99002a0c50f40038080268f008a94800a07a400000256b5bc0016b85a50003e07e79c000602b138000a63ee44005408000c108000fb034f8d006c08011472c583c80ba15ad400006080065324bde4801808107510004a480d408009fd0df4448018080146f04a1bc804c6a269c007808005a701188c80aa089f241000050803608002090120a480220861d03000060805a08081a7002b8c807e12f2d000f008003ad04eab08600,
  0x8ec2a5000014806ca178e400660805c77001f40806c0801e2b001988807008005cb018588805c04bef0008208439d500015c8006d317c000ba0800e09006f3c802c08023dd0440a48042080042517605081d2080002f1160ac81c208027b30028c884c4c6bec0002a26b3ac0060080e97b0001648034080015d5c0274801208003b96647a080246a282800141839500042d38704001201e2480078102ce8001e08004c10242ec80280806fd7010c8c803c0803623001074800c080e447001f2c80122cfe380032082450b0001e480465bbc480006080008b0af3bc801a0800d4f0b19b88108a3d8a8011e080b63900380480a208000d30800277025729015019bac8001a081f4ed00007480300801b5503fa94804208630af0000e0807c080014b031c38809c0800a5731fe3082d673275c02d683a3d8002a08043cf001c2c80120804a39000d20800c0801529004548806e0d120c003026c2e40048,
  0x80058f2e94a8804e0801147004e34802a605df8000c035a800036081c30d000e848010093c3db000024807e73ffc80014080025937609080a80bd08000e8080038bad9a3080b6080474d00791c807608000ad03c34887641a61d0003c0359780016036234001e08007d323cc708030080013705c37080480808b1300ccc08006049d04002a097b60002a08013d5091a4c80440801183001abc8042080010f91f60080640803acd000a68803c218940006e0800e9b211fdc80061c48b8005a0800bfb10b0d4803a0866e7d00009080da08084f10032b48040080146b125784803820d0dc002208045c7007488800e0800a1fb5ea7c80b408005ad04508c80180c5fda9000004808a35cf000046080115f35a804808a08005c94949a080ea083ab402400809e870008dc825e080010d0fa770818688ce0c00081cb32c001c176ed400020374180030080559700d3b880185afe780042,
  0xac7a0000205092400465a89d000360d8b64010208225890013e0800608016a900f9cc88ba9e9c20004e0801837222e148016080022d080032901225900240856dc7000270807a02acec00460800e9b6e0190803242325400040e373c000e080004329bbf88010030678006008001bb0244c8800e29cb6400060878b2d00014080220806c5b00ff84803008000b508003a10192b5001e0197a00020081012f001d20801e0802b55006ca4808208047050052208050080ea35005fc0805a08050830051c484ae0809da50001b08282080c145002d8481c208007c30b1ca8803c08000c5029cd0806e50b42c001c08c7fc00020802327000cb8802808209dd0001f88014080011508001c90acae1002e080044900dd0480086ad4c40016080136d0014288044d8f80000160801aff0058d4805c0809737004d0c803001e94c0022023088000e084957d0000348004080f485000ad480980ee2040036d57d180018,
  0x8c0293000038806007cf8800b8080044509190880fe080135702b9dc807008001df061e548122080166f0c776884960942e4000e87e5f000220803d19000d2c815e0f6470001c08002572710c8800c35a60000020800ec302285c800a080613900b6b8806e08045110033d4803a088397b000048800273ec640064081ed150000848060069834000e09b810001c3ea8b80092a485c400060301b8001243cbc400282c0dfc008a080002f0b040080a8080095522185080860199040412100008326da80838c0acacf7000008802402876000b83db6f0007808021410078c080380804db30003108022084b39500008480da0800abd005ac880180802b6d0048888006096ba4000a195ca800200f6ea80016080222b00072c800e0800fad19fa80809a1b5a3c004e40a5b00032019eec00160800cb30271e0802602876c000a08002d70de6c08030,
  0x77aa5c017005ddcc000a0806341000258801e0806e93003ffc803c08000f101719c800c081cc5b001104804408000ad37ce04800c04c0c400b438a1b400580805b0f000834804a082e9c9000340800a08059210006e48026080044513a6e08078080396b01885080060b6b5400960800ce31b69e880a0080032b00b6288056156a34001e08c210006a9269f401fe03084001ec080015103bef882d6059f6402760ac7d0000c080007f08001a50386590026055b1c0018c1e794000c080e48f0022b4805e0820c11000498800608003d102a9e480081b668c0030080013901b6348012071348006638f66c0018080bb690001e4810e24a55000363dfeac00160803ec900061880200800d1f0319588006193a2c0010080481d000c0c8122,
]

theorem S0 : RSFrame.seg 52065121000000 52065121997482 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000404514410111515515144511555514514554510554515555154514515515555555555555155554144154555555555155554505505555155555555555455454554555555515555555555555555555555555555515555555555555555555545555555555155555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555555545555555155555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065120991808 0x0 D0 7539 = true := by decide +kernel

theorem F : RSFrame.finOK 52065121000000 52065122000000 52065121997482 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000404514410111515515144511555514514554510554515555154514515515555555555555155554144154555555555155554505505555155555555555455454554555555515555555555555555555555555555515555555555555555555545555555555155555545555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555155555555555555555555155555555555555555555555555555555545555555155555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065121 * 1000000 ≤ n → n < 52065122 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065121000000 52065120991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065121 <= b) (hhi : b < 52065122) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065121 52065122 RSData.cov b hb hlo hhi
