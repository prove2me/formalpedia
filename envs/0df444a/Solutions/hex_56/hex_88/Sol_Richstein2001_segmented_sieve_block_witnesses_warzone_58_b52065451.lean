-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065451
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:10:09.429656+00:00
-- url     : https://prove2.me/submissions/62aaf4cc-5afa-4e64-99e3-8cd73534e2df

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065451. Every even n in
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
  0x8009d96866b8805a080377501c7dc8002080062b1941e0803a083fe290001a4800e081f691000d9080643250680072080058f0a998c80240803229057ccc8036080010f0b2b90801e7363d4003c080ecbf002de4800208004cf0077d8801c0800f67024fc08038080274d0b9590801e1898b4005418e464002a080314301ce5880180800ae7015638806a08004c1293a9c80fe20d278003c0aa7a001cc08001f3441558818c03f750007a0800c6d59b16c8258a2fbb40250bc54dc017c08894790000f48018080019103aa548028082fbd5000084800666de4800360801b65004314800c080097104f43480140804e7901877c805816b51c000e0801a35000a30804608045ef0049bc80c808077b9001244802a0800029080007f0e0fc100d808099c700091080220270b4007e0def30004a033bcc004208167cb000f28800408000ef0100b0801a08028d900c8b4803608055c9008530802e0800277019a64802608035bf00fcb89638,
  0x804e8b025f7c80600405c4005237128000780811629000db0806e0aed4c004c080107b3b34b4810a0803c970037a88126080230300184483f4080062304430480263af5b8009c0801445007db080049da5380050080011b51b5b880280b668800f208000a3056b6c802226217000d2080521300c6b480080803ba700904480e208000b508002f5025f39002011a7d800940800e2f0bd3f0802c49259800b408003a1007690803410a17800120598ec003008002ef03b31c806803ab94002e04f99800480266580060081eb7d0002e880480800607018768800c04db80004e02010c000808053f300085480dc8baacc0146088b8950000d080066ddef4009408002770800595007fd50002080106901dd5880b4054650024601a11400940800581057c9c81161bc6100054080025700d298838a156fac00d608000fb020ad8801e0802f27006ce4807e08061c7000270800c,
  0x80135700af0480124a10c8013e08013bb00151480242632e400d2080378d013780803c3cd94800a00de13800240803a6d043080801e5eae5c009608003770081d880261aa5bc001008006790c36b4801e08000e30133508044080402500519880280800d030a58b880084b6838000a080195b007cec803c080b22d0005648032081066d0007a8806605632c006a080741500079880480804e0b007ff8803008001014c67e880062b1e14005608002ef04a8308036cf688c0136136f08045e05c1dc02a428d88c0020051be4003c07fb5c0070052e3c0012080003b08001078cd9a9004a08004c101966c80068a11c8000a08013f903cb0480900bd84c003822eb9c002a0a3720006a3d991400183a0bcc00480204fc01d024226c001008007eb00ba8480260800119413c8080280464d0005a081ab2d000bc481384a187c0014,
  0x800f003fa6195cc007aaf4ea80006081683b001c6c80240233140018080078d5d605c8084080f17b00024480900808f230006148058080020b014fc4800c080351700b5d4804e01ab6800b00820197000b48802e08001674a86ec8026bdc35000300801e250010908046080093540482c803608008db02db5880063209c4007a0306b8000c14ba80004228000054adf148004180000b2f561480141c9084001817e744001e01a4e000100806bbf0165c0804a0801ae3001954809a01dc58001408e466b000010800c0803fbf0005a8800408005b304daf0803e09982c003c0804955014d5c80ac083dc090000fc8012080239501a040800e11d98c001e08008051bd8c88030188a88006602f744003a01e2e800140800fe90225e0800608021dd0007cc8016083313300007880320214e4000c2d383c0094230c1c00fe9c3c5806b808015290030a88026,
  0x56f17c022c0800bfb0a953c80ce03e4c800600644d8007008027c50010c880240800209728910801e0805975012504806808234f50000ac800c080b1f100065c800608000e901108080ac08876490000a880020800b57036a0c802e0254b8002a084f34b00017480b408003058c826c800c180d5c006e2fa4d801d408004190164b082b801e200004008011a104818084f4080ea19000208801c0800a210874e08048080143300ba90805c0dadf8000c0472000004040f98002485da30005608008db0044d4802208000bf080013345a8c1004e080243d000e04802a0800b9301c1708044080006108000a70530a900940804d9501d2e080629a249400be39a4a0002008005a701d1a080346ffc78005c0802b4f0008808018267cb0002a54efd400040801ec7001134802418000079b81c48050a48ae4008e0800a610020108098564c40002eacb5340138026cf402f43b98bc000e,
  0x7a8f4002e08002ab017250803c2dd9f800f01af65801ee080c7bb0038b4811241146800900804e4f007038806c0800a9fba48c0808408012973081d8800c080442904956080380801999079450807008b5f0003c0872eb700019880322a2c5c0070c81ce4007808b0bc00e639c45801a20802b4b00168c801208001150296d0808c414bc8002a7cc82c0076080ce93000ca8806873a278003a0801c810008dc806c080289700af1480020800607048518803c08000892b10008010080547102016080420802ce3005f7c801a1f574800be08035710007bc803c0209f4004a0803001002ae0801017ef8000500800191583220800c067ca80010080480700169880b6081910b0000dc807c0ba2f40008043dbc00b408b1e690000ac813e0fdb1000363f545c008808026cb09234c81340c2a5c021449e1d4000c080cb0900320480422be798000e,
  0x4ed9c000a080009535b2008048d5c8d0002c080b8a5003748805e01b39c002001d284000a05e2d800422bef6c022a08ec5af0000108060055af0001c021078000c081f5d90014a08032080164504dddc8172080005303dc98800808630250000b8802408059b1000680808a51b4d4002e0a73700006080028d287214804e08004a308bd888062080013905297c85e0080131902b02c8074094526d000014801204b248005e08137cf00045c806c0585fc00201455bc006a8fd330007e02499c004a08005ad010060802208003b302c5d4807a08175490004a88018080079f46ccb8806401e6f0009603b034000e0b1088002e08001af228e94800601c14000e4080015d2006b8803c508380015e080061f072a1c800c080020903f2ec809c0800f5300ff64802224bb5000425666ac000ecb0b90002e08014992d2814802006d49c0084,
  0x28d79c000e01e2680040590f58001414612003a8186d300168025c00006408000b30c4398809c080003506ba008042087a39500003c80029c4cb800660807b5f001ce4801e08008c300e630800a0800a8107e59480ae08021af001b0080240240d80012080142f0094148044020abc005e095a9000b008019cf21575080b20800c5b12db2482be0802513000a5080020800b1105e3fc80880ab3fc005603f65000100d59300008563d20000c0800d550520a88004080035b01ad00805067d7a000220a3f5c900000c80fe0805b01007060802e08031ed00066c8146080008301ef0880e21c8fcc007aceaf800204020ab8017208054eb009ad48024080090711061c8038506234004e0665c0004608005e70d08848018b66484000608092b9001bd88060051bb8001430b2d0007208113ef000274804828d8cc00520800c250035588032,
  0x1a2bb0001808151c300022080a605e8e4001808fb6d100005480ba08007c32e3dd080aa096d8e1000014800a16b408002602e21c001608004690485d0800c2b3788001e081e02900008480260248b000180800c110034008022080022300a344803808059e900a894805e080127d0c8bb0803cc20388001a7a19c401320800371114b8080dc08045410019c8812e13a464030cbfe96400ee045ee801880ff058002e0551ac000c05c724001208001af025e308014088b68008203c75c00380804c5700e03c807c455f1c0098d02b2c001c08022a302313c801a078c200004080009718de48801e080103f005b5c802a0805fc500025880aa08000c15899548022033150005417245801880529b800ac366ae0008008003cb02f2608058081708700075080500805efd00083080ba080205f0077bc8078080364d000bec801c080017f14565c8048,
  0x800943002100801e0800e3b04a60480683a0774011e0a69f800500800a8500272880c47c55700170d4593000c0080008b03ea50803a3e895c0192034668000e080c499003514802208001eb38863880260a576c001259b8c8005e08002f92a0054818809b324051a0834b55000078802a0800949112494801e0808c270001c8800c0801d41055da0805602c45c000a9e57a0005008008a508534080780800287080031302aa31000a08048b9019cbc803603ad10005401cd58017c08001390fdc10802a781acc000c08001bb3cb87c8064080085f0257dc8008080215b0007e4801808004a301a9fc80120800167024d48801e0818ccd001eac80a0a55b8c004208049690059e88002672c940016be519800242c0220007e0812bad0000e4808008414c04360806db100025880ea30e0040038083e7e300026c813008100b50008f48194080044f003e0c8172051588005c,
  0xa9b6c032608001e700aea081cc080032900f738802c995c30001e080bfcf0005a4803c080005902cffc813602025000a80801d390a3d40800c6f37f800300857dbd000258802a0801e070015e48062080050b1d0ab080168fde04001e080f93700028880fc08005090039f0801a0802ecd0108ec809031189c0126510b90003605a79c003a0802a9d00fff08012470cdc003213fa08000c8bdcb005fa080002b080028113c325001808665c00220801369020cb880900802975035b9880de02469c0050080003d048afc80643bbd1c001e024be8004408ccdcd000040801208000c5016184802208025cf054ca880aa080772d001bac800435826c007233fdf8003c082b6b1000ae080b07ed1c000105486a000ae0c4f440032ce4f2000420801c81002024803a513108003006ff180090081b6010000a880140880c5d000040811808006bb0050708108,
  0x8001b70139cc800ac85470004e052cbc00480800a210042b480426ee380004e3ee3d4002c35b55c000c20c8c4001201efb000102b4d900048080009d080073701da610002073094002a08053230014f880284b8bf8003008000b34aac48805c0377e0000a0811b55000d74805a0801c4f0009a880320834cff00086c800a63b76000320800ac102075c8094087dc4d0001448098083f50b00059c821a08012530019b08002080305902b9dc800a01d298008aaa406c00320b4f200084080094303e6388046b39754024003609c003008009e3036f6c83680803ebd000adc807208080bd00af188022998e74002a225060000cd26e580024afbf000006080059f003ec480260a8d89d000008801e080e2c90070c4801006948c00782ac95400f205bf180004080042d02bef080081102a0000601f53400de0cdbb80016,
  0x803f59000cd08028081027d0032a0801e08002a10380f4806e0800517009538805a08040f902e48c803608011fb02eef8801c08079cf000930804808003c77b6c6080aa23fedc01da080076d01322881c80809bcb000a5882ee080404503106c80d008000b301e7a480960800095018ae0802408029bf010a5880420809f05000354803608000ef015dc8800608004d5019134806c080036d008fdc80120818c010005a0802a0df43400320800aa9315668800a0801df908ccdc802a0801e1700360080aa3f388400be080142113ef90804a08079b10029bc8010068e1400120893c8b000048803c36d7a0005a080c4b700264c801a040f78002e08b49e5000054800608003b90690f0805a03fffc012e82df80000c08181f10002c880281e0cd8011608042e3003314802e095af0003e720754007805968c0328080ff71000444813a08002ab090ca080120819ecd0000dc84cc080040706b84480320800a139cba4080720800c2505c4dc800c,
  0x807c93008d28807208004fd00727c800c08cdaf300002c81021db6e800b23bdabc038c084816d00004c84020800b9302a578800a080044f4126748024103344000e092ea1f000010801e07dbb40040080247f00078c800e481828000c1911a000043caa58002c08002a595ff00806c042ec8003408025e10975c0801e21132c00e607002800a0177eb80026080130d1157748022080640900fd0880380800ffd016af88076a7d3cc01da100e48011a08000d307d43c83fc495aa401f2080052912409880120bb22400440d8314002a080082957ccb880120801d390864dc803c08005ad01a2e48016080243d006900800c08001c1024c1880200801a3500456880c408018b3000960800808061f1002b3080a011bad000560804ed1005a44801e0802cff004778803c0989acd0000108042094534002a0805197016258804e08012530026d480120ac1de1000008816008011a709e0e88014,
  0x917bd4003c239b14004e0803c650008a0802c031738002a06cbd4000408001b7315c0c80d808023e300c2dc804e0801c1900ed6080060802db5000d44800608005db006138801a0801bf7129bd480300807b01004f648052204270005c131df80052684e04002ca2d99400040800dfd037c74802a082d33d000480802cb40a880126020a4c005206da58077408000c105265080329746140102085ec0d000028801c1321b000062179bc00720800da30c72c0800208002a552a92c801e0800623110a80802a0830c970005a4803402fa3c003c0801c8b02055c806e080060700287080047fce78001412bfc000360801ba700403c805a0917cb50000208010080930b005d00800e08048a103b01480a80806c8f00c0bc800a080003b493680806e08014a100959c801c080116305c0dc80b455a04c00a2035340007a07931c001ebe0bb0000c08034f10430888018,
  0x1b13e00048036c300024055d88003c08077e9000d50801a06a56400c60804159022d908046082258b00006c80240800a130022bc80068bf170003808280e7000140816008005fb00c180801201c41c002a136a580014080178d001ee08010154d40000e0aef5c00100800065542a24805065e33c002439940c001c0801db30ad2bc8032db8200003002c1a0009a08002bd0a84d48050298b1c0042080071301b2d88780080176300b518800a0311dc005a0803db5000780803e08008bd0466dc80d20800335004760809c02cb18000a08025b1000d8c8002042e50001c080085f075c48800c0805db90021c0807811eef000082140c00004a8dff8004e080063d01368c80547f03d4006208005030a6190806408071c90165d88008a6df38000c0800a63001ac0804e080091d41c22485fa25a35001ec08dcb80064080021d047850804e,
  0x81d933000120801e08024bb07a49c80a40800de5001fb4802e080021d00a80080f01dc52000360800b6f03b73c80142f85d4001608001cf1141e0803c08000e5080014b011e39003808019ab0089a8802809e688009001a4180062083b9f900005c8076080574d0054d8803c1d4a2000780800f5b26a750804a08000c71059ac803008004814e925480280800a611f2d5c82360c13c005740800c5b0021d8805008005510523b8804608011c52e068c800e7a2fd000602e1d1000060813ea100017c80901cf7fc001e1d71280012080246b0019f480880830161000204803c161e8c000208001f7011f0880460801b83002db4800c0800c2f457d64804e081180d000168800e0802f27091c7c800408012b30fc2f4804815444c004e118e78001e298374005c080597b005f14800a080008b080019906f361003608a53470000548060080139301a0f48036c701e800146a75600276208d44017a08008c349a50082b0,
  0x80443f000df480120e2bf8005a04a4ac010606895801a4080240b0905a08026046f3c001e0800e2f010bf8800a0801525003444800e0806ceb015778804c0803d19004fb08008087c703000040801808327e50002b0800c08002cf00c9f880221adf0c000ebda07800e2a3be7c006e08285c50004b88034080015100cd50803c082021b000078804ac0f67400d00800da300165c803008b6b2b00003c803208001c9080033b00fbe100360800be90017cc802e3a2d98009e080031303f644802286e57801220800f950728fc80962aeb48060c4398b0001c82231800185451a8002a1578fc002450b464001808ed34000608000d3045150800c1c447800025d8d340012492d90016808006c50252808222020254004209d400b000008802405735000ca085eb0d00014480021031180010081e60d000168802a0800fa7001d94800c08006a302f4fc8036,
  0x8080a500354080503e6e60001208082b5007a5c804c5fe08c00200820381000244802a08001150174b08052071acc000e0800cc70130f08028039b4000c27a551401d409ce04f000014816665c9e802963bfefc00645f79cc000e0e9d980028059dd8000e1ab39c005208df18003c6c0b10007208006470705fc8056ba9fa000ae080f47500066480ae2daf18011405b1c000460810ff70008dc80420803b23000ff080d49ad42800160801ead0019d480420280c8000c1770c000660800827084264803002dcfc007a0802b550040a080820383ac0008080118105984c805208027e300139880080800305429698807605b55400ea084d38009c08035410027608278080111500b15081540591a80050780548004208005d109733c80fc090bc9500001480760800a1f0e5440802a080079f7874f480ae0281100062,
  0x807aed00784c800649939000241d5f2800040811e5d001560803804f670000408000a708001c11de339003c0802e1902d9f080180800397499500802a080004704d2bc80900816ba9002874820041f3fc0172080037704d058808408000650b3b20818c0ba55800600809283000b8881320803ee10065f4808608b4829000068804e0800a9305d9a4808e0a58a000540818a7b0000a8805008050ef005288800608012b9349c9c802e080125f049c508030041070011008007c92fbb108094026f28000e08860e900007c8024080004f03788c800c085e46f000064800c08122c9002b9c8024080c6970010dc81000b3d540500239af400d608001392f46c08014d34108000a1ef9e4003e08064c1002378801cc990300006206e5c000803a2340028687a14007407f03c002a50c468008208223d90002948084080003b0467ac82b203db1800a8080091d432c1880201049480034,
  0x80406d0014b0800c1a01f8001c09e6a00002083bcdd000514806601d7d0004c08008db00cfd880184d15b8001e0b19e40006715740005a080410b00075c802a0800fa70057a880b4149010003204543400220802cef008f5880ae08010e7004674804a3db308015443e5d0002a0525fc0068080102102bb7c81684c862c03ac08000efbb398c80fc0802fd1047784800208608bd0000588016096984004a08018770025d880340eaba0001408597490002a8803a08000b30391a48002080157d000c808054080017f50bd18803651e174003408024d700120c80e00800f291ddc1c802e08fa48000e0800e4b01970c81120800be10692e88006081f4350005c480380800abd00d534805e0800241358fb08012c4d3f4000c080156b0025d48038080a17d00053c81840824425000084802008002f50089bc812608dfba300001080606a2bb00028b79c6002243e211800ae,
  0x8004cf3d65a08010080139f1ac280804247a114000e8de4e0006a2efadc004408003050096ec800a0802135065250808401efa80026131a1c001cb97d8c000c0800745156d44808c091ed401de46a898002c081a245000ca081f20801bc500178c80ca0c73c8003608032f300264c805c080e8e10012ac80b208003a101ff20804a0800a4914336c80340f9384025e157638013e0800989391a9481380801d69006e6480080800bcb01b0748006091244b000020806408bab8007e080006508000a72902d500080806d2500989c802a03cb18002808020e30016088002080457f00140c807008145210008c48092080ef710003208054070ad80004085434d000030801e2846f4002c080d235003ba482d001c72c031601c53000b610e194005a15101000124fe34401140800827005e3c81920803631005b408028080006544d090804e084f15d00018c802abc3b800008,
  0x8063d9004434803008004eb1dbdf4800ebd9460003c0800a9900fd1880062f5f4c00b40800745003ddc81c808009f700172c802208055270004e081880800059080028d07b89100ae080055113369c84f27c583000b4080864d002cd8800c0800ae5008170802e5407ec00783ed8c4005a08006f103dd708056080ceb70003dc800a080cc41002610803c22c90800060800aab0042cc8066080023b080040700c24100380805d0b0082d08022080b4e300066c803208b2b35000038800a0800b1574d9e4800609549a5000018801808001bb130ab8803c0800125080060d01eba1006c080247f002328801e019f1400806f5614000a080198115e418806004888800bc0598000078073570009602f164022208000ef0c4ba081f6080dd7d000744814a0af320009e080ae670077e480c408007cd00903c801a8903780106081cfd30000e48278080617900c6dc80065678e000640291a80036080018d01de74801e0d61100008,
  0x80120d00bbc8804e0802c5906eacc804e08004935fe6508026606704007e4e9d4800aec6a5a402262768400554155408002e6487bc0050208714000608051470006b0801c2d97080030080025900ecb8802a024d5c0056c108c8004c1543e00038080089f021d9080ca08016330b358c809c09014400240800f250853748006080016108002230112b1003e08005d1026c24800c080135d002f8c805e4f3200002408009591d5ae8807408017a5000d7080120893ca300001c8052080009701d808802a0802cdb0046748060080067f003144801420e9fc000c0806997001324800a152520003208028670053d48130906d7402840800bf507334c832e769fc8009831631800280fd87800920803a630044fc80465b90c8014a08001cd551e1480440809f3700d66480180805ffb00034c804c080108500633c802a080019108002d7031bf10008058100002e17bbfc0024,
  0x8003f5025cc0813c0802f4d06bf58810408007bb03f5c0803608010c10940c4823ea73448016a078adc00700801a51001434807808851d7000144800209689000d0022cb0007e0801319025f8c802008dacc006c5748f40016080003d080006d43b75100260800407061f3c802208000610800071030241004e080008b77388c801e0830ddf000078800e0879ab9000124807203b88800be40d16c005c0829c40154080b6e10070bc807208041f901d23880800bf878002a681db4008a213640035e8af3fc03320892b19000020806608021410006ec801e35add800600803209016198800c023fc0001008a611500006080363308f4001a080046903eb00806008004bd0fd3c080120a0a6c00100834bfd0004a4807209829b3000018804e08004190116ac80480800cb30a2a5c803ec7be5000360b2d0c00460800f5b02b42880ce080050b0120a4809c08032f9005a6480540b0744000a,
  0x1062e8004c9f06f00030599af0007408079f3000518809408006a17b58208006acc6740006913a28002c1ef2b000640804f750276d8809c034a70067a080f5c90051c4809c0357f400105e0d7c00ae080138b01e0a8808c0900945000010814e022cec00440adf84000408008f50ab564802408000472c5e0c803037d3940020083857500079480342bf4c400120784b0002c0e5b680006080044f33101c80480800b7b00b5b48012080001f0e4458801e0800dff004de4801e0803ee7001180801e01a2340016c625080006080048b009414802c08006cd0092b4803a08001b11fbe40800e06ba2c00dc0b59a4002c041954003408006d3032c1c80d4282464000a0805fcf00e7f0802a08012b3008274801e0805b2b0002a080ae038034005c22955c002203bbf8000608003d108007eb003e1d004e08000a30161a08114080047f028d58817c,
  0x2b01c00841a6684000c0dbd34003c0833f5b00082c808a081cb9b0002088070095e719000018803808caf8002a6c5c14003602b738002802851800bc0800649063d10804c32ff58003c0800d85007140809026c6a0005a081437d000d2c801a20cab800040479d0004416131800bec1c26c00b40800371011a6c81d6066e68009a08011e700498c800e09d628002402870000ba91b02c001808003dfbdcfdc80180818b1500103c80283907440048080f0e900021c81acacf8f401445956840262840fd8000642f9fc001a0cf778002208109f70033b480020416e0003608094e70006648046095dc5b0000188080080e7df0005a8801682cd1c007408000ef08001b1019eed000a04b000002c4fb148007e181c940070019b240042087a129000048802c5014700076080046302cde4800e,
  0xa0210c001c08038e1002c7c827008004eb0c42e4852865c094013e651e400098080685d0013f0804808004e100f9808082a2f1ec00140800c7701330c8010081e8ad00030c800208006d900355080b208001cd44ef44800806e8f400060814863000650809c08012792efc4880480207680016080a64b00039c8014507ebc0006082885f000b18807c080037136ca50801e4f5abc0014041ddc0010080549d00198c80a4088537f0000bc80783946cc0030081fa2d000a8480341b20dc001a0802ba300c788806601eac40034080011508001a300d0150032080020b008bc0801013c86001bc458d180074080146f00244080300801e13006ce08006082976d000a348078c4a6a400640800be90299c4814608026830154f08096080004708001af09784d0136080029513b25880183e88a8009208004490f6b4480cc0829c2d0002cc81f008001fd012d2c804408022ed02508480640800d79002c9480dec332a00026,
  0x5d184009c0358fc000a080006d0268c8800c0800653527e208044080177700191880404df4a8003e89d5fc001c0800083080011b02a3fd000879223c0018083346f0003ec805e08000650539e8801a739f54004010886400d4080c22100033481da86f338004c0800047061800804e08001f701203c80920801cf300094080045d07f8006e0f2644002e15f30001446dc7b8000c080011b013920802c06f0f8001808024b503c248804c0802b6f0770408060080004f08000e90dea8100305abfa0008c0813fff001808805a08002d7012ba483b804428c01d606bdc800b808004bd090c4881400faf8800100800757097c98808027b128000ad7619c00020626b0003c0be4d8000c08000a729d280800a08006790246b4805c080eac70002748036106ef8000408190970000c08078076b3000b6080aa6b0001dc801808005998ef1248004080018d0143dc8044,
  0x80125f006ddc802e029988005010f618014e17d924007a08001bb009178800c08009fd124f70801c08028d5039468804a26419c038ad270d00138080f21d001ba084c21be93c000c0801fbb012344800a08001852e73d0802a0262ec001201c428000c39f5a00012082a6af00033c801e080034702f04080026004340042101288000a08005a7bde124801e08005171a3cb88048080013302ed28800c080044f00d7408026080abd70001fc800602dbf8001808016691da658801c080146b340f80800c0800a61006438800608001d30800223070b5500cc08002d700705c80060806fe9014d7880b008132cb0000e880040b50b00018080015d08002ab03ca21002008000b50800377054461001e068df400886c870c00447990e4004c080028300e58c809608005bf0156d882d6a2491400a412317c00c40af6a404da0800527991ff88044d250f00018120220002408020c503db58802a,
  0x1a0a84009c0800a6f023724804a0804e19001e1080e80800017080001f3b3761003e860a94001c856d1c0084031d4c01c4084d01100007482e808015c5002a7c820808013eb38d51c803c548ff4000208000a708000b30170c1000c08000c5015728801c0810cd50000f08110080254f0867b080a608da5c0006080038f0094c880060801d4b01caac8044137bf4004074d21c001a9027b0007e0df754007e080da7d002fa88064062bb0027808007cd0dd200803404621800085f2fb8004e081fe7f00049c80520f262805f60ad77c000c01cf34001e08040b70010b8800c08017b30a07b0801e080a511000c64804e080003b080008354d829001608040910005c4800208058d50009e880402ad158007408028d902f480801c081979b001038807a0800c959178fc8010080091d410154801e3b08f80050080229f003368801259f53400280a8480f00000c80560929480010085d4a50000788062,
  0x1eb5000dc2f53f8004a0228ac000c080db25000494803c080a0ab0009048046080cd3d0023b8800808000df080034701ac39020808e812900001880bc3a895002800800061246d50807203122400324e60e8004c080446f02e770808c040fd8005e0800b47001a348072080065504ca888146322784007c05397c001844a3fc000203800000180d81100048080118d0e95c08040080059f01cec0811c0809faf00357881440800017101200801c04fa88000e0898f95000094804c0803d7300f654807a337a60010c080228700133882c609d10c023e08046a9000c008032080fbc00181775cc000a0803ab701720880241a961000060800397080059500b3c500c60806c19000f18805a080067903c81c8174bdb76c00b6080065b09791080820803541000f24802a080074f00715880a4c3af1000ae084d12b0003dc80b2080149901e2d08050080257300235080366920a40004,
  0x801da5038128801808064750002c880303d30d8001e0804859033a7c80120800d3f20e5e8801e08011ab28622c806016ec44000a08011590440888026999c7c00340801c81005d24806e0809ca300dfd880060727f400ac03683401ac0805e13001cfc806c08241510001c485042eaccc01c805d43400d80805c1d0033ec80060812193000dc080280819961001770803008001c1022ad0801a05ebd4000a9403c8003804deb800040800935012210801e279f3c00420a8ed0003c03739800d4019df0001c2afdc8004e0802fdd005bd480fe07826000e4080077300a4d8800a080494503465c803c0800cf1090dbc814a08000fb048828802008352930005f882143f3ff00144080021d2842c882360802b6900234480940800335005874803805651c000c08006170086248028040e8400360804b49000750803608bc74d0000248150127824003c20bfec000e,
  0x8002ab01065880280800d3d4ac388802a032acc001a080035509f17080281cdc4000423c1f4400f6080bd5f0096f0804a15dcfc0046a1985000a44294580004080152900d2608110080002b0c22c0c02e08009770c00e4802ca8d51c003a080032b005688801a080863f0003dc801e0c5db8001e080fa9d002f9c8004032d9c0014081fd8f0000ac8052080402b002178805a08014d52246048018080076d0047ac804201aaf0001a9149d4001602d7b0005665ce7c0226080e219000c1886ae080204d00462c8024080390100590480325283d0005e29310c002c08000bf08000c70227e500120800a993d835880542f221000360800b9301b484802208022a300804081145fe158001a0a2a24001c08005cb0661bc800c30356400380729d400220838ab50003608030080036d05c70080260805ea500788c8012067db000703275d00090080dd690003f0802c,
  0x800bdd00200880e440eaa001aa048a8400d80800e2f001054801c0801acf0e8df480780354fc00140d8704000a080036d004cc880140802fb3098110803c095608001004285800060816fc700012c8032080040900c5a8800497200000b008009eba26b608022058f2c02c0080191504c274837208137c90000c88004066ff000062a2f4c00120800ab50a2240803c08065c5003df8802008002d7128e28802a0800d011a6744800a074ee0002605260c0036085dff50000988028080033d02aca8800e0801a7d0020548046080102b04419080c013e9300048080041b4afca0806c0eab2800083cc1d80016084711f00003c80724fee8800ba080052901091480ae08005f311da3880500806f9d001508801c08029e90150c086ec1b1238003a08033c1000d448002097a4d900001080420821c4700008c801e12f6b000340800065032ce880b6080d3b100273480240800b9b007b348096,
  0x809a4b00fca8801208009a3004ecc80388c29b400ee0801d23011ef881a626f90c0096080094f375da0803a08025cd00618c801a100001716052880fa5e362c0006822a98009201d9fc001e022cb8000403cd50003608084410004d4803835f60c0040080072708f7fc8056082ecbd00033880060819a6f000154800a0807f3100034880540800b7b35424080060abb940084080de4d000a44801e18ec10004289757c00420801933000a6880c2091e140750080006d752614800a7a4bd00026a65c9400180800e3500ad1480520800d5500309080060802333000ce4803604a748004e080dc9300018c800208007cf025e28805841725800060819b230008f4801e178980017c081b5d70002688084080050b24a18080280824a3d0000f0806208e2acf000034809c0801bc5001e44801c080268f002e148024081456f00063c801897968c0002080236b00088080760a2bdc0116,
  0x841d5f00009080320800f6700b7dc805408059e3001bac809a084a50009608210a10010d48030080115f02252480127fd2e00006043ac4000e3fc298016c080028d08003290179a1003e0ad5f400a6da3ce801e008100730002588008055298000c080545500389080a2084f6210001948460080015b0b5a4c818e08039a7001450801c080016f00e5f8802c2f12800034080f1b7004de88050080081500e0788004205830002a08005c904a7cc801407939c001c0807105000bc480aa08036e302496880060d375400780800b5100b7c4802239040800aa080048127e6b4801ed6fd48002a4e19340022080098f02af008030080399b002520804494d5b800643617d0015208001e7015bb4800a08327050001c8811408019930044108146081d647000154816208003974a9c6081d4c8916800160800f4f0069548054231ef4000208068bd0003208118080055d002c108078023280003c,
  0x12aca000540801d6900816880462be0fc0080b7efec002803740400a801b0e4002a085571d000318802a081576d0020f4806808036b9000ecc814a0800bf50019c0816205bde40034080013900f1bc801e084ac8002408000df5c15708108633d80001402fee80006028384000a02140800680801b2f007ac8803a08025cf06942c8008587474001c080440b002d9c81380801b6b003f848350081c26500165481aa0805803007e98802808000b3080026909169900120801391001e0c8008080014b04dc24800c0ae8d40010048204002a0800d3f006c4880b4780690000e2ac674005a080092f032b0081ea080ebb1000b1c81f408017b902252c805a28bb50001c26d138000c63fe40001a039bd400be08078a1002490802058f37000341dce680038084f5c70001b880a808000b508000c108b1f90096589aec006a375288008c029dd000a0,
  0x80033d080085f00502500060809ea10004408018126310002e0806d25001704801a0808c53005f0080120803f670013ac80600246c4000a036438007208069bb011f64801a0590f0007e08685af00008c808408093b30009dc805808005cb0323ac806c3e757c00504640fc00640917bf9000024800208003550050c8800a08428b700056480aa4a1d70003650e0340088080114516da3c81b68a196800ce080c2a700284c801c024ccc0048080002b5fc7cc81bca5933c0014073964016c081181b00033c805c18dd9c003c08004430070c480ee1896c001e808000f10362908058095dc000024c3c7c00468331f000c00363900026145b04001e0806011013768806607712c001c44abc4008003fed4000a0800647090f308258097e60035c080b0bf0001e8804208ffa3900001c801e080089b9073b880100802cb70912a880020804b3b02a8748012,
  0x800955002ff0801e0441ac00161d87e8003008005f347bcc8805c109d9000580800137d8a8c0808408007b500baa8800ea98efc00360286300048080be21000b20816640e7d401920434d001e6080316700e57482101c344c02e808028d5001c8c807a158780001e08b2640006a021e8003685789c0024080aee900085c802a033170000a09361e900000c8008081023d00143c801c0800a850037748002087fdc50000508058063660000e316114000c0800c61042a1c809608648eb0001c081080546d00070080218500807080fe0800af10065d480580a9044002ab1e9700032c0d8dc0054080f94f00028c81960802aeb00f918816e080468100189c806c0804f8100acd4804841e8e40002080299b0065f08066084f80b000074801808731c004610636801082123b801fe0802bcd0018e480c602e950030202c9840030,
  0x8353b0030cb8f4e8039c08013ed010080802c882038000c31ebb00066d6bae4006c0b5edc005a6723e80082080001f08000477e67ed0030095974300000c801403cf740046080005902a960807e080076d006e4c80b4080015108001f300c9e501dc0755bc00404c9eb4003c080122b01731c80440874a97000094807801ca6c00062c1e18008e08013450025bc80140800c114435f4800c37f694003a08077210019c880da0804faf0005cc801e5477c8000c080049d018790809608024bb02ebbc8018084cebb000124807609f168000801b788000ace3de40018080bb27009e4c80140800ce53322cc806c66e94400300803f0b000b2c81e404d60403f6812280020ad3101c000e08098dd007510801e0802d43094754802e0801ef705c9b8804408006cd0789d0802808054110143a081e20800a619c818c80220800443059bf880e608002f5080052f0096ed001808072f500ca7c8036,
  0x1bb3d000c2081f7870000f4813e08bb5d300005080a013ad30003e080241900ad74809608aca2700005880460993f2d00000c801208001c14e6948808c080187d10c700801c080048b02a85880c823b9b8003408284b1000e10800808100010025c080720815fe90000ac800c2e6ab4008ab90b700010c5faf0002c03d4d8000a0800a6116d12480600804fcf00039c806810a10400c0a2f584056e0800be900a5a8804e20bf44002ab5996800900810b9b000df880020801efd0109b4804e2810f8000c08029650334f0800408481a5000318801a08545e300008c805433d2dc00180800239023c14807209fae8003c08028bd000b00800a0ba69c00bc0521fc00180800d3d0035ec816e08cd98000aaaf94c0048080030501038c8042d76dc0001e06e04c0020293f740004083051500015c800e035f6000280802f75093a50802a1311cc0096,
  0x41ef380002837c7c007e080079f4c6088809c04ea10000408083d5000558802a0801c13005604807a0800397009d4084ce02bef401ea3fabf000300609f00036080183510a2a4801a080dfc30009b0805808001a30c1560802408000f19340f8807436989000642090b80012020664000e01d1f800062a1d8c0010080035f01283481089f9654013208002333077b880120800f95010e9c800c0804d590029c4800e198dd000041b92880044a5e920001e0800a970060f4805420248c006a0e92c8006209cb1c100001c80060b00203000008805408001011d11f0803c082c90900024880180801cf3019fa8805208006531dc154801e1886b8010208092b9001c2c809808003e507afcc80a00810d3f00386480ce0803277001bf8805a097183b00001481fe02a32801300800e8f00ca98804241373c0138080048100f06c80b6080010f080055100e619001203bc24006a,
  0x8459d3000454810008002f900570c80ba080a22f0054d882d008110bd00052882661c658c005801ce54001e080d3a5000480800217945c00185b40a4000c0808d8500044c80123124100046080006b08efd4802c28edac03b421398c001208db2bf0000208064095fe9f00001880064b49ec0036064c20000208013490057bc8016080010717d0308008080be9300046080460800c072992bc8002196fd000a608003e53e96ac806608016db074928808a080064117a15c8050163a9c00de0802eb700ba68855261c96c00840e94f40004080da7700015c80240808b07002f4c801808002c50f37d4803878f0ac000a9d1b68006ca189800038080c2cf009670800a086ead10001448018024294002a080094f002d18801208028f70007a480240800f0d0b7e64806608004eb26a8408026c55d0c00bea97b98006816d3680174a76e40011e08002dd0425f4801e,
  0x1246380060080015b08004b100a7e900360803ab7065b2c808a080871d0006188012083d05b000084801e080d483002a1880c20809aeb001a6c833a2860800522080006502bddc813e023640001e0800d550033cc801e08025cd0009d880620800aab001d6c800c080033b006e8c800c025304002a080244d00bc00801e06da1400720800ed503b020801e08058730034c48016080150503ed78803e0803bd7000dcc808208095b70002e8800808000e308001f7020789005209863f100000c80980801a35001114803a08005090049e0807e08002932241fc80f2080005907814084802ddb40024c080009743e1588022081ed13001434800e080543700a5e88016080132d004bb4800c080060d1a019c804408000b5080010f024cad001803f68c001c1776e40020080803f008e648046100548002408000834cd880801e0809faf0007bc820c08033fd072d7c81660807fc900dfe080080800fad1ddcb080040c070800d234845c000e0816f9f002ca880040a6080001a,
  0x80113900450c828a0b03200072082734700021481ae298c200048022d10004a33e0cc00040800a6722b53480203ba26c00304743c4001002a00c007a46c940005a0988dc03a60826c810000c080120840bb500015c80320800f29183db880060807f3100098c802408008f9005b1c802e08000c5075a08800e0802e1900adbc801c0281dc00440800f4f03631c802804430400121f75680038093b1802c40308c0001656d294038c11a4ac0034298cd4008c0811c3b0005cc8054080260b003934803c08e39150000448040083f5d1000144801a080025103b04880180740c8008809dc3b9000018805c424ff0000a080002f08001a34a39f500c0085eb850000cc801a080202d012c58800a0800cb500b28c804a08011690c7640802e06de9c003808008ef1b22c4805408007e100322c800c08095390001f48034047e5c0006268ec00018081e595000150803c,
  0x80179f01f5d880b02ea458007008002a52d958882960801f0d03e71c81b43197f400240dfc5c004208004ffb2c66880f8080035900e558808e08001df00f7bc803c12d3ec008608002a10096e88178022c680014030c50001e083105d0001048036188ae800240802f4b000fa0802208535af00018c80c216d228000c08005951c9a80801c070e78002c089c3c500007081fc49dce80036080013700d7f480322027d800ba9d4af400540bea5c009c01bcec007001a04c003c0800e3504df64829a0803871051e8881262bea8c0002078a18002408007cf0025d08066d1f4bc0030080a5850045c4808208005ad475680801408003130ba748805401f1500010080006708dbd0808a08002511a4f84803c0801421005a0c80500800425004bac802408a589f0000bc808201cab8001808065ff000a08802a08001671ec594804a08015c50a0900806008004e100e7408166,
  0x321f4001e0805047000550803a08007db0aa6648002086d5f7000028801e18f0ec002a082d680046080108706657c80422bbd9800200967a8003408000670a0350800c838518002c171160005a6035e40066080001f08001070a1fe140160d656c008c0804a5d0112f4809435b9d400080805c39000fac80540b9a27300000480300808cdd007f1c8036162b9006300c1d300046cc014401d6080078b3562e8802417bc70004604170c000e3b98480004987d20001e080277700780c804e080003508000b52a2809002c08003371514308028080032b03e2e0c06e15df54002e080013d834ac881206274c8002408021f1004020802608000c10135a4801008001f300bd6c802c14d1b400880800bdd001e8480600805d1300440480061000095256980802a0275dc002a0807d59008898803652c3ec0036080000d11100080620800d8508bb14804670ebd0000c,
  0x81c1b30004e480a059a5ac008608007cd00bed880f00808ba3001bc882a0021a580012082e8c1000554803a0802285005460807a049bbc008827912c003608029d701e15080d2019ac4002a025818000e0804f630007048022080013704c7b8800c0dfc80001e09c573f00000c808a56bb9000d85a678000a217172c000c080012508001c90511a500120800755004b00806c08005db076f0881be0809da900eee48010080035b543a44800c2ab40c0008c62b7c00180803acd027494801c275fac00c6080005905faf0801e080206904914c8008080011b069614802a01ddd0005808000c10d2a208066080005308001611038e500500b69cc001e0801bf71c36588036133cdc01080801475200fd480de080017b08001cd0175c102080800e57025530808a0804e05000b6483060800071023430833c0841f4d000168800c13ff80004e55c5e40020080164f04663c8034080413b000c9c802c080115f006704800c,
  0x1a5584007e0800061080028706c571001409210800580802bf30a81c880c812e818005a08011d1009d24804008066e3004f8c826008000ad73f9c48034086fffb0001d4800201f0580022044754007e0913f80164032e600048089207d00007080100d45b0007e08276400b0891a0c03be136bd8002c09d600003408000a369d3f880122f3f4c000208006fb04ff30804e082097b0004b4801e08002a10112b8804e0a1bb5b000014808208004278a6a38801896a42800260275cc004e08001cf0780a08052ae356400060803b9b00c930807e409c4400620805eaf000890804cae8dd8003807b44803a20805e3101d21c8090864ac40016080003b08001bb0f7f09004808014b722bb28809e1b4d74000408003a9004af480560800be9008cc8804e05a5e4002208238e1000678802408001750ed330803208005f300430c80280802e25032f34801e0f66c0006e,
  0x8192a70000b48014c863ec003406e784003e08036b900058080300aa260005a080431f0038248024b4bce4002a0e82b000be0e3db4000e09e9c8f000008802206791400240591240056080020b2b7f0080400800065050b808026080050b15b6bc81fc0806d2b001f2c830e0802af1000b208376080078b0062048002094bb0000a5c5b0c008c08004bd018c7c80548aba640012080259d008fc880600806fe30065a880241ff19000460d179c00300800f0d0013d4803c0800da30031d480060800dc7008f40800c2d4e48001206872400423c5400007405bce8001e1e2f4400a8080620900113c82e608000df48abc0822e0497ac0162080281f0025e08008080728f011030805a0862a9700026c801e07b7a0002a0803db50600148066041980004201cffc0046080002f080003d6526b100180bde4000fe839c7400100a544df00000c803c,
  0x800a1f007248800e0ba0de3000004800c40b26c001e0806be100606880301a94f800cc020cf0042a1fd604000c9d496400480af0740008080027703005c8018080040f00a91c801e8ea7b8001e0542bc002e08000611bed60801408071c90003e8802208010bb0016ec800e082b9a9000178822c0802a9d0456c080aa0801ea1030254816e0803f3700109080dc080144d110d7880fed77c7c0046272f700026065a5c004c08002334c64dc802a080e8ed000e8880660800cb500161480780801025019d1c805008009eb006a0c8010080107300447c803803b2e4003c0809bdd00055480180800dd301e29c800c1a584c001e2a4f900004bdfe2800c66199ec04bc66242403d208000ad080010f06df810020b758c0003008241310001a0804c026658002c182110001e08007457eceb4802408000952a54ac8004080001f239274805a080110b04e5d08008255760000a,
  0x8009710b23f88018080fbe9000498805008021f1002588800a235e84000c8a3edc002c0bbfdc000a6e4d50007e08190f3000ce4805008045f70345bc800c0800a63001fdc800a09c9180024033300000c08029bf00fac8803008068bd000b58805608085cd0138dc81260aaf30002e23178c000e125ed80078082dc310001788298084c93d00022880c62d558c055e0380700042080ae2b0014dc8026b75da0005e080264b01e06c805c065794004e085e6510000d0801c0800119161e08802a01f3a40050a3d384000c08001a300956c80580671f4001a5479d8008e0216240008080006b08001af067055000a0811041001db880387f03e8008a080075704ca74802a082ae6f00029080360807c1b001dcc80184c0bec000c05b8040004080062bb21214802c3ad2c4008e08009a300cde0816e0802513000e4c8014082eaa7000064801e080132d0030208004,
  0x80017500ce24803a0800301080033b00c7b1005a080bab50057e4814404884c00080800a31004ab480300d4c24000c023d4c00460577e0008008001f30f9560800c08009fd06a438801e02e4ec0168081500100020c8016092c18d00003080240800cc70027d88084c273c0041a71ef74029608001c13e2ee08042081b37f00017c801c08000c505dfb4807a2dcfd0000c02436800840ea11000240fd6d800220800ffd00573c8006081799b000ca8802a0805e2b02499c801e080076d0878b88008196ec8001e15f0f400040800283091434804e0800ffb0ced1880080800779011ff88004080327b02352080e6afa6d4007c0809c2f009a8c800637443000a408005ab03e108807208298e500065c807808015c10c3d4c806608885e300012881fc019d1000f21e4a54023e03063001ee0af8dc005208e9b0006e3136b4004e08001eb02412880345dee50003c,
  0x159c30002607b33400547c3f9c00ca0d759800ea082fcc500006c80fe0b64980076080015b0326f480125606e800020808641006acc80d03d8714019208002bd01b4e0844408005c9ab775880ba35256c002a08004438ba5b0803208006f70a1e6480360a9400001c1ea008006295de2c001808177890001ac804e0261b800340800f4f1b447080123222e4001407651c008a0891705000050803a080030501f68c805c0805bf10052e48012258b6000061911a4003c103f7c00ba080a2f70005c8800a0b1c240026020158000c0800115080068301d6510054080281b016bc880101f7c2800fe08123eb001d0c836a080040f01726882303a1468001808031d5000e9880d80e11e800a2080c2930095ec801c080116f007cbc802a08005e700caf8803008024dd001f38800e0805a2f0045348006024e8000162799e4005c13b14c003c,
  0x5d4dcc0006663578004809e554f000008800a096024006008b1040018080c4c900768c80ba08006df073560802a08003c702da14802608003f500a1c0808e08011d124d2548032080017f080028100d0c10070080038b0194a080240804ea100202880201ac4f8001c08049ab008ee080148e7f18000aac50b400ce083b90500029880cc080060d92443082aa0b6634002a0806e77005bc8802a08031ed033f3c80c8088077100002c801c080183700399c85280813d570000fc806e080036d009340801008007737d89e0803e02c72c000c08007ed0152e4801e08058f1025d9080ca0dc044001203aa8800420801297001674804a08004a3005a808024201718005a0e4644004208002c5011200803a0800517004e6c8038085af2b00013480e208035bd0005b8801e08024af002b2c80060211b0004804ed80006e082643700020c804860856c001c08002b300683480441e36c4005e08004e11290d88024,
  0x8007db01fc0c80040a30140030083b5d50001bc801e0801e95016b608006080045d046ecc803826935400240800ef931883c803c0804eaf00ea74800a1cef300068080019139e3c0801008002770286e08032080166d0cce84801c08001f308003fd02856d001e080650b00190880780800a3900e68880180805df1001b48800677fe2c000e083c6df000200803a0663b400e408076550003cc80c208000c705c1408160080006b0655808108080031d02bfb082be4223f403d204041000721a724c002608006c5527560808a0d73b40010080634300564c8026d594a0007e022714001868ad84003c40ac9c004230aec80022080089f4ae47c801a2629000084d001d800160810ad70018fc80020803901000c6880100800089b695688084080122320b9e0804408002e700539880180805c470206a88072087c48f00014c80349749c4037804566c015804d27c010206d8f80342,
  0x8058bd0210f4800c028b7c0082080179502a0308090080130d005df080260adf8c004c2af804001e08000970432f0806803e0e0002e13f65c02640801b7300bb44803208010b10028788072080e61b00013c803c080c27d00070c803c080634f0040fc801808005c91c450c8018d1aab400f00f541c0424080044300b8148042081eabb000108803e162844000a317b08000c08002dd020310811a080686b0228cc81165b5a10004608060650261cc8020080273700dd0c80222bbae00006081df270012cc809c08001d3022254800c268884002403b64c005a0801b6b00a27880020965b4006c4a12840082080001d080038b085ff90054a0f74000e408002d72c6a78805a0800df3001eb480020809715000a4080a2080050907e6148036080babf001430872c16dee8000408001af0800511014df1001e1ca274002a080076d00a6e08086078ee4010e9429e8009008003d12a2cd8802a,
  0x90fe4c001861f79400560809985000fd0801008000e92de5b0800c08005fb101b6880240807a9f001830803c3354180066080011b04a4fc809601be40038c083a819000548819c08003ad00b8b081b80800aa94b19008022080076d6def24808c08f44c0060081ed9700008c819808645310001b480ba5525c0000a15fd4400085be9d400060950c3700001080040809e27001b18803e08015410017ec80280801e13026334803074cf7c0062c3633800160c4b24001e01d0700024081264100013880780802eb7015c78800284fcec009a080008908000970507c10090068ee000ea51e6ac0204322bcc03c6080024104252880f005f7d800781f3c38002602dd1c00120800e4b0157e88012080cc910039dc805a01b46000fa266c4c00c208002ef11c42880782afdb8000a0800c31004a1c80965a103800200a1f8c500000880301e3b080006,
  0x87f8ef0001748042087c48002a59c7fc00c807817c00a2050db000ac0d633800d808024cd017e0881bc12de30001401c708006401fd4000180420f0002c032e78002402ddf00024080774b0003b88126080041b0189dc807e0800313005860818a08002ef24a68c817606ca60000c082e61f000278807208989c0072028e8000ac3606d8000608039a7042c84805413047c001810df64003c0c050400180810aff000b348062080e3fb0066588046125e44008406249c0008968494002a08029bf0009e080d008011450f924082f6467ffc007c080d04f002d5481e823f08c00e808a08950000848024080b76d000fcc808c10e64400400800679002f7c8044080091d44c974801608001df080033500d78900020816c7b000cf4802249ad60001e24a4c400a405452c00a2080e4cd00326880240800ed50168508022,
  0x802b3f00082480ac08056170002dc8050af8a6c001eccf6e80006738cdc0084195aac008e1dfc2800f89a5d8800c00223e8005e080e053003d44800e080050907414081c04c5cc00020080125f000e8080d20b947c00120813c39001a68812608496af000074800a03b298005008007c900a748803a08000c1048b4c800208111b3000ec0804618c68400080e45e400b2548940003c16b9a800800800a850268e8817850aa3801d008059d1002df8808e1d80bc000e5ae000001e080009d7502fc8042b25ac000120803209000d6c80220250680060080010d014b088168080329f06e448800e7501dc002a0808c3b000f9880a00800277008e98804ec3857401f206e208026621eac400240803ff100b9b48036080044502d0e880b8080640100bfe8803204903c0006081e60b000ad8802408018d9104ff080b40804ce101f6a88016,
  0x80364f0005f4805c0802b130b593c8072080093597403080940801597003a68804802fad800601bbfe8003ed8de7c00ba08072fd001138838e0ae9cc00740806a75000214804c08000fb0c9c84800c02dd2c00420806db10003f081100800a7f2b18d083a2081c39300010480d203d4c80004080571f0035408012080a0fd00081c80324e97180058080c551000258800208000f1519ea4802e08de99d00004880d4080002b080003bbd628100120653cc003649b170004603ebbc00120bb44000b408001670124f880780200580180080042d22a56881521fbf7c00340904377000054806c0301d4004817f964042c5f6664005c100001308000c15426fd00060800199009a88804e08006f706f764804808003050097cc8046080cd3f003a20800e0806d5d004634801e4cb488001e02c46400a60800ae50bcac080ae08079ff0009e48054023f9400060800089032790804e083cc470004bc8014,
  0x2e11800300e2c480160080880300feb880b607933c039412a0d4011004ba7c00460807741013de8802608003970c3e74800a0800119080020908d109001208021e90e984480980802033007454801e109c58000c13d650008808047ed0005408098019af00144080033b00597880427a4374005a080303b01a810806c0817b0f0005688016080bbf700963c8026049d80006a3a196400060c5ee0001808000710ea7b0801e01c7c4024e081b6eb0005f88054019d300042085779d0001e480d6080044f3255c080380a69100004132138002408005cb08005e700540100300c0de00084032448004a08032cf001f4c82aa080077343251080209bca7000340a37e80056080360700f58c805808029d500087c80240802e79001b548060101d3c00120800c9d05c880800cc14aa800d408016e1004b408058080406d045e7080a20809e5f000c5480020819481000188805e,
  0x80bed90038a480121dc3f000c0bce67001120b0cf400ea08039b302d2888056080a26b001484801e08001cd48691082d40800ed126f50881ec080028d0359d0800c08116ad000f18803e08194e90001648058080576101ee948008080260b0a3fac807002643c00020ad7f93000008804208e53d300006480d22e44b0000c08009f77d6638802e0800653023c4c805608004eb0053b0807e56d8e4000a849360008c0802e1f004e9882260800fe900102c81e0081e4f90006cc806803314c0012080020900ac48800c080161510a170805a08037750047e48006120250005208016af006b4c8012080010d00dcc8808408001cd0181208074945ce803e2080021d149f34811408011812e0854803808091bb003c2c80300fd384000a032d7800245c9820002a080899b000384808408002390d812c800608664ab0001388002080b569006be48066080062f007088803a08002a50cf0e4800e052b680006080ae61000d34802a,
  0x8887fb000064804e0808ab300bb00802808008bd00c150816a08001bb01fb9480de082335f0000e08114674b1800c408033f1055d10836e069cdc02d00801a03000d7c80640701dc0006080d597008460802a081ceb9000924803e121910000608015650fe4c4800c080109101b6ac800a51cc7800540814e49000b708006080030101c584800808006cd00235c8004946fa400601f4bd4001e080393d0006f081f481e78800060800d0316202c80460896623000030800e08053db000a0c801616ea68002a0802543019fd480ec08033730007cc82280800481005a8c83d608e69c300006080300801c4b01ef008126228b1c00ea492ba0002008001df10e0a0802a07816c0012080065303ca28800c17ab5000060804b6d006a0c802805af6c0056d15ce8005a08004bd0072448006552b4800280800043035868806e0476bc001c0a1c4c004808001c917693480208a98e40030,
  0x800c2f003fa880305a31c80024080159b05d060801e0802a89079df481a403741c03f223510800221f4e14003c6503dc0056081cd990007f0802a029be4000a080a291000708805408118cf0001808030080048b0091e0800c058a5800423ee284002c41d34c00c4063f9c0152080dccf000d00806a081fbfb00015c803c08013d9146dfc801208ac0430000908014081234d000cc8801e322fdc001c08015110ccdbc80620837e170001f08072080555b001474802823421c00600800841007854802008652df00008c8198080b5ed0033c4827a080d4f50017b88380080e0170005f880041c87b00062095c4c3000014801e08425c3000190801c08082d50003188072080071f1ebebc800c0804e8b0003cc80605d8d9c000858839400ca080077916a32880800f635800280801b3113cd5880244715a0001409d7a8007208018e5009ea48078027f64008208149ef000ae08002,
  0xa7fac100000c80084a7f2c003a08001eb080048100c88900380800133055be8801808005d1043a48807008c4d8003208005950051f4806c03a544001e08011a10739908046028e0c0032080229104d140800401d208003808131ed00023880366fcbd4005a0b52dd100000880280804fa9005a18805a094909b00000c803e080b5d5000f38800a276bc40146080010d00f89881f808989510000f885fe0800f29001044800e08001f70c928080160b19840008081b2e9001dcc802401b23c000a1464a800c00800e5d004038804a9a4c84009c0802c3903f6c48048139a8c000a083e4a1000228801e080648500b3ac801e080038fd47780804208016330060b4800207dac800284aeea8004e08000c50800239012835001e08002934412d081500880b00012030894003802a5740036542a70001ec35f2c00de05dc68008211e2e400540804ce10009e4800c0801f85001dc48036,
  0x8000a708000df3051a90074081af7b0009d080780597a000b80806c7700093082aec84f440034080040713059c805c019cf4001c081b4a50000b4800e12bd20003a01bf0c0014095734006a0801c9900fb708038342ac0009608064ab00c5548072080127d0c667080241e0aa800100800139182928802008004d50033088010080041b0053b880b0080011b05385880280800805005958807e08023c50039e4831e08033eb00390082d2080016708001910100cd02ce0800167176040802c0804751001aa8800c08001b7080058f0107f1001044a570003c08008ef4b7e1880080263f8004002c508000c085260300003081681722c000543777180068080109300198880240800ffd045680800c0801999007a088012108064008404c39c001c0700740050430994001643717803480802861098d788564084268b0001e0800e080397d039e74807e08088370001b88034080006d0a48e0804408008e154ed688016,
  0x5ccac00f605f4600020080014b038f20805a95dc1c010c02108401d60d7fc801b008103cd000e18844e080024b4b974480ec08b9669000014804e03c77800600827d370000688010139cc80008082c6990000f8802808c439d000018801e05a33c0006080070906e430809c0800259023118805a0801d090d10c480120803e05023a60801e081e70700015c800608003e5497fe8802648b40400060800557006ec08018020f50006a109b6c008602ab300028080029312f1208002080a41d00121c80a8081a23d0006dc8016080081504ed20808a26609400140801541000c74843e1128c800a0080ae71000ee881da083dfcd0000548030080aceb0007bc80360801e4f016e7880144607c0001059b6e0000c08011d10be0f88030256548003202209c007008005575abe5c807a8e9df002f20f8c1c003e01c7500058096c60000e0801ddb0037e48046,
  0x800a63004e28801c0209a0003e08de32f00002c81e69efc7802be0ac6c400100801dd7035acc802408011f5011c34805031823c001c14951400ce0800d3d004300800c0803ae5016a0880700801ef70b45888012084880900012c8048080694f01d69480080aa3fc005802f55c009c68d714009eae83200078185110001c0806d5d010068802a172d04005ad672b0004208013f9037d4c8006080021d45fae08032db6f5c001208001615c3d2882b00280c800c20b83df7000004803a5b69800030080107b04c0e080020ac34c007006204c00b40800bc30b5d0481144ec4ec020c080198104492c8022068610002008014b1173630807c0801885000b28802c0250c0001608001df0bf69480484ff314001e08000bf080042d05aaf9000211914c001805d1ac002208e12f5000030805a0812be9000234800204b3b8001e23a1c40028,
  0x8072fd0006b480cc0800eed0043ec80140800a750043dc805a03ce480004080076d007c80801a01a33c003408009ef006edc808c041e9c006c29e9b404060800f253403f882780802e97000a78801208007cf0031648006020ea8002809d43eb00001880061a895c007202f44800240800eb901fa4080620800161080017b00a815002e082072f000120801808004c10059d0801a0805747000c4c802408003fd00503c800a080ca00048080b72900021080c60806c4003208024430078a080120803a03004e048088080007f0f282c805604c900016c350bc800309dc48800440805281000dc0803a08011c3034674829a03ecb8003808004cf021b388046348ec400fc0865cbd000054810eb76528011a0e307c00bc9f50cc0016029250004a080c57700407c803c0856ac00601d0644003602274800720846a9f0001c4804608003d11537988008080dbeb0005c88090,
  0x18e54c010608018eb22d50880cc082e89500033080da12583c000c11a2440004363054005c0805d67029d74800a080534b0002d080320800c8900bdc48046080006513470080b601f73c033a2d0ba0023a19bf9c014c080358f001a2c8082080aaab0002d0805005f0f00022080038b080244804e086f53f0000308038a1bd20000c1ec008000a080128f00189c80962d61f8004a98011c00120800fb5001510800608437c002a074ef00004080665b019cc880420803eb900092480301ffc4400c2080049d381a4080280eb6500098081b3830002c0813c0800373487f38806808072a3001fd881c80834d4d0004d882e8034bc8003612cd6c005208000c1026d18800c080056504d5b08006b70684006006000c00cc4c17fc0146a4540000040803ec5001a58803c01bd8000180800655045630800c03e08800080206080016,
  0x804919001d208474081a27300024880b8082cf35000198804a080820900ab1c80340f4f4400720348a80114285240003803ad90004021f8d0016e080085d006234807a0800239a27000802801eed00012081962b000ce4800e433d3000100b53b000180806539008be0801a080af09000c94801e080c88f003a7081f6080d42f00135c8038080080f06d76c80100800653003294801e0802db30067c880301937b8001e085902700008480a208220e50002288008080263b0b879880a008016d3000b588138173e68000e0c1054f000004801808520f900010c803408000fb1a41bc801a08030fb0036b0800c087cb6b00005880b40800905a3cdb083900803d1f00071080fa181c8c00320b3aae100000880602aa5f8000408011a712fb70803008000c101c7d0803c080298004208002bd02f604806e08050a1008ba880c00842557000398807808005a76461a8804649f674005a049ea800500801867000b68817a,
  0x1e6ac0046093d3fb000018801e3f66fc000c08007e116d79c804e0802635002e08801a1025ec00b408006a1004d8c800a080276b07a3b885dc08006fb120600809c08015cd12cee88056237f440012080689900ab3880a602a72c007e08002dd04119080681b88a0001863a810002a081f657000adc80820800511007a58804e095541700000c8002088f43b0000c8802a37cf64003c0db0bc00942e4fdc0036167208002c080050b18400080be0803e1d014994807408788c0120022f34006a080ef95002388831a08034ff007984806008511a900005c801622927800c837bdd8000404bb70001816d8e0021603597c02540801e07000d4c802e08011d70051f08056080268303fb2480280a457400320800f250391708016080021d0074c4802026da6c009463e9c400480dd49c001e080008337a9d0809e08006850dd164802403a9840006,
  0x8619ff0000288022080c7a500027c80180802d61003ccc802a08008530024908008080025f02ccc0802e08c1fc0018080326f0018fc803269c01000420e111c012a77be180012080044904a484801e58fea8003c0811e4b003a208068080006d08000bf2f6ef1000424ab780050080868700dca88034081380100294080080801d4b02bb7080820835b0700054c805615848002525e75dc00102c645405d21179b800246a6210002234cb6c0024661d0400b40800c0b002ea4803208b88f700002880040805da900d170801a08007cf07484c804608002656c8310800c83ac78008a1bb4e4002a092f7000060840e1300006c802408005ab00921c8026027c70000a0800481b52864806008214bb000ccc806e1215e0009c08023a703ae2880a6080009d08000c51e3cb500860a4a2a100001080060802fab001d7480460800067080015d0dda19004e080569b00033c80060c267000e4081c8c50009488032,
  0xae97800080800463045f58801c080069d18330080d4187718008808029e300a3c8802a024b1c005c76418c00240822d0f000284808819fb3c001e080128f002bc8802408001df025da08054cc1ae8004e08023f307e984809e0801cb5034ee080289ac590006223fc7402b60803df3017e20834e03d344000c91f1f400f81ca63c001e08040bd004b808036080082786892480240816381002284803408002a5039bac801208027e3000cc0801a08028ed000694801e0802a73004190804c98d1680072086e740024020d3c0068080021d52258c808a080035b14ecd8809408001756b8500804808001a300d950804e08003590a17fc803c08002b327b2bc8062086dfe5000068804808032b701bc3880b2080017f0c720c80ec07cd1400466b124000f877fef00192773ad4029a0fb7e8001e08eede3000014840e08017ff0130a08022215e8c00240800cc700abfc803e,
  0x1f9104001e0800c95016bc08068093bb0003013459000522e329c001a08010bb002468801e0800b23031de4800a080066502b0988012080528100078c80020777400028087c30006c08c4a2d000018801862e5480014080b791002fc081020801bd100512c806c080521500052482f20207000002098f4ff00001c801e080546b0010c080820800b7b0323dc805a0825b050002e880c8026b78022c89c6a002fa01c4dc008c943564000619c3e80042253f94007c099ecfd00000c800645918000240800295015d388014080253d002210803c0801b4700b018805a080028100a42480583675fc000208de47300005080160807219000204801202ac60001435eaa800e4465590001608092a1000b7c85360dbf98009604e6a4004cd47a7400260808021003298801608584b300003c802a08740800a8080007f045df880140804c8d0005f08004,
  0x80032b00f0c8807608179050019d48036083ff5900018080060707340036080013d080015d0741d9009e09f9d4001c0802c93001fec80027616500138080110b00716080c60316b40012081be110012108016090b9a100003c803c0800139158d6c812618e5800114080109d05764880bc0ba0a004f6080049d0649d4803c090fb590000248024080a2830018e4804e0f2ec800b027a5e80016796224002008003a91b96f4804c0813b6d0010ec80b008183a90018048012186c5000065240ec002ab6ff300004085c219000048803c615330001801b06000ba080aced00246c8080158ecc0042069d28002a0801ee301e1f4803c08002951fb7c48046080015d08002d70357f1002c01b17800ee08006f112408c86c808052e500068c80220548280020080056524ecd880e4087d67100004080280801d53012e1080440800c0702dde8800a38b74c001e080062b0133f8800c4974000102,
  0x233b64001c05e074003c12da040008084e3910000bc8016330ea0003c08006f1011c88800e2494b4006c03a4b4001c8b7d9c000807388c0028080f7510003248006080019900aa708062081b1810006d4801e833c50002467e36800481dbf28011802f508000c05fe5000600801a3f001bf080140c110800c008004c100c5f88156030ddc010608022b7026370815c7c5a0800ba0800aab0088748024024c240158163024032211aaf8002a46a07c00120801faf06cb10807a080157f00518c802a40b8f8001c5a5e5000202d00b0003001a990002aa774240042080092b00926880fa080085153a3cc8170194d7403a6080008308d22880121022dc001e0800c310026e8800808000a70260c8802a080137b03d8ec80ac080021d006d8c8030080623b005c94803c080001d08001df15aaf500260804de100030880c0,
  0x8000c5080041b045191002a0814db3001474806cc7f19c001e146ea80016080065b25e81c804208068ed0006188050080ac5b006ce880820272f40048704ed4001a1b601000f62eb2e4008208016550cd68080920228940046939810014a440a84032a0800d8d3c3e588008080040f00c178805e04e02402e408005c900311c80880810007000324802c0829b4b00056c8006080032b041b60809c080105100b258805805b45800487513c800ae3c8604010808000431fa81480020a729a10000088006080052900427c805a08011ab001e28800a080029500a3d48008a51de4000c0229ac004608000a303fcf08062a263d4002408001a5018244804e1918480016080108712567c8038081db3d0002bc804604c4a00080080017b2240e080fc5a9448000408d07d1000060809203445406240804a7d0032748012080065308d6d0800408040db000798804a0800b8d7ea42c8054,
  0x46869c00e606b4e00030080114505608080240b43c97000008801201f6cc00603a2afc005408526810000d4807e08005db003230802476ce98001802157800523b1b7c007a0800337080037101b6a1003c021ba800a6080080503549c8110b231bc025c4d549400060800935082b188012068d8400420353700024080064d02299880e60c7bdc00761a7e10017c080161b0061d883420b071400e40800137080040702a3dd006c084cb190000c4805a02e880001808001a32dbff0802e0800949d0b21c80240800fa30cbb44806e7ca390002e08009070e2dc480660800aa9004488800c730ad000500824b47000070800408d4f5900001880b40800199080046900a98100ec0800a85035fd8804c08006fb40a1f081ee02662c001014dd2c051c0800fb50e97fc80180299c4009c0801ebb002ed4800e08148fd002a68800c0800ed119184080100806b930023a08018080031d071c108080,
  0x84af9f0000e08054067dd80012099124000a080023b1f2c0080f2092b9e900003480d008003cb00461480c60800de70095d0841c1f29f80108085d751000178809c0d3630005e52584c003c1067f400443595c400289722ac000c08000f1080025703561d00440d5eb4022826b1bc0096080abfd005588805e25476c004808044a5002ea4808a0803bb9009168801808162a3000138803c98e5c000240807be900127880360b2e0c00080804dd7000eec800a142b4800140512c0008e08034c9042b64800220f7a00090059f00000c04bde800700801b050561188048080181d00154880541ec57000a208006530e633481f808004ff0800665005e2d01080803275001adc80f6100005338f6a080080801307011db080340300a80038059308003c0800d2b003d4082ec0801169063d38807808657410000a8802a080064907c95c80149da864001808172810000a48010,
  0x2b1e0001808003056236b080de64e5d4006408026c301524c8036150d800036080021d17877c80204fa6e400b80803feb000e948038086bb6900019c826a0803139020fe080707629c0004e080e48f000c0c8056088b31b0000388054ba0b9001847bed7800a80809de700f198803218f8d4003408000bf06b2748048080032b0800713006d15005008010390467d4802a08008e9002d38806a0802dc702a1d4807a1c32a002e0084462700036080542e1448001e17ed940008043ae400520d63c8000808018c70165f8803c08001cd01b80080581aff70001a02041c00240842683000104808aa483400072080264b008ce481903f8dfc033e08062530003408012140b54001c080015b080041b01b8ad00f0080031d00dac4802c165644003a0807f3900025880bc0800445360f4080060837661000224801c024e1c008a08d54d90000788032080af990018c48004080007f48e424800e,
  0xd1bcf80018209e680024080091d348e10801408045bb000488807c0803ebf001e30804408000b301445880160800ae50251c4804203ff48000e2d3af4009c403f1c02c4080c9bf0004dc81120dba68002a862f44008c0803b0300b9bc80580946c2d00000c80060f2cd000660801dd700218480ea0800b3f077e5081280800da300dfc0834808000e5011710807c0831b31000198801a08001c9053b4c802a0fa8d0006c1c7ac8000a056acc000809765c300001c800a0949e0000e08a28a100004c801c08280d30000b48032080144d019528815608011ab03158c8006080be250055d0807c08003371d17c88030080002f080004f088f69003612f02400ea080163d00130881b201ec4c00d008db54100003c80e00800b03001de480ba08000e92779a0809a081fda5000e6480960800cbb68df00802408001b7016f08801408011a7001a908052080134f0403a480740de2cc0286051af8000e080026500d4a4801e,
  0x80aa8d00043080040800af10058f880f6073a4c0194052a240070023064004a04dae0002e08000b514bf2c809e551858010606b454002a5bf36800060801fd306d94480d408003cb009e0c806c08077a7008e7c804c08096e50059648012019fe0002608006d300611c80b80801a3f00f7a48272500000276e940c1b05f8a60001084d980002c080134900308880429371ec008e0800283118c088054080020906f6608006080142f0085d48066080016108003cb0193c9008c83215000a2080368f000b6c806a08018b9009948808602170c0006081374d002e408004093d9800ec08043f102a62080f44815d80176080204d00090480b8080077903fce4800c08001a5008664809e0817cb7001af880a26c1b440022060e40007e02f784013e1bcd68001e093a6cf00000c80921f1798016eaf51fc005a023068031c100002b24d920803203ce24000a,
  0x9e124000e08006d900bd2080242de1280030021398001608688bd00003c808404a8ec000c1c12440014094a8c0094080036d071244800c080909b00707480306cf60c0042252120007a7116dc02d007e20c014e8d40b0003008077ef013b90803208005652706348076080c9890003c0803008059030083a0800c8467c8004e080052902e77c8054181a4c00380762f400340a251c00aa03fcc80034080019107b270805c1a01e8005811b84802c625baf40070082692700050480a41375dc006408008cb0050c48002080edd70006b8801608e19400b62603500022a1c9ac005c08369370003d4803c62dff4006c01fa8404d44b34dc0036080115905a59080280800bb901c8c0802a02880c002c03a8c400280800de7001a9480180800ac107b144805425d6ac002a080132d024cd88014,
  0x46b4c01c2082754500035881a80807dfb012888804e080016f069564802608008293a10f080481465400036090322500001c80101ce42c0078a0a604002a1c1c100042137ba4001405f6ec003639d1a800660801025003af4800608000b508002f5015b8100ca9127bc0224074a7c009008021c100322c80ae08012af00636882b20800137080013d0c2535000a044cd000ea0415d400a8087116d00003c8078080015b022c2c80f0cc8f940002086a105000068806c08009432ec660805208178af00018c801e080089f553b00800c62f4d80080280e5802080800515067c68800c08006410303c0801a08080c90003348016081c637001da08006080348b016e0c805a080b165000360803808002bd0adb90801008003cb163410800e05fa2c001c06a344003e1c97c002a6080285d0164ec84200f73e4002a080574d001d6080b203cc9c003e03638000400812ccb0021008042,
  0x80113900113080b408019b1019ca88004530be0003c082577d000b88804403f5e0015c0804243000c0881685f4f88004008013ed010b4880300800e950d73888024082a02500039082660fb1ec02be081006f00074880f00838c270000e880240800443033680805e08000ad06e4b4803c89aedc0006084eb0f0003c0801402f5a800160800ab500273c8066870060002c60a178004641a7ec00143c7124002208001f7080028100fed100300800821003750801e1422240116027488013c0800335080040700993101280804d0503a340803c0526e8015408000890bf9a0809608004693bc9dc80de11bc980042080040f00438c801e0800abdb3ab58801408013690296b0801e1cff0400240800b2d425c3c80b86a43c401f4080559703317c80220800c6101779082d608097eb001dac8032024a6000060d543400100802203010644803e0800dc70018688096080058100358c8028080983b000bac8038,
  0x801ee3055b90832cac7f48020a3bdcac000a08028c1069150800e08eb62500001c805e0800593199ba880081ff1a8006c080062f00e3f080f03dce70000409c49800380844ae50000688138a2b6d8003408067df0004e0802a22134c0014083a187000494805a0c70f000220800e7d02b8b4803c2a66b400aa1a3260003c08016e51f0cd880220800f5300143480021f35a0000a080dde9001a1c80cc02f8d4005008001070156ac8052080a553001d1081200800241059c70803805b30001c018048003b60803fe90140e481a26609900026082012b0001b4808208000f10148808038021830015c08001fd3ac17880ee081a8b7000834802c3de59c000a4288b000083026000016080701f0030e480722461b000b6713cfc000406cc8400c809816400d608029d7000fc0802c08071e10022a8801014d738002a080047f4035e48032,
  0x576dc001009474c0056651058001603fe7c0026086d28f00005080b4bb5698000c44063000240b4a01b00000880dc08763000140800b2d0018688036080abd3000ed4802a528908000acb160c016408000c701537480720b0a08000a08015bb0b93c48012080048100eaf080205e16f0002201e7a4002c0808fc900caf480ca0800bb700f540821c0800d0300a24880bc080079f002c90843804a3200012019fdc000a08005a700fbb880a27d1e9400061049e8005008031210063b8807e08009d909cc44807e03ae800012080022d08eb6480660801d890014f08004080276d0262f8806c080064d007d108008080003b0564a0c0cc023368001c0806113000990801e0424d400120804255000c30806c08003fd999498806806bf380012080595d005adc80348a20ac003cb3474400a808006fd0362f480e0080042500f8e480e4080476f0289cc80ee,
  0x83861b000578801c080033d05883080380814c45000c40804601d2ec01140800aed014f64807a0b6168003c0224e00024bab9f8000c020bc0005208008230021cc80060806ebd0009f0808c47afc8004608000df871e24802a0800e21183be88032681104003c13856c00340800287733194801a0970b3700002080540800a67001ad8803a08045410004ec82120dd0e004ea08004d500e4248018085228900015c80060ad370000c14cc8800124215cc0002080017f0800419018d3100040803145000798804a0352840024b57734013c54171c008a08052bb0004208158100e10000c08154d900134880180801c1900a408800c080010f2f4b30801c08c4ff7000018802c08043ed0017808094081d30b000d9880a423c1b0013c083a2e3000168804a08000970ec09c801808605c002e08018550235088198080dd530001c8825808011ab0040f882b8854928002c080366d0165b0807e,
  0x53143800060a4844001808027d102c3c4801408062a5001894805e0a5df8008c08000b5068000803408006179608e8811c081228d001a60804008000e50105608164080ece9005018803a09413fd00000c80300800805007ddc80321e37a000180c49300082bc0244001e08873e9000090800e079c3c00be388d8800480800d5503298880c006e32800067d76cc037e08f040027e0802c9300e3e4800a0800c73004bf08008080023b329c2080060e830c003608025e1011a888042080265900274480ba08000f108002690aded1004e103fcc01c608043a50021a880b603bbac006403003c01140800c9512a8cc8012080082100640880140894375000020801008009a92c85c080120c2214000c08045f500110480180a05fd300000c804a1cd9c0001201a20c014e0800059512880847418eaa800500803e81003e18805895482800080fa0280036080107b06b98c8132,
  0xe06f40002080018d01d510801e0801aa70205948076080109d01d7a8800c6940b000ea0801d7d0055d48026035ff0003402b3c80006217d34003201b9b8003abffae4001a0935505000010802e081b4730000b480540852edf00011483960b2920003e01f85c00120909bd7000040802808a189f0000308014909298000a08003b90800529004aad004e080156501b46881620a8fcc01b2631430005202907c002a08172630005588044391f70005408002bd012f688018063e78001e0324bc00841e49ac000a10000590819c080260805e2d00190480460af1e801740814a9700168080360391a40044100000da66fcc80520803b590303d8814006168800300624e800fa03cedc007e08005113d4658808c581300000c496f88048006d9a800d227b4940012030ca000360800f29075f748046422ce80078,
  0x800a81120f44801208071f500395880460804e850364d4800e0807c07003050808a0802c5900259c804e08044c904c180800c16b1b8001c08000e32f1570805a08002a10374c4810e0871e001c408082850013b8800a147234003c0e721c0012080013d55d6888036028b9c0006080e2cd000ff080f808001f305684080a00801b050019808236a1e90c02ce0810c67000138809c080009702c7c080e0080aa35000f80803031ace00012080078d6f2f6c8006cb591000060808245000bcc804608016d30d0638803e08008a5c055fc801c068b8c002608028db000ce8801e080173300dbd4800a5fb398002a085d79300012c8014080015d0268f480301be3a400ca0802b4f001608824c086a0000900800be1003120809e080147102f29c81a8089156700005480a8aebafc00aa08009c705ec30800c0849a5900018880b403a9f000b408022a302ac588114080103d032aa081b608155fb00031c80960803173004d68800a,
  0x80003d080027737dc010066080a90700056c800a0817c570029a0805c7b5de80018048478003c03e5400016080018500d3a48066080395b02a2e881ac08000c1134cf0807877f380000a081aa41000474800808000fb0106c48022c30a0800322556bc004c045b94000e080813b00e90082080802615005490800806cf200082080099b31770c83c8083468100049481780801b8300222c807808016691883048024083553100056480840330e4003008068630130ec80121b59e8001a0c7cac001805c35c009a1ad300001e0802b3f00171c804208696bb0000c08006080599f0002c480440bf421d000004800a02cd7800083a4788013e080199300617c822005dc84000608035710066c0802009b780004808153e50007f0839608038530058348028081152d004ac4805a080201d09aec08066084388f0000548060053ea40056046888008201be64001e08010910085c88026,
  0xa31c040066084d33f00015080060566ac00320801a89072ca0808226061c001a08114bb002fc8821008aeb11000058833028b398024a0821bad00024c80aa15434000400801e0b018cc0800608201b30000cc80365c49a8002a08000950c0e04801208e5900126080517900125480b409f15c00440dd84c003c09136f50000148030092bac004c0755ac004408003b91f576c808408050290131a480f608007f70112888076789294006808748af00014c80160800133055440804207e5040054a3f044002c0500fc003401f46400360804dc901c66881823143a400c0043e1c0138081761d00037484a20801ae301581080860a244c000435ef2c0006080e8a90006f08032456b5c002e08052c300087080f098b6b0002a080038f08006cd00867d002a0827f250000d88074045a6000700804bf1005d00802a08002390f573c8014d6c4ec0042,
  0x16d1e8004808076c30061e8803012350800480e0018005a080546100707c8136080018d014cb881f40800be106ce508018080089f00e3c0805e08028210078e4808a08027350013b08020270310000c04284800424b6004001c0fda7c00061e7290004402e76800a808241ed0001b8834c08007f70493208038080e35700073080524a8df402d23537b8003a0816b9b0008dc802a06e160001403a538001c02c280006e0807663001664804c1ddd74000240364800c608009890fbecc801808025f90013e480060883a9d0000408004084ca93000408802a093e15500000c8102ce1960004408005b3002af881e40801a2300231080c210059400240801dc5133d2481c60801e4f0012a880480eca1803a408001190b2b20804e45b5b40012080040701b3208054080096b040b3880780800713317cd8801c0a5870001804b4e00038080003d080007f624671000a,
  0x81397b0007e4802808000ef011814809620fc88005401a850008008031ed08f170807008001f306efd080d8080042703b6a0830c10000132eadd880c80378e800400800083059b38801a08022bd00409c800c7ce0ec001e08044830026508006080065300dccc80060301e8004c05af0000862ac08c00940bd3fc003e0800a130067d08298080410b02f46081a4071ec80020117bc8000cbcc08000300c346000460800377011f948068022424002808004fd1c812c80388aa91c00520875e5300006080200803029003ce08028080775d00261080149ebe8800780286d800b20800949001c2c82dc0801a7b1926cc8038081e41300060480480800b230ba79c802e081ae990009c08066337df401202ad0d401560800737002148800e080079d00329c800a1e3b580044080605f0002b0802a080298700128c8036080018517ce308066022aec004608000d3014f288020,
  0x8030d7074f8c803608011152e26a08024082f62300023880220d76340050049e0405825936b00010080169301d4f0814a2e25f4000c080040f06c354803008026050fcc8480ae08016a90c88f8801e046b84005008007b506fc648060080052f00efbc8046080194900bac080361790ac003c0800ceb02b74c80260800cf10082f0802a0c4e7690000048084081bb2d00025c802e0801f39156a0880300801159136278802408000fb0920d0804a0801567020fec8084080085d0c7a9c803410bb64004409ef73d000014801c0f8364009005165400020c264800b20800a75003114801e0802d49009e288026031eac001e080055704cae08004080ce4d0002b8800e08017cb00359c802a0800371004678800a084519300003c801203a170002039625000340803c6b01b168808c080238304843082da08061f10014c4801e08018f5004a408026080024b0134d4805e0810f19001188807e080136700344480083e7cac000c,
  0x61884800480fd88800340653a0000e247cf4000c082d733000154802808004ff02d654801208002390473e880b4080269b012870800209a984026e15159000200804e6700043080460801fd302e674800808000a72a4f0c801cd5429c000808014590026a4801601e960003c080061100d278803e08004c100db9480120817f51000898803608003df11c914805e0802fd10007e082b40ab428000a39167400080802ba30010ac8004081b98f0011648044080028108003a9023a8d00720800d21689d2082da900bc4036c080006ba7169c803c0938dc000229274800240800175b45330800608014d50d520c800a080ae1300027080080810007000160807808000e9080014b038a11000a08146b70027cc8012157ea8003c08009f70288c080140806c1900200880ac08001150fef408084d3b1f80024080144d11193080e6080063d16e7348106080618b00c858801208013d5000ce480dab41b40002e08002d700ccb4802c,
  0x916ec0048081d5390009248030080460900125480020878f97000028800cb821000042080036d00ac7c80040460d4011409aa64003695f5e0001a0c652c002a08081df0011a88082180000508000a3d1121d000209045c10000108052080051100492c80420800407079ba880900800257007818801a0803b9b01633c806611c8b8004208005b300bec482be08078bf0012988282100024b00cb14803a01f95000480800655019b008056080ea6d00031c815a08004c70dd520801e080023998b3bc801204fa40001408002bd00a768803a0800f6b006dec8018065f64001408022f7000ed4800a0c4a28009208007571b0b84801808016c3001244801e0800337080035b0074f90082080946300060c8042163e6000c6100007f0fd5e480ec0815ee90002d4805e08011471c050080540800ab50052c8801e08da81f00005480020805789003508803a026e5c00088c23b4001201a3500016087412500003c8228046d94054e,
  0x800095080010703345d007808732910000e48092084126f0001908018080100f0bde0080182e0330003406e4d8005408023a70c8340800621ec4c005a08003df02d000815818e21003be987f84024e029e58002860cfd8002408132ad000720800e08003df02e6cc8030d3bfbc001c0781740036a7e980004426612800580813f6d0030a8816a2d8804002808001af00bcac80260e4218001e0220f400160800805006630803c08002e73bb848802608005db1d0fe4802e0802acd006210801e300000374795480060807d3b0068888032bc3a7c003c09293710000148012080210d0018988034080004f080078d0493e10026080f07100011c80ba025fa000600834b97000460818a02b83c00e466731403861ce4e800786f8a08016c0800a3d00d710805c080b65f0014c8800ac46fbc00c03dd964004e080025fb4ca08805403f7e000aa7b9d7c0040,
  0x800e2f0012d880200800dcd0095d880480801ddb030ba8810c0803dc10007808210080062b013320802022f6a00040284520001a0812db50001cc80d20800d87010838819808008050022b8819e0802681000bbc800c35060c00065194d80022080040f0062dc8044080fe4d00016c8058081920100012c80141d9714004e0809cbf000bf88084161e3000580b37c0006008000f18ad3808024080283d003a9880140830c490000508054080215f008ab8806a7b771c003601c93800e60b9884b000004802e08003290df200803c100006d0352c881040e768000760801087064df481bc258dbc00482ec95c0038080a9d9001c84804e080023303c080802a2667f400ca1471f804160801433011f9c80a2034238000c046cf0005218b84400600387fc00b60801d4b1b05c080ba08121db00034c806a2f5a88000808000df08001c10804c90034978180001808024850177908006,
  0xa4e4801a4080058f009b00810c080582d005ce8800e8a3ab4000c3e94940010080044f02ec5c80b6022bf8007e081918d000b3c802e0272700060081def3000690804462c998001001f368001e126cb40008080fd6d0025348010080019100a8cc80060800f67082b30804203a584002c0806f65000b5c80109a3e5400ae020448002c0801391007b40809004ce2000ee044c6400f20800fd9002ea080de1062bc0190027474040e0800151149118802602982400160805c77021db0804e0807489007a1c801293d290004a080112d00299c8094080033b00d05c80500f5bf400340800a9300450c8020080121f358ae4803c080013903a93c803c392c0c000a189618015e08010f10732dc80280800f4d004a348044080314b081e2480100df194002c08016cf2db6248070271e0c00360800ae7141c90804a0c2c7400102e716c005a,
  0x6f1e800486860c8001672ac740024080021d20ac3c80600806e3b00b72480120801d2300270080480801a890012f08026080156504d32c80580bf25c000c05fcf4001e4b7860005a1f08cc0078082315f000d2c8084081124f00015c801808019c700aecc835c080576d000f2c80060800f534a54808042119554003608046f900637080a00800c5b073a7080440836061000068803c0b57f00028068a00000c01f398002605bba4001c0803f3b008cdc822401c01c00420801d950b3b88804c08000c7080035508e8010018081d0b70000908008a7c6c0000c6046a800fa08016930117fc801a5fe880018a08018df08beb4802404205400320800097080017b05bf41019c0808c3b0003a880023766ac001e0422f80010080919d004e48800c0800773003090806c080015b01a8388026647fb4004005a024015c08029870013ec82d836a71400780800eb900505c8066,
  0x2f6f1c008c0802c9f04e3c4814e0377b800b422794000f0080f42b0013e080380800a670836b080a619be6400180a931fd00000c803808001cd1c483c801c080ecf500033c80200801f0d00411480180aa534001e08009f701c82080123e8004007e0b1880003408000df01678880448cdb5000480800047080029304330100ca080f04f00027c85a808038330006a4805e088c87b00006080060800503008dcc80020800269586850801c26bf38000e0df67c000643e6d0004e08003df00672480ba4c3ca000102ee3c0000e0824b9f00041c800428dd3c002008003d70c96bc800c0c8231500000480a608079f70006d8806608006a31dadbc8096080010daf050080080802fa5001870823a025a8c001005ce5c00080805e9f0002a48006949040003609570e100001c804602c418000c080051b00f5d081340804a81017c4881aa08004250060c4807217585002dc28eba801f8,
  0x251b8026a08a058f0000548002082bd0f0001d08042171e5c00280809a91000a14804e08005fb009180805c081409900246880360801acf000f94801e0801f4909d520803c2910b80024101c60004652ac4c0008082e7c30004e480060f5d38009002231800060c8a0130000048006224480001608005cf2bd4848006027af8002c05ac1002e608007c38d74dc81a0080121d012d7c8168291ddc00fa0800df312ab60820602583400280800b9300320480c2080007f08000e31c8341001c1c63f800026cf02c008a080214f002530800a079f2c001e03642000300800f25103d40800cb196a8008c08031b106ec30800c08009550030c8800a10001d300f7ec800606d698000c080005308000a3a358410048080184d1118d0805017a590001248e9b4005413a5540274039a5c02fa0879a8009e1ab204003001da4c00942197140024,
  0x804f6700235880242e1250005a2e62b4000e5d952000ac40d148001e080011901262480023b01b8005a08067450012dc801e0800ed506e818801c068e20002c08000ef02dc98801ea5dabc00360800161a1a3a08048080128f0104f08028080002b06c4808030251d60001808009e30038d0800c081c8710000a88542083bae90000dc80042b314c001208002cf0225a880085ac008006c0e71c0002a080008903839c801c09825c002c41e48c003cb5fcc4008804c8cc00b608061e10003e880b8080c5d7001398801808006f72765e8803c626a3001bc0800b5d0015a88056080032903c9ac80887755fc012008041e70005f4803208006791d0f08800a25a9c400744d6954000629749000300800b930a4890810e08009f500380c80a608072a300088880600827cb5000be880d8046758021e20bc34004c063ec400e667c0e80268,
  0x8001015d1128801408006d3005d7080a008013450069f08008080399b041420802a0801b05002b0c802209762b100001880542897a0003808003fd00bab0803a0efacc00122e73b8000808c8ee5000068800cd69d90009601ac0c019001e744009e0a62c80054080024b00c340816e01bb6c000a68a39000180800db700a6208078194490002603f7b400a80800e2f00280c8126080465d0036c884b008052c30244d880b40806e15005200802e08010fd004884800c0800815013a4c8008280f6c000408006a30584348026028118002808007f796d09880360455ac00241d3f9400c012c4a40074081672f000314806a08001df1bd21880e60800b9900b4c4800603dbd000160abcc8100000c8024b279f4000c9e594400024ed5800070080480704a8e081944cd70802fe0843d1d00008484f4b36d2c001c085c1af00003c800808016930d684c800a,
  0x8000ad26a8ec804e022628004608014712261f480140805e8501787c803413e5f4001a177ef80010d2ad5800780800653005b08803c0800061042f008006080018500a08c802a080014b28fb6080a80801697001ef0801803d560001808000d37524f0802c080a82900176880300809037000ed8805408059210010d0800a0800c3101121480ba0813643001f68801408005cb00abe0803a080009503075c8018083130100006c8014080f9370002cc803a049b60002a04e60c003008000ef02961c80cc1feb64003608000fb03cd08810808010a3415338806601f86c006e4d479001bc0854fc10000e8806408003fb020e5080060efa84000601fe7800f00800a1f0016f8800c080006b07fe6080300807fc3000780805c080016f88e428802e06dddc000c080041b0149c4806c0d2d2c006617f7f000260807439000f74800a080475d0005d080420505bc006e08063f5008ab083762146d40096,
  0x81c427000080801e0803eb90175dc80b40646c40054bd84bc00300c3f14003a08054370004e08002020134002808142e10000b4800e08009552fd310807801f700000402881800320b9f5c002419c154005e0f2910004a6aae6c0052315b8800ea0e208c000628e2e800320836c23000784807e0af258007c8d7320002605138c000a080dc490006c0808008000bf08001372c1141004608017b3003e9484ce080020b0234d8808a464964002c05642c00645cfa54003059847c000e036ef8002402512000360806e8100041c803c083ca25000094805a7014e800540800d81001820802e080045d011de4801808031b1001e54807e637128000835fd28003c080022303a85080160800727003d14801807b6fc003e68d508003c08004fdcce20083a218b8ac040e08049d3023f2081f80a8b50001e,
  0x32cf3800060803455006c348028080007112c30c80660800329215310803001c2f0007208000fb02ce4480361402e0001e1e8b8c010e0801a03035178805a73007400682bc7ec001e038858001008004693d0878802a081002d00486c80140ed134007002106c01c481bc2400d0080b8270088d4800c079bb40008069634000a080165500e2088026080c20300044c801e0800e5961ce2080340ec2c8011419f1d0012e080013d1d296480fa51f900008c080092f0061a8801c0803ea1008a30803c0809ef500067882b20800377c8c12480ea0800fd100180080740803b53000ec8802e0602c4001408006f100e7dc801ec3ced800060802669009c2c800408022310015fc8006221028004a0801ef7085c1c804c080015d50940c824e080041b008ed081907e7a70003014adb0001a189d94005408080150082e480a608004190159d8803609780c006e,
  0x8006adaf5264818c08002c508187c804420b5a400060441e0000c091708001855bbd801080804b0d0007d880160ec7fc001208bd1b1000018805a090e04001a058910009008053ef000790807c084d08011408017ff2237d082540391d8013c9624900096085211d0000b480cc08013d902424c803808007db01a89c80460800ae55d9030806e454cdc001203d0d000ba56fb0c002275f528001a0207a4000608008a500c8c8804604b0b40054a9e18c009208037a30028a080f49470580140080478901e0e880420818bd50000dc802a56516000f00803b1100ee00804c08001e702281880f20801537021a8480780800bb90148848052080c5a7004cb0805c08002b31279b8808804a358005047c4f8001e0801f91007954803408004cd00a7ac802a0804d05033990803c01d7a80092090f3c700001483160800065065b0881707a9e1800d8,
  0x8000d34fbe4080240800b0300847880120daf1c000c08033cb0709bc801e081ac5f0006008008082141f000d10802a0401a4002e0802f6f0120c0802a46b7a4006c2c9cdc003260be90005a14574400728a9428002e083ee9900003c804e01fb60004210000470380ac806008738400500800397009664803a0f9e58000c080040f07b7508012082874500008480240800295a103f480540807039001c448036baefd0007e08002e311a234808404923c005408098fb00084c81b2080b26d006da082aa0800427077d6c80785f33f4001808e244d0000248008080628301145c80061fdcf0000c072e9800821617b4011a08037030237c08020106700009408010e700c078802a05772c01940c8f25f000004801e08001c1802a6080603bbb20001c746fe8016e080ded100114c80b018ebb400640696e400a4158a2c00900692840178,
  0x7f7c540022080024b007ec080120976c2300000c804404004c003608009eb018c08807c218cd0000e09be6c003433089400da0800abd1949088064080955d000d50801a810a34012c1a5dfc00061fe9c8004c08000b32ca600800823e750008e051b9400300800b7b027e4c87bc080112702ab4c803e08255a1000280800c026d38002e187074001422402c00040b2ddc0012080008903d42880620805f2700038c802e1ce7f800380492c800480201b8006408332ef00015080480800a1345b7c0806201d06c001e08000954c7e40803037e56000040d42c8001202a114000208037d502d13080a80800a63001f608006080191b0061c4829a08011810020e080360d9bf40054080065b005e0c804e0800e0902f7b0803abd4a7c002c022a5c06780800a7f43fa248034075a44000c1e768c008c95b4e4002e,
  0x50a6c001e0800013204ac88020702e48001612575400b67f7b60015428b1c8001a10c12400040808cc5000fcc801a08004cf003bd88078093432900002880160800ad900339c800278617800407bdd58001e0803b21000f84806601d2e000da08002ab0245fc80f4585edc05940855fc002008064ab00c8d48058080151103393c8096080020b0b1e40804a08002b3010bdc80280800827002844803c0800dcd0186fc809608011d7001c68810e080745d00bb2c801a080127900de08804601ea8c00143a2c44000c8b14d400963bd4700034355cf8005003a2f8003608ab24100005c80100802f0503945c800608001999988b0803208007790179bc8066086ceed0001608030025e40004833b770004e08001af0334b48078af07bc0052043500045c08005570042488084080044333324080980800d3f003130803001adb00066080009d038e1c8030,
  0x8054550090e0801c0800dab42fca8805c087370f000170801202a55c00c008005f305d1648006080067973e88080181eeed0008218312c001a02f828001208000ef714c1480de03554800b408000d32da370801808770e30001a080ba080230b0079f4809a080565f00814880420801607010a048332080008b08003b90483b1000a080130d0084cc804a0a37f8000a0230f400600804087018bac80c808270590008a4801801c8d4001c0800b03004a4c80140878c550000dc807c0800815009354802608001af01331080060df11400182d9a5400600f4fdc003c2e3edc005a05c7b8003c081599700179080040804021000b28801e0855a5900006c805c8259f400540c6d243000004827a0800053080006d0a67b90066279c84046890d2e401a6080003508000952e7ff1001208004cd005c0c80460599a000501234400030080010f0adf20801c2c93e80014c8b700002e3ecf340018,
  0x82f90b000a2c800208006cd0045b0801c0800b6f0396d88020077948002a08215990000a4805208000ad080017b0ee50100180808609001b90807e0804b0b0241d4806008001f300a35c80020801855000d908034156018001e0806ebd000b64803c11cf04008006c6440042674bd0000a08006bb20cea4803c08000710a005c8036313e780030080259300679880720804fcf00122480bc8aab440124081f69700075c8054080433700036c80eaa03cf8009e08003b98094048030095b0c0082028728005408003c708004d500a2f1001269648c04802c9094013e080007f09cbd08018080214f014ca08014081d4cb000448800408002dd007b30800e0801e95000af4801e394ad8006a080015d08001df00a8b5003801ba84002803d854000e95c918003c08530d700031080641e94c802d608151330023c48036085d595000030814a0ff6fc00500801349019e648016323bb0003e0800d2d002f2c802a,
  0x801e251819f0800c08136790000c8800ac343bc0068bd427c00100585fc005c03052c004c080163300345c81f408020b1000f748052080166d071688801408004450ff5f08016080090530f41480f8085eeb900017c82f821f8f4018601ab0800e40b7f3000b608008c300ae4c802a0801607024370800c0802e2501c1188058163428005a0801c2b0037ec80c6529d880002088ab8f00001c8052710ee0001e08041ab04e47480120800841004080801469de6800100295f8008c08003a900412080900803a27048200811a034f3c005e080109101e990802008002930374b0800a0d113c00446dc1fc001e080040f01e098813208123bf0006dc801c06a614003008002091023cc80020805077002e58802a08019150313348036087152d0001d880a6081751300069c804401f15402289f0b4404720a1cd0006c080079f00769880e603113c00b48a45440058,
  0x44d300002080064100ca1c80540646ac0040084303900023480545554a4003008013df084d8c81b20806c9b001058813e0ce524037807d71c00340800449861ffc80022a112000880801b2f02d4b080780801933009420803ca69de800080f91a80046081dc6f0011048048073cbc006c08023b10846cc803c0b48c40038080e6bd0004cc800a0800239085c98801e08071630030248062080187f000bd8800a08008f546d874801208000d308000e907c6510044080265900d10880520800827052bfc815616129800c0036e88002c083ed110002008006080d89100011c80229dacd00036a4bee4008a0813195000e1085cc08173e30005f880040eac30002c08001e7583ad8805208d089b00008480a41a5dcc00220800175021f78804863dc08001a09d0b7f000014803604bec8006c01ac0000286efdf0003c04d1180060c2f028000201d1640012,
  0x8000bf1b1ae880d208bb3c00324041b0000a0802063027e34801e66c9c00002080051504958c809608007bb30dbb0801e2ceaa4001c0800bb7002724805050792c00a808007f700436480780d633401240829ec02d01c758c02e28efd70001a0828e1100014c80420374d8001c3c8220020408004270049c880c808002dd2f05b8801808005a701d27880240803491001f70802e0803701044bec802001c4b400100341dc001a1cfea000ee22d76c0048084ac5700006c8018098770300000c8002080bf89002300801e080132d0033a48052081365b0002a0815213c34c01f672d41000f808951490000a0805a02d10401680806629011b0c81c003d494002a08001af08007610083b9006e08012711975e480640800a9f0023dc8002221f2000129849dc006c08004a9a491d48084082947700044c80fc29cb3c004c03711c0006083a000018,
  0x807d8d0158ec810e0800dd5006d88805e2586fc00bc08935dd00002c81061175b800bc070ae000a8080035b13ee30805282ceb400020424a800dc14733000180c81000002080033b08e5bc803c06d6b4000a0f0c30006608020b90127bc804e08022630043f8800816a7c800240809145003a3080360801ec101dbcc82327e46e000681c48700028080005308000e51f3a41006c08000611310888006081023d0000e4801806b754014c070bbc011e08002dd4bade880500800ae57a5558805808001cf08003a9010f39005a1f0e0c04ee6cba88000c08058bd003b2080120801ca30278bc800c141c1c00120802ea30174808094a71a68004208003f502a624c01a6a2ca000180803e29005630805e6a2dec003c080018d08f49c80060802969002070801a08010a500184c80282b866c004e0816eaf001ad0805a0802ce90155ac800c08011f50d17cc805a080062b004650803c,
  0x80015102ad148030140c64002a0a875000020dec04003c08165650008e48030093f9eb00001480c6b4065802bc0800eb70e61f0801eaef4a40036bd4698001a08000e5116e3c8286080239503fd98805408003b9035820802c18c028007e166dd4002e0801da517d690804208005d10d72bc800e080085102c3f080d00800727003e70807e0800d3f794bd480d80d9c8c00325bc12000060e23240070c71994003e0801c4b000c68803c05fb0000ba0801517027394805a080033700dc788154054ab000c00acef0012008015c5004bf0804a08009550366bc801208024430014a88148080566b000bb88008d78118042408016eb00ddd0802c080037108006df004ce9001223a9c4003c09561400946b1eac006e4402d8001608004190254f480627461580010052338000821e6d8001220de2400b8084e0c700006c802408000bf08001cd0433150014,
  0x801df50015788024c4e4b0005a080571f015324800c0439ec0006a591680024a2def0003c25bca8006233db2c0058825fb4001e0e03580018080817d007de880080923a80010ae84a8001408000290bc8008072034b140046086abfb0001b081e83e5e40004001cec000080805a9d00887080160809e33001b3c803808019b5008c8c8034194dcc002405421c001e07f09800184ada380002083abef00009480780802cdb00235c816c0801a7b00aca4816e0800059071c708218080048101cde081980801073124af081620819f3f0002d48012080468b03d748803a098acc00380e051c000a01e270001e083760300005480061a0fb8004a03119c00300b16a40058080401b01a34c803c5c897400724a455800320443d40130082618900009c80240808c9900020480260845979000110806c08000ad08002ab02a879000a,
  0xacc808016012a9c801ec080006d2fc6d0807808029a104c200809603c594007e8f2cf800200801a3f003f3880485d2188000408006d302d300800c080147500142880080800959031d78807808199bb00083880de0804e3d0009ec804846f54c004c080c36700801c85d201df20000c2b3388003629c18c005a09b7c800c4779160006e08c26c007036c33c00026142a000ae08041b702f984801e08071d100aec880060c15093000004801c3346ec002a3ad43000540800eed0dd418811408acdb100006080360800025092e5c8002080d4e30003708072c1291400b20656e800660800b3f006bac80263a09f0001c08001fd080025100a759002c08005f3024e80800408007f7003a08805a0b38a4008422356c00d404a2b400fc247d8401f8550e5c058e0787300046080002b080007109603d000e275d980022c35f940006,
  0x803eef00f89880040e2f20001e058374000808013bb0012bc801c264d14002008000e50b102c801eca41e0001c3f6588000288193c003c080cb3b004154802a045298002e1f1364008a08002c5025bd8802a7571dc00a25376f000440829d802140808b130004208236b51974006608001af06a4c88048103058005817914801ee0fa36c018c0326a4008408125db0004e48082080043f02ba2880060800fa300165c801a0b7bc800228b566c00240ab42c001e4e4320003202961400241f09dc008e041a18000603792c001e080099b477450800e085344700032c800c027ddc0010080055100dd7c8018105c6c007e0b3010003c102318023c08008a51c0960830008043af000fa080ac0449e800200802c35015988800a05f8bc001208009c70282f0800c0800829005e688038,
  0x410d401380fa5dc008a2c5888004009325800c0080a53b00d668802465c8e0001408009891448f880281db938004a783f4c00d013080c00120800053080007f345b71006e18b17c00ca080a061008a60805a080775d005e5c801a0800f4d003d78815408053ff000b70811a0802335049df48026080321d0020f08208a3ecc00002b6086400182f5f54002e01fd1000c208065c03dc17223c01ce02c3880060080092f1247888014118370003a03405c0006080017f1f48b0804a08616db000214801e44e9a0000a08043c700204c8006080048b0e1900800e01a47c00520800d1f27f9c0802c2439f80006057a6c0018085874001c0bd06c009e77d2d800b80800335787fc88012021eac001e08f5845000018820603a3cc00760802ae3004890803803af00016808002e301ba1085c25499cc0002,
  0x801ae3004f7480360800e170024d880300805bb100f408800208f0fcb00002c8036033358000a06305400020802aeb00a87080584f7ca0009608013870162b48014891914002e10000c703087080300800f594e7ad0805cc60178006c3f7240000613387c006a0562e00018114570002a080a0d9000d5c809e0800e091ea4e080280801d63015d5080b00800b2d00373080940847dd1000288812e08008bfa754d481444ffe8c047e08016f7000c48808c08016e10013f0800608038e1000ae4806419b1a400062dd11000720c5b14002602f9c0003a01c0d4000c572334000c082b67f000594802c08215f30000ac80160818c650008e880320814345001fcc800a1b6de00020080ca01000e20805a0b8a5c00ee080015b0800377043351004e01c92c000e0bcd3801182e88b8003003c078014c08005b3060a30817459370801a28d2e8c00ec,
  0x82f66500076c80280937c8d00003c83ba080048100ab6080720830d970002f48408083a3c30003fc804834755c0014080048b202ef4800cd908ec004e086f1bb000080809408626800449336d0006a03e514000e488b6000400800b570265e0805008be400012080003508001e704e46d0048da9b64000c825f2c001c0c92640056082580b000c108016080058f507c9c800e490238001c080014b01bf90803c23ce3800142beeb0015008033c100c070803c3e6558016e08002b3092bcc813608029d70680d08096080001f08000fb0a863d004408b623f00004480be6b45a00186080526d00060c83c2080136706907080120b1dac003a0801a4d00598880bc08005810928c0804c5a25380018bae538001407ded000180800f07029a20800a102fb40012b74968003c0809cbf0002d0808c080006d02456881081cd4f8007c08097d3000b1080ec042f38024a,
  0x1b96e4013a08bc191000020805408761bd000068802208b3177000024807443460c00fc0809f530001f4806c2cec2400d6088f82500003080741699e80060080280300a14880dc08036af01c77080fe311b240066090769f00002881920bb63b7000004813e606c3800287ee4d800e41145d0002c0b64f80016080139f001cbc8006080010f2527e0807213babc00a8080085982d54480f008032f9004e9c82000800c315278fc80220800059075138808c0807ed30072d0803602142400c00881cf500001c8022055d4000500de7a000280800d21003db0803e080632f010cfc80ee088c9950000d880ae0800d0f017934803008001a508006d900a08d002608006a1007690803603470c005808007c30e955c800c080025f01e93c80029c299800903c54c8000a08007ed01c0448024080325907662c804a799c480042080531500064c80ae0800b150045688034080007f080037103a021010209b070700000c805c,
  0x803cbf0021e880c6080846100f254802a01fa18004e0512a40022080834d0004c8801e0807cd500020480aa439af8003c0802ed3017ba0800a822474008c187e2c024440817403a224a8a801b008000a763817880440800d790016c0801c0800a7b601788804a0800481193a8c801808001cf080028700e055000408001b1080020b035bd500260803b71001810805a136fdc007c4a1c9c0006080d1e3004d58803c080033ba323c080500800293007b2080220805563027d148026080033d0cae1080ee01efb400bc7bca7c005a1e3898002e080023b08003f5009c85005a08002775b32d880504e915800c68b088c037c0800b8d006564825822137c01500800d87255f6c800208000e9633e8080061cfc24005a080044901fc40807c0c661800d208058c1002e8c800638c32800542bee1000260ae2a4001e027b78005e08024cb035fdc80749824fc00a06acdf40078,
  0x37b444009c0863b750000248006080e12500745880320803d7900358c801c0801079004764815e09ca10046635c19c005a06213000020800c950020e4805e946350001e79c2540042080009d438c30806808005952234808018152d50008808004cd57cfc0800608018c701719c802a0803b7b00ace0804e081f6b500021c804a08019c7001c90819e717134004c02922c001e081d12f0003608018080071301a010803605df3c0012080033d06c2a0802cd90078007c095490004a0816f9f0000f480780bc44c001208010af01664880160805bf3020f0480060801a51049050804207b50400500800fd302486c844823652c034a0a6b76b000008804e0803b8100044c801e080010f2ed47080520800773027da4802604bfa00076048f9c0048081efdf0004ec801e0802ccb00c558805027eea800042c6f400038080187f163a50802a080443b000bbc8052020c580038,
  0x30210001e0800e0901973480d8080ad81007614801a082ff0001609cdf8f00000c809e08008210398c8804008a0e7d000018805a082fd400c80c2a7dd0000048040080024b00cc6c808c0806ac100370484de08004a301515080fe0837d690000ac8250051054013a080136d001de08004080296f00f6a8800e0842b8100011c803c08002330800257017255002808006070aa73c800c08003cb0800463008fdd00121fdf58003e080b64700980c801c1d56a400b408693850000248026080019101397080180821649000b208094044568002622a7a40016180000708000535a7501000c0802a83020a7880c20803a1500a64c8064080393d01152c809856d1640144bc3f3c03e231d9a000a203cec40020085d6c500019c801c080017b0176c4807808d71fb00003c8036085ff7b0001c880500802011000fe880ccb34fb0003c080065500303880e808046a9001c9880aa0819b7d0000dc80c002426c000c0800175024c1c801006d1640048,
  0x801cf30030d880200cb5b80010080085300232880da08003477ac284802e080010d040b18801e0807f87009cfc806e0e91a0003c4bbd08000608453b500010480e86b4eac001a20de68014e0317dc00320800acf002ac880e809d278026608005f300f58480e8080412100963c8014142684001819cdcc00b4064e1c008803276c00140806ef9019474800408013c3007fd4801808005e7003cfc80ba080006d1db638813205e3bc005008003590348dc8076044b0800f008c5f0b00004881820801a51000fd480fa0808365000c0080300800517007860803208009891533648030080220900088480120824f800240800c2f0022908088a43ee0022808000e30d28108120080031d0d4a3082480800e35001ac0800a276954000e23047000181a27e0001cb99f880054080017f8fc100809e08a9ec006008a166900001c8066080606b0005c880648193900030,
  0x2dd2000482f9670001e1c031400140801b250215e4801212ae080058080425b004d88807a08006650523b4809a0800edb04b27080cc0834e4d00055880fe0802dc500702480281078d400d80823bcf000cfc80f607d1f00042112ac400200657bc000617b7600024080049d08d6e880ae0800ce341e56482aa380298015ca819b000020801655001b9480a20809ebf009818801c085b94f0000f0803008001010c75f0807e05b92c017004367c00e4080146b18c9dc80be0800071889b9080260812f770000f4808e080d1030035e880200520780016080730d004914805a080a60d008448800808020b90dc37880120800c91028fb4802a02bb20000a118fec00560805c0500476080100807e670039c08014b0de78016204de9c05200cc3e40062080074fa9be90800408028750163388042080b0ed00b724802409c0b400422a415800020804459002b248046,
  0x8002830145208048080232902f010801e0800e8728d964810406b87c0120082e86d000074800a4214280020333ba800300e13880006c0860c00ac08004ff003bc4800c0925bc007e08001a3013b6080420800dd5011154803c08682eb00020480f6080293f0007f8810252e17401d053d254005208118c7001a70809c01ba08006801b3580004080cef5004aa080500801c4b09ea8081960800815015bf4835c03928c005e0816cdf0002a08002080009502966c80c6086f0bf00017080060836d4001e081a993001c888004042600000c08008bd47bd2880140a30c0006650c89c00760816d39000168801e080132d1d6ab481d60424a0008ab586d4023e081596b000390801e08006ad017bd4803e0804fdb03b2e8801c0800b290218a08024b7d038000e0801a7d0016ac80ba080e0d5000148809a86e4c4001a081fc190000e08018080f4850015d0811420c5180034,
  0x42d9400465832f0007e0800ae741fd8480de080215906c16881502bce18011a0805dd3002904804a0800167011bd08036080325900124c808e0860c2300007880080800119022e68829e08001337b5ae4817601e170005a043d2c01b41c18d4001408031d5001684802e027990001210001370ea0e48002080006108000bf05d0c900600239d8001e081de55000104802a08005bf3b9d58803408002d7054b10809c10e7f8003c08004eb34ff808158080df55003710804008002f904737080780ae12000605395e0003853903000780801b8310414080180800bcb08ddd0806c0392480304080572301497081281626a0001e0800d133ddeac801886857c002e0801f67055a28800c0800757147c00804e08161270003fc804a0805300004080a4d50002888084080da3f0003c0804e078b94002a080028d00573080542526a800fe08496eb0000f481620252e8001203ba4c0052,
  0x2df828015e080089b088dd480a8096f22b000014803a8d6bb8001e08196bb00009c805a41d10800060238140006080019908001fd0221a1002c276098002e08084cd0138e480325da318003c0802fdb0073f08022080ee490004a480c2069d78000c0569f0005208000fb02597480561fac6000b4080034700956880c0da5138032e0802d4d000c9c80cc4b29dc000c7eb01c0068283f6c0064080003d08003770f0d4500620a5ee4700001080300806557000910800a0802a13001be4813805342402fa44a198003c08001cf010140801e15bd240026026cf800c6080026b010a548018083b13500019c802408c09c5000014803001e31400b80802c0f032d248092743d400220080a0f100d38082b20844b550004d4801a38d248000c0885775000050800c0800c770644f8802e083d5fb0001148002080014b0177c8801208021b5020e1c801808002698d19ac802ab2d290014a,
  0x9483ec000c0800b11001a6c80a2048520019e028184027606be480004082763d00027080f01f68300002068fe4000408006651a09c4807e2f40d8004408002c58d1000802406b318003408011694a4930803e088114001c02cb8c000e077f80005a085b00f00007482c403464c014808001852b2dd480720801f7500f63080740211880016027b340078459fe4017a484158004e0800f9501e3e480ae080c613000f6081fa079cf4004808017b90043e480969258b0001e08006230024a4800a0504600026061a5c003c1f35d400040803cd1061c2c803e11b2e8001805e658003674eebc001c12456c002a08001e7080042d016111009c022d8801fa080108542649c82447297bc01ee08006d9009ca08006625dec0078099ed7900001c800a9c0ff000780803e230094e0801408095270045e88148,
  0x154444001002cb14002608308cb0009b880040801367024390806ccc2568002c08009890041808040080308508e200800c0802e3703df6880187cd1d8002608007d300942480429f96f8009c0800d3f4000d0805808000c701bf00801412ce98003a080a1ad00038480c20805aa30021e0801e057c6400a00fe72400300ceba4005608003f5508e8882b20804fa5012af482aa08079390005a080a21fde14001a51774800240801d0900092080060463ac00dc08005fb08a1ec808a0800f31001218815814abd8013c2290e00090025a400006232e3c0002084e5f9000050803a080007132b6ec803602f13000980801247433b208024100001d0800047871389002a08008db00b4f480520800223009720806e08ba82700001c807e08001cf08003b9022859002a41213c0046071bc8011408001b702838082340849c6d0000a880200797d800b20805fcf0147cc806c0312cc0050,
  0x9aba44003c105c5400860800679012740816008000b308002a1137b81028408001df01d8488006080575f002f44807c0cdc8c000e08004fd3f2198807c0800b1500c06080740da1e80348d4be2800a02a166800aa7895e4003c0803c850041548010080824900a3a4805a5bced8001a0cacc4004e0800581091b58800a0245c400025163a000040344e800ce080b33f00049c80040800593537c9c8012150b100048081b70d0018c080620858b6d0000a4812c0806ac900046c80760802ecd0035e88090080013901b858807e0332ac00720807655015528801a080240b000fdc81360801a8706f97881040800083080052701eb91002a080032963666480100a1181f00000c801a094658001cc8f9d0001e085fb0300006c800c03f95400320826b3f000098804e0bdec7d0000048082d4d6d80056320d8c057407ce9c011c080017f16b97480c0080adf50033f482260800139024540800e,
  0x70b30006c036d08005c08000b508005950419210052080048b0156fc8008080017baf33648042049da800c408001a3027720802408001b1022b78805a60fc0c00020802f110018a0800a0352d40014088f3c500004c805a0801c4f00d910810208929330000dc801c0d99d400548ae19c001a03cf9800640800427c36ab0814c110008002a09458c003a0800a85096c30807aba620c02c8136cd4004e08000650362d0804e15ed84000e080050324df5883c40878151000030802a02ecd400720809127006828801e08004e104281c800e2b2980001e4bdfb4002408001af00d8bc810c0800ad900390c801a08000b3041e3080840803d0d02e0b880cc0801500076251b5c004401a144003c080017b0354bc800a0d8f90003c1119a8005008019a90121d880045e84b00024080013d039828801408007551781808016a010dc003c1369a4000c,
  0x8a5f71000018800c08010930015008018080046903f270802a08024f501f2848012019f680020081216d0011a8800a1ae8fc00026742000060676f40000c299a2800360801d8700de14804008011690a527c803208055850003c880f6ba70640306089413f00002085025062d400c608078fb000d50805a43a16c0048080095500c6848030080105100216c800e080e1bf003ef0800c0800eb9006e68806c08007eb07eb608010354d8000021a881c005408064390024c4800608000fb0359f8801609dd3400428a79f800365b34dc003e08004ff035db080420801877000fdc8004080742d00ba9c8018080f0a3001b3c800614212800261409b400340805e2b0042fc800e080768018c13b5800144025c58000a080035b53edf485d2080121f0022408042027db400d20800281065908801c080002b1034a0803c0800a97045a08800c942390000808000b308000fb02aec10028,
  0xc56e00016080329f04ade480323ae670001e1a9dd40096bc2528003c090f100012080b040024165524003a17c0700066080fd6d0032f4803c0b5f4400540335c40018080464500249c80242fa804002c0802c5700253c838a083913100008080f60803d4304412c82f408029690a4ac480280800b150029f48026184cd0002ad5ec9c001e08000e91dd58080180360d0000408004a900d968801a25a39c00f408033070013448006080380b00042080140800713009988800a74fba4000602de8801160a09f4001008121c00609eb77c002a080959b002118800811258801180f6c48002a5b3c740024080035901c6bc88ae7295c0004e0800d3f0c1de48024080061f0061848010028f8c005c08010af0d493c80347fb24c007e09fba00014028b6800160801eef0009cc80300801b551074e4802a,
  0x8007d304089c800e080229f00085080066ba19c001820881c008208000b508000c101daf10038052600002e3ed4ec003247b940003a08011ab1a38d4802a01e16800300802c9f002628807208003551370ac804208003014f0a70802a081d7890008ac8012082f4470000a88018039d08009c101eb00038080119b01b560809c0800fa72b883880fa080295d01179c810e037b18001e04266c00020bbd18002a038884005e068dd80036080010708001750a6df50020074ac4006ad37ef8002c0806ccb0011f080e20466a400a403359c018a0812ca1000150820408002234fe79880e086496800360807b17000484800a131aa8005c080082119c51080b29318b4004806402c00080802d65000e84807806208c00d008002a1005d0c801404a1dc010c08023290024e480de080013d080022d087b41014c080079f2afbc88088416cb800ae18279c00ce,
  0x8000df080015113580d000407626c0002798d5800400804f87005b98800e0800a3d00ce5c80720800409008ca8809c1e22c000160804177001dc480027048900046045624002008017d50058e4807e080adf300c788803608005ab02cb348010422034004a133f88000a02c0f404b00800cfb008b8c83420e75d00032080024b02f5dc805e0802afb00369080120800a490f03fc802c08001e701b82c800425857c0014080629500deac803c0806a370065b4800c0806b9f0003d4802208005d556f0d080084a6e000168035470003c08006fd00a838800ca245a00054080028701de788010081e5cb0000a8802c039980003c080037302d0e8800497f5000026080091d030f3480580811a1f0000e4800e0b63d8008208e2001000054803c2e995c0002b5ba7800220803ec500141c824e088f7fd0000388438055b28004625eda4000c0a7db4002c082655b00056c8028,
  0x85858004608033b90009cc805607dd10004625f62c00600828a11000204813a4a8e1001a8080000b24c000c092bb39ac007c126624007a08001857fc07082e80800cfb002ba08258083d23700007080224acfc4000808003291d842c80303299b40028611d3c00b4389cac0042081742f001080801408004270a2598801e0250c4007808006d3d19ccc806c0c9558d000004801c08515d700003c8032255a58002a04bbbc00460801d530015d8800c0803bf5000cc08132051edc002a080006108000651d7b890012080d29d0047f4801e08002c5008a48805a0b31b401ec08008278a597c80fc08006bb06939c854c0807a9f00021c806201e658001e148bf400060800d8d006e8080545dd468004c4e7d40001e0800d5511c6c48014026dac00540800b0301bd24802808053e90258e4800e6fc698002a95622400064fb7a800481f58a8002a,
  0x31c038004208001f7aa97cc802c08000dfb000fc807e7819f00052080006d032634801208000c508000e50e46d9028a242534049e08004cf053a38807e0800a853c00ec801e08562450000408048581510000c08227dd000518804626f07c002a08847e5000108808a08000950af9d4804e2a95b8002a080010f080037103264d005c08006c54f20c4811208000b301bb888068080030502c188802808218e70000d8802008042230488388018067e28006a0800cc701f23c800e02e2280034080107b52ca1080180811c230045c0802408002a1994c38803008001a308003ad0174d90174080201b005370849208003130c266481fe0800a9711a5d0806808007270034c0802e4b1f2c000c6641dc01040808af5001fdc8024084ae3d000304805a0800b110246e8801608000c50182f480200834b5b000124804c35f0940036d43268001a08011590013f4801608006d3057738800866a018000c0717500036082daf30000f4801e069a580030,
  0x80d5970020b482a00809ab7006874800a04684800685baa280028080023baf2798804a77393c00f05ccfd400be023f88000cb9a8700012228b7c004208105f10017b8803c0800335cbe9b0801e0484bc001402302400ee08000e9023c10801e1281b4005a080690b000660805c0800df3001f28837e0cb51c01564e8cc001985fc1d0002203549c001e08004450409b08032080187f0115ac802e042d50007208012fd0045b4801a0f8b5800225e31c40024081d7ad000084800208000a308000c713cec900580845b630001c8804817a138002a080014b064b24805a0816a15000120815e0800e6b1ead2c80fc2ef8f4003c0816b3b001714800a081e7310004e0803cd797480012019a1c0048b6c6c4002490e4e4002c080096b2db494803a1052a0000608279a10000cc803e0800eb700a7a8804060cbe8006c03b400000c,
  0x8002ef01328480322e5af0007208003d10109fc80a627e2200174028c08000808023d504c558806a0812f79002514806208018df00e690802a08004c1007214800406f4ec003e0877a8001208000ad05122c80880950e2f00000c803202f9600172080202d07a55c801208002ab0fd5a88012082f7490006548044080028d06acf4809c083249d000184809c08001f70945d4824c134e3c01ce0d04080004080013903bac080180c7050001401d4b800540800bb70113c081fc08001991dca1880260ddefc002435042c00ba03afc0009a08005110050948018080160f037944806009df2f700000c80240801933000fb4804e088565700004880780804cf302f35880b402e92000240514f8013e0804f6300264c80b68d26f0018c0806997000b6882700477680036a73ccc00160800653141ea08008081dcc3001730800a0da334007208007cf005e98804411e4500012,
  0x8005c90bc41c8066080794b0001e8803420655000360802cb300081c803c0803d030008dc802a080065b00dbd8806c080534b004200803e08009fd04de0480589f4be4003e0800f5b005d9880d0037788025a08094b5009ed480a0080b44300038481580807cd5000cec801e01df0800060800cb911964480520801c8d01b768800808870e9000028801e08028c10008fc812609364c500001081f84ae4e0007e3540ac007608046c9010c38804e08007092560d4801e080006505e560803002ce80000633e88c001a08002e30b5f40806608001af034694806c05a53c004008002ab095b5c800806731c0028080047f2a9b04801208000113a7c5880b60800685408e74808a08002f50aa34884421182e4002c0800fd10024ac8004080673100e28c8002084fc33000050801c0802ab902d9a8808408002e70c8eb080681f2c200028c313500018584e20000e080048b40de9c822c09b5d4001813edd40024,
  0x97a94010e080028d03c018803c980b500008080033d130f60803a01b56400b60422c0022001e60000380801b411efaf080b80374a0028a083acc900049480044b5afc00cc1f3c5c000c080008908000b5192355005037f2d40076080d0bd0034388042085cff5000054800e0800101013048802e26f244013a01b9c8000615e3bc003c0802519059774805e080302900d7b8800c41df00002c1d1a1800702ef5180032962f44002a08002690473f0800a0815cad001adc8074963a9400400800c1100ae8481fe5dd69801b60805f5700120c8026080824900022080cc08ece8002a378a940054023f2c0046080243d0411c085840800a61016328800c08145490000e0800c5d1b9800820453fc003208038650023208010080031305dc00802c469f78002e080800b000a14800e080b1f50071908024034cd8000408001b105a72080ce,
  0x801b9100150c8044343b7c001e08061f1000398819c08016a90dd6a082240f4bc800a001b648008a0726cc015808001cf08001e702b155002a0800d0f0098008286080924100047480300804d590014f4806e08010b103050880160c1df4004808017ff030a2c800608001af01a190804808002f50079e08036593304001e0803f9102ba288044080cfb300301080481fdd20000633589c0030054ecc020e0803b1b000d08804a721fcc001008255eb000234802c97a5b402500802905043404804e080657d000ab081c2aad20400b40801b37001df4812204582000b8080c775000b70801a0803173004cac800c080008b080009d01bced00720800f0b020600806408000a308000a7126b5900da0803d37013d0c803a031fb00014128ab8005a0830b8700006480300eb51c00a23d5310013e08010394cb7dc808408066b500035c802a0ed8f8003c2d0bc0003a08012d1045b648062080007108000a307e0f90022,
  0x76f68001a0ad0d4003a08005d100630080022d0f8c0022080050b08007f7002f89005066387800fa04b36c016e0f13380504080003d080008b04aac100a40a91d8009c0800269018d408054052dd800820800b2902550c8002038ef00034a4e39800240800751475da0805008573e5000040806a080143309084c8038080009d0283ac803008005c90f437c800a8095680018087f180074025f100004080b9ad001f98801408031a9049540803c136d78002a085b24f00005c804001f68c0042673a1001160803b5300088c81140800eed0043b484503c0cac0364087e36d00003c80120d19d0000208f330d0000148016080012508006170176a1009c9c1e480020080032b04c478800a080017ba9ab8c800e3e88c800040800397011d30801a3043e4007e0803d73029e00804808127610010f0801e3a8c2c001c080059f12c834803c080027700b8ec80e402bd340090,
  0x8013570f2a208088080033700e01080c8331d00012401cab803b6049de401f63aa2200056031cf4002a082640700092080520801445017f1c807208087c5000408802a08006fb00567c8014080010f04bc9480be083044f00096081560817f9f001b0c8014080979300c074804620c2800020080010d020b40800608000e5298754801608000df0ef928806208016a9085f34801e108f3800161aba7c009c0800c412c3f7c80c2081d8570017e082e608062d5009ad48402080006d08000e5088951001436d50800460800a8501e1a4801202dd3800aa068e6c002408017bf0582bc8018080341b033a6c80423895b80072051b24000607b7a8004008000650c89b8803608020e306c0cc8020080bb5b0004dc807e1213d0001c39e598001a08000df0224bc80d008090af0036fc816a08018d90011b0803002ad7000de080101f00ea64801017cf64006208076c3000470800a080049d13a5bc80ba,
  0x836f4803d80800595007448801c100001397770080120800757005ae4801a1d267800240800065b39f20810e08388130006a48046080bf4d000ca8805a0a82dc00020800527013d00805a080164511582c802e0852dbd00015080144582b8005e08007ed03228c802451609c003c080276d0027b4803c564804000c080016f080044f01fd4d000e,
]

theorem S0 : RSFrame.seg 52065451000000 52065451997816 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410510410441551541115450555514551514554555555155545555554514414515114555114554514550515514014555515450555515515444555554515555551555554515555554555555555555555554555515555555555555555554555515555514555555555555555515554555555555555555555555555555555555555555555555555555555455555555555555555555555555555454555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065450991808 0x0 D0 7614 = true := by decide +kernel

theorem F : RSFrame.finOK 52065451000000 52065452000000 52065451997816 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410510410441551541115450555514551514554555555155545555554514414515114555114554514550515514014555515450555515515444555554515555551555554515555554555555555555555554555515555555555555555554555515555514555555555555555515554555555555555555555555555555555555555555555555555555555455555555555555555555555555555454555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065451 * 1000000 ≤ n → n < 52065452 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065451000000 52065450991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065451 <= b) (hhi : b < 52065452) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065451 52065452 RSData.cov b hb hlo hhi
