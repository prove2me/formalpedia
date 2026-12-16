-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065025
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:38.399489+00:00
-- url     : https://prove2.me/submissions/c4be1977-4ad0-4126-80d6-076d19fb3abe

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065025. Every even n in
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
  0x8016690551fc806a0800da3027fd88062041d2c0064028dc400a208001f30b8a88831833f40800ce16cfdc00100802dc700f42c801a0800abd01d0d8800c056da000e211d87c000229b7d8000a022ca4000c03306c007408006a30084ac803603ad98003008001bb085778801808001df01c658804c31f47000c2c8527402b0080025908002ef04791d0218080571f00a3948010097452700000c80da08033eb00b8e8802e080085d00507c8018080637f001b9c80d8035ae4000e037d50009c0814899000188800c9822e000360822d8d000ae480300f82c400ba08012c10022a0806a08018130820a48030080ab110009e48024080020b006bf4800602f808001808a528009008021d7009ca8801a10b194001e0d8a2800043b4270002005431000dc080211302b128805408012710041d0801e080258d032e2c80360809a610006d880f8048e1815f0,
  0x80075103676880305e65d8000208d7fc002803701400320800083a03f70800c080475d008f38802a0802f2900da1480420815073000820801e08000c508001750989cd008a080341b0071f080a60800ffd00e154809e131cc8012c06343000820800a490156fc80300806317000b0480320800e175712c8801808120370001a880d20800359080059f00cc7d00a60802263014c5880080c5c0800640cb31000180802ac50161408006084ba090002048002080006b1e023080340803775000888826008007d3028a7880fa08011d71e74f480c209c83003fc0877a85000038802e5591dc000cc8f0ac0008a02bfc00900f2f1400128809900088080022d4296c0802a0801b9100227480020802d070042c8801213135c001203152000161f1cc40030080012501e1ec80420801693013590801a0800977361c1c8034080006b04262480d804362c00740806a69021f6480b801e51c02ee02e8f0010a,
  0x82a65b0001488394041cd000aa0800bf5004fc4800c1006340024080580f006064802208006d900556880300759180008080035b0a445880102d8dd8006254b27c0100080148d01ae44809c22c83c0068080546b00f6ac801021b19c018e0981e001600802a1d064920800604d5bc015604a778000808024c500ae88801c08031c7001620807a4abbf4003c05477c02e60801181000d38814608008690e59648006085f67d0000d081143b5ee8015c0805efd000dd0800408001e7008928804408012b9002c60803a08000e308000ef0b7b0500680800e5d02f3d48078050e0400a0045ec40024086b273000054805ad28e50003c08086a7002ef8804a0e10f400ac08010850369e48006080003b06b940807a08009c70215248052080321505b8a88204909a20049a0802e97000a1c806a0801b7f0329588032080395b001e94801cc240e4001a08625ab0000888040080017b271d288030,
  0xd5758c001e08010692591f88136c7c20c028a8c084800cc07d03001903e31f000140800c9d001d7880ee07367400604e1764019e194c1000388b5d00001e0800239007e8c81060800aab8cc5088018080164f13db688104080004904168080100e86200050109dc000525de4e400263179f000940800377ac6428802c080ca930003b08012149e0c04b408022e1000ef4805a080348105ae70801408003f1ae05a880180356a800049961b0008c4af158004209d1d4b00001c809c36578c01082ae78c004608057e5002f4080020801a2100611c803a04c6c800360801f99018504804202c868008407bb1000264d3abc002a08050fb0092908090078bb000640f6b28001a08008590043e4803a0804ea1019620801a2e84e400063c8a20003c4c42580084bbc9a0002814bb90005c,
  0x1b3d80026ceb414001208008bf0130d8801205543c00221926900110c1715000c408004d5013d588338080085d063e388360081fc870002188024080292105add0801002c7900002214bc4000c0824a330000a4802802244c00720ee1a0000e080543502212480520a43a000ec0f1478005203327c012208016a90f2ea080dc0804cf10004088044080b6d7000460801e08006f710f2d480160648180014082ac9d0000b08016085cf7d000084803c080046900323481d4080f35b00393c831e08068e100ab18801808050b700394880180800f950723d8800e08010a5039194801e091fd0002a1070a402020803d910025c8827212a90c00461dc7d8000608000952144048048080003d08003fd14b975003808013271b668c8048ab4424000c64a47c001e221c980060080006b1e2e7880820840b4000297b85000160809c9700039c806004d67c0020,
  0x223408004c258810011008003d160a310805208024cb00194480f212ffb8013e080010708003f1018af50558080051700e68c81020e1ef802b2080007f080033702f12d00220b2d10000c08011690365e8801809469030000188090019bd800060e826c000e0802089021460801e1d07740006a50cb8008e4d11ec004808008bd0019ec802a080040f004a28801e09b3c4001e080a00d002be0800601a004003e5c8f48002808089db0005e8802a082a095000594800e08052bb00e738809c080055d01276080c42747280134080010f06ad3080040800ab54ee0e880de266afc00f8081a9ab0005cc84de080008b027b40816a085bd770000648022bb3f98001e0801d2312354c80060800dff007da08012184a64004a08008dd01c018802e0da2bc005a038a78001a08042830439648046092b68003c703ce0002c0800b99007d48801608044bd0060cc80de36c8a0000c,
  0x802159032ebc80180825a870000cc8006080009525a820810a742324018c86e91c02d035d554000c080c7ff0017b4807e0807b0100098080400800d130cc300805c08083690015088198080028d00b7f8828008cb4d90000188006080268300075c800e080783d0024b0803a4b1be400260afbd000180873fdf000100800a15cb7c000808009ad02236c808e08004c700bac0804808011ef0231f0806c08003d10d4fe8809c8e4460002409251c700001880500800b29a05158805a0800fb3011084832e080031d0c9828817c0800fa300ad508034080aea70002588030760b78005c086abfb0000508118080019101ba8080a2354d7403540811aa100177c8014c7862c004e0805f3300a0d0803408000b508001b1070ab9001808036d10024a8803e080753d0004c4801e08000c508001150c5a810028449670005445ade8000e02965400048b4a3c00320800065205900802e096dd710000248002082c03f0000a0800408020fb02da088008,
  0xaf118005802d828005643e4c400760800c890731d0801220cb8c002001b0a400420801a7b0800c880040b3820002008005e70090e0806a03c4ec00aec5d210000818eaa0001612c624004a0804c570045a080962498740016081e58f00007880180564a80026080560b00443c80580199ec0018080b0e100017480bc225194006008004556de5b4801608046d5000528805a080445301494c802a08003297188c080ba0807e9100185481740411cc019408006531231dc826a0878c7f000188810e08096fb00140c804608259e10000c0809808276f70005308036080006b0cd93c8010050fac004a0a5c93100001080520800f314ee364823a0807e2f0009d8800209362c0042086d451000130803c0800dff007df88066080154301d25480182fe4ec000a1451e8001e04cadc0036119ee0001a01f99c002208021850f24d880d2070e8400b4,
  0x8420650002f48042080214f01c650802c08001eb016ee8800408029e90016b0808a080071300f12c828adb13e8000c0b8a90001c0524b8001e08004931ffeb48012080267b006198808c080043f0800761004a8100ae0804ccd03ba9480240805437014ac48006080002508000b50f41b100b2d0fc2c0024027bac00420803899024d20801a08015c500166c80040fbcc40038080013d37e2a480b8081027d001b5484b8083b5c100038c807e0801c73003e9880220800293022bcc80200ea71c007e0840fc10002a8832217b3a4004803831c004a15e3b0007e080746b00769480100861b4003e01cd98000614faec001608008e102fb208014080b61b000208800408008c303261080b01d06f00052d0b5ac001a08670f900005880be1a90f4003e080dabd00190080780804d00028083334f0003c0808c0802ed3014c08804608006472c9ebc822e080222b134c408074080fccd005e18852c080b15b00018080d4,
  0x80004f080005903553100580805da9008400803c2b94e800600800b29010cf8802468748000264ab69c001008083d7000aec800e081b433001ac88016613584001208001b70aa298801203f08400660802581000d38801222167c00480802b31001fec8012080e77f003de081b2081fac90000d4800607819000040fba780032c5b3b40010080109303107484140806e75004c8c809e08017e103ce80800a8b6ca400780b8974033e08003d1006b008064080580f017c88801a0801d230478b4801888dfb400100806869010dac80b4080008b0426cc8090080215b0064a4802a08963650000d880ec0800053254900801274891c000a081500d001a58806e03044c000c3cd714002a464080004608217130000cc802020116400b4294d9c05866a5fc0015608000c708001a5014dfd0008383e04001807cc3c004e2e5248005e080011b14b62c801808038ff0020f4803c,
  0x85ca190001fc80a608037610006d88006080052f9050048072036e2800d8080a6510093788008080368f0027f8805a1f2e740012048760003008412450004c0802a18b7440084c008ec006634f47801082657180018021d88003a234d44004e0806f9b01b3488036251c9400fc080026500a52482d8080cb9900531480a809f66403cc0807939000a4c80700801a231018a48006084a1d30001e0800e080179f1a9e84805402a694003447520c002a08111d3000de0800608004fd0399fc80140c5e38300000480220b6808006016c5780020080004f08001fd077b79003408012b50088808002066874009004ac8c015a0904ce3000048802c09b4c2d0000108010089790001a0f481c000a0801e8f01c8188084087420000c08ec4ef000018808a0802d4d0062dc811605124802a60289f40192097838015c2ab8a000b4080085f103c588024,
  0x1a1bc4000c0c8fdc0030082e8f5000714804806ce1c00081672fc0040023094000c0800829002d248024080025704833c800808044c90006bc80ac08051df008d54801808005170db75c8008082cac001c08000612aa65c806e3b4a480052093ee8300002484d6112ad8004608004c13d9c4480440e7524002e0800511004458800608000c50ab3248032080016f09ada8800a0291e4003e08028070139588084081ed81000a308220087cae300003082000439900016080561501293c8032080421f046c608078080eb8500077080b21c596c0014080a1a500247c8028097a7c001824e9f400142f665c001c0800a81005b4480023cb740008a0a4e94001604de800026080bedb002794802a080100302dce081840abb88015c0196e0002a08018b3026e7483e01e9f9400be04e99000a808004e142ec408008025df0001c0804e79000f1880c2,
  0x80112700563481700807a5f00f7e4819e10028800c6082ba8f00065c803c2b2e3c001009cc7e300000c8020080004904b79480648c670c034a034cb8002a0801e8f0f9cdc805e01b49800480800ffd073fc880140550f000b2610b24001a216938002210002cf05ae648006080017b450078802c0801a930294d0805e080011b00ec94803c080201d00906c801aa70e58002e0834b8300033c8036080071f047940809601f3bc000608004272fdc48807e0c6444000cb9ddec0038080842500137c80363ceeb80064080010d080010f07821102000802285000df0865e080917b000264813e10fa5800020806ddb00b524806008069e300d4bc8028080427d04ffec8062c71cc00006372a84007e081f7d5000a28800a080121d005064801819607400120632d00062100001d4ea5348012083aeaf00005880160800c0701098c8002046b28008408010c906733080041c3a88001e,
  0xc6683000b2080040f004ecc806808083e70035a4809c1c5b8c000a3d0dd00050096021d00001080a231f90c00460804a1d002760809808243a30000d0801c1b5f5800680800b110666c8803a08a570700006c80962ed2c8003c255db00044080002f1c310880362d4fb400cc0823b61001114806640ac18011805a70801880800fa3006fc8819608c21401942e7d1c00f6551f78000c085033f0000a080be0801e2f0323348012080011b27708080020801319020ecc800a448248000c0800a1fb3fe508002098078700001c808208017a5258408801e04f5b4007e0800e275e899080080800355088f0082d40800449004d2880da08048790006a480dc020ea4000e080dd7d001d5080282c7d8000300201600008259810000402b69800321c4fa400e2080022d0187e080840b33e8004408b2c61000050808208045e3005514802a02419800d2,
  0x189f2400905ec53c000e0808225000428802acd213c0060080079d0575e48012279eb0014e32f73c00440814ab300015480225e9f6800420800083857c94806c1676040078080f2b3003b048002a6bf5800662966cc000608017271ed6a0800a05e2fc001a0f8588002e515bbc008a0507d8002404c02004fa23cdac01ea04bfd8016a080023b00ad0c8072041420003008001519a8a0080280801f3904d8b080241e5b08002408000a702aa20801e0800d21005f7c80362d00d8001a08001cd08005f300a5f50118023e2c000e0843f8d0002c88064576150001a06e18c00b218e748000c1d658000441a9798001c02bd40001e09273c100003c80e6056c48004820bcb802080800295a09578808c076900005205a1bc00120800f5b005ef881c20830ed100048c831e0800c4150df488014,
  0xb041a4002c0802f4b0052f48018182fbc004817b31c003408011ab0015fc805aa013b80012b8d2ec001808353a500006c80120cd8600008080013700faf0807001d4f000260801faf002b348028080040f0c09cc800c91fc2c005a0804c210006d8806e080051b0058b48102083dea70001b88280020508001e080022d6b46e4801e941010010402aff8003a0803dc1009bc48098084724001c08000b3896d3c802c2b7ccc002408062410002d4802e6abcf0000e080637f00047c804c080025900f6e4803894249c000a49f638007853293800080801a8700207880060be5ac9000004809a05fce8003e60019404240213540044084c2ef00009480163e03a00032080017b013d44806664dc900028081961f0002a0802a021fb4006c0e673c0174066f540404157e3400060802af1001058804204a8cc0028,
  0x813fcd001be880280800463087af880060816ecd0000cc8252080658f00f9488018080eb39000108803e859ffc00466b0640012208060850008a4833005fd34006c06c54401da08005651668b08024081016b0000f880220960b3100000c80601acd84000208003fd184ac0800c081eae5000088801e06eabc0076080092503570080b60805dd30002d4800a0800af1292380803e4a0eb400f608001c15162d880902cc6680010080142f0049988030a34bf80024080011503b13080120b9e8c0042275fb800540831a750007208074080013701d42880100804c1b0003a880ae04407c003e08008f900550080a0080775900a8c0800c0808f71000f18803c9255f0006c08000a308003c7049369021e080023303d88c85a60389300010091391700003080120800fe936b88c80840ef4b400b4080136700a6d4804e08001cd0bc280806205111c002a083c6e90000f880940648c0005408000d308000e308ce690006,
  0xbdab8004208079070045c4802201b090007408003f1009308801c7da9f0007e080f7cf002d6c80380391ac009008072430055848054080b11f004d2c8024080121d000e0c803a0800829008280809e88543c0064080370100792c802a0800fa13e6e688044080064903d720804008024850f9ae0802c0800bdd62c4e8802282a99403a817757c02be171b28003e081cf5b00052c800c08128e100043c80280800ed5060f0c80500802777092714800405ce14003888009400364be450002a0800a6700896c806608000df08001c102dfd100c00a0ff89000010805a14c0fc004608064430093f08032080d8d70021048040081523b00255c800e1ca27000840845a2b0001288010080001f08000674026a9011c0802c930196d08028080022d37ca408074080003b04adf8801c8917200050080ad5300040080040803be3001488809801e45800429947ec005203882000240944bb70000188066080006b08000a33d04dd01ca,
  0x85b86d000164808208a1c990000188002081fdd10004c48016051528001a0816ae30000ac80a2a87b400022082a38500089480780805b3d00ac148024081de4b000c6c80a80804ac300404480060800c830030d88024080024b7add208072030024000e9dcfa000ca039d8c00fc080032903b37c80f80801e1300cf94801e0800ab5cb5318840e06cd1c014a080800b00dc48802e080f7eb0001748006080139d00bc7080680810ab7001100801e080026b080036d00aaa50030019774001c0f38f4007202308800440800a6f002a40816e0811d1100074c8010080346d0016a4805a08ae9e5000090806e13277c0010080011502d21c80120e52f0003824758000f43182e801ec2079c0004808008ad55473080243478c804e2439394000a617fd00020084cb000940801ca5000828803e08d50af00001480220860c0d0001c8800e13609c0018b6c464003408043eb0027e4806e,
  0x6141c4008808000ef37251c80660802987001f08803c0452d0007e08080cb00885c80140800a97027d64804c01ce3c00a45ee67c01860ff70005221c42b4000a08002a5006498801208000d30bc8a4800e0801475137ff880220801c99004794801a500350002e3ed29400181acd6c001404b7ac00cc1f351402b803c91c0004084dec0036085b2350000c0801e0518f4004404991c0070226d94000805afdc000a081980b000618804e082364100009c81040530a401361bc798007e0801d9f1340dc80080d247c000a080038f01729880803e5c88005a080004708006170331e50022416070003041f4900020a66270005830f78000da0cc75403160801afb017520834a08000ef080020917962500525446680006024e64000208001750112b8801e3e953c00120e23d800780851d8004e,
  0x8795170000fc801a5c1230000408ecc80078232638000204b35c007022587c00ba02f9a001e691e8ac01d6080327b00d118802208001b105976c819a5ccb300036080017508002e300e78d003c06da8400300712dc003a56bbd8001408018130dbbb080b88953e000128a13bc004a5f9de800b808023c50120a880023c3ebc001e05c8780004080189b009810800808178bb0002208006080708d000a6c80e20801ebb012630803805d8e00136080201b128a54802c1189e4016ebe3480001c0804897000408808408119750021c080302a3420002a247764016a0800f31001768815c080004707580082ee32506400d6084a21b00004880fe0a2f8c002208026b30d8e5880264785ec000a080d50d0053e8804e0800af3223eb48014080082703eefc80040800065080020b0550bd001a0801fff00339880100800e2706f078802699fe2c0084,
  0x8005935227d0800408000a31bc018803c4656f000b00886309000070801e06289c003408009ad014064802c0803581053c2c808201cfb00024080234502f508801e0335f4001208000e5058a5880b408003fdc8b980802408002d701f7b88054080125f02cc70807209200d70000248006af8720009c0806965006228801228362c0024080d75700096c800c0606e4003c08000d3d5735c802a080204702cc28803008000bf09fb28812e269c84000a0809715001218808c0800a490d53b08046793944006c0854f370000b480080a36dc006a080109d03ac688054080010d043ec080380800c11494870803a080563f00042c82a8958444012a08048470065b8802a0805b790002f480620801675006d6080700801039030e4081e84fb190001c20d0d8005605ecb400467e5e8000ce020f6c001601dbf8001a081da6d000e0c80a208004c100514081e40860bab0000d880aa080663b0147c48040,
  0x80226305e078803a080027701da9c803e1275e80088360a680014081d2ed000d0080460a2ad4001a08201230007c082f220adbc013208017f5004788808c08004fd02a0e080725afcdc01e413227c033008001250800223027c3d000c05418c002004bdc4002e0800335798ae0801a09b1ec002207957800141ac380002406b8b800180812083000cc88052080013d08002b301c14d001801a79c00425b5f90000208326470006bc80240801b230043f480286065c4001a02dca0005433f78800b4080037700c1d0800a0800509061a7c800208072d7001bf880528c199c00262a3cf800180800fad1b11a8818c180000b42298081fe05b5f4066c57fcd4001818c34400520800b1b010608801e080023302432480180801de115d734804e08001a5010c50801a08034570025348052142ff800020fea5c000cd0e2a4000ab206f8002c,
  0x809287000fac80425c1c5000900801ca3006490805e07f95c00c00800f53019014817c0801807122a148066080048b003a10802808060df001200800808011fb004790803a034b3c003c08005cb017364802a0812a370004b08018080008308000c70bd7810024080a76f002f5880140819661000b90804601bc240030032ae400320800a390041c0808e2bf85400360808105008238806e080cee300155c800a030108003203fb0c0088266934005a0801d210010e084dc0415d8000a02bb8400180800bcb25b1448020b8db0c001601d56800444acd100004080232703f70880d208001850373ec8096080018d08004b101162903b61508a4003608110810008808054706f28004822b878000608085d300049c800a227bf80020840158001603561c006c080363b005db480240457d4001805bd04001a080dc270022a880468e4724003849678c008a,
  0x80236b00c30c800e0803d9700bc30805a080e8a500011c80640938d9900000c80380813c0d0002ec807c5030c4002008015bb12ab4c80400800f0d55ae2c802601c9c0001c081cab30005288014080187f038720802a0801cb70042348048036874007e080016108003b902c38100700801af30716a0800c081014b0027488078081683d000648818e01d77406c408001af06bf7c80080217cc004e0800371010108801868c69800be6ab7d4001e0e8f20001a08022db0038cc8016a824000044080762d001d3880180c330800900ea578001608002c5051144800208002e31b48b88046148e9c001a0804739000da8802a0877b7f0000dc806c03babc0022156b580024080279b047880801e4731e40038080065582e284801c081f11d00165c80e4388344004a10304000040235080020afbec8005a08064f70003ac80a808010c94dd46c80cc03a97c04b61e9110007e,
  0x8005510459c080440c3d28002a08005f3011abc801e080014b0488c8805246e24c0006673a5800923660ac01c008255a90002c48198080227f00083480120810d2d000180805c03f36800460725c403d4080980b001f7c808401d04400160fb8e0001e46572c006e6876b8007c080161b0026d0801e08025cd0009cc802c059b54004608002cf0c90f0800c08010c902434880140844ab90004708030080ad5f0015b0801c0800d130214f88012080bdeb001a9480060850b43000228803c78a590008008087bb0060d0808413c64800401298e8003208001b7080035501513d003ccb2f4c012679c60000c608002ab0e00748622045510017007a51000221134e400068c97000056253934006407d6c40024080006d03744c80120801db300486080065aa434009008006852459f4806839775c005812843c001e080214f0028c88036,
  0x891c39000078802c080bdb3005290802808c21d900006080060800455080076d00576d000c08001cd02b35c80840471240006080026b0371b880020800e4b086ddc800c0801ac9004724806a080065b1bf378801410adb000220800d03005db4807e9e11500030080da2900027080e00803899030f10806a080187f04e744832c03337400760800287550f98802a07524c002c082d2750002ec801010000290866dc803005376c003201aac800ae6d07ec0474080011501b46c8058325adc003c086a5fd00012c80260807f5b0001f08070080015b010b30805046d57000e808024670040808044038f6800222bb054001205e4100056080e7c50002ec8042080cfa9006ca0801c4d2a2801320804307050f4c80fc08071c900021c81b2080ee7b001b98801e09b194001c022314006e3289b8007e0815c8f0000a4805e081ce1900042080440b7f98008ab20c7c005e08018b913b37880e4,
  0xb4f428002e0800515080078d004c8d002a08037f10056b8803c025f80002a277b54006004172400249280bc0030042ef4003008023331175c480180ff8dc0012080d493000450802608437e1000154803002677c0028080c3010003b4802a0800295d839c0801417f09800660801fff052a84803c084c8c00760802e93000e88803c06aef0018808005ad08e7e082680800fb35312d080200809ac300055081a810db8003f008003d7006660801208703490000b480440800347837334800a01b720000e08002bd08004b1018b0d0016084db8d000198807e08003df018114801208018c102ba28805c224fc0005408000e3080013d0b6c490036080031d0875a480240806b9501bc8c8006025b9800360801bd71437bc8036081de1f00008080f0080009d0881e0802e081002d0008f482a208007d3a2410080a00800313080033701d9410146176a7c019e09ec881000008828608002c514718c81040800d2b008d74802408005c904b17c800a,
  0x8bed7400920800151451e88803408019a3016740803216be2c000a080038b0081a8806e021d4c007e080006d080023b02a071007c17935800200810e770020c8804e0800115080080f00e975001e0801ce101de60809c0800ac100a288805e03e4240006030060004801d5b00026085a9eb000284802808004d59d6464805c08039a10064b4802a03c3b800fa08004bd01b624801a08009d91e4a808060c383c0012a03464404f80840b1f0001148050026a64007c2d20c4003c4c45bc000208611b70000288004080002b08001bb0db8a1004e080141b0d821c807a2f4a300018080227f01196080e8aaf55000360822ac300072c800e0a7e4c7000008803c0800907002e308036081112b00293c80300842a9700006480821000011080004faa280100201604c00010080febd000f60802c080218504677880062289740004080083f12b79c80503c333403c608006c501d46883840800bcb06c800825e5d4a54004e,
  0x80812f000634800a024768000c0802fc30743708012081c5ad0007148012080684b001338801809c3061000018802408001190653108030080277f019170800cc0d668001e08014330010a4801881c09c00140872d40022080061100306080a208005276da40c802a17aa3800420800acf0b90048084a3c794004a2a60880018081cec70009e880a2080081552321c808a0800c770458608066083d7050001cc807c0810ca90000fc805a080052f1090f883a20801bd900291c8008080025f03458c8028ceedf4005662b8c80004120330003c2630280002c4003c00c408000a3984b1c809e080397d000c708036024524011e08001bb01e8b883c01c3968001808015b5019b78801e0805b4b0018fc803829fa5c0018cfed2c000614ec10005a0805071002d748018080174102edcc800c033614004208006f7073cd0805a8c191400300303ac005a1a48c8011e,
  0x6aa6c0024080083f007fb4800a080009d2d369080b008006f109fd30802a08000ad08001910a1a65004c08154090004bc800e0800371047a38804e082665f00060480de08008290b8490804e08017b90241e480543eecf40040080b0ed000d748018080079d003e34809208025f900099881a40b5f1000e20f066c049a0802c87000aa880ac0209a0001e080132d0504fc8036232f3801040250900046080d103003a2c80060800445098a188018080037300ea1880200872587000028802208000b508000f11dc88d0024080055d041b2c803c25ba5c000c20057401020801fff04c42880620c905ad00000480068d6868003c096b800018080edc5000d30808e035124003208184eb0005f08030096650002208027950136a480a20803d3f007278806208006113d17ac804e080006103ea08803c0821d510014f0820a0806965000a9c80280260940066031fe0009c0800e950a9d58825a080da5d00398c836c18cd340180,
  0x82d6250005e880141bcdc000300801b7f03abe081500826ac700044083e808000c701b8708042083528500005480540804cfd00039c8002080033d004c40802808013f307aa30801e16a90400e412230400b00d84f40306a3c40000240800737037678801c0809ac700018080e6081403500329c803a08005150030c0802a023a24006008b6740014080819d000b84800408003b9034ee480024da548006a08000bf080046902bd7d00680bacc40012bddb10001c05e99800261b598c003421960c001206f5a000860d80bc00b2080003d0800047402bd100360800853002dfc80cc0a5747300000c8420c01d3400260800f9501e22081840800ddb4a143882a62246340056080bfe30003e0800608083210007e48030041774003c08004cd92cbf4804c080017512360c801289e380001a080022d117adc80361da620005a0809dc3000f4c80060805a67000da0804004a9a0001a,
  0x801c2b13571c80060922e8004608011ab0c47ac805408003d167545c8008086b5c9000184801e080217300e73880580b0748002a6ec2a400320d144000a608130d9002a9c807a08026d500ed80804608008ad11f63480681443a4016201e4a0006a08059db00072c802608029ab00d940802a08053b900386c8076080012518300081040aa879d00000880de0801459003ab4800a082ef3d0000a88012080c41f00075c80e60591f803304a3a28020a08094a5005c448034080158f10dbd4800608483e5000450805a3a0c5c002008103370008d480340d4604001e0804f7b003528804806d90800120802719006a74809e045f3800041380c000600800223015900803c080a8c70045d8802a5f547c00c8393a0c00120802273001b80819c080080f09b9e8800c08002e70074d08060b1f2100048080006b0cb4608098082418d0002908004082d38500010880200771280036080010106f034800a,
  0xfdbf8000c0566200040085bc2100006080480800167026610800c11950800120800b29496614801e0855a150001688036161b2c007e08061e100d8908068080065b00566080900801369002780818a064ee400200d1c3c001c08159ad0027cc804e08be3e700007880800893b1500006881420811a910016bc81340800a611289ec80cc66a0b4017408008ef3888d483e20800dfd057678803c080008b02019080027c4c8c001c03311400205ba504000408009a903e7cc80560800137052a8080520801c730c0a14805a1021980050186ef8000a0800c5b0044c4806e993968001c46866000aaab0dc4001c0802659001254800e020678002a08023090164448094834e940024080003b08001c10a728d01b0081000700210c80d40801e13187bf4820a0805117000aa882fe0814e8b0001a480020251c8002e0de12c003254c7b8004601d2ec006e08016c3002b10807e,
  0x801723000e70820a2773740026993b90002808448000980801ee300c350801c12010800748f17700004107508007a0800f4d0017848012080534100035080400621300102080443b0362f481260802329017640845c08000ef02adc8802a0800bcb001ddc801e08029d7023c2880200b447710000088006080112d00f17c802a5e85180016019d940008090ab4004c0805585006f0c80142557cc0036080062f08007db002571003008000591ca4d0801e0800b5d08618c803002ae5c000a08036b901ff2080140821b5d0000b881560208b4001c0800779126f84805c08c2e4005208008db05cce8803c080005908004bd085e01003c04e1f8006e08070ed00815c80242e850c009c081473d000a6c8162496618022c080083f006e1085a80800ac100374080528ebccc003602871000140594c8007008001eb0cd3988032080039700c224802a081143d002d10803a69db9c0002,
  0x8bc64500003c801208016150bc448804a082461d00032c80122a6520000a38c64c0048080201b001074800c9fefc4003803a46c00480806e17001fc480a60800137bb8fd8820c0838c000760afcbc005a0b4d20000c0605e8002643d8fc004e080026508006f700a8a1002a081761d0007e4807c7b6a5c001a0eace0000c0801327012398801207fabc001c0770ac009805f62c00780800c6d30523c8126061cc0002e1069a40122080064705a0a080e403ea8802020808fef0011048012021390003e08009eb06f634802837a1fc00320b2400018cbc8228000a0805bf101535480560d877800280800277214a2880ba080040f0800641003da5044603cbf8017205f5d4001808200e100018c802a8c0cd000260243dc000c08016b50019b4802a01a278000c17dbe0004644da1400541f9a7c001e,
  0x1b3078001208012c1008e1480360804a03000378805a0b6ab4000c1c383c0032044bb800b80801e71011808801a1030cc00101a886c007860606c0012042e10007801a3a00086b7a4ec000c02d28c00180d26bc004203096807421a754c00620b75c0006408002411c1538805408001cf0d6590806c08005810059b88012081d95d0004ec801ed8af68000c0800a6733c300806c028758008c080067902f7b0800a08001a50a65cc80200801583015fac805807ea2c0044080191b0235fc800608037030036b88018080187f000ce8801eb2a1f4001608061c900096080184ad75000600cf5d0013e0a1604007a1277800096081ea450000dc8174063acc011a080166f02f218809c08000e389530080720803577000c8c84f6080046300b7f08018080008b49080080023be17400180800c1123a9d4802e080019907d190805a,
  0x80214f0021d4806c05aa0c009c03728c000a1c19400030080030168fbe08012080079f011a6c807a08002e30056388016080492b00c18c80920801da70010b882c80800d1302b1b88044250ee0000441fd1800181f35a80006080062b002a9c8026080031308006bb007d91047e9c2bd401be0802e6f05522880700801b4705f5c8800e51a5ac00040809d3d0043a4807a0826599000460803a13341c001a730a18000408002e308edd0801428fc880006080cf5f00106c8024042c34000403ee5c002c080568d021704800c08000fb080018501b83d00520802db3002a788038297a1800d60ca08c0024080dcb500482482a83c61c4000c08021f1025bd4800403bf94001a08006a1c512f0805a080388f003c8c8066080116305ea30810c9cf10801040f0cd002c4080704f001dc8814a01e9dc001008005296acfa4807208000e91bb910802c0802239005858813eaf6dec000a,
  0x801993004080800208002cf08006ad006225000601f9f0001e08027af06d45c80280806079015aa4803208004cd00fc8080a808fbd0002e08001eb0800407012dbd000e0358a8005a2e915c001608285c5000078803c080305b016260803e082872300005c807e01fe38002201e32405f60800d7901b848804808003590d4f0880280853cdd00007880980800f5b02a9f8805808004090a3db8803c07a580002c08098b1006368803008009590315b8803c0808dc50008f08016080095500a47c804a1d70d0003c04c25800a602f48400ce23b450017e0816147001f14808a0ad160005a086600100003c802a08006a100f6a88026047c5c00583ba774004a05dd5800340800b9b5c18a08176494764009008001a5051bec803c0812173002a1480d806aaec012403edb4003cca63a4023c02fd3400282ddd4c001a021e90002e080972b00defc800808000e3080015101819d0030,
  0x1956c8000a0812943000a5c80ba0802417006ae0803008182390009c08054a3a17800b409f630026a0800257032fdc8048bbf98c0042080181302365880b608005ad1c3234821a08009c707ac5881e00972780002094f34004803553c002a08001670134008030080006708000c503a0a1000608041e7013dfc8006080290300b4888022080095f06455480920824b33000a60808a01c9f4005808005770568ec803e24ab200010056940007208001a508008330090b500bc0801ac9001c348054082b9ab0003bc8054139154003409171c0048080f42b005784801a09bbba300000880fa18e1e4001a04874000462acdd4028a25dde000180800133049db0800a0814f810004bc807e08023f30202e0802c08000ef01c5588078066fc800340e277000800808f710003d0810608039dd00a26c81bc02a03c0284069d9c000410b0840048080211300108c80126704e800b4,
  0x800935307cc0802888cbf0002008007cf0861508082080031309ab3c80120a5678001e0808c8900026480d808ee789000024804208007551185788186080013903519c81b608c04990000608144080138b0096d88042080b39300024c800c01d7cc000e080040f0062608010080001d080024b2ccf410002080bd1d00020c802a080083f06a5f880280804285000888802c113e40002a0800fd100751c80b408001df0327bc801801bbcc00220801cb70010b084880804fdb000e00801808002a111c870801c3304c80054321d5000329227bc007201cca80016139df4003e02f500002a0804c7f00202480180d149400242ffd0400229f11700002a77344028008005ab13734c802608048590005e08160080328d0010e0800c085ba800d40800b110049a080ae08720c009a2435d000500801ebb191fb0806c088aa31000028802aa82f9c00d2083648100052080ee15cc3c000e,
  0xc6bc40000e1161dc003697bbd8006608097b700f8d4822802b60401c016fbfc004e06e400004a01c7e40060080160f01e1348004059874001a080028d0165108006039424012a07173000380803aa9000b608192080758b007b5c80e40802eb70007fc82d0087cdb10000a4800a080010d104100800c0c5148003608000f108005090391bd000e08c14fb00002080400839ab100006080300807271014280803e0addd4002808014a10067a4802a08004cf004f2080ce08089f500024484800f93a4000c0800191080059f00eb0d001c08000b30bd8dc80060800295029118800c08000610800067040291000c2eb4f80042080914f0016d4805c08190210000dc8034080644300075c801208048e501ce3080300c5790003821a42000460802e6f02b95c80560800cb9056798800408003b98a82e08024080cef5000168805a01971c0054080016f027954800e1c5fa0007808029d7007e5080d2380d8c0366,
  0xbbbef8009605210c00ac02622c007a081f23d0003108022029064002447460c004a3c115000280804cf300dfe0801a046e8c001209b96f7000008809685d8ac00a608000c1080044303393103080808cdd0014c0801e080169700199480040800025080015b0e319d001803ae240008083283f0002bc8054080005908003fb06da0d003a08064010151208080038360000aa4255400180342fc008608011ab007090811e7b84cc046e08007e1263e088014080035b20ee10800c2040b8001c08050b7000540801a019ae40030083404b000344800615d22000040808e7f003d0880122ee8ac0050080077303005c800c08005b30254748010435b4c0066080003b080022304911101806fa890038420ffe80036416a9c002c08001c91f8fa4800608027e3001418807808004c700c4a880180f2758001c08014210169e0800e08013ed001024803c6f9214006408075bb000f9c8042,
  0x80023302316c80546ca974001e0891d8700006080320452ec00100802bf30058a48038080116f0212148012080787900116880160245f4004809855c002a0800aab0508688056083baaf0003d4801c10e5ac000e0870e65000038803008010c11ef3988052c72b3400241f96440066080010705d2a0802c1aa688004208012971a4fdc808a0802a5f0a8f1081b0080046911a490849203cf6401fe0800d8b006c70803008015cd2d5b108024671fa8002e28c0bc00721589b8001e08025cd0020dc807e081237f002c10800cce659800381a6d08006408000bf7be10080cc08fb43b00004880ba2e2c6c001a08022b7006740805408000f101ac18809a08103ed0000fc80261f1eb800780803f8b0005c880400806b5700040880ae0803bd1007ac481aa080038f092538824202b1d4006604160800421181a4005e080120d00ad28807208009050fca5c801a34fdb00024,
  0x80900d0001e4813207d08000a00fbc40003c0f6a0800363f150c00061a361000680786800010b5fce00320080010d080014b0175a100364a6a04001c08004d5adbe0c800e0489a0006080516000042a26b800542899b0003608038570009e480120d30e000786517b001f4081c495000a2880ac0908c89000030803e07a9fc001205c47000346c31c803141de90000e4080398300386882b60d4874002602798000640800265051b28807408044ab013f308004080260f001788803253ee4c0024709f0c009aa5a42800440801867031a60800a08119e90033548012080d8110029e880320709fc00280a794c0036080004308001d30667f9001e021a140024189c9c003c0800a9f021e648434083f41b00013c80cc0801df9003a6c817e0800a3d007170804a08340330000c4807e08000b30800239014c81020a04aaa40034,
  0x801979002d588060056e780370080531500b478806c08117130009f08018270f0000066fc024005a081736f001bc08014080214f00fef8802465a470006404f3980030080774b00751880605970d80084b153a0000815c3500084085e5a70000c8809477256000b60d019c00cc0b6804032e080012531dc40804a02cffc000a323238001408000a3036410801604919400261399480028623448000208030a901271c823826f6f40012034e90000e08002ab008b04800a03d260001805ffd000a20801fb50401648062080006b062038806602ba0c00280801d95013e84815e08028d901b49081ea080739300830480d2a5ba180066080307903a28480200805bd5011adc804e08006dfb8c2d0801609d1bf500000c8012080129700246080d40800d8110e9288006019bf4002a09ddfa7000008806608000e308001e702bf65016e080072701ab308066,
  0xc5814000c0800305080064100cbc500b40807e67012414803c0801bc5001ac4804202a1e00048174d500020080112701039080b2080202705256c808c0800fa7043b5c8052080061106e6d0801a342ae4006a22e498005607a15c0046080016f08002f5016531004e0801079053f04800e0a3418017808d7c80078236a4800ec8a40c001c89ce87001980800e3b11090082328dfedc00b4080062b160d64800e061cb800c41f81500054043398004a080087103d7bc802208002f900531080d8080007f08001c90232e1004a09dacc003409a4dc00121bf24000200800ddb2b670080640b9868001408004fd007f90809a0b56d4002c080079f0043fc81d80800c251683cc801a0800043070ee080181c1f50000412c5b8003c0800089072cf0800c083297b000438800208004810550e48156084f2cb000058815a083f2390003fc811608004430f0ab880ded17a7c0072,
  0x4f350001e080817f01301481040818d1500182c80044d3a24007a02a2300010081177d000870801810a940009c08006a332b7e88026ac3e64000408002a5a92ce48014242cd40060081d6990000a48034080474d00af8c801202fc4000060804c0d00ba9c800e07896800dc0800ad900efa082c6080742d008ce4854c855bfc000a080015d1a4ee8801e0813523003aa48030081adc7000e94801e080163d001e908030080be5d0073508014080064102cd08804008022f7002ce8800e081e60d001624802401e28c000a080127d0c00f0806003f93000180c07e00024035fe8000c08000f1d43e80801e56bc4400500806be100086c8010b3679c005c08007db009c7c800a35ea5800960801d6300452480661e4bc0000808013bb17705080229cc1a4003c0807ea70012cc80b0080098f3e9f2c804e080006b0491c88798099ba8002a035b7c003c0802d3b000d3c8010,
  0xd156e0003c14044800024b517c001caf5f240024072b1c001404c97c005a0801afb000e18800a087fe4007477a68c017404f7e400e808c7c3700002485760815a0f001038828a0800133011f24800c129a4c00428ecee8001c080035905a3008002b37464008a2fa4a8006a0e5a34002608003d7008df8800a08151150001448012080044500fff0801e0809f890044ac80120801279026190802a0802221007c7480964d481000501bb750002208000c701592480084f7b9c004e12e620006c08002771d6498801041d738002c08087c7000e90805408001a302f798802a0800a4907b34c800a08001a5010d40803c0801073055a58815e152144047a07eb0801ec080811d0025c0800a0800cbb6f7d34803804bfa4000408006490040d4807e080070908007db00364900180c69180024a2b940002c081e7630001288012264b0c003a,
  0x804c67007b6c800c08043bd03426c804a080ba5f0056b0801605d0fc001e08004bd029a1880541b68a00042080064111c13c810208002810800283006cd900320808d910001e4800ad9ef60000e27023c00162987e8000e0199640126080063d253850802e09720db00002482cc0803ee10162dc816c084577b0001d480ce0802807002498815c08006552d671080600813a2d0000d080a60802987000fcc8024081040b000294801e951000003c44a7c800a273479c003855e794002408016e50205c48054080050b0184cc8006080365300beb88022080042500389480020801723001270808e080169f0038c4805081a0fc020e2a958800360800fa700ad1c8038cc788c001801ae0c05920800cb98eefa8805c0800aa90032f08022081b4d5000084806c080448f0004bc80c008b8e8500009c80120825295000330803c0a7ce80020055fb8000403b0d00032085f66b0001848024080af40022,
  0x2a317c02800801afb0249b4818608011a51f7d18800808018f50be1f8807811ca98001008008ef004c98800e080061f013bbc800408003fd185a84809601a7d8008c08000e904af20802e03e15400986a64a400340801faf001fd48038175f9400b44fa11c001e080f7690002d8806042b25800d608199a500200483a808003ad005c3481fa08021c10055788036138c04000408108ad0039cc805c8de6cc00ae01a6e000a80800b110040908016080b80700132c805a0800ed105211080264da9dc0060078bb4002808000a708002a101f5e5000208023f3073a5080702e1bb00024080079f001f9880b4080004732ce80800208001e713bb54803408146870008f4803cd8d17c00602ab06400540a83ba900000c8014cbfc2c00660800e4b02c140807e080238f00094c807c122184048c08022e5000ad4801a080051701d000816e08022750019b480de0801c131aa898820a08004e1010e74801c,
  0x820b1f0004fc80f6028348005a2e11d400dc08004cd36e19c802a045a6800b608014b100163c806cb0e3b400ac080042d02468480ba0808f450018d881260801b3b02220c809269fa28004641850c00121dc0880018a91aa8000c080004f08001df06b8b1003c027e58002c0800281013f00800a08006d3007a0480ea0801607001038803809b968003c08b670009c080954b000f38806408032ed00129080a427449801120a4341900000c810e0da1480074055fc001b408009ad37243880782f7a68001a0c74840040080210d00117c80ae080151f07eac880380e8ee800280a05a8000808031270143c8800c0b7590002e0801ab104437c809805306c012c669ddc02ce6000900026081bdf700065c80060209c80042080015b080055700edbd003a080041b003c6080020801c990e4dcc807085128c00480802659006cb4815c0827a93000d2c8080,
  0x8173f300196c801608a5af1000078813e05e26c019a0ae83800a2080016708005ad0132a5021a0812653000240806e080569b00038c800403102c00502c065c000a08081af000df88062080b32d00035c8138080782b01522480e4080033b0159dc81da0430d800a017b758006296f4ac001c01b8dc00180801cb500522c8074226a3c0034124bb400740811381001264811203351000140e4358001044ab5800240800a8b0055e080420817d890000b482847a15ec00e4083a58f0001ac805206bf28001eb28684005447a0fc00788dfa140020080332b0362a4801c080035900cf9c80cc0b1f9c006003dfd400141c2214001e0808c530036a0802408034bb03aee880120d0aec000a085fe0006e02ca2c001208000a7511760801c21b508001e080a6bb00023480660800241420ea08078554970009e0811ce3000c8c8420,
  0x3e5224000c8e39bc0002080098f27a390804008022b7001170807e080013d080035901cb6d002608093f7003c58806608001e703797c806ab6d52800f00800f470071e882340806109004e00803c1000355007578812608078dd0002f4802c080222108288c801e1263c8004c0800595157fb080680801f4900094080340e6da8049819c968000c0d7f70005c0801ab1007e0880420800685008944802a08000290800053312a010030d7f1e000360801607311d4c801e4594b8002808005ad061368801852633800140807d0900f5908024a1ece8001808063d90010e88034080006d08002ef03c0f1004a070c0c001e73216000240808ed30002f8810608007c91bb04c81b01cd48400a4086e44900005c808208000c108000e3066de100ec0829baf000568802e46f8fc0002025c78000a901e0c002a080003b09300080620801951041824801e080796900830080700800095080017501d5210032b43694004008005d10eb98c8014,
  0x3cd0d8007033d308001243176c002c4b8d94002a07bb1801360ecba40062020f3806a265b86400cc06806c00b2080d015002e9880440806f3d0194608028080259f0356108020080623b0005b0800c081d18001e08004ff03511480060309d00070092250008a0804e4f00ab54804e080107b0019e0803c025d58001e4f9fbc000c080032903681c80440803401000fa4803405580c006608011394293788056a9fc4c00903324ac00880c8994000c050e740054080b41300858c818e68806002aa40599c0018080e129001344800c0fa794003008071830011c4807e09d78d50000188086624d9c02460457900030080018d0378b0808e0845b210003fc8098080106917a0dc80060800a5700380880b804bb28016e0808cc50048b48006080ba7d000cc0801a305c3c00760849715000060801ac519dc0010,
  0x862dd000180804ecd001560802402d67800380317a8004208004cd008c1480160cd8a800600800b5100cdf8800c080017f1aeaa0802003d3a0000c04ce380040ced348004208788590001148006080003b08001f32db29900c8080059f5a1d38808a6b853400420800df3004e1080060fd304003a1630b00014080e761001eb8801008007bb002208802c08004fd975970802a080274d002044806408047170029f4802c0855c3900031480a824559c00a0082a63100084c816e0800fa316a19081282f0d4001840803bcb000be8832c0803659000f20807e0800151038edc8046348618001830bf28001a080092f515194806cb46974007c2151e40030080b7950056048032081947d000820808409d348004601a81400780801e0700b5bc800648dc50006011c610000e30f8ec00420a0b72f000010801201fe1c002a0801e490019d880044082700014,
  0x80993b00af9880ea02bf74007208003b317e89080020800295479eb48030019e5c001c08049630039e480da04652000220801391207a44800635a810003e08bce310000148016024d980030080065b095ad8802a08032c901c3bc802404e924024e0802e970031f08118080457d000420800608aee3f000024845e678538005808098870009d88002baee0c00281298c400140e58c4002808002812dccfc807a080006b0990088010080043f38a88880020800a13007c0c80be34f36800a20bef5c0008080c8b70009bc80760800a6f0082c8802a031df4003c0800239080045d00ba6d002601d29000220811519000e64804a0883a050000f8802a048e2c001602c898005a08002330137ac80b68de42800a80222e80670b81028003c08001fd080026901851100124e4eb4001a080f499000778807c0800f4f002400801e080177b2a8f04801a080050303f050800a08002f5022f2c8036,
  0x127018003c08004190048a08064082f731000138801a03cdfc001e0294c8001e196f040028c72c0c005003c71c0016080a625005610807a0b0524004e0903bf1000040880a4e280c002a9aaab800240610f0000c08011152fc3a8800408080770060f0806008004690b04f0804e080d12d000d2c800c05a4ec004809c9cc000608003370334e08018080b0bf0001508066080b50d002f4c80b0b438cc005208018490474608008081ed670009b0803408003351b95e88048dac088001e0824d91000d8c802c0842fad0000a4806608008e1097748802212fedc00c80800e1d0d9dd4813208129d9000dc0801603fb64001208002cf0278d0800c021eb8005a6001a4003e0801bef00d7a8857c080146b0114b08168c6ce20000c0800eb10012e8800ac5fa6c00780535d400120817e7f000120800208004e1053714800408010930260f48026434d080070,
  0x800e7d001728802a423474002490bd0c002a08000e908002330348190042080668b00296480140806859001154814e30be5000740800a1302040881c6080ac27000b648140044c5400160800fef0025b080780800e7102a60080120f744c00022e40680010080059916fb4880de087e7d5000024821208024b50015c881ea08912dd0000e480e60397e80016082ee610002dc801e1b4b90001e0801ce101fee4801a0e5420001e08280b70002bc80360ab93800040801b3b0109b0802c051f38003a01cdf4003c20f81400141fbbfc001e08022ed005ca880160800aa941cbbc80080809b9f0025e4804640efc003aa59467c022c0800095080019901e51d0008078d9c00462f6448003208010250025ac807608002e754b3e881220801051042acc80ca082bc2b0005d0800608003d1588b7c8072028560004e0507e400e4c0da1c001a0ae6e8003a0801c2d04dcac803e,
  0x4e99c01aa277f20009c0800a3103d06886985e08980006081228d00098c8006080189d000e60805a0477ac00585d25d4002a11b9f800020803445000e14800a296d30003008002591284f080260808843011f5480540e51ec005a09e5280016080341900044480060820b4b0000f08014080003508000970593f900228b401c0044757c6c00e24779d800ea03927c0060085e235000174800c08000b5023d0c800208006ad004f4880067a7c74001608354730000f0806e36f70403f60803055000a1883c008005d5063f588054045d4000160d23fc0018080244d0476348072080003d080016f0ec88100a408002a10121288010158e68004a0fca4c006a082e30002c2d2d88003c08001c101b6a080160863b2900018c8030029c7c0014490fdc001e0459d000300801b47022330807698b20c0042080d247000420803c089eec90000188030,
  0x12f674005806c4d400980801a2d006464829e0808dc500ccd88008a4a578006a0f98ac01d608055c900add881a2c8edf4000c10eef400e40800eed001254801404e374001e1eb7a0001c082d64300034880120804969000b4c802c0559e40042097d78009c080ac1b00a490804208017e100aa148018db49840022045558001a082d059000134803c080acd90006348030945f1400460874e000240806b5f020b38814a0800233b67744811cc42ca40066083ff55000080802e09450c024206ef60030408006470263b88044074f3000ae41b85c00661e5968000a08000e515ecf4804a08044170005c0804c0802aeb04dbf8801a03767c000408004fd00561c806c04854c006e1fa558001c0808c9f00078080140800151107228801602ab1c001a056cf8002a080101f00f8fc803008062fb007dec81d80800ffb01791c8030,
  0x8000a7063b58808402c58000441b80f800881f4ec8001e2cac84000e08015110037708012541d84000408009a3001884802c0804dd70033ac801e08000c1013fd0807008014750062708026b326b4009a7bf5d0009e08052a50002bc80483470140052080001d080006126640100e408020e3080538809c08005b3005d00803808008e12292b080060822531000c1c801e08005cb006158802a08011150c364480840800ec365185c84ce0800e17138d10806c084206b00026880340801e95010cb0802c385af80064b205f000360801ab903009c801208001b100a6e08032081bf2900026c801e080022d007e4080a83cadb0013c2840e80078863f280018082b1110001388086774b6c00100865b7500002480780b75c4007202cc58004408026530315b080fa080062b09dddc800c08042e30008f48012ad8c2000302fdfc0004a103fac000a080084100e1a88212080403f0268648030,
  0x65338031e08010fd0052ac81ec080037723bb9482a61af90800401833a8002a080df6900039c803030d17c001202e680003008020b9001f2080180800761004d108030aad570006c15b4780002107cb40034026964000c0833b1d0002dc802c08117f70003bc80102d075c00120238c8000c0800ae5c0a980807e08058c100f21c800e05e8b8001e2ce6ac006a080003d0797e880b408000bf0476d080122028fc001a080de190004e8801008001990800371019399004a0a621400362c4808003408074e7017bb0812c0800fa1034e188018080010f0fb6288006bb191c00260863f0002e042f6c00e0081a1d1000664800407fa34001ea7c73000240802a1d0057d88054088505d000120863608001370162b48050080438d00065c803c0801cb5049004811e044220009002eb00001ed17ef40002080178d000c40800608028ed005dac8016,
  0xfa8b40018c287040068080024b024f4480160801f91000c48800607bb4c003c0e42dc008a25023000060800d3f009e6480ce080783d0002a880586925c800140800ef919ae90805e3820a400027b4550001c08014bd00a218801e083dafb00008480e4a143fc007a080017b05d5e0824c6e6c9800fa071ebc05e8080016101043480060800097080023308a61900740801a9308bdf0800449c4e8000c081172f001ef080303a4eb0000608007096bdd8c80120800f0b0017a080d21ce63c0014649f6400060447880006080690b0029848040080382101d85c80562846900004080037348efe8801a080505300149c801e022cd80076080064900f45c8014083ff5f00007c804e2f9c4800a20803cc7010e5c80a009cffc001e0802b6f0103688030080adff0043f88050080259d0021e8805208038c903ad94803e085655d00005880280801e17036318805608000e508002cf02d3d5014a,
  0x35b09c042414193c0072080025f766578802c3c3670004c04702800e67a578c0012040828000a1116b4009208006833b569080280803e41001800801e04f5fc007812bd54001e0800425023f88801a5d05cc004c182c34002c0b1f64004e0800dfd02223880e2080c81d000a74816a080061f002bc086123f388c002282b948000c0800ddb21c3c0802a08016cf067eb48014080038b04930c806a191a30002aba9f3c003608001eb053a30801e8a66fc00381270b4005e025098004a046a6c006a0eb0e00032080103d052c7c805e0800a81287dc08024066ac8000e4cd96c00840f9bb4001608001b100da588038d16ee80010080022d4376e880b46f3f300008047920000608009d907ff5480040781d4001a028448005a080006702ea6c8010080b46b00027c806c0804b250018b4800c,
  0x5287800140b9000000c0801a69000ab880700301c8001a0801951002bfc800406d404000e08199450001d0800c080059502c5d880300215780028080031d3d10b880f003c6780020148a48003408002cf06aaa080060801b2300249c801e080125f011598803e08000fb022f9c809a04bc7801321e3cb400aa2d1e5003cc04370802a60800407003cdc800a08019cf095e98800e08010f1004cac8036041470003c0801feb000f0880461058ac001a0804dfb004018801c0805189000540801e08002c5092a84801a57b870000c0803e0f0004888022080016f08002dd0456fd004e09197a9000018800664fa1c0002033ec800460ba0540096080092351dfb080da0254e4002e0807f13001f80801208003718327c4801e1360e0002497b43801d0574e8800940edb7002241e4d3800047566c0001a034004007e080156500a250807e,
  0xcacc20005c085cdd9000158805e0e5ecc002a3787c800da080acbd000374808204eea00098062750005a08001371e544c802a951d58007658e68400320420b800180800f0d072098802808040a305bbd8802401e0f000840941a93000018815c020fd0012e70968402fa08000a70e068081720e32d4010a17694800b20800af1113874809810ae3c00040cebd4002c01f4bc000a0800d6900138080480802627086f10801e08008ef42291c80020802ec104315080a2024fec00ba0800209015a18802a0806dc10062ec809c8bdca40036102d000016080051108005cf0044c5007e08000f11ba87880180801c810134b88078080009510d1a8802c08053830045e0801808008f50190d0804673335c004808011d100c53480e408040df01b3fc80f6080262900d260816e375cb4019a060f5003660a8f040018267cac000c0802ac504513c800a,
  0x740e0000a0fe22c003008072fd0007d48036056ac000120832a490001a4803004e2ac000c270f24001834ef3c00680810421001c24804c08000e30e15ac809c08000df01bfe483fe0215f800421d8aec0022049d10003808008336fa1e0804008001cd00d6e081d608016b5020cbc80f6080db85005e28803c080d4e70002f08016783d2c00c011aedc00320817deb000380811408005cb517e98804603cd4400a41ec8440042a00c00000408234e30005588044b68870009a0834dfb00042c800608000c1022830804801e6600012526d040044080586d003cec80d20f0a7000fc0800a9306399881b03190780052036c24003c08003f100fcfc8006080049d3482d0803c2a3d98001e6638ac015c0212ac035c03cd9c028e054fd0002e08001f333ce648032081e45500115080726899a4003c0819b9d00130c800a,
  0x805a1100a7388024080155f020ce080a608081c700029480a203b7f00024081b7bb000d68801e08ed03d00002480380c8bc4000403e43c00420800b29032bb080548497f80014080016f015bc0802408099170004e880820802b3d07e534803c08006a10297cc800e080652f001b208018aab99000429cc10c05d60802e0300220080b2072d4401a60367100028032d00000242919c001cd279140030084b95f00021c8044037afc00b4081781900013c803c080352d001dd48024087e0c001808000bf04096c801609f1c800cc0b9340002c08007450141c880340e0100002a0809ef90068f4804e0800727018c908032081002d0037b4801c7865ac0014081d47300037c801e08008510e70b0802a066cc40004080bd9d0095ac800e06fe68002e09fe64001e08009a9006000801a7a82bc001c080016f080020b00e6ad003c1439ac002a0261d80014,
  0x395a00018028bf000b612e31400be08006f1082398802639ad4400720800515009368819c0821e0b0001208114077268001e08210b30000b4800e055520004e0814f570002ec803c05292400420361880022080010f00f95484bcc34e6c00ce05bc70001cbc74f8008608346eb0000c480061b1ae00066080013908001610debd50004086d4210000fc802c06482c01920570d0000c080327b003338800a082499700006c8014080904f0001fc801e08001250a81c080480800337080035901fed1007231772c003603c260004601a9f4001a080021d007d208046080d631000984802a080163d00b7c0802608001070c58ac80840db04c0072080f277002ba88042a6e8fc00042d789c000636abf0002a080958f00498c80083f54440094209ae403560801a5100509882a408108f500021080020808f830002e480520917a31000018808a080959f000ec48026,
  0x8199cf000b90802a080fbe3000e44802827a7dc000c34b3e4005a0801237068be0802c1313f8005208002c505b3748002201b2000be100006b19bbc48006082119d0002b8809808014bd08040881601954f8014c30d1f00360080c371001930806401b858007e0d2ccc001e0825d930009f0801a08048ef03d5a4801e08006c54aae2080340808249000d688008072bc8000c085382d000170806c5d6f38000408028810ebc50813a0812fc1001cf4804c0e637c001a08004070b79d0804608000c1126ccc808cb58e5c00343e874c00d2080068508de40805008004a3080052f0095e1004c08081b3000978803e08026ef000dfc804693918000fc0800239009d3880980800137173008838e0800b7b0622a4801a08006fd0195c88082067e6c008c080229102c5c4801e0c42700018b2768000420803be3004ed4801e10000710238c0808a0800e210f529c80400802987009bac800814bfcc005e,
  0x84bc3d0000b88064080ec21001740806208016e50056a4850808019cf022bfc800c080521b00378c8014080050b046a3c80540800c0700803c8042080048b034300803603b15c008a0802f6f003880803a08010511f4a3c80b415a734006e08002230f3b38800c5aef30004608b0d23000024802a0800065227190801ad6a024003008768a7000094800c2bbf740048080095557b53c80940975cc00900d32b400260800047080017504fc0101e008003c701ef408064080036d0825488152080dc0d00259480a80754e4002808013450234e48024080148d1d661c800606cde00012b50e54001ad01ae8009a0800b8d0fc9e4807a146c2000960e2e1400900d98a400b20cd0b0021e5fa85401c608003df0b6d18808408007ed001c208014715138004e08022250207d4801e1452a0009a08015831a42ac82040800c9d01658480ea36255000300791d0001408005d5041ac8803c,
  0x3a23e0006a0800cbb13052481021fcc98002c085743d000310818408004b10800679004129000e08008e100208480100257c4008608003b300ce6081b606db74033c03947c00040800a97216aa4804408b6bc100001c802e080be790027908018502ce0001e78579c003c04cbb401340c0a9401b608003f50052188090aca168007608b68d300003c80541b92dc0042080038f100fe08054080042762bbd8804e0878f4d00018c8030c8bb6c002c0818eb700009480540806b870140e48034261984006c08000e500ffe480020801ead002ff88198080016f08004190180590046080b1f50017f4802a0803367026598802a080098f19a4cc804840233c006e08001af04c9a8800608114890004c4802a08001c1060a7880280800683040cf88048082305300055880424158fc001208001df0105c080240991c801500800047080004f0edaf9002a0825bcd000a2c81ec182b14006e0807d3900395080d8872da0000c,
  0x800b159a3eac817e080a24d00871881280804e1d0026988106ae519c0020080199305aeb48012080100f0c5b7880100800b47001488805a08464710002ac8042080011b080013d077851007e0801b7f1a09dc832412912c0132085ef9f0000788026025dd4002e15e94000140404f8002e083c9370001a4807a0800283099ad8802e080028d0180e4815e3e3e3001420800f292aeb4480201f033c01ea36451800b0a2c368006608001c10100f480940802a73000da4802408253db0009b480143fa1a4003a656d6000060d0d940002379b5000783bc36005620dc2cc000608a0511000030801e0801a2300207c809c0836d9d0006cc80185194a4003231140800241214c0001e08061e101a914804e0809a7f000e18800a0803dbb00ec34800c080003508004e108bb3d00d4035c6c00be08064c90004988056080bd5f00014c802a0801cb7021a48801681b814001e080a2430002708188,
  0x495b40044c1e65c00520802ddf0384a880c808015cd006bd8800a08023ef01907482763e7a0802be2fdaec00ba0803dcf002f5880de4a54f4001ece88f0005c0805e4900369880220d31c4004808c2c0f00003c800257a240004c080ac45000558800e01c2340048082b37b0001dc80423a81580078b0d5d80076d21224002a09a12800a408000c124200080240802ee7079108801c02fe800002ac25740018674b4c000608273f5000140804e1b16dc0066585368053a1adf6403901da86c006408002594e9d8c806c0dc59c000208004190046a08016035bbc002a635ca000300802cad002c4080060abafab00000c8006087d8ab0000488014086e1430000808046083dd2d00006c8060080c8e30001a4805008215f50002e48030080050b00824c801812c14c003c03305c003c26d6a4002808013270b96648050,
  0x115984005a22bc88004603978c00ea080009d03e62882900800c9d0ef2e88178081c14b0017b8800e080114700d90c803452a184002608000e31d564880600d911800100801a2100985880186558a8001a0a14dc001808529c10000d4800408246dd00009c8048094764029408263050001a4806808031ed064934806c3593d400820801b73026c88801a0e5784003408811c001e085daeb0000f0800e04cb7c0046082ea330000d8801208000df019524814a01ba50039002aa50014a080227f0a63d4800e080010d014fc0809c10d708001204a444003a0800af30483f0802c0dbf58005a08055a90006448072063f8001240803055000ca8809e087034000c055244003c0806c83000c1c806c0344d4000a080b69b000180801e0804e37001df48098568664016204c7b00010081e03b0002d0805c07779800420289dc0040,
  0x80ae710001c4801808160f70000c480060d1c0800600807621002fa8812c080690d018b5080160801f4b002cdc802a080247d001c50804e0533ac0056126818002243422c003e0adcd6f0000088010c60a980026080554f00bbfc805a080289f00171880160802cef0142bc801e4356c0004e08033d30009b4802408001af08001b100db850090080832d004f2c80eac867a800f001cf6805e4080d535001cc08022080132d1656cc801408030e5019fe480420809283007df0800a0e9a0c004408010b1001b04805422e4c4002a08026ad0021088010080576d010428802c084a51b00004080b40378280010ceba58003e82ee9c013608000610800757025ef10060086746500003080240803457000858805007dbd800c6081e4e50001948010341a540014091324f00002c802a04588000340aebe8035a080aa150024cc802608001990135b880c00800d8b00147880be080048100a80c801e0801fbb02e8608062,
  0xa61d0000208a0f8500002c80f608007b5001d808004527ec800745c29d0003406e8980062080316703713c8010080cff100087c84e0080006104f56c81681477d40014893cd4002a043228002808042e301a6e8804413e920002e3084fc002a08000f1029e50806e055064003408004a930aa94804422649c003a01fe90007208009ad0020ac801e0f6930001a08020e7001ab480be0800fd1000f6080f0080179b0035408032116dac0060080035f043d0c801e0916923000020802808040f70044d0803221ad740036080556f000bc08042094e39d00003480e40214f40066041cd80768080059901e39880160800463006f3c802a56c41800060800595003174801408d4555000014801c0800cf14a582480780948fc00060263d00012080167500fb1c803c08001c100f93c80080848cfd00008c802808000e322419c801e1000007c4bcd880300801db7039048801a,
  0x802753053fa880065e9fac004008006df0067a4804ab378a8005e0800a75001884801e0800199038d9080560223b40510b7a66c000a094df31000030806008019b100f0f0803e17362c000a0810b2f002b80803009d620004a0800b5701186c801e0805d6700f6708030080428900205080107f695000328d58ac001605a3c0000e1989ac00ba080b46b005c3080cc08007550180e881a808000b3726f1882583232080002117754001e082c20f0002a88022080006d054384800651a7e80018080026900991880e00a8d20300000880160800a390038f481560393c0027e0818b9300044c81300812eb30006fc8054077f64000e080735b006520809c0800665014558803605a32c00124739480012083eabb000044801e080388f001588804617670c00202f204c003c0972ac0096080003b0800119be8869004608001150fff3c80720801d4b0a990880bc08004b10081a08058,
  0x82c6830007d080840802d3b009818805809db48001e01da9c00360803b21000bd0802c08472af000458804208103e100368c801202b090000c33d058005e0803707000f548072d700b800440800a670063b080ac080253d077ce881a008070ab000778809c10102002b201acec00100800c61008124807a085554f0000388034080a9fd00ae00804e02be5400a208024cd00432080060ded8c00b4082c9330000b4801208012370078a880140800a571abfa08006b99a6401f82473b400b8210c8400060858433000048800e08072a30002d4803a0800083080024b04a7190012083c72700006c80480802bfd05da5c820607a108019e080059f02bc5480060804c2d009310802e18e6940018078bc4002a08043e7001d10800c080159b00970880781c0de800e40800469049f2082dc01c87800140896b29000040801c0b69b800440496000006740e7c003c066b44005a,
  0x19b00002a36a92c004e08da305000030801a1d53ac00360802bbd00b5d080166be32c004e080976f00640880da080d1590006f4826a08005090405e0805a84253c00f6080027700ab80802e4ce99c000c08009230303b4801208002c5005d48805a1f73f4002a81906000e408015c103595880c8089d69f000028828e2b220c003c522854008a08231af000560801e0800c5f005cb4815c08001f702680480160be2c00012080f96d000564800c0800a855fbbfc802a0800dfd2b5150800613c7ac003208004ff2d49c0800a15adc400120801b25002d48802a08001c101f7ac800202d670001008002094c467080180802149001ce080440e481800700808f83000c48825e080160903c53481f404d6ec004802b08400340b0d84004e08018d10012c0800c0801b590224b8800c080079d08f4f080501593b000e251561c0084d81df4034e0800a311b2d48805c,
  0x80d4a5000268801c3bef2000020800d0f00478c80580ffb0400140fa4ec00d608023bf001de88258430ae805c4036060003e1e4a2c001c0808fb30053348012080065b022f08801e0801181346e2480a425adac003c5a78bc000c123f94004e0803d7501f228801c033ea00020081edbd0000e0802e09bcd0700000c805c034d14010288ef9800720800dfd023c1480120808be1006400803a0d35b4001a28c5280004080017b08005170153f1001a26440c001e080035f0105a080360300dc00660801d35008408803a04cb24011a08430000c8080385300109081900357f000e008042dd005450808a025bc400a20b41d80024080139d0f4d30810c080095500a6f8800c080007107c740807a04495c003c02f71c009608e18d500003882da082284009e08023f9006658801c08004d514a600807e05f64c004e087c67b0000a880b4,
  0x80001d3bede8802c0803c7101e1f08058080012503c9608180080c6f10004e0801a7954dc005209c244b0000188002080a6ff00b11485882b99cc023a0821d8d00014080a204d3e400be3fe700001a0800aa9002c5c806004ffdc005a084fa6b0001d88010bbd4d8000c082b26b00012080661ef93c0012019710003008000fb08001c90d0e310008080109d0014c08006083184700009480d01d214c00660809a13004b48800e0bfc601000004808e08002590132908066088674005a080033d010890801a080d265008324802a02fa58018a080184d1555ec815e714818037e0800223524efc807005b284006c0692ac004a080023300c9b082400802b3f006170806003bb100060080049d0d3630804e032354002804abbc002a0800dab001770803213cdec003a19cfc8000608091c900ed9c8012080023b020f88805a1ee94c002a08004a30800607004da1004208004a903b9ac8002,
  0x3e387c009008072ef00bd2c803a08bdf4d00007880800801ba7003f58802a0c76dc002808008cb2184b4801e0800455037a288018080aa3b003948801a08003470e30e4805e13309800bc08051df033820806408006df01cf388044a68790003430d7b800aa2adb4c001c080001708001a52330ad009624711000080800fd3002f2080240806caf000538800663919c001c069d1400420801471345750803602a2dc00aaaf8c7000b8bc68e000200800c910027a0801c0319f800a2080083f02109c802c763924008e833f10008603e3cc02440803d370052d481227b5fc800c6080206900c22c81b653d4a000ae0d1dc402b602d498000e160444000c69edd400e2080006108000650695a10030080180706d0808014404c9800100806d99000d68803608003e503d7048036080040900e0a0801e050b14002650e1c8001e080749b000244803a,
  0x7e79000d8080046300c8c080e4080025701f468805a08009e304db9c82d6080539f000db8815008003ad123e388010080083300bbf8801208003df014124800c03d6bc000c12374400324ae6a00016080472f001a94809cd7dffc001e113280005a8662bc003043b234001e1aa750012e08003d7010f54826208002cf3b961080e612848c00120800859003ee080960856cc002e084b67300004880240807aa1001ef0804a3271cc0018080026b04140480460802225065a00807a08009f700175c8004080518f0017dc801e0800511005d1880301066f800840800dbd00132081ac09f17fd000008806a0b382c0032080a11100283081f81185e0007607f7c4002c0810f07000364800a490c08007408118bb0015e080343b362801340803c4f00041080040cffd800600800e570017e8810ed3b6fc00de0806c5f00ed90806c0802285002d78827842c5f8007e,
  0x805fa100031c805a080675b001d30803c08041770018b881f6081f2b500021c806604b6c0001a02cc84000c08000e9032fb480220800fa30055b080e05f5a3003428ad62400844c08d4000a154830002c08006f7021ff8805208005573da1e48084080078d06bd848006080594b002ac080900800133075ea080200dfa6000d60800d87192b7c805c0811827000104802208277b50004f8800e5ec15402dc7fc63c01020801b47092ce0800625f22c006a0375000036031224005a0855ce100006080241000185028fc8800e3fbb1c0126030cd000640eec980230080281b004f5880400800029080048b148e79001405a560000a3a377c0012026b380012080024b405abc80485afa8c015e0273f80216083712d0002848022080020908002b3049069002a085d8650000b48036105dc800420836dcd0001a48026080011508004bd00db09004808707590000c880b86fdf6800a4,
  0x16b89c00a208005171298388208080015d080026b01120900620804d6b02a644803a08002650800301034351000e0815d450006348054045b74029e0420300054023cb8001a06b3fc002e46fdb80006b2668c001408001392bce4c801201e9800082065424001808042cb0009cc8032080bacb006a8880520dff14000619c4b8005419ea5000b40802c57002f2880540db78000e022924000ee08176d500038480540800acf05cdcc8216080191b00c09081a0080016f8c635080881cdf40000e08399c001c081c0d500042c803208001cd00cbf8802409093eb00004080400228c0006208080a500058c82342622d401c8080dd0f0063ec80be0883a650000788014080003b08002590402e1000a01d394001e0801709038e5080800240d00016080004708000670e883d001405b48c00f4130824000e146fc80004100009d0ed270804808982000c60fca140038,
  0x3bab0003c2004b8011a0801583033484800c05e4a4002408212db000b2c805832181c004a03ab80001008676000b003a30000eeb30244001e080b46700175880240800ef9024120802a080027700a35c802008052b100112c80b201c90801e008195a300034886180804205022f38812603222c0006080001d08003712bb421002c080020b01dc388010027678002606d38400661bc5b0001208579fb0002548006bdfe60001c08b4e69000048802a08574c000803c224004e0800161035638803008040a3004198802408005bf048f4080a0516d8000ea1b765c0108080ae6700270c800c1abb3c000802200c000c0805a4d01847c809454a4dc00140e132c004e110210002a080039711b654809c080619300bf84802a080049351f8b0801808007db024aa0804c0800a7b010248806e0d7b5401fc0800ad91fe51c800208014b11c2190802a,
  0x15efac0008081f9e500024480d2080063d1db258800c01b290001c0800e5905c5f8808c080015b64f1e0805e080081557a7f481a429ed04045208000c5041de88046020544002a08046f900cfd8809608082f9003ec480020800a99a5f4e880180302a800360800a8531f8a4817e088152d000090802c080ff2f002c9880220363b400742e8eec000408070ab00033c8006080368b000468802c08762c5000020811808e6dc1000030800296656c00760261c000420a014c005c02056c00040606840026080085d0622d0804234f384000a26191800a404567001180802f83028b60867a08000e908004630354bd008425b094003a080721700b8b0800c080060d033fd880242d34b0001408009a9001778800614f43400100205bc0032455df800d209ce287000014801c0800d853af0bc801a080c8a1003398804e875bb4003a08011390018d880120253ec0002,
  0x80028d080035f015de10044400948006c198100000a04fa940066080028324cde0803c08038990380b8804e042bdc0078081910b0007d4821c080135d00372c800e1e224800300803cd101ba5880640804061000d2080180800a130018908042080003508002e72ae0f5003208001b700eb28802a025fcc0028d4573400b02779ac005208001a30259e081e8070db0010822eb00005208000ad02a624801a12a7c8001208002a503664c800455374c00082b3004003a080149f001458800e143c540030a56a7c00840240c400280f99b4021c08001df01a1fc820060fb3c033a03b538001e080009d026a84800c0f9e4c0032c247c000160e5d4c00060800ffd1631b8804e08017d50012b4803e080155f001090805e080230901569c80620bc77000a6065fc402041077cc000e080028703dc00800606874c001808006fb61ce048004,
  0x9b3a4002e0801da50d9830804401b7e8001c0800f47666930804a0808563000724801e095ff61000020801208003ad30ca948010080014b02f46c801a0800acf03a268801202404c003ab44830000201c5bc001608008f900a9e0804a0808da70004e4805402a884043008475550000e4804a0487d0000a082c5c00140800b2304ecec800a08000ad08006410179a1001a08043ed00a7ec8012083f96d000508802e082e54700011480320803c17007ac880d210a5ac0190080221b000e6482660800e3566b8788024081770d0002f0800c08013ff1a3b28805808083690040f88042075b9400300801e890a9ecc80780802add00450c805c080091d0dbebc80b208014b104b6d8820408031ff0043508032083f84b00020c806a05f8680026080fdeb00010c80100829ec1000174807210ab98019a0805219000b6c806008771d300007c811408003cb02a82c802864a034003808003130304948070080359b000abc827e04097000e8,
  0x800175396f5c80181fefa400220808885000a2080366c9d5c008a0320a0001209c714020c02721400700e214c010e080044502350880c2040424000408011590b369480600800827002ba4800202b7c8001c082c2390001208078220b9000329edddc00f608000f1010de080100803e63031380809e081041b0008148046080049d0c53b880ea080021d10260c801e0a8eb800265da87c00c601b970003c0bf828000ab8c6d4016208000650388808282092931700000c801808215ad0002ac800e0804c61001e70800c1184c80024028ff00036080bc8f00014c802413a68c003c0788d4000403f45c001e08077a700486080080806cb3011bf080125308cc00220800c77007db880e608011e701f08480dc0764640294080356f01023c82ca0800a93020718800e16f57c00425ce768000a080dae700117c800e35ff380006,
  0x800d4f71f10c802404debc0014080052700b7bc8046080127902c32880180c1398008c08001c108009fd00896100a6156a5c005608016d902445881a801b8b802cc45e740026808004cd1e4a1080260e48b4008e080003b052e18801e08012bf23418c8032080501d0014c8805e080089b84a794800608063c10005a0800e08010bb1779a480040800bcf0aea14807e08001330b0a00800628a1cc008a080076d056460802c0a7b417000008807e080108703533c806a43c818001a080b1e5004c54805e0800101b2fab88080791d08007001ad18016e08e379b00003c802c5e5014003c1a3e7c001265ee08031c08022e505562080e60442ac0192080012501f4f080580800d03018b408006056094017c0aec5c00781aa974002e0800cb95b2b1080140cc9e800640e9700000208028bb029114801c6d82c400126326a0003e080585b01084c803cabf694030c,
  0x809bcb000940800408014d50bec38802a0806cfd01e7ec804a469eb000840805f99003958802a0802a83045364800a104ca00006080624101f7f4801e0827c070005e884100802f05001f7882580433880010080130d004068800e08029d50397b481aa61a708001e080229f0014bc80063f6470001c98a2e8000c080050b0800755002ee1003649c9d400261b6f28001c01cc50000e04ff34000a0802e01003d808018080006108006df03c27100a20803ad5049c8c80c80885e4700008c80308b9ab4000c046c1c016c0804efb00836480304661f4004803659400240fd8cc01f49399dc045a08b0857000048816808009d9008508800871add8001209362f100001480400800c6d01d3dc80060800257074ec88026096e22300001c802a0800871474b68800a396e9400307de914000e083264b000628804250fcec0060083bbf100004480ba080013d016b20801e097cfc0160,
  0xe241c00f05a39b4014004a1a402ce080035b026ac084400801c190074c080280c6330001808026f500f9c080060a0cec001a0800059083c008004019b78003e080276b0010cc800c7d2dbc000604f2f800421a57e4015a09c36000500800fef53e580804608000d3dab86c808056241400600805341000f7c812a08026690016e0801e08003a1080057700735d0026080001d08002b3098a590096080013d12a28c804e080152900e5d08064080107b009a98802a08033410111848036080f4df0003a8804e36a08c019801dd6c02e401acd400a0317f040002080121f000f10800611e63c0090235f24007e080025112744880040800305013e008044bc9b4800641f2b1000901bb4900030080684d00c090804e080006b0800095254ff500c8080134907510c805e064ba80104135d4000d80e989000701b5730001e080033d16efe4800608021c10012d88014,
  0x742cc00960801343000dd8803602e3cc001e08001eb008c9080e82680e0009008236d500018081640802f83000a7880be3ba63c01ac084af9300004c8036080013908001e702004900ee0847c6500012c8078080254f01f5cc80545fc15401a003b18c002a0801613000cb080120802063001cac8028080032b00d2b4800806a76c002e083d5170001508036198c6c003801b49c006439782400125607a8003ead985400580805a2f00e6ac808a978858008408002e3012180847408005cf01903882c408008bf0f7710800837b10000040800ce300f1088044061c10006c501898003408002bd06ecd0800e1e9fd4002808015492a315c80320803f3d018260808a0d0744001e0e91500060080010108002dd0ae951000a08034e1005bbc800e08006d901a120802a0800095080059f01a4ed004c127cbc00320ec770000c080026908005e70069b9002a080079d019d2480242cb7e40070,
  0xd3c6800062453c4001408001cf00a94c8052151ce000300800281bdc1808008080a22f000d90804604d40c0050080427d00058480460823d770006d880180803a51062478806c039210003651d6740092cc5ba0004e080553d00091481380808ac7001d9c82280803c35004e1c80a0080a72d00087c804e5402b8001e444d140068080ca3700177480100800955002544800c080bfdd0001bc800807f77400400800b894351148018080cca3004e9c80664125a8008408008dd3537308020193a500018080008b08000e90274a100280806b2d0018908048080010f2871c08030080cfef00396080a4151ca8033c28d020007c081a6ab0001f881b6088a69b0000e480320628a8010c0d3a40001808043f10083d080423a52dc006808416050001b480f0080357b0475c480ee08000c5069a80801e0804bd90005c480fc79f2e4004a08021f5001868803c08063430004c080400a5cc0003e,
  0x80057725be54801821a114000c08012710c0af4808a0801475011b28802e08013f9000f54802c2987ec0076080013d02122880c80800a7502aff880583bb878032008030fd0023d880f42674e00170081774f0001408232085a4c0044080cb590004c4816657fa68003e1672cc001608006530101a08012080075117799c80840214a4001401cb8c001c08083e900038480440e807c001608023090556e08002080017b0505c4802408068ef01460c805e0cfe2800800800287077948803a10eaec000c080146f010e3c80360801fe1000ba08056080031300d30480280800ad90167c480260707f800240803bad05f2f08006092ee8500001485f46dafcc0276080022d16f57080060802c0f0c0d3c80220800083080055102d06100360605dc00180800e71018f84803c370df4006e1b6a3000243647d8003c0808777002150804021fab0004e07cf740098266e240016,
  0x80065300252c80ec6efc9c009c080617900da0c802a0800b99004460801e08012232464e483ca08002dd8d68d0824e44f80c0028080028102c88c80063547f800020475f4008208002570c5fd0801e080121d2c937c805a08238190001e080120809929002eec81a64af830001203a88c0028087d1bb00006c8056089cf0004c080f6ad00043880de05b88402a00200f4000613a1f00002247bf4002a08001cd0780588072230dbc0018040db4002a08010f3002b30801e01efa400185526c4001808c5027000044804e01a6a800160447cc0080073b2c00580804d8d009aa48096065f70033608118b500198c80260a0678000608025d900187c80220f7938003803fb08001014ad980078080044f0151f8803e0803d030004dc81a208000c1ade87880c608009430267cc803e080c8f900212080041bb50800080fcec80042,
  0x809bb10001c080e49e9998004c1c3da0004807e9f0003c0800e950dd0b880129cb94c001a581f0000360804f250002cc80183d3edc001c0809c650040748008024ecc0018bdf9bc000a0396a8005c080332f00ade0806a06390c002c1eb764006a080017b07eea0800e080292300a13c807e0810bbf001ec8803461bc6000a8080002f12f390805c50c168029404ced004cc08157190001688002022dec01360800e1d4dcb68801e02ef5c003e13a990004008361001280801faf0f31a080040b29980002086acdb0001f48028487254003208004810033e08070080c277002640801e080296f00c5f480240803191008d6c800202802800363d5a9400280822661000534805a131a180018bd145800b60800c6100143c805a08011c30061a8812003e3f800220859c21000174802ab88720004e080028d014db48060,
  0x100005908000bf04b5a50042533720005a1c1a4c00660a08e000122ea89c00160801b31023c70801e02742c00e6db2bb8001608004e1003e4c801808003591c653c8056029480004008df000024080125f007908807e080002908000430b20d50032080232f07d708800412f8d000b409cd680152080ea1900023c8358080148d00705c822a080e5570001c0803408a13350000188042391b24002008040b700085480ca08006c509b58080cc08c8380110467f08005e0801369012774801408027b3010b7c800a080524500d35080440452f8000c048bf0000a0948e40050073d7400240c484c001e08010c9002dc8801e0800443040c54801e080020902d2808046080238300740480125a4e30000e0801a5106dafc80523a7df00030081fca30001b080660801c810219cc804208041590014a082d20800581423a9481ae08005ad0538208438230430003808006fd1aca808060,
  0x80005308000b50dc07100100efa30003c08014e7018a088066080d459002364800e081b4250000b0800a033684000813099c00480800e4b002a7c80460c6c90007e35c49c011608001a30143d880160800aed0bd72c803022d664001e02ec800038636c50031c080006d038ec880800800943014d88800c08028bb002e40800a08031b10099fc80f20810bb30001d880e80801ff30bc298808602e2bc02f2081907b000228812e03f6f4000a8ec9c8008c08268b5000380802801b75000060801e49000fb480c0146dfc00c814c08400280801c731d7024800c026154001e0e1db0001a075ae400120a5fb8002ac24ee4004008000ef02a00c80f608000ad0800905016b4901800804855029da882a8c6014800280b2158001a5a2abc007808007bb0bf48c800408013af0217d48006080b50d000780804451a35800960d63b401c6193740012e,
  0x1baaa4003a7dc640003c0584280092044abc048c08002650f95a481ce469810002ea89c240044083e32100016c80340800a3908271c801208005035787008018080013908001f703f991002a66b3340086082a7250001d0804608093110004bc8024201c0c003808017e929683c80160800ac1073e00800c4b9fa800182765e8007e080051105555480380e02f4001e08000171f0630801c08024cb00139880784f3c980014080296f0025c0807c080675b0015a88096080018504692c8050080009d033314803008c9035000014802208016cf0026588014b7e51000cc08001b100cb6885e00926c8f000018805a71a99c003208055c9001840801001d9a000241791a8003208003b930dc3c800404ddcc00066d0c200068080ea110056b0807808434030001a080ae08196430006448070a22604005409b12400360809bbd008c708042245ab400060882e230000c08008,
  0x8005d5003b78801e08052bb02b0cc81da01a21801a20bca0c001207d610004a0800943801bec802a0800751016f78827c8c825002e20800d69008914805205b6f8001208178c90027b480060f1b78005404a7300024103ab8001408018770b5a0080060838827000104822e0803a3103ef38802e0802ae302523c80360801bd1001470801e29c49c005a202f2000c20800c95001354807e353aa0004c08000a31c24988014abeb600064080055d004968805a1755e4004a0800d8100cc50800408175db000df880f808025f9016e6883a00803139045be880cebdd21c004c3da07c000c080174115557480320805975002e88806008034bb003518803408000a310158080cc06616800ea04b41400f61bef58010a082d6c10009ec800a080050930660080b4094908002c0ed04000040805a67002cb88068080a213000328800608242bd00073c808208010690145988092,
  0x801f0f00a138802eab6864008a0809ce300109881be0de374013e080064d0036a085100800fad070100808408003b90f953880401167a8009c0803995007bc0803201ae64002201bdf8000608000fb080033b00ee5d00120c6af800200800dfd017e58801cacc530005008015c1001df080524c34ac003c080357b069a1480c60800da30e7438803c046b30001401b398000a02838c000e085ce1f00008880100262f8004201b7bc00187152e4005c85fda400300864f7500025c81300802e0100a14c8024080246b0f4fa4803e0802e1900101882260800f9500945c82425039d8027a08000bf08000fb6bf4fd00e4b431ec00a2080004721fa388002080ceb7000b0c8012080854f001990807e07886c00061c3f2800221853f4006e01f918008208000e525f974806846d1a40034da04b4001408008bd01576c8012136b20001c0809cbf0004388080,
  0x514b780014080db8f000d30806008015f7016030803c0311c800482b2fb8006a0801c190273b4815608003f102929880e017e7a80024087a000070203520000c08033c100b148806204ee8c001e77bfd8000c0800c41562790801292861c001c0800029197544804a0800be9007f00810809bf3000a20648ac000c1d92cc02b2080016f2b8e9081fc26536800cc0802f7d002a60807802769000180b6e8000320802f6f00fd548046733b30003c04ff0800180358c8004e02e46400e008076c300097c80940c46a4003c0800a9f0064d480c80802cef000db480c408002d74d732480060801f670028f88012097947f00000c80240803c290003b480021862f80054042fd000580759000020091b75700004080601bbc0000d00317a0005008001eb08002e704bd41000408cb0800260dc42400644fc4dc000e,
  0x261a38000e248d640006080396b02c1a0805a04252c0118085d42700003c8026080a85500be10808808001b1008820801208015b5001344804e0805567012de0823008002cf007a8080de08001372620fc8156036b08030c0b4400008208003fd024354801808008c322c7048014089b1df000034800a0802e25010f50800c0800065023118803008001b74f798881ee0803eb9000a8480fc0535c4004608000e501a6b880240831e950002d0800c0804bdf006ca8800c0d254000120aa880100000c8008725c54001202f9d800160800449036ccc80a21de1b8000c2467e000c60891b430000cc80ce08005ad0034b881365f5e84003c1b4764003e0a54d8006409d17000aa080b6b10062d483a0080025f4d21c4801802e0740050036b840016087945d000180818005148001322b43c400260809445001970803c42def80006080037307eb9c806007e2bc000a,
  0x20ac6c000c080048b4c470c803c05660400602346b400121aeb00002a08002cf75fabc802a080832d00211880125e7f7c000808579fd00013c8046c5806800c208018c700093480668a0268030a0800e090079bc819a6f1600000a0896cb30000548044263d74001202ca4000400808e150018c080060603cc001e08188830020e8805a0893a270000248024080061700cce48018086569f000054800e02ebb002ecd96278003e08006cd009b84808e01c8c000380800713012bb0824cd936e8007c0800529296dc0809c0807993000498805a1a082c002008001d3011e7c80780800107abdc7c8070081e9c700153c81e80800dd50022c4804e08006f10270088006083e8c70001ac806009e8f400840249a4001c08f214003c039a4400121fbdb00036080039701362c8030080049306f234809608003fb08006d9005f2900122573c401b208018550039b08094,
  0x1c4d4006401b30c00620800e9500e82880b4677f3002f8080000d1ecae08014081ef290011c880281285f800021e51ac0088080002519689c804808005db023b14811408001f30800427007bb50504af1d3c00308f9724002c38ef4c00065bdfb000042d7a88001e109dc4001801e1d400020807087000578803c0357a000b80800971016410800e0800ce301bc0480160801a87126b28802c083151100067080120520ac001682344000720321b4002a080041bb65788801804552800e002990800d2083cc9b00038c80de0800d850bfa6880cc06db2000883bc13000c80764800564080743f0006b8817a029a740052080040f0358e0803c1064b80030080d171005bc88018074d4800020812c95000434801008065b9011ea480082a35ec000a0800dab5bb81080720801cb501fe0c8012080963d0020588020120608000a,
  0x20ce98003c2e69e0002c0850887000218804c01fb3000c2080f88d001dcc80045df75c003208008410609408162080025714467480160f33f0000823b340003408001cf0285a8802c0801de118fe8081d816fe90038c0800139019c48806408002e70eb83080360801f0d133c8c80a81123bc002a0817aa3000420800808027d10005f0800c080214f002bb8804e172b0401602e479c00b408010c9005d6c8134030d040046080006b080047f07f801010e038d9c00180802dc7009f0c80320804859002cf0802401fec80004269100001e3a0efc000e08000e3080015101f8e9001608001c112143480620806db70038a8809c08035bd061b8080b454359800ba8aae44003602c6d8036c190d20028008163430001e0803008e500002408004bd0532988012029cf400325d9d70002a0f7bbc001e1191a00058080098502e89080b07d3ad00006,
  0x1408a000547884880054080166f0c6bf0800a08003d104172480742643ec000c08015cd1edffc805a031df800540484a0009404f87803aa080080505f30c82bc0800d810f387c800e191a70002e0800eb72c4d2c805a08006110b9280805c0804561003248803a080078d0050dc804a1022c0001808005153d54d0803c08007130074c880a038c178000c01be40008003b54000100802b6d00a1a08140158020009c080602f0061a8804608a2dc005408025270032ac800e034268005e080521b00039c801e08000f10d3da08066080428304e15c806c0808243000a5c826c08025f700532c81b00800b4700298c8358080017501557c8018080c7cf00222c802608003a90b8d988024af0f300028a2f90000020801459060f2c8076158eb00024080061f1853b8808a04116c00ceaecf38002206db6c00ec2d24c401ce0800241013e2080340c1e180030,
  0x858889000028806c0800f43002b90801008013f9243f908056102124058e292dc8001008003b3120fd8800e08006415e825c80282bbe94002a099ee80042090357700003c802a080017f01aaf08042080009d08000e3018b7d001a0800b0316f538804e1510c4002e5fc0a00066087645f00003c81400800b230037dc803684e7c800100802f0b0033188018080087100424880440d8070000c6b9138000402cdf0001a0a79b400d603ec70002c08150f1002368807008018350063a88132080029328125c84aa31a460003657c0cc0032081e3a90000b0805a08002a1095ffc81503183ac006a08005771ca86881b0030918003808d1249000068803c0800dfd048220806408002ef1606c8800e083db370000ac802e0802a5f004860800e0801ab10a88e480060d88780028c09738003c081245b0003f0803e082ef550009c48030d77aac002208bf50004408004cf00b2e88054,
  0x800d5502a318803c13dc40003c08109c90001f8803608133d90001d4801a080016f11439880040330600080d86da00028080002b08001a33ad4f10030152a30001a02eb64007c080028195cd6c80a208000b50ead8080543442680104c4d6b00346331bcc0008227af4000a08021d70c4fe0800c080abdd0072188008087ccc300002880220cecdc0078080010140ce248062080049d07a5008024080d1d70006f88022b172b4018c080ee0f0018fc84c43a0cc4007e08010bb037958800a08015d7039e4c802c080044302c8dc800c08002d707de24803c17f6ec000a0a7f58005409c5a000060813481001e3c805a08058ff006ae0804a080957500029c800a08af7800601c37e800080869a67000088806a26f24400540800dd34ab0ec800e080103f01ac30803c0800cf700d37880d0359d78014008006f7006298800c08021c70009e0801c055938002617327c002a,
  0x94da4003612e04801d4a687600096527cec00ac9256d400380802bfd0a0ab4803408006d33d8a44802002674c00888b412400541b780c0042083937900007880180801a7d08e2a8803008001070800241014e990152080e80100592480460800b6503a7288066351c3c031e0800223080026901518100bc08026150f4018804c0759f0007802658000080803419000f7081de0802485076fd480140def1c001e0af69000300801bd70792d0802e520cd402de29d1b8000c080978700a640801e08029d5013eac801e5c3d98004008016e50e6ce88012050274001a08004ffa1fd50801e08003cb003e248040d414d4004208246bf000090801a036d540132080287501533884440d3b50009601a78c003a08001fd0455108014080685d00084880782f4ab8007002a888002a44cb740012080004f08003a9150601003208001b1018cd483a84edd8c000a,
  0xd039c40042064640003408425890000d880141d0630000c0800f670ab718800a08042c50098c4806008004a900b70c80086867d4002808375df00051c80746f503c00a608002dd0a07d0823c0e051803b40868b97000050809a2fedf4018ec60a0000100e0ee00002080042d00535c801e08000970800199161f210022080491f02085c802c080f2db0002a48006117a4800184db32800ca33c264000c080059f01f29c809808032350245bc8004562bcc006e8d13b8001ea77b0c000a636498002a02f8140044080003d08001917228ad00220800c5f0095b880066c57e4009c0802a130269dc801a74266000ca779cc4004408df0400c008002516c84ac8412049da000c6080eb0700035482300c8df4002e08062d7000918801e080025908a81c8014080095fd4368c802a080279d003b608028165990000c08026dd00b9b880261988a4003c,
  0x8000e5016080801213f13400ce083c431000440803c0801a6900da68806a08001b1080063d0125ad0012080096b007890809808007f74a8c60807206ae340022416958003c080021d00b280815e080028708005bf01051504aa06bc9000240808bbb012ff880109d7e08000e08bf3e100001c8004080d5b5000534800608008e90058f880743145900018080075700cc408010080008b01c560804408025930116d8803008002d7080038b0105b9004809d1fe9000008803408153c50024c0805a51b0ac0006077100001e0805e0d02b944801e0679f802002f9818016083440800a808145030001c880060804aed003a448014c3377c004805189c0214369954024e081037f004f3080062231cc00160823a71000348801e080c4eb003f8480440b10ec000aa7df6000ae080295d0085a4807a315f5001fc0800829027d68801229d18c00da080047f01d6c0800a08060e9005874803c08f00650000548038,
  0x80013d07ea2c8020080350904294c8028120edc00022dcbf00006080010705c13480220800a61010080800e1da28c006a08000e909c750807208078bf00a1dc802008044a10331e480120b1b38007e0ac2140004040bfc004208002a50216c0801a0de65c00220800cf1011e0880fe08079ab0002d4809c08017a5034dcc81cc08001eb08003b9015b4d02f4080062f004bb4800c0802f7d04706480807f7024006408009ef0542f480020800bfb517190802e08007cd16f62c80920800dab00533082622e6f5c001a08009a3144a88806c08005cf4b232080480801d1b0532f080dc02f05800660631a4013e08004fd005370803e08000ad12469c801008069bb00b8d480203914bc003c5631dc0054080e8a900659c801c021294001a12f5f8000c08016b5005a50800414560800a4080006d080040909e001005a9bc80c0034080071f004e84804808004ff00e9f480d2370c5000f80800d813da2c080a0,
  0x670820000a08015cd00b8a48024306d14002411e44c005003fcac006a080015d0161e8808c85b01000460800eef045204804401b6bc002e08004250054c08012080766900417c800202e178003c08013eb009fa0809c08007610f51b88018c2abd800dc08000ef07ed8081ee08000d3546e5c801009b8c3900000c85ae01ae48004623613c00380804b6d0371e480100800e7108b2cc8020083a47500010c802804173c003e080011b0a010080040800ab51d947880420802ea5089e5c80140835f8300005c803c1b68e4003c06b7a400760800fb3179d90801e092b82500000c801e0807019015258803e089b849000044801008000a3599994807208013f3000e28804e0831d1b00014480388c71b400640c58bc0164327074006a152e0800e608014e301f144855c08052bb00546c80420800ddb01f800801e080003d08001d31e32c500323fc020004c0800925366a6880ceafbe3c0064,
  0x58971c00260800cf102843080600801f4b003a30802a09577c00d033fce400a2080004f080016f06367900120800abd00a614803c080028100d1048036242d30002a081e29b000ef480ae0800515838fe08036182d84006660c9d8013a3db61c02be1aebb8000408001011cdbb080420c45cc001e080af8b008f7080180800dcd008a0080720804e5300858c800e0803cd100d900812430bb9800060800a753afe6c80bc02edcc00040800e3513cfd48012084ba5b000078805a0801b3700128480480800139014574803e045b18000a416fc4002608001010481a8803c09bab000881ec2a000681aadf0022e0808c47009cf480dc41e59c002a0396d8001edb0b04002a080269b012f7880860be200300000480541e8abc00700abe45d00000c8026081a85d000ec8809c08c180037c0806caf00e8f880a408004cf02f14080060803fad0097548018080034702d0948012,
  0x444ed400540802ce1008914809408020c500873c801432f654000408005930136ec8030081a4790000e480da0811695001ce8807c1000061132600813408003e500e668809403f75000b608010fd19a2fc82d096718c0172080024b016980805664556c0112092dacb000030800c685ab8006e083edb30003c480240806ca900ef9c800a08035dd0032a0805a321144000e080047f003d30822e1105c400121d5150001c0e1378000c0800083026ac0801e08064270177b4802a0800d5508dff0802a03b34c013e764e200074087a1010000388060082c7a100060883d22eeaac0006086ee37000058803608027d107a03c80ba1867d800181355a8002a081fa6b00052480460800049080418800e0803259000c5c801e08bc1e500004080700c5ee0000c2287080006069abc0006080049303fff0805a08003f5068e74808609182bb00001080220800bcb06528c80060802a8902dea08042,
  0x8018710096dc85a4080129711ea1c803020e8cc001a0800d1f0a23e08072041254007e0820885000440800c26955800160240240050035dc4000a02b66800e4a37280004808bb8650000308026081e2050010cc80580204fc00240d0e5400080800abd058e4c8028080006d080042704a335000c08028bd0010bc801a08000c702f8008030394c60009608003ad34775c817e037c080008080059f621658800c0800805022e70801e0735640058080eb31001cbc800c08039a1037adc80305718240020080aabf00a3fc812a0377e800a408005db32381080100800c950f0c90805a08006790030cc841c08b97af000014822668d9180054022b9000125d603c009e080138100401080640800be101669880260806ac900e06c80720a36495000008800a019a7c0020080e4b500089c80280800779885c9c808608006d30035788010080cf5f001728807e0802e97005ba4800208000c1017c68816e,
  0xc14b5c018008032e901d49c81ac15887c00060807c670002988010083a78001a0800fa7012bec80340cad7c006c084f87300021c801235f4c0012c080856f002fb88140080007104bfe880602a0fe800721d3ad400460810e8b0053888186080014b00d6a480200647bc000c0805aa100043c80101c9764000603a428000e1e6f3400c4083cc13000264806808015cd104a3480a208352e5000050801c22efa8000c0800eed0a15e0805008001cd205300809017a4a003b2080068500297c802c080082702e594807e05273800460806371007bfc803e089efad000020803a080001194b6b4811c14c6bc008a080b31d0021a080160807e4100048c807874daa4002c08007cf026834806a10b0d800a808008c316fc988062164414003c08006170855d480a0a42194004a0807dad0013e8803c019fc000228699340014080edf100016480280801fd300ce6481c4,
  0x80c173000b4c807e04aec800500874acb000068802a08528ef000154804e080092559697880220801d0918a2b480f808536c50000dc8238088d6bb000024801a77e2b0000a0814f570002f480560800a75062c5080361217ec008208000430b08e0808c08051df007598809c08004cf083d1080220c5dfc00360801091017a6080240576d80054264bd000320801f67003184807e28ed900012033794015c0805e4501d4ac83be080260b000a98805a08039830007d4800c112e0c000e0800655003d10801c02d6a8009208002e73f6acc8024080093502e2ec800a1090680014080017f151b10804c080696500223880b603f90402be080451301a4b080cc0f35f800de08024d70009748004084b75b00036c802408025d90222cc8048081cf150003e480246037d40006731e08002408427e10001e080180266d0000808002bd5ad5e0801e0802ce9000acc80820858b3100006080205715e002c2,
  0x5007a8002a08010f3001fbc800201c310002e169b6c003008000470f43ec802c0801c7300178c80480800641122abc800a08039fb0141d8806c080006b762e40800876e710005a1121b400040968dc900000c804a08010fd2db560807016f80005280800dbd66e31080140872467000028803008044a5002938800408001af01c9e080140801c330d737880e209305401c2080079d019290824608002c50065f4801808178910008f4803606d3c80032ab799c000c08000b308001c12091bd0012347af8002a08000d302d49c800c4d998400480806c35007bec80964ba1c00030080413f001a20802408018d123fdb8801e08004a933d12480060801ba7006d308096173b7c001cae65040050034a5c00100801e3d00153c801e0b6070000e065cb400848c5f24004e0802c77001ff080c00899ccb0000b0807608038a70349748134ba4d5c013026d0840294080221b02a8348030,
  0xcb99b000060801f75011204804e081761d000bc8806408016af178da0810e0809b45002d0c801437215400c00805a0d0038ec80be08002595f8920801a0805435001004804e0814b5b000710804c02647803e4285ff0012637b54c014608004633e0698803aca13ac006005cdfc006e0802bfd009d288012080098915f81480460800d0100337880de0805c1d00420c80aa0d812800f608006070161d48030080e48f0008b4805a55b2c800ac75d5f0001e0807633005334803264bd10005807d5e00048080005308001cd0748b10030098d90003e0803b3901a5cc81440404cc00ae3ee3f0046e04b0440016080059f0127988078080485b0158b880b408a9889000030802c3846f80046098578300002480600800b892fcc4c802c080358100076480280804dd7030594802a3e1930001e080073700567c817017d64c00400830aeb00006c803002ae7c00480800a490405e4804e,
  0x81556f0004748008100e1c001e080015d2e9f90805208f680500003c802601d6e000240380a80064052dd000380803517005e60812a0800d1f0404c4837a2000007771638c4f206262c0024036844000a08019ed00502880ae08038570022d48044127ebc001e5cbe6800120af3840034080038f18396c801e0800de72def70800808000bf080050b027561000450431800441d5850002ec1c1dc00140af7ec004ca5822c008008004a9068684800c08006fb14f134803a076e18001e0801c2d00a2cc8066081d8e50004e080d23e039400ae0802b6f00b3a080de0800773017afc840e0801087002b38832c085c9ff0000508034050778000c080006706db30800801be2000482ed2d0001c361d5800141668d00064080042d0d8af8803eb422ac0004080009d0216fc8032090986500004080100c942000440ebd08000c080045d0176008018,
  0x8000e907bb24802a26bfa8000c25fed00028080042d033c60809602258400421f88d0000202c17c00c408041330022d48032041540039403a968004408510dd0000d0804e106bac001ca98144003e0800a8b001540802a0806a0701653480ee0800397656c10802a08ae4a30000248008791abc001808065c005407021c0034081548b000294808608004630057e080d8c2a65000cc0803b21030de8800a03ecdc0050080127900110c803a093cf0008a29bbfc00c802272c001608000e90229e08026081b0d70000dc80b20805b870095d080060817d230011f480b0d5346403b810643402f40802e7900131480b04cdf8400122d8468001e08006bb096674804c080066500d62c803639481800080801feb0a14c880841461b00010080024b00657080b60800c4142fd24809a40d190000e027794006a0800a750039608042,
  0x8a766f00003c804867ae2c014a0823f150003908354723b880014140c00002e080011901bc9c8014081f34b0007e48030080051b0244848064080009d03576c8296080035f011ff88094177c0000380807415002dd080d60807d1b0002ac802c19898c0030701aac003a64fc98005408051d30021308044080139d0010b880820fe664003c0800869268e3c801e0801fe1000870804a08009052ba4d480f40802c17000edc806e0800329169da880ba0809aeb000a6c8042080015b112880818008003d7038d80803c04a3d801fc08002b3311f1080140800907058e38830a08981400aa068d800028852c30001802c70000083f4390001008001750205b080061fd3dc001e080160928c1b8802c0abaf0000c01c3b80022080352d006f6c8078080002f08002815183c50054081792d0027b48042ac9e180072097c48900000c835410d13c006ca98504002002c114003c,
  0x1c5650005e080285d00870c80200808baf00f8ec80fa080019902f2e0800e0801741004fdc80166e43a80008080152519424880f609c0ec0006168af000785893a0005a0a733c00360445000010083d6000202015e0003a0802f29000bf4809e1ab39000be22e0e403f2087612d0000b0834e09c44c002443eaf4002a45ea0800e202f3ac00203d660c000c18fd64000a3b3358001e465f0c003c0856fcb0000cc800238beb0000610e244008e064338001e0764dc001e080a9b10007508008080107b07ea408094081c5df00013880540dcb300014080958f0050d88070101ef8001e1fa90400060628e0004408001e70442b8807008003b9019cf8806c080a387001ce080660803c43001d4c805a08395c30001e081209f95a0000208006ad01677480de0b7fe0003a080052903a0d4803c,
  0xa527fc005ccefbcc015c080fd9f004ef480940800c11008d54803004659c002c0801df9005cfc80a008029a7001bb4802608002e7080078b0055f100a808120d30004c081bc0817e4f001358817a0251d4034c136b3c00060800d8b5d2af08002083649f0004b4803c0802ab9008c748006028c78002e0801645002ba4800608075eb000b40804a080135d3d88fc80720811cb900203880040204c0001e0422f4008a0811ca50002d0801e01bc240084080076d660aa4801208000e910579880d20801a1700a5b4804808058d3002754801a0802089009e60807c2d42a8001408001c95bf28080c0080017f02a70080220800d2b00150c80240803f4100804c80540802a8b00135c801a08dd48049c0815c79001b6082ee083a240090080095f08e0ec801404e1e40036080012501963080940801727030e5880680b8dc8005e0800dc96c41c4800c08068e10092f4802c0805f3b023444801c0803f0d00bc048026690668006c,
  0x8050290004f4802a0ef9c8002e0462e4002a030bb8004e0800a8b001eb4802c03afe4005408201a100031481625a8a3800a20da95c00f60800bf5003638801608095b100983480247bb10c0066217848001e89277c00080806689013b1c802a08003f1005ac88030541ec80022021ef4003c08000611a220c801e08016b50038d080560800233019624805e0801d5305653881325e0adc007e124ba8001a862d7400f40801ebb00222c81200804be30016148372080bbf9001ea882a2125c9c000a1530300066019bcc005a0800ddb2af3f0800e0803afd00925c802e0800ae5098aa8800202f5cc0006022a48006008001f7014fa8801201d834003c2b396c0030030c140028080edf7000ec480180826d250000cc810211f02800260801421015d24805808007550030b4801e0800511088470807a07ae0401540c939c0084,
  0x808f450111ec80780801c4b0032848024080021d08003fb008ce5000608059f500388081440479a8000c08003ad2574208048797990001608002393b22b48018081a35d0010d480140800b15027e9c80d2191fa8007e081b4ff000dc480820341b800e60886e6900013c80f60804a1d025c1082d408058030175c881f40267e000120885d4009408056e7001e3c803208005db01ecd0804002dc900024084450f000078803c293d300018082933900024080304c25a0001e080085d9ccc848014306244008803399c009008068b100033c801a03adc80276083b9c00520800cc716e6a8808c0865b1f00005080d285087c011a080153d0030b8801c77cd60040e08005db2510dc802025e2fc0034084af7b00018c8024c84534004a08005bf00344080b2079824005a08002692c17f8802a08010a301cd4c8024c95b74003c080010f3eec44801e081a26f0002b8800c08010bb1ba4408002,
  0x80057758fca080ac081de4b0015d880086a01f80084021490005a08267ef00031c81060819d650002708038104780023408011c30a8f58830a99ed6c003202ba6000460812dc1002b2c80660813913000468801806a27800480800259007ff880a86192d8025a0f75bc008408014330c3554802a080a00d0001a8804c0831d230000f08036080517100093c8024080f23300012c8026080a8e5001ab080340801c330570a880200800ddb0aa1e8802e0804e670009b48032080846100690880280801ddb09b958809254f92c048401b6fc01d4070be4000c08004cf0d0df4802a03571800aa0801bd10063f4800c3eb514000a0800de700c498800e01a14c0066080b17f002530807c080220f0017b8800e08039b306ab8c807e090ca00028080319f016050802c30f7a800060f437c001c07ba1400aa2851a0006c5aa70800400801b5900e238805a9ee8e40008,
  0xf7de400c008001eb0538cc802802b3a40008a9b00400360800f25130030806008220df000850811808000290800425165001000c5fa8e8004808005990055f880140800175080033d05dbf1002a0801feb01639c8082080356503ec5880680b61c80028080043f12e53880ea080061705852480c04c313400085bc48c0010204f6c003608000e30111a8802628e68c001c080b2150013a4808608e988000601e8bc0064672c540014080224b005a1c808e0800061080009521d0e1003c025968013e042bc4001a08090410003c88072080d04b000fd481144e40dc00d0080277f0ba11480c0080175d009bc4829a0802b4f0018d8834a080004f115a84800c08000c501da348036084735d000080805e086bb5b00006c801e080018508001fd03e0e9002602894c001807c66c0006371e00002a0800779063c4c80524b175800080807c37002188801c0198c00030044460001e080022d052b9c8002,
  0x12c6c000200af78000400800fef3d9b00806203e75c00427d15d8019003bc88000c09fd8002960802bf303e63c82821e8ab0001001d0100054213a080042080004f1922c480080354140090a338dc004c080af2b000804800c60c354008c08006d350945c80843db41c01560800eb9014a98826a08005cf012cd480060803f41021ec88004c3e5500048285720001e0801c0900108c802402e98c00a208054fd001db88006080bdcd005f9480022316f800ee080006d2045dc803e1936100016962c1c001e0817b670001988116081d2ed0003d4802a020cc8008808075a7017208803208000f122fa3c80400800b5701fb84802a08003ad6a4880807e879984003008005bf0d01048078080ca25001a6480901e78fc01d6080083310f0888058080106900106880260800b1b016f4c807e09f590054408003d10161b8800608008710343748050,
  0x80092f0c914480c20746c804924f213400360802573001268800a08014330014ac80840800d0f0105cc805ac61038004e0800869002a2480140809c6700c5cc8010589b9c001e29f118000e0d8b540010080157f000bac8042a9b7080026080745d00169c802e0802a9d005d308038080800300046080ae0800377253c0c805e0952380002090fb19000014801c080c06d00018c80322fd068003cb37bb0005e01e51c005608029e90017d8808408222cd0010408120077a800568340050009208051f5002e34800a0815b1d0001f8803e11e43c006c0c5cbc00340d2b04000c030e040012100000d86bc80c02008004e1d4b240808e0a914c00322d1fc0002e0801b4706410480020fdf6001d20804603034be4803c08000e3065bd480c00807d77006cfc80780807baf000474800e08032cb000748800a0be4ac0038071fd4000a02fee00030,
  0x80002507a2a48030083d2790001d4812008001eb007b0c80a408037a3007ebc813608006650090188596082e9bd0003648036080006d292c60804642a524002c83c89c00340804bad0037448024162f2400a2050ce80014078220002a085093500010c801865d4c4001e080011b08005cb013ca1014e08002a50d3b3c8042080065508006a100450100682b3d90004e0800cc700f49c803a029b200060102ea0005a035ae400ec08042c5009664801c080008b02634c803c1a99dc00960885e290000a880205b0a18001e080c499001004804e080006b2046a08036081b4af000164804812c98c00420800265013420805a0e22d40048080017f009f64805208027c1000d6880540891be300003080360800fb3000e1c803001da9c00080832cc0088080100f444c548026a63cd800660810843000ae480060800a850017c0804e5037d4007808630d700004480420805dc70083b082100e8b10012a,
  0x25cef4008a037c0003be07c59c0048080bfe30060b4817a08000a7080041b0285010048c42870006608001510101c480083d29c4002a0800e3500574080600237800040080128f00ba00802408000970d83d880180a150800960943e1500000c80120807bd3001848803808000e908000f10cfc5900100801ca300493880420800943026304801428cae4001e08011ef00334080464918bc009035ebcc0008080f60500028c809c0800c73002524800c0800b9342b4a48148080a7ed0002dc800208005030074e080a208001eb13a1ec814a406fb803ae9e2b1c04b608026b30089808034483198000808015cd006928801c0806d39000210800203580400040f76ec001208ebe0d0000608012080df4b0007448018080c15b00018c8014080037320d10c8040029f64000c13ffec0140081389500035c816008005cb00305480560801b7f0041608006080ba7f009cc4801208016eb000dd0800a08006fd003b048048,
  0x3b82e0003a1d77d40062271c7800700800d2b0153d8800c0c4bf0006e08000c10884d4804284c35001aa96ce740010080007f08002e313b565001e0b98200054080801d00055880b022cec8007c080016f00b8e0801a081c2770000dc801e27e93000481298e0010e15fa84053a943e500082d0839c000c087cdff0000fc80120800115184a708078080119b003a20803609ec08b00000c8054196ee40002080240b00e4e8809026edf8006a0800883004524801408018070012d480160800805014b8080305267a000360800e2776d184801e178548001208061f1000b64805a08011d1000c6080120f099c00661a8e90002408002dd0336488018080038f019e48805c3b7f80001e04780400060800e9b00656880540805aa30013908040081683b000db081223d456c004801f2d4006c349c54009c080875b00c34c801c0800f4701f68c82f0,
  0x9c51ff00001881d40800653012390803208001a30986d4801c11c6ac00240801ff3001494806e08131b30000d0800652664c00122d68e000960739e4001e0b74d8000ccf5c60003c0800f29017408801207424c005e080e2cd0010f8801a0840ee90000ec800a0807a5f00054080420801867002a9c805431c9a4000e213508002ab87bdc004c08042dd000654801808005db00753c80720853f170000a883bc204a00016623b40401f2178d1000e0080083f030af080280805fa10006c0800e04f60400280851961000144804a08043ed000f40801208037f1000b548048080610900560c80520825c6d000858801408000ad26c540803a080016192ab4c805c080033502bd9c80309f5e9c001e165e0800580809a4f0026e8802c0800f4f50e8b080040801253008d78804a080211305fc0c805a01daa0000c065a080112050f94001e0805dd70230b8801408000470f04008090,
  0x1313a80010080040f00b32880bc0d369000300810b79001630810e05da34018404f8b4008c0801145006c4c82be01f3d803d2170bfc006008024cb02c89c80060726c8002a1694e4000a0800df334d9a08032080267b00082c802a0808c170138b8800402fd6000061e06b4004a1226c00004080018501a0288030080006b2cf08880360801a2d00f51c809c1c3a7c002ca395dc003a091010d000018803c0236d00042082f4dd0002348096080177b007d408036080062f03278480f805a1f4008e047808015e08001c901388c80f63f39e0000a080a70f00153c803c0801bf70009e48036080092b1e4cc88008087b18500002880040800b3f010470808c086c49f000058801c08008db842ac080e408005510671888054080dc39000390800e08005c90070348090041efc00b20807f1500ad70830205f8ac00b4080094f49fe9480520b37600050a07e000244,
  0x23a86c006004303c001808004a30800511006255002a0800e3b089d70813e0804d650007f4801016cf2c006e0734c8013c0801f1b0c9d8080d808006b93c77108012080016100a31484b055dc0402163b54a00044089878000a0801979003e1c80201893ac00120801aab009920805e080105107635c8024080d2b300873c8008275324000605330000420800355562b4c801e0800da30175c0801ecd01cc007c080cee7004674802608146990031c080300800943936160806c94526800060802ce1025e74800a0804109015678801808000bf028698805c066f800018080327b001bb08046073a1c0056241328013008010b124efe8832a01f9d4047a080817f003ed0803c045858001208ec07d0000248032041630005a08f8d4900002c801808001bb2dba148048080652f0004dc805839ac14002408000a31c365c8042080010f080025108718100080800455080060d005bd1000c047ff80018,
  0x8001613c5e50800e081832f00019c801008009eb5df30c808a08025cd000900801e0d415400a808000df080016723409d00080800a3d03017c805acd11b0000606aad40042d1f7e0001c05cc2800540800d8b1335c08014080021d080078d00924900701ca50800080802fe7067cb8802a081b70d001354802e0413e803360806da50019bc82d007707c034e259110005608898f700005c8024043184005a0800c5f0303b8802a05c69c007604684800021c8cc4008a080017500efb0800408009f7003d38804a17fb0c001808001eb00805480700481bc0024080b8bd00029480080807cd5002bcc80061100c0004e8158ac0016a818d80014a3abf000b80800565dbdce08006d66254000e0808dcb000748807e0800581081304806008090df00ea4c801c7e31ec001e35a85800de08298f300038480260d2200006a023214000e48235000ae,
  0x800fb301b9b4801808025070006fc80324da9e8004616f68c0084500a3c00020800b3f01ab00801c0800283080958801203f0b40024080015b053b2c80780803eef000c54801808015d701a334828e08035bd05322080982a4510003a08137b9001f14800808038570017d48036080007f03580080720562b402b608011ef104f1080de2dbbec001a08000e9035d40801203728c003c08036b900c674808e08079d50045d88090029358009c080006d08000b50348f1001426d56800a8080cca7004dc8801e02151400340800aab00c15c80181880640038064d5c00be08006a3004a8880080800259216b1880ac0964b00062080061160010c800c4ee65c006608025270051f8806c0800511002cb0807cc83718001e0804c210072fc80180800fbb0065348326080109300986081a803d7d0012e3bebc400a008000b304c374815e2c76f800b80f9e58002c080006d28b5b08010,
  0x80215902626482a0080035f022edc804c0802e19077dfc80380808f1500038c8004435804000e02c680000a080306700252c80060800277118c20802410c8a800122637b4001e0808ed300400880440800af3049250803c0be6b800a2080031d1231fc801008061570009848084080009d02a3b4823cb3775402e6027eb8006860e5d8001004eac8005a09ab8400080823939000cac8048428b7c002e09265800a4080005908001f70b38a101000807603011ee081bc238ed80072192b94001a08006a3069070804c0acff800320806c5f0002bc800c08157a5001c64802808013c326d63c80623b4f9800340802e5b004e00802a08019ed000f5480e6d610e002b2144f64001c09710400200412f4006c0bb582f000004838a08000b3107b28800c080004305aa0080220801d2300822c80120802a6d024fa8808421b6d001dc081e14900039880a808003b9267e48802e,
  0xbd92c0126544918020a02096c001c080051b319f2c80060800c9d03f5a0800208028db01bdb4810c0801d6304649480f60800aab9c1ab880260945640006080e84f0013c0803c17b3b80376080006105d9248102080321d0012d880c8024c280010080076d004f08802a080044502bc14802c0800773012a6c80181889e4000c08012b3015b44800401ca4c008a080006d1bd278800c08002b30e1c0080e00808f1d000c4080520394a401b608c022300003080b0449ed001980938a79000020804c080358100d9c8802a3c79a4000e0234e8009c48e4a000040ae6a8004e0800e6b0610d4802609d5d0006696165405ee0300980030080384b051d5880100809e5f005448801a91afb4009408010870024b48024b6b7ac00380800f430125d4800a080188504dee0802a0727ec009e04ca9000520ea39c001e67eff0001a6797bc0048,
  0x118744005408021b30045d48072023978001e08031ed070de4805408011a10622f48012080006108000ad8020010018aa3770001c032fb80014192dd000283cace000ec0a244800600809c7f003ad880647062c0004e9cf864000609947c500001880720800503701ae480800a1abf5000014800c0c6a46d00000480a60802cb3006b70801e094eb6100000c8024cf686401f20801bc501bd6882300a8b3c70000088150081451500044882141db8c0003e0869fa70000ec81c803719c008408002bd00fd0c801208003fb0458d88028080191b0015a880180800241006f788002422b64002208002ef0075c080020d1704000a058db8004e0800d69001254802a52d11800fe46945402763bae300004080121d01fc388060080b165009e288012161ba40042080022d0d90e08066080146f0166d4802a080091d0651c0800648cf84003c080402500510c802a03e2380152,
  0x804d810041588134089107f000020815a01e2ac032c03442c0258082ea8f00058c804e0814f39000b08800408000a708001371b96010030081580f0023a0802a082ceeb00015c804208001df0102a880380800fef0ebcd8800608058ff0037b4800a5d874800260800641004aa48042080a585000e98802e08073f300b43c802c34361c006a0800167436f2080540802f4b00a06880c8080a1ab003f68814a08018550010fc818608027c506b04880ee7f3e3c000c080655702451c80e40a80d2700000c807e08000f105fd30817408026ef000f78812c0800cf7006630810202a6cc00a208002ab1835588210080002bb94bb8804831b078000801ca78001827c3e80012080e43b0001048030143dc4006608004b1005ca8801608002572796cc801a084726f0000988024084f22f0001a0803608004c101780c8042080016101c8508042080357b0074a480940eea4c0360080164f00429c80961a3fe8003801caa800060803cf7025b748024,
  0x80108500227c803608435a90001a08066432d4c00a8031bd400dc02c364015c0800cb307ed7480620806e7b006c10801008008cb00345080388b6dc0007225daac001008036ad000744802ad71dc8008c056f3000060800b9300447480fc08003d7003d7c803c0404d4021c1332ec001c1d034c04162d362800126eee64001c08020ed00b00480200970dc008a08001e701862880160a59cc0006080018d0b0550806e080c6cb0001b4803c08000ad2d0724800a08e587d00001880740800c83003800805e08020e300806480240800c2f011f4c8018423e7c0006071f4000140aa55800c408010934521308030080be2700a2f0802a167d6c001e0803c2901c02080360ee4dc0026080032b1b8c488076080038b0551f480300805deb024204805c19b5cc001c08010f3004d4c804208011270020e8801e05c84400360de000007e4c79c4001e,
  0x120810000e078404005a080064924f1408018024f50006c100000ba46d98804808035c3052358803a08007cf004c2c803c0800d8d0120fc804a080e22d00236880cc02539000160205bc018e0802063003178805e080c895004dc4801e080008912b73080080292c000183e9b10009001e7700046047ab400180805b3d0098ac82120804bbf016f70800a08002f91fd64c80c69d7f10002a0cf18c002a080422301531881160445dc003c0908e3b00002c824a08032ed0008d0802cc1df080064066870008a0804243000b0480080819be90000ac80780801df500226480c0080003d118a3c805208007eb048258800208047b1017b7c801808069f700082c80161a7f4800121514940042079ad0028808021410022e081880801d9f000d108112082603300014480540800bdd8136548060080043f0091d4809c01f2540026080564b0003808010082eb05000060803c080019107bb28806e,
  0x800581054e048044080246b000674802834d4e40012080ae13001ef08008b75180000a08c2da9000024805041f3bc001008002cf00809480860800fd90015a08066080fabd0016e48018080062b01f244801e0264b8003a03a0a40026103bc8001c0801073128190801e555e1c000e2204380060373c48040c08b2c004040800493040958800a17298c000608053e90019f8801a080129704481c8042023d20003420e81801380d5fa800440814da3000100802a082d2a1000b1480240f36c40058080206911d51c801e0802773026c58806e0802f4103784c801808092e7007aec8016100003511dcc0808a08032d100ecac8030082b43b00012c803208636b30000c8803637fbec001208010f1071308807603be5c007a0802615004a0880340806f83003bd0802c0b19c801cc0802c5700072081ce4dfdb403500802353001fac800c0801a7d00f17c80520801b23003df8800c,
  0x1a410001003dc500026080078d268c9c8030019e4c001e080052f083608807c08003a90450f080187e2a60005a080214903afa4801467a8dc000494da2400021edb080072289714000abe5a80002c6983c8000a1482cc001a09c6a0001825cdb000160800b890ac34480a808010852e4994802a08002f501b66080540800e5d001ed8802a080458f002f94804a080c4cf00701080364139a4009a080173300b2b081160838bdb0002bc81a20807e41009fc08188080f067000730800c0a05f61000008800609bfbc0052a6aa18001215aecc002a08001f790a47084fa080045d0070848042080831b008228801c08382db00054080060244ec000e0bba98007ea20a3400180805dd3003724800406180c000c0802fed04fe6c80b002fc7400a00f6a2c015c42324c001a1945c0008827957001ac0805539001ef880a6,
  0x86cfbf000070801c03547800380802a89000818800c080ecc30005f08076035e8c01fa080166d00779080400800fd12c7f308014082736b000068803608043270017ec809601ea7000ca09c2b8900000c8036019cb00122474094011a0800175247048822e0337b401300836a0d000084810e02e9800030080047f08006f1005461003c07fa5800680875faf0000e8804e797b340238080059f00d9448122080013767f8688012085264f0002248052080004308001cf1424410062069e44000c08010fd29497480121cef40004808018d70d115080280802bcd00a320800c0813e0100019880980d48e8001c0806c970002a080022b4554004204af38001e080020b024acc80460800dc97e81f080840802029001d5880a2080de7700024c8036042dc8000e081930f0002cc803a0cb3b801400809ba100b1f8830408016150cdbc080b4358bd804f808012311da91880084195a8000c0802fcf06a8408018,
  0x8c98f8002c080189d004c6080240c0b48005a7a876c0028cc77ac00ae093eb39000018801208009590040a48134080038b57a15c80640815c31001cd48108039b040180082a2ad0002648488081331f0026cc809a0ff8d001e204f60c000608000490f4600803c08000ef7da0c88040080f8f90001f8806804fa480066041bcc00186d033c001808ac80100009480040800d79027dd4800609e298001a08032ed0006d480647136c4000608008bd118b9081ec10f038000808003e500cc88800408012b5003600805004cba000420533cc001c0801bc515dcec805c0800c5b025abc8076080028721c300800608571270001bc801e9bf9b80078080003b080033b03ddb9017a8d948c03fc080ada10001ec8014b3f02c0048080a897001664807c022224000c08000e3813b34804a0800025080025706f08100280804e850073b0802c0d9ee8000a0226ec0014080907300d27c80f6,
  0x80010f03587480086be66400660800eed00ac908012080599900127c800a080009d22354880500800683003cb8815c080006b08000e33c2e4100480875bc30000b0802e0a165f500000c8054a88754004208399af0006a8801a0804e79009dc4809404e8ac02c408001af0f756c80300813d2f00027c800c0800a21007ddc806804744400780a2fec00046fcf54000295998000664aa124002a2444e0058008001333b17e080625d87d4000408201770000cc80ec0800b5703113c80160800397006390800808005e701798080520872af3000024800c08096c100786c80140801f1b00077c806016a7ec003604af5000ba07295c01d408028210006648010080c27b003774803008003137e20c4800c22a3c4000e08247270003e0800a01d58c001e080014b00e9d0805017d5f0000c080335f01ffb88082080e44002608101f5000ba88082114624000202c2400028025530003c,
  0x8003010973ec8212023aa000160800065047a3c800808ae33d00008c80762625480006,
]

theorem S0 : RSFrame.seg 52065025000000 52065025997254 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100104114414554550155505555144515145514415554555555515555555545515555155514555555555145555145555555515554155555555555545154555555115555555555555155155155555555555555555555115555555554555554555555555555555555555155555555555555555155555555555555555555555555155555555555555555555155555555555555555555555555555555555554554555555555555555555545555554555555555515555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555554555515555555555555555555515555555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065024991808 0x0 D0 7601 = true := by decide +kernel

theorem F : RSFrame.finOK 52065025000000 52065026000000 52065025997254 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100104114414554550155505555144515145514415554555555515555555545515555155514555555555145555145555555515554155555555555545154555555115555555555555155155155555555555555555555115555555554555554555555555555555555555155555555555555555155555555555555555555555555155555555555555555555155555555555555555555555555555555555554554555555555555555555545555554555555555515555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555554555515555555555555555555515555555555555555555555555555555555155555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065025 * 1000000 ≤ n → n < 52065026 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065025000000 52065024991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065025 <= b) (hhi : b < 52065026) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065025 52065026 RSData.cov b hb hlo hhi
