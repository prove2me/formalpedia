-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065447
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:09:47.745661+00:00
-- url     : https://prove2.me/submissions/03a78afc-efa4-4cfb-ae76-0e07aaec965a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065447. Every even n in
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
  0x8f93c022e5f9e70007008002ab035190805608000b5080035903269d001608000650dad18803008013432df28880140802a4f01d6308010577b30001e0801f6702739c8044608f140028080110b002f64803c080028700711c8038051a3c00102a3aa40008062fec000c080067f3869748088d4a7740012081684d000948800e08020ed005ef480060810651000130804226ecdc04e60837ffd00004081cc7147f80054080e917000180800c08004e105ce9880ba0800449046d348018080336700114c802c1581bc004018a0140092080986b000718800c2bd630002a0415e40048080665b012cf4800a0800f5b011ad8803008006d902eff880666338ac00120800955005c88803c2d35d00008080118103b920800c0807b4f00ecf8801e0818c490007dc803002e32400be176010003c56a6a800180805455023088802c08061c700031080340800fb5001428803238291c1636,
  0x818b27000954800c08a63c003601f6b0000c0a95d8000c080008903432080a82a8190041408032b301b79882a6075d44005ccd6c540030081715f00097c802a0514300042102bec000a0800a7b0b3e98802c080609d0044808042080254f061954801805926c00c40eb4c40018080336b000714801808003ad08008ad0048b50024034c2c00c60318900008080013d83ea00809401fb48007e2111f4008c080cd4900016c806008005038e876c80220800ab503d8c0801a080076d019f64805e08085a900def080860c80bc004208060ad0022c08042a489cc005208045610184c880803b7068002808002c50074b88020093eb6900003880603500f80024021680006c08008e100d4c880b208029c3004164806808001bb0800257073d8d00601fba1c00d00803b53010e0c802c0800607005e3c801c03c744015e01c4a800b80932f6100001881041ef8f001f2,
  0x802ba300a7e080482575d00018322de0002208754570000e480420800c0b00298880180a8d380044342e200004997f98007e08774400b408019cf01df4c802c0800d130099748030084d7d700010c807603fb1000900800a31002970808a0842b830002f4801227c6a8001802d3d8004208001df08001eb05cf1d009024a41c002c0801f1b007aa4807808049ab00520481740801edd00cb5c8474080007f08000e30a9aed02fa0810a410003f8800a020fc40006080035925fab8801a1042f400103236c4003e09ea2b900000880060816a2d00010c801e5b59e00028020d9000780802b8d00b76080720ffef4006608030df0053d080360800c7707a3f480500800577006e848006a3d9d8007e03fc14007010000172c13548008084e463000064808208021c10502f8801e080526d0048e4804808014a10071f480f60808cad003c30800c08012790b2ea8807201bb64001e15b8680012,
  0x4fe8c002835a1440038080064100343480e408005a708006f7002f5d009c15f32c002802210400720814b850005708062080183b000ab4804e45dc30044e4d6214022a0802513001b2080640806e1700283880560e162c002208d9e6b00001880300646980020062648002804d568000608811b500003c819a0809f7d0088b88048aa9ab800348ec8c00038080017509d0d0803a29a474000c0322bc00020962c0001e0801741001ad48058246684004e4ce828003c0805381004d40801808122e7002b5080e48718d8002608003710068e48066081d4af000190803408016f7000f1880020841ccf0000ac801c080021d0160d48026080e77f000140803c03edc801a20801da70193ec820c08011054fd9e485d00e0e84004e0802a5f00b11080100800851292bf08024080003d0800097501f19002a4d97b4004808010b102894480080819edf0000f4804c08002ab044d9c800e,
  0x9f34b8005463658003be08000a308000e5095c9500c6029fb8008c080009d08003b304a9210016081fadd00042c8014ac717c00a226eda801f2084afe300007c80300201d4019008009590d33ec80260831d8d000098802e080092f005b5c80063ec970003008002d734c7108014a85488004c02caf0003c7ad28800180813cb5000408806608000b308002870474b500b60802969000b50805a081d9f5000ff480100af1dc000e08048550021408070080002b08000fb129721005a0554dc02186393f403ac081d45300030c81020805cd70013e0800c08004c100b388800201d14c002a08006fb002c90800639cc040064054a740030095b7400480800ae700f03c80121bb23800140800463022360802e0800d5573c764803208007cf00eb60801c0800925005dd8801408000d3017800800a0802b6901dcdc804808356d700084c8126080005308000b50e02b10086091694010c080013300d05c803c08000430800119051b1d0008,
  0x8013ed000c18803e08024a1000814802445aa7400ee0801ecb011208800cad421000800846f670001d080060a264c0076095932b000018800808023350096288012086a9ed0000bc80a268ca40018408076b7000228808c080038f974f2080780817a5900077080040807d45001008801e080006d030c24803001e12c000c123864004808005ab003c548024721e24000e08b9d4100008080180807c07009250807001ac7000200800443064b70808206b94c00f80800c6d08f354804004fa1c009c0800d4f45e37c85a201d2c000240e56b800d6080183500858c803c40638c000602fc2800020801ddb01b6ac80f003382400120800977057f40803403d518002a08001c908002390434950050d7921c001008001e7029d84801408195bb0000a4802808024d9001884800e080008b252ef080b24129a4003602f520002c059318006408000e504dc4081100801a210451a0803c,
  0x804ac500053880120800209021e9c80300803c650593bc801c080051100defc8036080016f09e88081860801b4f0149dc82961b7918008a08e777900002c80de08002e70f3418808a0800e5715ed74802a080006b036ef08012080138700128c801c080065b28968c80625c9410001e08009f501018c8016080008b04936880362e812c001e05fa60000621762c00780800e3b0177b481da08007270026d0818c080079d0a68d8800e37c61c004e08004932f68a080c408653b1000048801408015971c10f080822a0414002a08024dd001c988012080118d0092c48002080035b05929080d0149a3000560802bf90007f4806ab0d33003c04d5710008408033a3036b588060080b2c7001368800e329ffc002a650498001cd24b600002026e7c0006080024bd29970803c8f6b28001c03afe000320200d4020a0e06c802f8023988003e01b6f4000602b4500004,
  0x8ca925000050803c081f10900011880723266740028080138b025c1480c602dc48010408059e900029080e208b149300009c8024080038b09a8cc80140801aff00ca248090d278040042080049d2efda880e408024af000a90800c080006139a6d8809a0801d1b0016a4803632f14800620800511009de485ee0800239012388800c2c9980002812e490001e041a3c001e03a188005a080018d08001bb0f3c3d0162080056508005db0044410014080a5dd00315880580862f8002001b4d8003a0d9be400426a2bd000b002cf9000d6074d0c0018082a48700020480082c252c001808070e5000b7480460870d800620413240088683d24010e080164f05bbd880e008f271d000068801c0800fbb01fa4080902c8320002660680c00122083700004020ce8008a081a3bd0021e482ba0332200058080319100c81080b4036e88002c08005cb83e6308084,
  0x800cb3004c7480bc1e97540052080363b0230b8805c0801741001510830008043c70029f0801c08052930025f88018080251900a7b8803c023bb0000e0800d2d05b1cc80100801d7b04fc8c801a080015b080020b0213410084080d4f50003688012157ebc054408011450020c4804208004810113b8800808026690083088082080116900249c8002112690005e081313b000504800e03a5f800460d39bc000208057130008a8801e0801b052110f4802e080121f00267080901138b0015c080036d0067c8827e4b42a4001c08008bd01ddb4806802a7cc003a05b0e0000c07fc08002408003d7472740800c08053fb00c468800e0804bad0017b4805a080026b031618800408005034fa310802008009ad00eab080ae0ec104007e080582b02d66881a808009493cc078816208134d700014482220a1b20000608090c10010a48020055ebc00845cd304003c01e3f4015a080151102d96080a808079a30003308020,
  0x802d6109e9748046077220008c08297730000f880841515800072080013908002e704b56d00b4162e9c009c080e875003dcc8138081d1430001fc838e0800ed52f57d0823008063c1001370805208002bd039dbc80a4260fa4000c01b29c0064474ce400120801fe70082208020080092f031420802a01b7b40024080babf0020b4800a32a1b0007205874c00840a03a7f00000c80322ad2a00094081f7e9001788800605040c002a12f31800141ce8f000163c8b2c008a0808341000ff081020800a21014a8481fa4afd68003a088b13f00002482ae8bcca8001804edd80060092396500003880f00800241020d0880de0802231085f348208361a6400720800517b64d98808c0800bb90b5c90804c4f40e80018080010701954880ba08025cf004efc800804d8ac000619635800120802e0100fe14801008037f7076e84802431946400860801a03024a60805e,
  0x8120df0000f08084080202d000ee88438080132d0e5ba881fa08018d90e7f1c803c7946bc02bc0801741000c5480200802f830211c480a0080026b03251480b4080136d15174c802008075eb001184801608000c701bfc0800808000c508000df01b9b1004e081cd41001acc8004a51aac0032080037176f56880060803f91000e24800c20bce40016080198102c3e880560800125080017f00eead003c0b1ae4002808032ad02880c804a0564d000180fcb6000ea0875ba500002c8046030b4002dc08009eb015b28800e590cec004608000c508001b1220da101804007a00354080031d080033b0134b90014080119b007ab080dc312498003808017f3001ce8800a08006fbb895fc8012080b0cb00a0b0800c08099c7000ac880323a5034001c104994002c197c540030080455302f7ec800c04a534008a23f9d80028080000d15fb5880720800fd32b4c04805608001330a629880480800cb90020c88046094d84700000c801a01a698001e,
  0x8008ad001d70805473e9d8000c0800445007890800604520400080c4a74001608010f10013388008312008005a080246b00167c8034080010f4c1db48012080095f40c99881100804cf3000b1880ea057f7c025808018b90432948064027e0400080816b950000c4806c080b17f0001cc823402cc8402f4080114700215c801e080024b5c10e8803c2e0cc0001cd3f4880032080078b028f0c8046080006511b608801805f958008408000b501d220805408007c35eefd8802408319af00027080060800dd504f2cc80204028fc000a080563f0135f0821005feb000660800a9f0196448078082260d001434804e080017f02e5188026083332b000134800608030cb0079c08022080615500332480320a1e9ad0000088024080232f010b50805a1970d40018a3cd3c00460354600086080e4550006ec801206ac70000a08000c11fdc04801e139f20002c063e68001c0800025080004f1079110030,
  0x4a63380022080624b0073a48018080034700f90c806c080061f18630c801283a31800200809e95005d9880160a635c00240869dff000024804201eea001580800823004550802408022f7004418824a08058f9012714815e0829fff00048880ac08005991acb808062918d7c020a080349d0009c880ee22842c002008030950905e4804c08004bd01d07c803604fc980042076b84009202db200118080131913eff08014080b633000cc880ee0806a07003d8c803008038570086c4801408000a303d9b4801604d68800300659280062100003519432c80640314dc000226b67800041ab5000080080a24700040080ac0c87480170377e48002808079ff00325880060990b8f00000c80548bf20c00260800ce507bef8849c0800be10b16c082be13e1bc006e080128f01a7288006c9952c00040814263000e1c801a0800a4903eae0806a08047e10003e480620ca478004c,
  0x2259c001805b3440050082347f0012dc80dc07107c007e149010002008002ef106b50804c0800a9f004bd880f608117ad000324801a0804b5901e2a8804608011f5042b9480360800b511900808008095688d0000108046155c7c00200318a400300214f4002e08000712a86e8806801cdd8004e080450501fbbc803c0805aef018704800a082c76b0002d0804a8c993c000a04e01800e0084c02d000148817e0a8ad4004a06dd4800a81db13802043fcee002220800cb511c6748012061678000a17d65400080835e09000334808e0368e8000c080047f00bca0807208007c9014de480c20801bc50b23e88064082f3bd000090809c0800f470057488066080009d055e248018080092b0136bc80260802e3f0007108082080158f2753348020068a7c00dc08015f70a6ca48038028924005208000c108001eb0308a1008aa80bc400aab02e5800720800f5300269c8186,
  0x26ed3000220800119c7ece4800c4cc41c000e13188800e2080375d00e1b4808a080009d1f88a0800e080aeb90005e4801c7a655c001808000a71191cc800835f504000a0800233a05cd880020289fc0054577dfc00100800a3100258c8242064298001e38053c0024080417b000c148006567668003c5ea0e0001c08007db0028388044080029300a1e080d241d3f402da0848469000168819401eca0000408001b1009a0880de2d4f74004e0800107080074b01ad01004a082a0250000c480060979f8100002081ce0808f5900779c800a0800101179670800cce97d800380420c8003c760bd000482e5860005203bf0400d20b6868001e0aa37c00ba02db58003c0816bcd000e70801a6077d40024081bacd001dec8036080107330a168809a0d716c010808005d500d26c806c0800a7b00326480c8141d9c046003f71400b4,
  0x8002870ba168802a08113390008dc80420824d5500078080200800175028240802e76ece4000208002230082a080400807a930002a0802c0c1fa800160a7b5c002601ef7000068a6c44004c08005cf0195b480a830f23400420a111801ca0208cc013808000b308001fd203c3d000407626c03480823b79000b34809c0460bc008a080dd150001b08032081012f0039ec803a08000890444a8802c0b3800009a080006b0293f4803c080038f03fce4802a08004c115360080e60e91c40076088bf9d0000d880240801d4b129900802c021c880010388ff8003603ff6c002a080006b080026505728900540810799001260802608010e72a95b4802a08032c9000680800a5f43b400420801307000ca8824208005b30030a480ac08f185f00003c802c08117ef00417480060d0a9800220800985026e2c806208008290022a08030080005907544084720802b7b091a1c81b2021de800160800be1036534806e,
  0x470bb40042a1c0b0004c08002a508004d500bfe9001e5b10f4001246b6180062080281302461c8186080775d00c23883967acd4c002424e4ac003ad45320001a058dbc000a993df80054080009708001f307dc110048bd396000a44a82980064080217d00c390802a0800295015d74803e08006fd041600801c0802ddf007d28800c080036d09be508030082ac250000f0803c08030bf00a0c880f80800a8104bc2880960d04b40066080151f00163080220839ce30000e4808a0815bdb0011b880500800d810ade1880e40b6cb0041808013931d8b0080200805083030d4080040800f43013c98801a01d86c0070080486b0037d4801408000c7080077901c67d000608013430021d08016362b44003e080a60d0001e8801008016d9007ed880140800cb9003880809a0801f9701c824800608003fd05094080421382f4002408000b31af78480967210c800784400e8029c0801e9509a760816c0800acf001bd88078,
  0x27358005408006c5009280805a01b7e403820819f6d0000a882b408007270ae620814e08000e3080015b04265500de17e968002007661800420801a23000aac801034188c00b40800dc906d9ec801869a0d4000c0da7b400084dbc84007202ba800046080042d008f4c80320805e2d001030808a0805e07003cdc803c080562f00e07480a208035990013c0801e12895c011e08001cf080046900d6c9003e01bfbc00dc06318c0176080eeab000cb88210080d8d7000e1881ec08001b70d85f0801c08011631be89880260800935013934802208002c50a60f8803c0801517004b9080380812ee7000280800c8b6aa80034080010f0c0f0080ae0800bdd01f4ac80244b45cc00380800a610055dc80ca080121f033858804e0808587001f2c806c080027701a154802a0a3890004a0800ac1005bfc80461efb70006c0651180042ca3c7400360805383003af8804803b8c800180800191080060d00cd39022a,
  0x29fd70001c080db23000618804a04279c002211e56000480800a6709687081bc176b0801580a1526f000008847e0800fa1001fbc80060800833113160805a06644400260ff560003002864000180264700064023ad80006080395b00128480300801645001a1c80b60800a6f28d93080120a4b24004c025d04000e0267b8000c057f800016080093500be74802413a54400f2067fe8012a09b4cc000e4cdf08001608000350709bc802608013190478c082f808000d33e0d3080ba87fef40446080206301acf0802e0df86c0038039b44002e080052f0209b8812c3c89d0007a0802c35014504801203617800700801087002b38800c08003010087c080060804a0301eec4808c04a36c003402883c002628949800180814b790011d88028099c18005008080bd000368805a26d664009a08002d7080062b006421005c,
  0x800c73367220807803e350000c01f078000c08a7f83000040801888ecb0000c03d38801ec09ac299000020800a0eb0ec0012520968006208016d300bbb48034269094001e70e900000e1edff400720800607061a008040322980009c080132705923881f408021970030e0804003d7a00012ae28ec003e0c2840003a081bcf50000b4807227d7b801d47668c0022e0805beb013434801e192cd80014cdb68000300800529006620804802a6700012080013d080036d0192f5002e08024f700351080600800f25025e908032b34c1400121972a800b40800425080069d004361009c1dfd38002e0303cc01802340e402cc0c646c005a55208000280818f950008708002042ecc000a09c347700001880020e1ee400cc08004690089548052134fe801b2084ad1f0000348046132a38005a0e3f340062,
  0x737e0c0006b433d0002a166624002891d8a4000e2385b0001c080127d001278804e08115a90047f4800e085640000a5dbd3c0006080007f08000c7668fa10032080069db757148036087bb000460829a9100077482e80801f0d00081c86a44ba4a40004080384700080480023932e00010080007123c5808020cee940001e270b2c001e2f4188001c080045d121fb0801408001613953c88018080432700e908801ed13b1c004e08006d307402080ac082b5130003788024080041b2996408014a7a1e8007c080586f018c60801e4b6b0400386785a400de0e4da8005a080194500230c8076a33158016a08a7d2b00004c8064080243d01260c826a0802e25062a4881ca0801d690010b4820e9f7f08000608002e708109c80bc047654000a0477600006032de400fe0806607002308800408007371a8a708078080023306f7e0806e09ba040012,
  0x8008e9c46320801a081d1770005fc8690032ca4002808000b30a820480083ba1f40016058f800026080064106228480460803b9f0680e8800c08b4d000360814521000c0c80020825cfd0000a0802808001bb014730802a080220f0083348012080392f0009d8801408000e5017930808a0806901009ddc801e95d0a0000a08024b508b3ec80f025050c01082ece3c002a089aba7000018801a08021fb0048bc800c0800a1f00862c800c439c5400061800017131ca8803c2350a000963a04bc00120dd57000ba119024001e0816f1b00022080100800017158880800e0802fdd0106648058d2257401520dd27000220800b6f0c7c1480720594a8033802516802880807ebb0005c8805e0813f2b0003e480da06f86800460432540020484d44001808cbdc0006a1aad000782fc900004c08057a9012e58803008071d10022688042080704f004c748044,
  0x805fe30027908126080483d03ceac803208010510418008240080074f76298083300800cf7003d60809c08003cb02b1d8810812839800040457b0004802634000500979a0001e08004190a904c803c080c38300097480162a81c000060801fd3000e6480380878481000034800a08011c5149d9080120854919000204804208005573821e8802a035034008c520e04005e08010b106102080ce08255a100105480040800ad9001584804e0801c8d0037e080ce091f0c049c080d8cd000864817c12c78400520197d0003208009e31439bc801c4ee55c00560716f80090d0acf8005e060534001e080003b0800373088a7100502fe6f00058033900002608002bd0468bc802231fcb0002a080abc5007704801a08fec2100002880580800ae7002b0880203f1a380016080017502190c804808001019fe22c80141fdd0400d006038400da236cc001980924f070000108118,
  0x1c5ec4004a08006530028108058080017b0493e08014c7ffd80004080078d228db0809608032290029c4800e023fd8007e0f62e400783057c4001e2c3240012c083835f000218824010d4e800300805e75000808827c08a77000f63c5bcc0064080094903e7248002080043f1c78588046080023b20121c8066080013dca098081a008014450be64081bc03003800047125c000600802c7701f800801808000df97bcf0801e14276400543d517400120802a830b3ad880620800eef1606cc80105cfe44001a1962700036695df4002e9198a80078d822c8001e1a7ffc0018157ac4007e08003351bff30803c0800e1d0244c8808ad4dfe4001a0800a7b005110802e08072e301953c802a7f6260003008006d907bfc0800e127a2c008808018f521d734801208001a50122d080540801ca501f818802a043d340134057ff4002e,
  0x8039e501717c8046056688001208008bd8c9f7c80ce1a81480052080049d003804805c89b0e400780888ac018c080aa3500676c833007c6f402520800071080009d023cc10022080020900edb4800208016db126658800408009592f1150800c2c1078000206892c006a08097d300c90080022ae914007c12f6fc004a080d94500011080042535a800060afcd40078080b8b700498c802008002e30053d4803a08000fb0800751015eb9002a0339b400661692d8000c0809b27004980804a09f94401c60800151010aa08014a464b8006c080408701586080d00826df70000c080780816a1b000330805a08036e3004104802c0a79ec007861f18c005a08d602500002080b41e21b801c0080013d1107d8802c9ac7e001b60452e400fa080722f005e8080a8066f30001e080127900594c802a08062db0035a080480803f5f025590801805676000060801091032c648018,
  0x816e71002c108008080040700b42082680bde100072080074f003eac80180811e93003c848066080006508001c90410d100300800ffb01a790852e06810c00a2063150006c33f8e8000c080553d013ec080021cb7fc00c0080215b014f5480960630d0001c0603480008a06888000404e3c0007401c5e8001e0805245001b9480667fa45000300bd970003009075e50000108060080050b0379d0802808000c7080013703db01004a0662440006080e6ab001ee080a0212b200036080844100915c80d408003130413d4807808005a7030afc81bc43749402bc08008bf4224b4806e04013000640807c070021d8800e0812121001d8c802806170400060230100042080114700855c80324f6bb801ec48fdd0019008013df003ff0805a1f581c003c080ac09007b9c803e0800ae5001598806008017230fcc38805e075c3c004208267c7000078801e0806f9d0008ac802c,
  0x2d22c002808004b10620c4803c0c82ec003008008cb06c15c802002053c003c02f2040118098f42b00002480ce0800517bac548802208010af07e36c8158080b5df0032a4800a08000bf071a9080380800617002e00806c0801d09001468806a080003b080048107e8dd005008032e9000e3c804803c1cc034608148af000948807e080074b68ecec80f00c71ac007e0e13c000843a7dd80006080020908003f500bfad003e08013bb13957080dc080038f01fab8800e080ba5500093480be0316e001b80802861003af08022104cdc002a0801bef05f988800202aac4002a03dd800012081ce050003f480940800eb1076674826008001af00e8b4828e1688c80042081e413000be480040268440012080067f15727880500b12d800362c96e4002208001cf08004d500a5490020081468d00011880c6d9d57c000408023ef0369e4802608008f5050938803465d93000080803cdd0107c080160509dc0012,
  0x1c5fe40056083a64b000250801859a0e0006a026d3c009c0205bc000208b4e5700007080420203d402e0083be3300006c825208000ef0716e882ea1c246c003a02bda0003c3a9c68003c4549b0005a080a5cb0067bc8012080aa570026e88020048de8002a08001f3008bf4801208006d9cc18e0805209998950000248038080fef30005148084080d37b007484801cb4567c002608012cd39e840802e0804bb300075c8060127e24005c029ffc002a05f0d80030987908004205c974001e0336b8002a08839e900008c808a08000a3098950800408031190049088410174278006c08009490340d08012083fbc00220802e01054048800608b02df0000848018080018da51044814c349c7c00580254dc03aa0802309003f70800a08009f50b859c808c0811435000154801608012b5002f8880c0080013908b938802662380c003c0a219c0048,
  0x165b28007e0801de107f0bc801208005fb38668880b00821a31000e1880100800377c11808802c080006502b580856808077f30003f08066509f4c0002081d7910012e0804c082a7c100028880021125c4006c08000fb080021d0341b501ae08011ab071cd0816a44113c004e072160003650bb5c01660800259352ed88032087c2a70000648048080118d0065d4800a2408a00006080e85100354c80180800397020a3c800c08006a12af1a4803c2dbc7c00300805071021d4480120809d5b000e108002126f5c008e08001af01b5108014078b78002e080064726532c804e02601001bc058e18036e081db21000244819e361c40006408397090003a8806208008f5014e84806c0562fc000a080c953000168805a5e2234007208268ab0008d0800805fc20006c08079690005c880120807d630104a480420801c190d56a08010080266f00078080a80cce100002080490300071c800a10ff68004e,
  0x8222c100098480420800425075ea080064d21640032080061f057df0805e1dd1140342080220f02091080380802b8d0016c080181371b0001808058d30177e080280abb700026080a931001acc802a08001a308001cf0090d10052080c0bb000204800e087530d00013080701945b0000c20a6d8001e46803c008a08072cd00052882e804f4b80008204b78001c080143b007e9081b80800049041aa080788f6e7000280800097037aa0800e03f97400f0902d04004235b7e0006404ae9800ea51f894023431b15c013a0818431001718800a0800e57002e8c805a136fe0000c41f598000e173ca4009611b2800006027e8c00d6051ee8005615c73400f0080017fb7cd4c80300678bc005a3cd6480046084b29300009c803008053b9000564805a080002b08000ad083b09003608722f3000054804a0808d5f01229880400800bf50052688048,
  0x8015d724ffcc804ad0cc4000043a4358000208016af0239748030080025f70d81c80240803ab7000ff4807c08e74e700006c800e0800595384a58802a087663f000034801c12614400c808090c10061048156090cb001f208021e904897481480330cc00c20acffd5000008804c08002a508004e1014461000e85db5400461956d8004e48e2ec0008080725500e434801c074b740302080085f0b2f30800c080185500d2288082083bfb10001a4808408002bd022dc4805c271e7c0180080095f0259b4802265e830001e080560f0060248012097d10007a08bc9c000a419658003208028bd006efc805a080010700fdd0805804d1c0007a086087100013c801e080058f02f9508094080250701eca8803602ef8c00360e8dd00090062a90008a080033d01809c80d408006f1a4185480244b130c046c929dfc004449ffe40084080032b0afe7480accdc7940024,
  0x800f5b4793f0801208011ef08f0fc8040080dbad00246c80ae08006fd2a2bb081220804135000a0c823e019cb0010a01a6a4002a13a5d8000a08017d5005154800c045ef400b60810c870002b0823402fc180204080015d08002390d0d81002402bfe800040842c190002708012083c7b10000548096022e60003c08001c10501a880609157c8000c01ae5000500801093002cb0801608de4c003c080004707d88c806008000e503264c8002080004903897880460801795003174802c02b36c005a08001cd08002a504da7101980800167255f4080120835ee1000244803a08072170002b8802a080002f08000491e62ad001208000fb1118d0803e080113913e05c80340803df30188dc804485933c040608885a1000078803008002a1080035b024dc900200800f31013588800a259af4000802855c0016110b980084082a6a10009c0802a080015b01553480aa4b0a1800fad190dc00a8085423500020482a84eca6c0058,
  0x8011a519a8c4800a1c8ff0003808001d301cfc08066082a41900011c80dc1f752c00961700100678080001d080002f0d6c2100b6080949f003854800a081afe90010e0800e01c9fc002208067bd0009c0801808009ad0998708012861fb4004808b501900006c805c08001910800347025935003601f0d8002a08b7f5b0000148048083313d00092c8046081d69900058880440805567003ac080040743280044080025f18ec308250223a10000e0800af30093a480242f2ce4000415c6840014082f17900009480d636bb5002f0045590015c02e53801ea06015c00480800bb9010fbc80ce113d9800182556380022c0030c00420804fff027b408018089c7000560804879000b848076080028300d42880420800c6101df64802c080d03d0002d4803c13963c004e0800779d40be880460e7a2c004a52c8380046080152b2701a4809c08035d505105480306717b4004a,
  0x800cc700cc6080b445ad5800b6dbe8fc011a08006c5011668c36a025644005c080ad5d0005b4800caddb24000a6182a0002a05e584002408022db00201c8012085416d00006080141bb94800dc08000613d57808020d8f2c000280800493275970805a08005e7ae036c80440fd6540034867fcc0066080038b0ef580800c0816ed90003d880cc0808b0700d530802008005c903e7b081b0080170928769080fc08109f70035a8801c081c5dd00030086a4080074f00b31880300815e35000208800408005ad03afb08014199f2800181183d8000a27adf4001e2f863800020ca5bc00820803d3f046320803c118cf800a2080040701389c801e055bd8008a0dc80c00780800cb915066c801e01c188000c0873855000030805c1bbcf800040801d9f0187b0801808001af284b2080da08016e1000c948022029d180012080010700d70481fa08030df0057508006,
  0xfca18002ac6d414005206369000f608004bd02241c81b20eb9c0000a080100f147bc4801a030f38002a0c4ff4003601b9c800060801ee300e20480de348070010c0805b01007c3880c20801307023e54807e2509b8005e0861e9d0001748024066c24000277d410000608004430df5048016080fe7b000ca88014080006d02c0b0807803ca00004e080067f015bb48096076bb8002e08004ffc7d304849a08003b302e9d881f608001c1008a2480a80801115002d9c803e5efa30004c080017b7fe1f880660812409003e4c80480804bb5003c9c80540800dd3763e6c8036080050352bbb8803209970c00460910999000018802030a378003065d0680052081fdd50003b48018080003b0800065062e8d001406d36400c4080015d052f8c803008008c315cd748092080f2ed003c70802a08f5fbd0000648018a80b0c0012080d28b007978804e7a838401020812d730017088214,
  0x80c9110021d080b40ac25970000088004110820003008004bd02d00080540801c8d00559880305514180156080031d3655d482f4080d84d00030c82a652ebe800020800359bca124801608001eb080021d00e3e90032080b39b002fcc801e080028700e698801284182c0040035ab4000e0800049047228801e08073e7001e74801824f184002865127c00620cb4f8000408000590b520080680800e2109fd70810edabb3401ec0801af300f94c800c020df401ce14c098004c0822af30000f080aa19e614014e08002951e810080500800b7b01c0a080240800455cb063880340841b210001b0800c0800ad90026b880d20814cd100231c80682934dc001608008592228888054080059f25e21080ae081a465000c9c807a08001bb24680080280802683015bd08134080006128fa98800425adc000260848dab00008c802803cd5c00360801fe1032b38838a0808b5d0085d48156169278002008002230071688018,
  0x8022b700c09080060ef754004e08006b908006df002b390014081c303000680802e6b50ec0006024f1800146e2d50001e542194000a630f6000181122f000140800bb9036838801e0325c40022295b78019a095d4c02ca08021d7008e00821c4dbc8801b00721b800b4027d00000401ada8007a08023b101ab1c805208001bb63fea080060ae1ec002a0809c65000f008026080531500119c80a6080e84f00277880740806965004d8080ac143568005a0801d95000e64805a0804d51000e40800c080017500cb28806cbd9e70001e08000ef00fef480123a04d0001e08009eb0121ec80620800e2f735e90800a083066b000954802a0800071080007f046669001e080f11b0005648030025674010e0800cb9004d70806e02f2e40006960688000a022794000e86e6480022081076900018c802a080658f0007208018080010f0181b08020082af00030,
  0x800755003c84801e080009d08001330ee5790044083a3510000a080720800e5906898c80040813f0700020480020800c0703ab10803408014cb027f188062080089f010d248072473960011e01da9c01ee080223904b3c8801008000c70405d880120801e1700f414800e080f25f0001788012080163d0206d4804008202c30000cc8006081234d000168801e4f3cec005c966434005210d5200024b554c800140809aeb000730801e15c55c002a0801d1b001a208148060bd00044981158004808001cd636c0882bc08000710e4c0081e217886400060396d00010da7090001a33d02400580802ee700063c807a993248008e080346d024ffc801a028688005edc20cc00420801337002fb880420802a89015f0c802c08010b100190c81da08024d900254880481b4b88005408008512953a0800aa59fcc001808004931b1be4838c09f8c37000014804608002a50be488803608019310058bc801e,
  0x4850b0000607cf2400a034551c00b6252b98003a08093f70017ac801e4b6b58000c080164f0160b080026114dc004025a16c003e0805f3b025f30800408890a1000108803c0800241426390806e39357401fe614348006c08000a7037e4081aa0800241010574801605d840001817eb300024080136900142881b80803497004d08816203b2dc024a08003a911aa80804e0801b05003bdc802408e974000632cdf000140800a1f077c68801e08006d306b6d480b2091f08002008018e500c5f881020800c9500176c80cc0889c9300001c80580800bcb0ae90c800c01e5c400421592a0001408002cfcff358800601b64c0022031fc80290080475d00be1880540975200034083bea90000788018087eb8001a3e6bc4000c08028810064e480781fb6ec005808002a1063c5480c608038e1000b7085962ee6740022080016100fba0801e,
  0x8013ff01d32480280ebe84002c08023a700293c80100800c91158c6480960806f0d0008588102081890500018c816413b4340712c64d8800200ae538000a8d82a400206583fc000a081082f003f008096080263b001044802a0d998000260334ac00a80801421000bcc80120f6ec000165696f4000208005d5076a90804e0801b7f082ce480040fc0b40036271380002c0310480024a476e0007e0882c55000124804e4034d800240803217086c008010080268f0057608036080139315ad9480740811117003724804c0802c09000dd4803e344818003a080008b091adc8098080064702319480880305dc00e0035e2400e2080c7bb000fc081761a0524011e764fb8041a04e24c000208019b500a5a0800c0809bcb001d48806c08044ad0016d0807c08001bb0548b880380800d8550c878804e0877adf00007c800633ba20006a080139f00b70c800e,
  0x80063d03b1b4802c0804061003a1c80a6080013908003c70443b9007a512e54002a026bd0001e0803f91001c54807e08003cb00bd3881f60802fa5012dd482a6bdab000014083df370001b88004084c57f000150802c0807c93003328803c08b0000028080109d0111308122080006b02c8cc802e1a5e900068080019908003fb022cc100460800af100206480060800e75015fd8800e0800463018a3c800c0aa3fc00360542c8005408087f700322080160fb61c000e080556f00f0e880240800a750066d0808a0ac6cc00660800ae508705083701b0b700230080021d0171b08232081ac3300105c80120804f7500499880306b0778001a0800bcb0044ec801e032e280058093f7bf00001880487244b8001e080036d08005ad00428500a40c84ac001ec39f5800060815ac30000f48004155ed4003c08bb3b5000084806e08074e70008f08016081114004a08007e1003170806c70bdd8005a083d33f00019c800c,
  0x80016100e89480d236c6d00072679f0c004c0bd90c00200a6774002e080819b0001f880182278080014019ae0002801f6b0006c532cf8004a080529d00739c80040805d4100161480066539100018080007f232ce0804a54754c03ae08006a102d25082ec0800a7b0045a8802a51b1e400ae0802bf3001188802a080440b007f44802aa65fc0002a08027a7001bcc80fe03203000180800b238080c08012021df40066a24ab0021a08001a32828dc800e02c50000421dff240022c6433800120217a40026080028d022448800408667190000c0803c115d5800380373480012086c2b1000194803408279d7000a148044080b9d10002d480c0080033b11f24c80521688a0006208000a305aa648058032094002408000c7080017b02a90d00b00ca06c001660910800de37200c0396080317f0191708060080c1db0023d0802a,
  0x8004c1ad22148054720ee4001008033cb021c6c800608035b70009f08024080016f02c808805a0808af10003fc806e02b6d8007c08023a703ee80801808547ff00003080d808116b9003ae0803008099490009c0807410866800480d5a48001c0217b0007e02429400f626d798007a0e5834012008008a5aca29c803408005bf002e74805604cf60001008002ef1317c0800e0920b8100001c80d20b39800090087c6f1000020801604973401340807d03006a1c846202246800040800527003900807a080062303661480540ce384004c0800b2300990c803045bb5c0032031778002808001f702c748800c080006d43c1a080800802e7f0090a0807c080038b0d5dc8808a0819b0b000b7c806c5892fc00cc1ceb04001408003b900ba1c800a08013f30017888044c8a0a000541af3c801186d6308004e0800ceb11fff480f00801f1b02301c8170080c86b000154821c,
  0x85efe1000054842008023631008b4837aaf7e000054080d9790002688028036a08001e03d76400aa4555e800340802a830006f080a82c7e400008080739f006e508022035d0c0008084989b00013c800c08002a109026c8024024f7c002a667be8002809144e5000018801e477eac0020080414004608000d30119d0801a0529cc0076ba387000541b9fa8003008005db8c3a488008080534b0007e880ae0800293005b34801c18ba3c0002083ab6b0003808012049124001601cb30000c080189d00337880120a68b4001e08001b105a9188024080147107401080481b62a000aa0801e3d06f52c807251be28009a08005991016c480366ec3e80014080fbf3000f2083cc0803d9701013880300800d55837928801e3b8354000a322fc800387fda3801eca66c100120095ef0021608bfe1b00001c8058081eb6b00021c8008,
  0x80048b1e3d2080201ceda0001e0802ee7002fe480222a6360001a3a09e40082080109300ceb8800e091299700001c808a08005150774f8800661334c00100803fcd0011c480500da02c0060083fe9b00008c809008073ab0010348046080031303a080808608001750271048016081170d000168804a0800a67083aec80c4080011529052c80260802fa5052420805e8f3934007a080229d010cf0803c1636a8005e080b1a900071482a8080411101eb14838808009ad00993c80ba080023b0353e880a25a9e34006e089d4c90000c8802a08005a712ce0c80420e9e1000be05ff4c0020142cc4002a50fae00088080001f24b970804805c580005008000e9084da0802201fb24000e58618000100818e59000420803009b40000800800209bbfd0080180ad9f0006a035f3401a604cc30000c0f7a48001e080474b0004fc800608001510a073080282472000066,
  0x8152c9001c0c8090151d2c00baa9ab78068408001df1eacc08024039b0800244666d0003605075c00466d075800300807195008b98805008001fd06e6d8804c08000fb07b1e0803c08036e9049578802411d7e00030051d8000200800773004b40800a080361100e1e48012080864d000b288006032304003c0801f91001adc8056095e18000608003cb016ae480a2210358002a0802149000d6c80d008059d1001854802a0807057008c40808c080017b41fff8801e08005cf12b35c8010020184000c0800199309eac801e08001af1596488038086b58004608019db013bfc800c08050a1004d94801202964000b40800f43001c38806624ac5c00360701a0001a0800161080020b0d0535000a1c6998008408b09a100003080f2832d9c007e3796f000400804963011250806c7182d8001e0800cbb0046d4816e08002d70f6c00813228113c033c0800869b4654c8222,
  0x28425000269a3ae4005e522c7800ec01af9001060802353004dac802601d5d800640801807007350801e0b412c0078696dec0002028ba0008a0800e2f093d3c80044f22f4002c03b2ac008405ea24002a081834d00239080100d509000740a0fe8001c08001d300b1f0805008000e30133908048bd27a00010207240001ece4bf4000c080d4ab00018c80304693bc003c08116fb00189c801208001a30293d086bc080d71100027882ec0800653880fe0801e8f5e6c001e0802b7b003a98805c0805f950030d0800a01f2e400200efb840006aea510000c080011b027638808e08005ab002f6480440800e2100104c802a080109d00428080044d78b8002c0839e0b0003e0802a135c4c000a08020e313c4b88038080af8b00066880162025cc002a209268000e08080ab0167e48040080062b03f03c804e080098f0040b0819a,
  0x800a5704c448801e08af66100001c80d053486400c2520bc801e008a9e80010080004f080013d0447790062c9ee7c003c6fe1340028080374f000f54805c2cd7c4014408006790d5fc4808a08d028047e080013d09585c802631b73000040f5f88001e0800b3f0bb8248054080016720166c80481c55ac00b406408c008a08001d3009f78800608068570110c48014795184002208005ab1390e08188080b435004790804008012df14a3308012080003d1a433c801a08015650013e880d21879fc016e2de368009680d364001c05d594000c23559c000e0e2960000409ec580012af4c7c00080813df9000c8c8040080b9dd00456c80ba06fb10000e0606ec0078080102b0015ec80283713ac009603e2c8001a124504007814eeec008e204b58004e039b0400c80800d1f00d30c83a245b0a802d4,
  0x8000831e07e080720800bb7039474808a08242b9000e888014b6a58000283000003080006196cdf1001e081d491000474806e51d76800900836fd900005880420800e750b561c825014694c000c16a4b4004e08000c5475da0802a0804729005a84811c14501c00040800d5501a75480300f9f24000e027b3000900808f590008b0802a0812c77003b2480640803b5904d4cc80a208000e5012bd080140800cc7001988801c080010f01fef080480d1b20000c268788028408004bd2d2480801008030230461a080180806fe30029d08168d123200002024f2c007208001df0800821009819006c080110b0016a0801e4e850c0088858a1401e61b1cf800f6080148d02a8dc803e04a8600028080061700ff9080c603690c006e029338004e08077410108d48028084a201000144815008000bf3c5b8c802cd4d41c000c08024bb015cac805e08006470d1250800e0800397012af480280800d8b0028ec8086,
  0x8006ad083ba88012c13a9c0006190ef8003a0803a6301074c80320803611001c1080240ef228001e08016cf1fb6448010141abc004e2042d0000608011ab00294c8002082e02b0000a0800c080f4db0000f88132087926500004c80ea0804b590003d083a21bd9cc00c608002f90163008252541c64000408003fd04c5fc801a0f0ca0005434f7a8002e0800935003e4c8036080027715b610801808001af08003b3023881008a0802807001e3c80180923ac0030080a913000bac805c05aa0c000a08009550024f0800e01a04400f0083e6810000748142073050001808001c108002ab0152a1404a0818840016080085f095a6080620821f0d000224846e77ff00024c080014b080032b0428d900e408039250030e08072080177b00aa548046075c90000624d14c0090080028104cecc801a1468900046080669b00069c8024080033d725db48024080094f0149c48048a9476c00082316bc003a,
  0x801b910226a4800c080d06f002424806808b54db00005c81f0555b1c00b00800745001f7c80ae08004fd08a3708312080005308001e70354bd032a0806d3101e4d881540e5fb00008080204d016340802e0a0820500000c805408453b50002ac801e080092f0042008014cec2d8001008029a1003bb88018080023305dac8800e12044c000a027f780006055d4c003c0285e4008c0801dc500550480400caa4c0002081f1590001488012080649f00023c8016080233507a86880ba0800083383c7c8026029e88002e080451100f08480682fdf34004008058df00342c8026086ded300005080ac17e398001e081c3c009c0358d4000c080059f011274800c024c54065aa8ca8002ee080026b0efbbc8020b8ee6c009008003e500c6dc8046080079d005bf8808008afa5100005880700805df1001b7880140820bf10000b080065eaa4c001e0b4de8003c080002b070030801608010bb0064d48026,
  0x1b3db0007e08005cf12510c80c21717d000dc0800175009bb88170080cde7003188800a0808ec7005dfc80620208c0003c08aa44f0000b8800a0804ffd002f64801a0800371006880803649088c00422b71d00030098004100001080dc08018d11637b8801e0811b370009cc80481edf140024080004708000ef0382d500020800fad00436080820800c0b01faac80060803e87023250816e0800259080055d009175001408007db4f3994800608001af42c340804008019db003240805408004eb040668810a023aa4024a0813b25001d10800c08006c512fa38845e0808e8d006acc80ee0800f070036c0806e03357400182760f400060edcf80036418c0c001e55a6000066036184009a22f800003610001a5119cc4800c0804c73007014802c0809dc3008ddc809084490c00283767c40012082ce630000f08030084d905000030802a08081df0016bc8020688a840046724ad000747ed148009a,
  0x2149800a80800095080015b04693903b0085e65700029880c408017c900c030801401fc48003408000e52dc0c08044cb7fc80046080b2b700102c80441b418c008412e7ec0004146a3c001808025ab00b8d480563fba5803d216a57c005808000c169a4c4800c0801f0100282c8042081affb000dc8802c058b500070091f177000030807e5871cc003608007ed06a9988068080c895001af88078080008b2c2238804608008f57040dc8038080440b004424814814d5f400440800649037eec81681b286c002208008530eea408044033a78007004105800362f1dd4000c080fceb0001a48018080084104e684801408000e901065480e20802d1d000ac88032081a2f3000d34807c0801c3d1a63ac842810c8ec000a0801697000ee8803c019b0000680197f00058082c8000540804ab1002358803c49ba20003c0800b03b82318802602c3a4001608928f30000308120,
  0x807c8b0052b0802a08020e3002f948036080501d0071d0802c5066d800280804c1b005808805408000d3080016704bea100442dca5801ec0812037000d40801c08036b9001e78803e20bbf400fa0bc5f8007401d6b0009615264400640806b41001dac8018080c14500044480c60800191009600804a53a13402102c15bc022e080092f8ecb5080e40c7bf8000a06573c00062793480024080024b080058f0155410072082cf17000084808abea9e800260813dc90000dc809422899c007e0aaec80054080028710899080682ac2600066040acc000408003011e0e94802a08008c3003228802a0800283418c44800c0803e050023348024084a16700003c800e081488000a2596a400600801d7d00119480fc08016690105b4805c39802401c808000c50290a480ca0800265013bc080926c88fc00280800e1745cccc8054080047f05778c80388c746400160800329019ed880c0,
  0x80268f04c6ac8042026f48001c1dbc500056080012501067c8030d6208c002a036e3000640f33d8006e0800fa3002164807808002e300b434800604dad000120dc0ac000a08a1fa70000d880e0812398002a2b01fc00f60408f80300c2c7880016088a6a300003c800805e21400281cab5c0056080179b2acd60813e718774022e08005090354f8803a01b174000e080154303ff88802a04dfa4015a080bcf30002d080264741940004080176301b27c8006151ef000740800bcb002c18800608a2f7f000064800408047b100032480ea2d6b4000840878b3300016880de081205b002b1481d608023c50ccd908070080e3c90005d080b00815be100019081742e6b6803220800c9d220f8c809e080189b13ed28806c1445b0001208028df020efc80520b173800084ee128000c07a4e00030c8d40000101cf5600018,
  0x814c390038048390080dab3004af4846a08041ef01828080600243400010081742300012080500e270000366da924004609cbb80024080ac63007ec080bc080c2a7001cb8804e12352c000a080071f00ef88801e16e414004a0daa68000a0803c1700315c80181d24c400327b1d20005e0803607001b0c806c0accec0014939cac02640801f4b05057c8274080474b000e4c80123325b000540d8dc8000c024030006208025cd001394811808008c3002eec805622ecb00376080bb4f0002dc804e05bea800140dd480000c6795b800280804db1000318803208012bf003164802207c5300032a2f13c002a0800b510238e8807007c1e8002a02f04c00262a2ff8002a080281300203c80227f21e0003ebe9de40124080101f08f4b482ee080019930180080380c091000161e10a400080800e870075348024,
  0x8011c30016c0802e080003508000a304c375008408009e31344fc827c1d819400c20467e0004c08000e3080030105d6a90006080028300678c804a080100f1d3098805edbbfc4001a080fe4d002858809c0809829006080801008000fb09ff60801402ef18005e599b14001a23a988008208001cf091c44800c0801c8d002f7c84e8080039702cb8480285b374c003201e5f8001e08047170003c480a2080041b01b8c8800a084d5cf00003c80140800bfb003fac82dc080429100b0bc802418bffc0004080013d00c00c80142e621c001c080417b00ce7c81ac08039910280f4802a063358002a0800e9b0012f480421244000022068c34000c08cab970000248024080e61b0031ec801e080005313056080120817d19001f44805008000c70780f4807e080139f236120801008005f3003840804a189974004224c6380004080004f08001a5375ba1000808007cf007150802e0808fb9005094802c0800685003efc822c0800043080008b37695d0048,
  0x804f6d016d3c810e9bf6e00130080003b06498080da57e0e4006a080180700e3b880e602f99c0024080319100067482ac080091d0398bc81c80801d7d01e11c804c080001f08006b90833c5003e08000b30409a8808808003cb011ec8800604b27c004e080010d080013d01a2b1003002ab700066080565f0013a480ce3abba8003601ad94007e6f0d0000fa08051a1000bac800e04a6b0001650d75c003c1203240080080336700c2b480b22e6d28011c080462700049083d2080059f1ef304804c0b18f400b409a44c00fc40f7f4018036b274001415c25400366903800004080476f00046880b014ecd800480697a800040ad5800026081285d001a24800a0801fbb0262e08012080d0c100189c8026080094d004a90828608005570467ac80e00802011057554800416b1bc00020800a67003398801e16614401e6b95ff0008a08001cf0418cc807e,
  0x6e59001300800065029d3080620664f4001208002ab00e618804c199710002cb02cd80016565554001e08001a301f95080e009ddb0003c252ef801da080345500bbac8040748af401520801f7b018920804608027e30034bc80304c2b1c01e6080258d076938818604a25c00560800305014a50801c193a28001e0813c7f00090c80600802e5b006e94800e048920002a09868400b808006410178bc81e66eb59000c6080fad90012b4803e08021e5001ce88034035e20000813f97000120802359026a14801001eef4001ac87e6800ae080008901de54809408078770090b48042080025fc5df3080380cf6a0001208021a10379fc804208003d1004b388024081fd0007c28d83800020802a730020bc801c080fe630001d48018083e2c0098081f2b500028c801e076120002208001d310bccc803808707630000bc8036080049d036bc080a2,
  0x22cd400360611d0011a08000b5080082301a8ed00140802d4d0830a48040083c0590000fc8240080059300729c841c0276d400241d192c002408016f7001264805a08009a90150288004085220d0000308018434580000627e874000e085a5710000688010c829c800e00bc51800ca08b02cd00009c8144025cbc006e080020905368080225ea69400240b22fc000224f95000acd12728001a080159b05166480240801bc5014a2c810e0803c01032c0080040220c800060802fdd003c8480e621ad2000100800083080065b01c20100fe3e79ec004069270c00ce08000970207e8809c0808077000d70803a08021fb01cfa4812208052b101d8d88034080ca09001ef08014093e68005808018d700a24880201f1648005a08000830800355045cf500ac0800a6f11843480c615d92001f8088ed9f00003080bc12dac800c40852147000330821802c8400006bbebe40012,
  0x82492b0000d8800c080107b004ce0800e0815eb7000b5c82b608000e3080020b020ad9017c0802a89005c608024080015d00d6188018081e63d000e18806a080062300302480240801c1317eddc80b408002cf65a7d480020827f91000b20800c02cbd800787a08880006081f1270000dc80120806ef3005db88034080b8f7001680804e09ef79100000c8020082e6090003d480280800d8b00b70c815e0356d801120801e6d00543c80620802291006d7081d804710000120b3e44006e219e000016080139100366c80320801cb700b690805808056d50086408404080069d002378820801f518000261aee40024a9627c0004548a9c0008080050b03e774804605467800020800d4f001c1c80820800cbb06d9b08006080c659000144804208000c505196080540803dcf0241988018080a8b5001938806221311c0004080033b0f6e34801208005db06055880020807d75003b84810208006d910d77080424545bc00422df5680226,
  0x9d351800742f8f0000341d5488001eab41dc004e04e0c001260abd65900000c8024080219500c51c8030078ffc002c04c954001c080006709045c802a08004630059e880500801b91025718809408045f50005a0801e320ab4005008002c508004190060f500ea084ea3f0001f08180a67e70034e02134c00401f6d04005490c264001a1df468005408009c70218b08274076548001e08001670229d4810854bcac005603b5100016081acad00069c808408013f9105fb4800e0c392000340241f800080800083080025914dec900066c73cc002808010791907dc805a080043f0c91c88044072d10004805de0001302416e0018c5055a8000e0805fe300131c8024080179f00133c80780e6cec005a080d2b30053808088150810003c29bb48003e1aa1c4001c0803f9103d7ac8044080158f003e74801e08020330021808064,
  0x80d51300686c806468c484001e96cbd0005002f570001c25b9d800200aae521000008803c08001c93985c0800408001cd5898a8801a0802aeb0a0574801c0a1883f00000c8006080647500084080540727f80008080023b28dae88052796d1c003266b50000be23de4c00560800b154225a88042080772d002114804634d238010238235c0188793ae40012082b80b000590804608000bf08000c112498d01220801d8907574080fc0805e2d01aae88216080621d00eaa4808e156a80022a02c23c009608019ab17dd008004080359b00ee3880026d1b04000426c04c005a08011a10160c88054b5ad3000f61d7abc003208019cf000c40805829c8500008031d80004611439c00b43c7f4400480803659000bc481020800377016f08800825c5f800b8596808002a08001a503c3b4800608011450ca878800c080015108001f704800100080800dff0023508004,
  0x8019c70110508052081b49700024c8054021a74000e08006850585588082026bbc007a080fe9f00103080a80800761002140803c088e68000a08020c30006e48002081b70d000df0807c1c1fb8000c0802c3500096080840857fe5000048802a09adc7300000c801a096190004e086afff00002c802e080871f000c7884f208005d100bd24809619ba68005c124ab00084082b925000158805e315cb4012e08033a30144b081260872e5100002c80d0080894500051c80960c4c08005030f03800060d711400100801a2313ba7480362b662000b0736d800024080c96b005b18804008000ad08001910ef5c9004e2d231c00140785ec0028080f86f00368480420806a6900c5a081b2100011b1bfb6c8006080079d0031d0804c083e21b00004880ce08002cf0a08ac853212c70800aa0803509000e24812a1bc1b000140e72a8007c824c700020bc8a5000064eab740018,
  0x801183022b50800c08007eb0164788010107808000e38b34c0024025d2c008e0807907014a78802a05b884008a032730003c635e9800480808477000228800c134010010a0817f5f000334849e080026b0169a0801008009c7004d4081e20870b7d00010480ca08020510206288020080089f02be6880103000003770e9880089ed8c8005a081d3c002808043eb0034d480c0cbe224004a080042784f2e080062b127c000a08016db085d40802a0408cc001a1000053080009702ee89009608001eb034c6c80c4d66254001e08023950fa54880720803eff00ce6480e0080e593000bb4802e10000a3151c088042080023908004eb0082ed00f00de66c03060806d5d001cc881e22da56401542fb5fc000e080a1a50060d0814a08005ab1e71b4803008281870003f4802403bb3400ca0800115ab6300806606266400320234d000066a18e40088cbdad4002604bcb8003c,
  0x80328d0030548050020ec40052080b56f0027d8804a14784400120953b2100001080342f920800440bb2e0002a04168c0006c9d240008e08005b300465c80c00d2c3c00fe03a07802e608000f108001370139d5007288b8b80032080020b017cbc804602a1f801a0080010d0116488082233dcc00d4056c2c00f60800ae70072d080840800a7503a1d88004080009708004cd02cee100240801afb003138800e7660dc00040800bb700bd6c8024080e61500045c8014080010f02897c800660a7480004080295d00093080180800191023b80807208009d901e80480ba080562f001d58807e8915dc004e08002230800419009cf1003e0802b99002264804008366e300033c8038080854b001a848004080005302a98480b602323000b208025e106cc548380081cd830003a481f00809e2300300c80e409ed64b00000c81640808af100a5bc8036080027701bf508040ccb4f000080cb3e0003c665878003c,
  0x8011393dad5480c608002ab0220b080c05979900014b99de80016627abc000e033a60002a0800a8b35a67480160800407256ce0804e08009f701755c80c66d94b8003c08014b7001ec080024c525c0018081196b0016548154d94e2c02300265940058d98ffc018209fab4b0000108018080130704cba0800606362c0046977aa800240800fd30039c0801815d7d0000208156610008fc80d21f5c9801b0056188022c7eeb50001808024d9086700800c080010108002870cdc69004401dc6000100801aad0063c0800c08023bf04201881100f4a48009c0811e6f000890802a155554002808039dd000564800e08004e10198b0809a02d9840036080067f019bf0806e080a28b0039a4802e08001a5080033703823902e8080d7450006d88044081692d0019a080283a4c1000a40804465000a58801c1216b00012089557b00003c80da0800cf700338880ac08000253110a0826a,
  0x80f13d0001a4805a02454000c8080023b08003cb0081b1004e0258bc01e413d0f4064a026168008448619000243f83d800046d9da0008a0804b1f01134c802007c4cc00400802fb301f17c800608003a1b7888080600800b03017ac08036116f7c0026196c280016080e09f0056dc801841db6400140801807018ea4802e08001b700b8988006084fea90000b480980fbf3c000c036d3c0036484ad8002a75c1b40018080ae4d0011a4811804710c0006027df8000c4035900008cacd80006cb6e738008402dfa001200800d030023e087140802f110200a88028080006b04acb880547c58400006080008903e9f480020802fd100c7d08064080058109c8e8801e080003508003d1093bf5002a16d478002663800c002808003c7005afc805a0803d33000558801208016af011b5c800c0855b050002c48008081012d00193c801cb093f40054,
  0x8081c700343885ae18b9fc002e080051b1c5cc0800e68ce04000c080ea85000244808e0f1410000c088fe8d00004880080d8c28001c080006d04e3908012340434003802aeb400120800f5b371ee8800608012c1004ae480184bf9dc00467c33b0000808008591c778080126d7c54001e210ee0000a03ecdc000c2a948c00483bc304007433c83c00040e3f4c00060983e800920e041c0072080033d7ab6a0809a080108505bbfc80600821f710008f480184d778c03fe1e23c003e80620d0003c08027e30042d880260c21ec500000480601f019c0064081a98f0000cc802a19dbb0008c0803cdf04995880040808143001530800e084646b00007c806638d3f800040800463432fc08038476f30000a0800167403bfc801808150c100023480241317e4008a07c3500074080043f09a7c880361d3a2c0034,
  0x80fc61000b70802a8ce16400360804f9103cc90801e0dddb4005604f678000a02673c0096080002908000d328fcf9000208002415ec03c803a0800049080008b05343100480806caf00042080a203963c00747a883400fa08008ad0c9180803c081c1870007f8804a081c5dd000ca4813008017c91bfd5c811a0822ae90010e080361b258c008a1d0ca00062542fcc001c08010f3003384800210000df0303e0802a01a894008e0d90500158080c005006c4082d608000ad08000d3037595017a6773600010077e800020c23bc00012ba8b5400600803fe902efc480b808009550234fc80180800097a161cc800c080042d00b4cc8042019e60008412304800440800125bdca908012d4cad400ea1d32e800280800da304b738809c089e5000020801d211a0374826a08003fb02057880349a7310013821b160000602ff340056080329f007fd8804608000c7bb9e5480d2,
  0x43052000220e1c8400780e1c9c004408041ab00058c800a080001f07f7108080080281f011950808e080172315ea3c80f8080b27b003b0c80040802f1101113c817033fe3c00900912601000034805e08008711bdbc08036080580d000e64804449ebd4004e0944d1500001080180d78000016230de4002c087306300004c803402b41c00aa0800bfb02044080580801b051d4bd0828e18d76403d20baf9000a246e354002608034450265c0800c049918001c080003d0800061043ad1000208018b30109c480102fcbec001a080397d000cb8803a08003df9aa0dc800808010c100f85c801e081a6b9000118801c250c2000e005f360005a33865c001608017b3001f80807e08001e7080032b01188d00301188b40038309ebc0288094f3c021c0239b400061b48a0007825ce5001140800ffd0030c880ba081474f00035c814808005ad031884805052b89c000a,
  0x59ca6c00a4d0a474003a0806be1000ff0801e080095f1707b480303c761400de0800469090c1880aa0800095080033b024965027a08abd0007e05efec0018288774006806fd640016080064100e808801e0800c9d1941b4800e245690003a082baab0001bc806208001cd1891d8805233c15c001a0a4ea0009c14b2c800ee0800bf527e6dc80aa06657804801b9de800ba02d08c01060801619002358800c069ae0003201b6a400362361100100080b22d0003f080e0080017b00bad0800408016a90a1f58806e25be240060080002908004270b6ccd000a34ea980024943dd0002408001f308001fd01ba09008a047e5c005608b84ad00008880060804eb300175c80220663a800aa0c59ca7000004818a0800617018870852470757800a61cd07c009e14bc40002a03334c005e080038b1560f080087d6060002a02dfac0036,
  0x802605000734803009469c00580800a6100188480025ab018002815b148000e080119b0010fc800a08fe00300001880da0800fef0bb39c801c080004f1c85f4801201e0a8005c08599ab000050806408d37a5000078808a09870c00483cd5fc0026080263b001508849c08001bb00a44080fc08003a1004218801801fff801c8019758004a0813f87000bb480c42b4db400bc0d0894000a5c3e20001e020694002c0cba3e700000480e40802479027b14803c0fc134001e0801f8500b95080340408d8004808071830059e880260533d4003008004451479a4805881e5bc008c2e9bbc002a034fd00084370678002819f0f8010a031d0c0096062d880354080f6cb00019081c208020630239ec805e0867fab000030801e0807bfd0011dc800813de64001608004c73f96d880b008070a50012988004080035f0247b08026666b44004c,
  0xd28880194080326f056560800c4674680034084420003071598000140574180040285e2801500801349007788801e080028102394c8012143ad800fe086b24001c08005512d003c800c08012cd0dd67c803808019fd011dec801609cdb0000c908f28000608037d50163d480328927f8018c08000c502fe10809008005770029f081f8080092b09c8c08084080ebc1001e08856e0cdc14001215a3f8000c080e2c1001b6080960800a9947c3948054080395b000b3480144a4814004c0800aab15fd2c801417dd1c002e90d788000c08303a300063080301fec300026183754000c33f4dc000a071d18002a080159b0040a4800206d6c00040080047f03dbc080504e0820000c081479d00089881920806e1500055c803a08004190069f0804e08562b700006c804a0808c270016c0800a080e4a900489c802408004c10083dc80060801efd0145688026,
  0xc6861c00a2080279d0239e8821c0800b1510f9b08290c924500090080139f27e7b0802aba481c002408011ef2a9b44801c027414002a18000670225d8802c099155d000010801e05284400280805705030ef4800808097f7001bf48060080018d02aa84809608002930073b8802e08001cf0ba2dc80380802e0100bbe4803408000b308001d313f1f502f603527800a20857a4008805ea7c009003addc0026029068019c02e650001e0801bbf0011648092095a8e5000010800608026c90009ac801e0803b450228c88004082745d000060800e080ede500025c81a204b000008008006b91b7d00801e08087c50037cc8028080059f07f3ec80600ec7cc001e080155f00139880180800be11af86880c8019fb8019212a37c0096060a18010201b304004208000f12064a080f0080010d02c300801008000830d6ce0800814d0d00034080010108001b707c6c900900b422800780800fa72f13d88168,
  0x29b14005001c92400300806c19000514802a08005270a8f08800c0261e0002e0807e71006f548036b088d8003804a9980036037db400420807925008138801e080038f3a76a480529c36d8003c10000653fcf60802a0801b73177b9480060dc500006c5940d80032034a3c000601a638004e0800a6f0355f4822c167e14030e09afd8044407dc200024080198100170880de80c8ac000402c85c0026157af800063f805c000a0800425005f88801e08003a1010ac480ae0b4db0003005efb0000c1de75800301028b8001808006fd002838801a080103d163c94805810515c00504086740018080555b001a8c80300800fa707ac2480160800595254ef880440802ccb004c408028080004922ecf0c06c381a98029a08001cdb75cc4806c59c754000845cdc40046844590012e082697d0000bc8094,
  0x510d80006e0aa434002e136bd800142c09e000100801c8d0f6900805a01eec4004408010b13673948034080059f08008a500369d004a048ce800460800a21069b1c801a091f28003a01a604002c01bd24004c05e7c4003e198188009601f43c007c08002cf0089dc8006d3f068002c21e920007204ea6400226dfbd805840801a7b00df108118059f4000cc0a9de80188171308000a01f11c003002a3cc006850fd9400240800e3b057e0c800a0818ae1000288804a72d9e400460803215000d38803808003d14d1de881500801871016f18802e070c74001e0800d13201cf0801408011e72dc7d88028080098501a658806e11b96c000c9cd78c003c543a0c00460801421001740809e0804ded000e2481c608056ff00571880cc9940e0020a0801565154d348410080023b0102ac805403a07c001c,
  0x8032ed00d7dc806246b058004c1237e0005608007d300d28c805e0637c800d2080729b007c8c805a09e7600114153c1804a0080020b0c6d5880225b53cc000e080015b080029500d259002a1074dc00820800647010d40802c22f3d8002a02588c0016080098f007728803c08001bb53571082d8bf0cc0001c080671f000af8801e10038c0084080778100021c80260809d3d000ba880d80344780144081f2cb0001c0802a080630500dfac80227c5738001801fdb8003c080152b214b00800c06ca9800080800115209f988016745af4000c080f23b000f54805a080017f032220802a01a42400265740c0000c0bba38000a41ee6c00500800185013bbc8004080016734f71c80c004115402068f416004f208005cb015fd480400803d3f00050480420800d01001e48805a082366f000084809c1ddbac00680267ec004002f1b4001e,
  0x805da301a670802a080156b042684801a081278b0001b880300af77800640800c916ed120800c01cdb80066080018d05e1c4803e0808f9f000740811891e810003c08038800120800ffd005304802003853c006a08002591103a0805a080185500245482be08055d9000ed0853008004430203f0802208db3190000248086080146b001d00800c084512500039880040800cb30d0920800605dda400142a2ca40016051480003e0801da700af7c8046080073746d838802c08005d540372080360bb1001000004801018b46c00b001cb7c0054080ccd10017148006080029308007b5009c810012081057f0001fc807811beec006c8c0ec4000a01f680003e084f30900004c80786a397c002e08006fb044748800c0801cf3022ce0805a049c8c00d2081661900214880263f84ac002a60e0c800120591bc00520826e4f000960803608dea9f00005480c8081aa670006d4813e08026c3002b888076,
  0x94dd1b00000c806815de1c00f00800cb500a23480de6aa8880400081dd3d0000a880602b5e580030100003ba2f5e880500803401084b68805e08008410de4ec8026080010108005d101e28100900747e0001e0800f5b01c12c804c70e93c00360802db5001da080420e165400021a0d08004c08012b3001800800e08000d30e159c800a873db000122104bc006608028750087608096082c1c700009c80060803455001128808c0801ec7058850802408009250330f881da080249b019844870208031990072d08066081b1810008ec803a610590001a2a25dc00880801327007d34800605a000001e0805ffb00155480020807591018f40803a0804fd9031ca4801402d7940034080013900bed4801208217bb000ca8801e26300400900883ebb000084801e3fc300002408007cd068bc880480262f8001e080033505763c8026091460002a1d068400100808ab300039c808c0800a81001b048022,
  0x8052930007ac806c0800251153fc4800c03b20c00940810e7f00209480360d2fa8002c0e7ec000340802f090007f88020c156b8003c194720002a02e904001815a0b400060802f4b001b108082080b4b500080480a40c6ff8b000004801608002bd05359880de093b79100000c801402a1640046083588d0002b880d2081156f00054c80200b0b3c000a5d71d00032705494009c02caec005806c024028e080a37b00064883cc080217d007dd0831208001f7080024105049d000e08041bd000d9080182338c0001e09a1bc0036a68ed8002a03ee4c004c08d6a1d00003c8026185fe0003c1b8458002a0800047aa6a2c80360812adf000d58803a08013d9005e448024453234001e046e90001a7e3db4005a21f02800900800d2b0016e8803440254000da059a2c0006274900002825ca7000440803ed7000f9881ba,
  0x80c83f001b5c8046045f48022425ab60001208d7fc004e0492e0002a5813e4003a1000047112848802c04f700003408a109900001880060806c05002e2c80320cfc88003a088e8df000054803c0196d40006068d900026031f0c006c080269f00e95c8094080166d00c8c4802008001a30800425020d8d000c08005adc62404802801c1f40030087059d0000b481040e423c00ca080075503b1c08116080119b0492dc83820817e1500171080242d6df800141e242000100801a050a4880802c1182e80076c5204400020800139080024b029319006c0369a0004e0802c3500d26480c0085084b00013480b408139eb002c8c8064131814009c092640300000c807208000110f2268800808006532eb5a880160a28ccb00000c80060801279000f908020bc287000580819b8f0009c0815808bc1001e607585c0226022158018808000890212788034080490d00b5808032,
  0x800bfb95afe4808c35e52c00100800d8d001704804227c900008a08026ad04701c80020801951002f088180519ea800ba6ab79c00041959fc00923076b80046c86784009632aa50005c084153d000158802401f1900064080587b000a6880180f4338008c0804577005980830008008231b8c8080520805471014904801e0801675021f6080140281a800a02cde88032008107770002d88012080059901000480282e3d94007208017b9010ce0821265eb3400cc06a7cc002e08003df0069a8801e0802bfd042c548024080649f0250bc800815046c004835a3a400a00b4a1400488818a4001a20d9200004083fd99000048804808bcbaf000048801888bbb800b408002ab0bd450808608098090014a480b26d59c00098080011519081081c0080000d3010b080a40800257005ff881e008020c300c128805e058efc011a03487801b2,
  0x8000c102b0a480080801025069f14802a0800059b48540801e0803f370071b4808801cadc007a081368500050080e408002e703d3b880ea08014a1003bb480760800061080006d0b11990002030fa40030042eb4001e080d1e3000118802a0801ac90048f480c408024cb000d74801e08164030000c080cc0800805d27ba8803216f75c021008031c301a6bc816208bbe890000208268080043f006bd08050923ab000180800a310070c08018758c500028080003b0bfac0800608178190000cc80060800257913278804eb3c82c00d408c5aeb00001482463ae518004265d6340010080771b00066c8006080cd51000168801e080441704176c80f208095cf00332880bad0ce340004080a099007854803e08048cd029690805e07796400361b44b8008c0800241080047f01309100160800aa9594924804220256000ea05f99403ce080715d000e50800608017ff275ffc8006375d48004008004450039d8805408013370c3b70805a,
  0x75c3f000143efa2800220808ad1007bcc80240d2cb4002a080037102afa8802c20b97000040817080002b8093400360800277006578800408009890026d0802a08025bd04e35480200c60bc0046be73d000e408043330016f8802a080107901265480020d5fd0003a082e60f00015c806c083c34006618745800300800f531399f8824c03c840013808020290168f0823a090933300003c82280813c7b003c54810e08004cf11efb0804208037df01c0a480200800d1f00df34803006b504001e051ad0009c080275f000e988054c4d3b0000cdc2148001808013570027f880300808843000e18801e08046a900217c806c0809167001784801208002f5009cb080543d269800340bc0400036080013900c084815608005d1266178844c53129000363ddc5c004c084f8af00003c801208000830e7f7880b46f5d0000064243ec0090b32f8c0018,
  0x6ceecc0034020664002a0697b000800801a23058cd08028080004f080009d2a6f0100321d0b24000608233290012b08004080247f037e78802603ce9c00121ffc78006008e2ecb000068803c0803e33009b20815c1188f802c208007132673cc85463dcb1800f0080c8a10019988098080010d080021d012d190004d08f0000080800dcd072b90804608003ad02a2948014338854000c46212400820385200024080034700afc8c03c0800427473e20802041eea00096080023b77719c801e084c307000098802a080b17900bf6c804c08036ad039fe480301b7b6c00383cf31400280800949002514803c0800fd3003b34802c085313b000194802a08028d9003098805408018850045e0800a22677c008c2de37400c6525488008eda4b9400680cd272300000481261c337004fe081040900187482dc081d040006080023bc87ef0800c287d28008e08016390092348006,
  0x80061105a660804a623da4014e025dd0002453de58002ca951d000d00800043447ff0836e0846ab70000bc80a2080652f0050f0807226982401320802db5000e38810c0404d000c0084ca870000f0805a1c668c004e080010d0125a0800e0800d69001bdc80c437e2dc00780208ec00068c52c000080b16500076d8039c00ae080412101096880625a567400280801a89009c3c803208004430033b0802a081bd5100019c800402447400020800dbd44c0f0804e080b14100065c808e08009351e0618800811b7d80046080102504d0dc80e00800be1017294829208007bb0c145884b00800a970026e8800c16c62000620809ff50002bc8030080077310d0fc807c226e0c0006080401b00e86880320803a870019f480520e34900144871bd8000808006bb002e4880600806e3b00fa4880160800c5b07fd64800c382314002612f0e80016080144d31d9dc8008,
  0x1bc8d400400801e0100c6e480240d782c000208011d1029158804865cf180010080042d0157c8805c080052f0d5700801e4f1e9c0004080697100b514844c0860e5100007481361a34d8031a080acf9001664804808963f50000648028080007f080044f08997d002647822801180803d6f005ef8808608002e300c8ec803c0800bc30019e4800a020bb00050048970002e08101ff0000fc80180bf01c000203122000101467c0000c18a938002008035d5003118803a080214908deac802a080068500e3a0801e52265400380800db700bf2c81da081a70d000740813e9316dc02fa74aeb00252091067b00004c802ed69ad0001a03a35400040712a400080802b6d0019848010119394009008005cb10553480260800a57004fd8801c080002b080004f0858c1006008030fd013680803842f3b00016971ff4003c0843871000114801e08001cf00969080247fa4480024,
  0x80e8e5000394802a21a658006408f227b000060802408052ff000618800808000d312eb888024080e2d9001dc0802e17073c006e08005f31de1d8801c065d9000360206c4015208046450044c0831008007c30052e0806e1127bc004c0a5924004a6d69b8003a0a5c54001e02182800482626c801680800f43003948805608001070eafc4809a08000e30cf168802c082480f00079080240800d4f07545880e2080024b669504803e0800a61891058800a0b6e8c008a080c59b0001e08080a5c82000ca2c6d0c0032080451100a988802a080037752be8c802e08e5b4f0000188086080166900106c80f60804cf1000b00818c0a6f48012c080398b012fd0826a3c65ec004c10e4a4006608019db0037c8801e7e9b7c00120803ebd005bc880240909f0007208b194016e080015108805081f408001e708002a500ec09003a05ab1c004e080020b09fee88048080018500a968801a,
  0x1ef518012408000ef080013904ab51002a0800c89006bc480aa1180a80102080032b0049ac81a2035400000608003f102e794804e75a998000816d078006408001375bab808014089a7a70000c880be08009c700434480bc9592940052080005908000610bc34100180299700536083262f000184805a1adc70001608000df080015b02ad15001e08012791e8958804e082a7c004a64f2680064772d7000a2c6c15c00140801f0d00310480061c1f38007c12fea0011c0801c13008618807c0a6530007e081e15d0001d4810805a27c00080804c0f0003ac80721b7d900024021f98001e08000832bce4c80be05127000a20e514c018817846c01c208043f1000448802e01a96400720811ef30003d8802c080172702140080ca080006b08004cd049df5004e0805b87002610803e082e4d500076c8036cad1c80010080254300061880da08005270051ec847e0800fd3001968800e,
  0x80a057001b5c80a608015f7006f6080ec03eaf80022082f71300006c8026080010701d69885dc0800a7f334cc080460809f91000aec804208009fd0023708060080fe690059d0801a405c2c001606ae90007808004eb00bee0801e08006410030e4805a08001b7d51170803003fcf0002c6ab628007e080044f3b92b4809a080085900fdf88062551774001208000530830e0801e0f55b400347819440062a8a4080018080032b08664881083caee80070080c42d002f5881920783e400325656f000a631902c01e02332740312080006b080010d079f21001e27680400b001c0fc003408002330276e480bc6286e4004e98d188000a0ea69c00680807d5300070c80d04b23dc00680805f0900e714811880c73c008c036acc002808000bf08003f504ce25000e977f800042080031d0550cc807e22e700001e08096fb00017c808408009fd0064fc8042,
  0x8042dd018e4c80ce05f7c800dc022f5001980800d3d232b6082be080057714ab4c82220800971027f6080080b1b50007002ffd0002c080ae4f00a37880968c71040010080491f044cdc8014d09f1c005408021730009348022324558000e073b9400480838cd70005cc80060800d0313bc8080160c1344002612c028001206f10400420876cb700016080240804e3d00458880540802fab0079d080601db550001608006070029648012080030505cb20802608008a5005324802a290a4000c610a5c4023202be3000442637080010c0310800ea0826fdb00014481dc4d2fdc003c0801d630116cc803c722944002208023c9003b58811c081a4e30005b0801e01ab0400ee081c73900052880182a1f68003009240a9000018804e67acdc001202ec680072080006d08002c5090fb500500eb814003a08001eb1c449080f8080083355fde0805a,
  0x803b5f007e6c8024080048b00813c805c7704ac0022053dd8005a2ac3cc004e2c1cd80024097f8001040802c870010588214056310009006f870000808007cf053720801c080314b00b928802a173b1400060817add0006788038061bb8000a08007e113425c804a0800a31005290802e08063050234cc801208ca64900003080aa048cdc003a09e1d800540803c97026b80801408002570086a8800408000b308001a301c3b10020027830005e0cfa8c012255ab30015a08013af002b5c837a346ef802d0039508002a080b6e1002644800c1928fc00120800cfb001bb8803426cbb0000e08020ab0187ac810e0a8df99000008802809d1580024165900008c0812521001fe8800404ba20000c38ae28002c0af07000760801acf0030b480420800107134400802a08001910ac1ac807a398c68009c08007e102798080a60800d0100feac8108,
  0x804a0300035080b435e5c800102f15b80024080017b072d808018080015d08001cd0655b100560813ad700010480e80800a4900284480a20800dcd001650801a080010d01fb44800c783adc00242f8904006a5d394802340800b5d0f5ac081140807255003af880240800071034530800e08153c5001c9480900ebbdc005408006bb00a4e48012080162506cc288012080021d08005db0137bd002a08008a5006950801826146000100ac080005008001372f85a083460803cf100255c8020089aa0f00008c8030080006d08000bfc74505020e08025bd0f5b9880180830fa100010880c87c2c880004080dfc300027080441d8328002803ef58003c080321d01ab80800801f970000408154f1000e288020231448001c080b7050001b080140ebf4800240806c2b0023808018080ab110024d082800800b1b0014d080ec0812deb0010a8807e0810bd700112483d80800ddb0263bc806024743c0024080112d0065cc80042de7840030,
  0x73363400488ff0fc0012024fb0016c08001f30aadd8804205a024006808001337c42e48042080011901a800801e08017cb11090c8010083a6210001d48164080f25f004754812408001610ff3e481a60801a510009e8806a08358f10007448062301e50000432d01800f2097643b00001c8010080bd17000564804e08d965b00001880e608217f9000b3c80360249d001b408004d5005958826605b6ac002a0202b8005e0800ad9049e54800e08078ad0001f0801c088918f00007880320803437040b1480187877440028697aac00120800869005bb080480800e2f004da08024083cb8f000168806616dd24005c234a54004c0801c9906f7d480da080963b0005d88042080189b0059e4801c021b34005c081ebed000214812c2ceb6400ae0816055000160825c080f971002e9883662b1f04009c4357bc000208003b923ae60800c080073730e318803a1a7e94004e08123df0018488014,
  0x572394003e061a480076025fbc000803292c005e0aeff0000c080854f0001f880aa082a3ad0000bc801c08024d7073efc800808007370a9c7c80460800a8b2ab7f0800e077e24003a86df0000060c2fdc001823633400801c64fc00460239880036080016701cfa48018196f44002408003df14d83480180ffcb40018080bf7b004314800603dea8008c06b4100018080546d0021a080063e19a4005e08004554f10b8806e0515b404362870d000b4080022d01ace88440286e3800046d1d6000aa057cbc00280643bc005c08026cb001afc803a08018d902ccd0802008006490029b08022080036d36a7ac8018080048b04c8cc80200302a4002e066a80000c080569b000768801405fd40002e08004191359b4801a087f75f0000b0805808112690021008008080e13100235080160809c9d00294c80a808294850002948008,
  0x8029ab0069e080580800463072150802a08013270c234c81821b2f680024084beb90000d0802e0580d400f007397400f20f463002800801df90017d082120805c3300fd1c801008001afd63f8c802008f08210000148036080566b000e00802e080028d44febc80320800551147440805a081a0b900080c803608108110039e0800408007db03be088060082e43500037880145016100078438a40001cb0299801c208007090058bc8020047804000a05ae70003c0800f59017d788026080121d00144480060865a0002408246bf0004a8807884ad18001208038e10636048084082eea1000554800a112db800061fc3a4000e0b2c40004e0800d813a6124803406090c0060080096b006dec816a0b4e7f300000880643804600062498fa400186a89f400cc08005b312867484260800ceb021ea8831850cf980034080415900369080120568bc006c080024100729c8078,
  0x52e78c001e492a98003e8b13cc01f2362168001656a72c00240a698c002a0844ba5000210800606003c00ba7607d00008080025900698080060801fe709c82c80a602548800ae3ac524011c0811fdd0000f4816602320800080217a80054486c7000820909cc032cb740c400602e1d6400b8080059508005db0028d500360801e13023268803e080011501c69c802808000c708002ef04ad6d0044020f5c005208010f3000d20816a029204000c080bfe100020c8042080037780dd10805202c6c4005a080195b2339e88192081b56500090c81b20802a83001370800c080016702bb8880460652d40026080112d0079a080b408013df005c388064080006b08001bb3b8a1100ba0800ae700809480180802c77001fd480c2153b0800780857f7d0000688012127c6c002a12346001420800c0b0093b4801e08004d5018660801a080109d002e54801808011ab00ab44804e,
  0x1f79ec002e08003050055c880202ff79800280f41b800445e4de0000402abb80006080016f0996248066037d400032034b440148030bc400120245e8002a030f0c00125e53f000ea0439ec006e0dd7800028028cb0006637c2e400780bd8dc00360800805002b0880600800425003ee8833008002e35be348801e080008908001f70cee8d010e080f7090000f0802a080142f00aca48042098d03d000018800e3facac00280800251da643c80124a09e8000c08003d102865080320801df50069d4802ac61cd800540637d00042076e4c00cc08026dd008b3c802a080010199a340808a04196c000c080518f02b0ac8436d95c48000e7b1c6c0024102ff4004008005292cdbf48020081005100589c821608039dd0033c8813208000c508003fb03dafd000a0884089000060810a049ebc005808012b900426c802a6d8eb8002a,
  0x802fe700264c8002080048b008768800a080146f0036e480d2097aa0003c080016f080069d00a609001e1c7fc40012080015d08001612293c9008a0f42cc000c080035900540c808a081ee230009d88002081d4170002cc815408009a314762485a20810e890001d881c82f11d800520ba24c00205698cc001e908c48000a08006d90d89fc801867f0bc00249ee0ec0018080013341880c800608100b1000120803c0803b7b0006d8806808075bb004748800a080340f00090c8090264ce4001e08005b3210b588056d3e82c000a080867d001f08800c080010d00f2d08080bad03000100800eb1003ab0802603b0e40006481e28002a080195b0a0c94800a080009702d690802c0801c5502fe588028081bc3b000a08811608f843b00001c83a00806d0f00030c82de202120013e8248f400a80800e59124544807608b58f5000018801a083a140096081127f0001a8802815c0a80030131ec80002,
  0x80083368b70c801002b2fc009c1aa23400960800445134070810e021084000e023d2800be08006c50ab564802c06c314001008000c108001eb1a286d001208001910264008020080025108003f102284100040800aab00fdf8806e0818e4b0002cc8078080078b071eac832a08162c700023880702653680018080032927a7888038080269b0088b8805208637c004808109630016a4805008032cf051e2c801e9ae98800a80821a79000f68805208d87c0072039e1000ba08017a50020dc81ca080214900603880d02410f80062080394100d2ac81120232e0008a08002a1011b5c801e0665d000a808000c101dd00803e080159b00196480ea080064103427083786e324000a20dc7ec0094080116f00ae3c809e08006550050c880a80803fcd011ac881560800af3019a8c80042c172c002cacd264002e0800551011220801a3ccd640078019f640022049398002c15aa200022,
  0x9bf40007a1d80e400043f50dc00241133ac0032080019906ba0880701cd71800b40805917001cb08024080122b000ee88014095e3cb00002080060ba8cc00220800047062df0806015e8500006027dbc00261dd9c8000a0826d4006604d5f8006608000e90800133010135013801c2e400561e93d000480808fb7009e608354080a41d008ac8803a080016104d8a482422bcf0002c40800ab5009de880900800bc3001498805808022f7000ca880180384a8002602aee40016c9ed00001808002b30066f0802a0992dc001eb63dc0002a0b8b9c002a08006110cae48806e0285f4001e080289f0c3e80804008000b5019e00800208005154ca20c809a080154301a5f8801208000df0595d4800208057af0003a0807664568400246a989c00060800557059460801e0dbfcc003608010bb0019f880720ed36c008c08062a5001b0482f4,
  0x68100005c03726800107d6c58004a0e8d5400700802c9302e05c817a0803217002340804e123c84001208410d10003008090082856d0000608014080f5cf0007288010440838002a08012af00dd7c8018171cfc0008080f8810001c48088083daad000054800e0800c6d0b30f88010080202d0627d880660440ac03860ea0a0004e080157d002864802808089f5001374802a080658d000ba0800c080049d00655880368c5bfc002c089e24017e08026c3037ab88018b60dd8007a080014b03df04807608002ef00cca880021913740016433cc80050041a88005a086789b0000d4831808008bd1cc45c8018089516b00002c80fc0ee304001c08002d7080044300c9fd00240805125029fac80560800cf10028f0807c3e78280012506cc4002a02dcc00018099f90000209bccaf0000148046080005308000c726fe81006208014b1000ecc8040023ae4021808001af15461c8226,
  0x30df40052020be0001a08097eb00db14818a08017b302b15883501e2eb8009009047800041c79d000480802135000780805a08166850021fc806e0804c2d005a50801808041330004c0802401b2380054284cb0002202c94c00540815d490005c48008080005308000c15aea75003c080346d00079480766a16d000f60800f4d4a094c823a8408d0001aa882ac007808001fd02dd84800a08002f9004f388026076ed4002a24f15800120807b770007cc80180800209080035501969d002e31a5c8007408a5661000020801c94a0280084082d4df000a2080c60820c930000fc80420800d4f0162308048080051724c0c08002089610f00001c80060800481059b90802408008db06d018801e2a7814001e08004cd30c8f0804c080004f15e20880a408021af00b5108384080085d003d28821c09af70002408040a9002eb8815c0802861005570809c5c5bf800060800ffb01958c803a17d228000c,
  0x8001a50a35b4806e080bb5b006250808202fb8c0062029d980028080fbc50025988032080193102dd6c80880803b5901ec24800c15bb5c006812a544004040f1c4004208046f9000a9880309c8958006c127aa0001208030fb03a31480c0080680300030c80d4aad11c00700c4bb400620800bcb0012d0802e08000c5080017513e48d0014234f5c003c08025f7001da4804208062ff004a3080220800f0700345c801a080374f000818809609ddbc001c080a37300bb74803c08045a3009354802001aecc001092967c015c046b24001e08db2230000488642492d5c01520edf20001e16631c0028080135700d44c801e04f36800b00801dd70e5378804c0800b1b02e4a0804a0affac007c0800c83002d0c801433004400220a93c800260801e8900184c802215f8e8001a0801d69021854801e7e3d58002a058d5c00285a26f40080,
  0x8010f10eab0080520815c13001d64801a0801df500e888802a08003df008fd480226e52f000f808000c701fba0800a0800d8b3041c48066100000d3e19c0801a08000470800449034e05000a08eb4800fe08022db000b3c8054080055175a6dc82140809b1d000d5c8002080106901df4881980395f800040c0f90003008070e5000b108020080288101f3f0804e234044009c080800f00664c8028080a7b900054c84760ec54000406a2cc000060802681000924803211d050001c0811d4d00013880060a77b4001a29e028007c080005906cc608074081aec10004d8802a4d4334001c07bd2c00844523ac041c0e9e8400e4080365900eb9c803ad65ab000020818c23001804801608031c700e1c0803608006f10fb10c801e047bc8000608001cd03b724811410000292de664801e529e780044416da0002440b72800c608437db0000ec804608000a7080049d0408c10002231a940028,
  0x805f350031f8801e12f75c00360800511003450800c0289c8001204dcdc002608005fb009da88118ced0d8008a38a0e4008408282a100030c801208033830082f88074080033531cd3080c408001b701b46880a408588410001a080042d88f80006080147117e9ec80262c9300006c0812a87000208803a07052401b20354b004f8048b6000ee363f0c004408072fd0002e4805464c42400244bcf1c00160940e0001e4af85c00840c2f1c004a0b5fe8004c080387d00e5508038080042540e200801e08107510030d48016071358000c08025cd077580801203bf1c002a08001b100c43880540800b93007b6080980801c99001630801e082382100008c803a4fd8800020083ba4300064080d00800161067fe081dc03bff8015c104cf0000c0d88c800540298900070039030005a0800e751e558c806cb599d40002,
  0x8004b100a8a482a40800be9003f6c80509ef2240076080356f05b1288014059fc001a2080f7d30003fc80c6080036d20e4d0801a0805bc90011fc8094083e3cf00006c826c2bb644001e081c201000080808a2cef84022003540c001e272250001e08009f500762c802c08039e50412dc8022080510d0049c88038081154f0008688136082e78300057c80600862c2f00017480680800df302a7e4816001fb6c006c04dfdc00aa0801c810065c0802401a1e8002e08011470050648050033f2c001c09cfb6b00000c802c0800c4127c2a4801e0800e7d01d2d0800a49a3dc0012020328000e675be40036081ef0d0010108178080028d03960080aa04e60400d0080d9f10013d4824c080084101cb9c82b42c788c002e01ef30001801bd8001a00dabc0013c110fb800382a3848003604b544001808035dd04ba04800601e250004209ec9bf000014803a,
  0xaef038021608371930000ec836009f5a402f20804ffd004de880320807c81001ccc80300720c400161ca7a8003812f5180018080097100a088805802b8180008080416500096880180a862800a01b0018002a02445c00185658e400020800b5d04a600802213ee6400060800c5f06e7308012068c94003c080349d01e81c800607d17800bc6a5170004208001c115eefc802e053c700018022c8000020813c250017fc80824bd908003c08016eb04650080140804549000848806608001b1021bcc848a53c2680344b2f75000160805c4d00e90480120eeb60002a8305ec003c15cfe400ce6afc28001008034af0899e8800e0308140064d85bec000605c988001408338000100800827011b20805c119cc8004e153434003609ef60004e69847c00160803605026268800e,
  0x800a1f666dd480c6b3b0c8001e080179f007ecc800825e6c40004080155f035acc80020804faf0004a0803c16b578001008023d5004128801408003c70044208072948604004c08012410087b480cc8141ac000639d8c00098083b9290002f08088c39180003808023830006508042096c1c00ea1fe60800e4080904f0007f0809c083627500038884ce836804020a05f938004e0815907001cc480468492a0001e37ec0c00242a7d34002452ae2c0084ab95f4003c080013d24fe04807e08000e55c6928800c0a6680003c0b2638003c0815da900087080c008005a7003990800c0398b8003808000c7054f8880540b9560000417bb18005c0407e0002234872c00e008016ed0f4144801e0db8600004238b180020039d18002e08016a9018a74805a1f0ab80068081136b0003388040099ef0d0000188110,
  0x457b000560800b29001c34804614e3f8001808d47b3000018800e080159b22066c800c080570b010a2c803c080003b083144801814b114004e06ead0005a08019db000a0c80a21dc438050a08006d91bb66c823408011f50036ac80b80fd4f40024080060d0685a48042080064102af0080260800a9300239c8016216ac8004e09c3fc006203b8a8005a952d9c00a2083744b000070803a080544101fc5c800c234c3c00480816a1b000234806e08010a500c4a880280800b5d6f0a38801e0802f5100135c804a08014cb099308803623dca4000c1258e400040806a6700441c800c080273500099c801208034c9000810800c30937800500540380106256e5401041b8d8c00dc080457700ad94808c3a38a400ca0404a0006e14ceb40076080032b005bc880da061184014e08135890003a8841a08039010211d48062080ec7b0001f0804247f1a40004,
  0x8984800100801391007968802a0800053cb52cc801a0801763017db0800c2dd778001c0801085059340808c160768000602b61c001e08002d707bd60801e08008ef0ef054802401db3c0012b5cee8004004d208005c080033d156380803c300e68000617b13c00181e767c0136080017f00d4a08198038cd0005008012730056f0800c09bc1b5000008804208002390800281009345004e0840e8003c0800f530de4a080520800abd0038048032080394d000f28802a4bc49c001207ac60000a19f794002026d76400420801e89001648808e0b1fe4004e29229002f008e6e99000050832202cff40092080153d02097881f6080a9fd00030c803041124c00180800f6b0020ac806e100006d08000a3030cd1004608009a90116c480022e17a0001c6167e800243808e0000e08006410426ec806a0801591053c1081263998f4001208025930605408018,
  0x32128006002b68800b20801e2f027324817c0800c0b008594814a08004a90e4ad882c80823371000bb8804408019b5002f50802e1e654c000610de9800020800277022094807008007cf010a1c806c105ffc00780802ce3001d1c803e1420a0003a080bcb700603c802001c42c002401c4bc001e0d95f80066146adc002e0816b1d0000c0811408031f700493880247ccd1000320800a4900ca94803604e580001e08018df098fd480fa0800653043770803808015b5007760803c603bc8004008072670087d880263ac82c00660804c8d000310808808003f50666c0801e08001eb007f44848808043ed046eec8046024978003e0629b400fa0823b8d0000a8815608164170001bc80242b88c4000e0800ab5301c48801242fab4004656e99800020802a5500439c811e08005c90cb688800e4334e4007c01faac000e0801ebb079f58803c081120d001730800c,
  0x8028db01f29c804a08006fb03cbf8808e0d78bc0006022a10006e08004a900781482e2085670003c06e15800480800e870071488028080103f002f58800c153480002a31e1a400ce01ef50022602880c002c24716c0004080011b080062302436d009810cc640022a0c7700038019a000004080005308000a703ab190018080281b0475f880a438638000c40842503000228803c03ca80005017f6e000cc080b27b0003b8800a01fb3c001208002bd0cb07080e608139670001048066032248003a080123702169c83020806e8900eb0083fc08002ef00cd28801cb90a30002a08000a70800337055e9d005a642828000e39d054002429ce1c0022080009d08004070494a1001809ce700084146ec80014081b15b001f40806c0800bc31a030881f00800737009af88012080071301716c801e0860e8004208006ad033d2c8018080024b00db6c8002100016f035ab0803c,
  0x800f4d006fa880b61bee3c003cd683140058080caed008dfc8168080006108000e504263d03a208091f9001170804809b0a000120b240400020824613000848800c16dfe0001659765400060805f3b0002588014692a8000ae080060d06c0a48132080624b002bc080700937e000744f9568007008007cf0911b880080800fd3004928805a0800a570026e4800608022bd004bf8804c08001c101bf30805008002a120edb08084080017f0aa138809408110f50005a0800e08021f50017748022080004303cd8080243281b8016e70119c01b80801381041d34801808008db02438c80f0a6b2e402440800a97147da480921919f0003470cd88005c0801b59000a708004080030100d788802a65a3240012af2c3000201ad65000ee0800407010254801e2a3b280014080006108003710b38910064cd6de8000c0d3d1000bc080016101a6c8808e08005bf07fb0c804410b59c0064,
  0x1d8bc00122c1b70000c084205500007882a80802c4100507880366bb7ec0028080020900dfa48012080c3ad00019880501cc67800fc08008f50945d080be3540cc04526286d0008e1f0764000608000d308698880cc1854f0005c08065ff0070788006080906d0002e48046080006d08002ef0c08a1001e7345ec001e08001f700ead8802608002a501bb24802a08007550feee880fa074f7c0102d67610003212428c0096080019101804080040208980056422e3c006a0800d55001d288006c0ceac004e1a5290003ed6264401da05dc200414048208001e0802875000ea4806a081f7cb0000a8801e08013ed2755a4801877d39c000c08008cb3f7e9c8020081d4af0008a48012581ec000160387b4008a0800053080038b0438010080af45000010080066516db20809c1c2e88003208186c004656f298000e176e7c0022,
  0xa8209400300508d4001208002ef1220e8808c024d70003c080a7e3007018808408009fd2873f08072080409103e2fc80a80806253002f5c80600807baf0025fc80360a7fb0004866fd40001e08002e301e7b4805a1cbd1001f8ac8620007c080169700982880782b2048002408077e100def08006080028d02f19c8032080c029005fc0802408003d100cc88811a080156b19f81482140802a130536f480967ddbd0001e0800acf0082ec80260800e8f382d38802e0802bcd01ee7c812608204eb000fc0814cad9e2800240804e4f001ae0801c2b3308000e0801d8708c4dc804c08002950eb5cc807a08002590d1b008186080f8350001f482a002188c007e8a0668001e03be9c002808b764004808001010d3b6c80bc03ed4c00400800cf1029b74800c035d840072080016741ec0880b608001370247fc801208020e7000788801e080044f0090bc800c08082bd00058c805808007732fccc480c0,
  0x22c95c00b0080008b08001f301f60d00960801c2d0008e080887e07b00086086cf130000bc8052081b8930001e0804e080030114ff1c807e01a2c8000e48025c0004082801f0001d4808a08084af011a30801405ce18000408023bf0554a08018082b9a90009f080060807f4300bc1c8012080094f00fa80801a08069e500032c80340215ac00022450200046809dcc000c0805eb70003b480ae080011b08004b1026b2101f8194df002646a249800720813d2d001164802ca6513c0012097ab3f000028803c0800025063470805408005033a710880580800167203b088050047fd80198420518005408003c7241d8080d008031db06ff60816e0800859630b4c8002080151f015e00809a031b0c000e117430005a0df2f400540c88707000004801c08004d539795c80260292900034080052f27cb58800808001eb080083f00b8290028080085f0068e88036080345500b73c80de080008b0a536082f40800347012a988156,
  0x8003fdd43910805c925138002a0803d1900b92c802e068808000c57b19000a8879240004a08017230eb684804607e120008c114ea8008a82bb140114080055177496480f40801d1b0044dc813e06718800900e9a180008080260503f658813e0801a8700e114806c08007c901271c80ae09045802280ce8780024083a9c9000190800c080157d00f8a880101d8b1800de3f654c017c030afc0052dad5a000480802875005df080080852595000040800a080872b00d4c4801e0a1df0000c4f3fc8001209aaa3900000c8030080018d013d1c80e6080e58028e139c3400f00802ff50005e4810e216710004c02ff5801e2080029500ab44807e078c6800ea080135d00874c803a080faed0000f0801e5e2c84008a0804121004800803c08019a9005a18802411fc40001808001c1488b50801e080b0050039b480060803fbf000be8804e,
  0x808ce90001e480520801349033f9080140800115080070901b4b9002224f45c0024c9435c00543cde3c014a081b343000180816804011000ea18e84400fc083d1a700003c812208431a50000a080520b798400443ab4fc0072db25d000100800053080033b1185f100f80886da100008080280800b7b7ef03080480351600002084e15700003480460801855072ff080020800bb7091a2c80b40696d40132084f22300014080f0080017f029ea08342080a64b000f44812c44f38c006a0800c1121db3080488aa9e000120800f0700137480440833f89000634804608580910000488056080007f04297c819e0841f9f00010080402c20800030030de00008080051b67ea10803c0800463250ca8805e080037737743c800603549000d806a320000608000710800119219b35000208000b5016870807e080061f1af9bc802e0801f0100a0f880740a4e7002c406ba3800a60800f47001bcc80b49785340042,
  0x94bf4900002480c2066ed8000a080119b1fb4d48018081d4d100008480c003b7840008046de400281092cc008c44c2c40030b2654c004003d524004408007cd00b0fc8042080994700025080240807d53001148808a0acc54001635b0c8000e080035b1888248034796134013e2e46e80020080c311000398805208000fb01a64c80960c2ef800327286ec001e5b9fb800e80800463463de8802c080bc5d000790832a08003b90380fc83a209e3ca700000881140333d0001809208000480801445001810802a25b39400283ff56400380800e210019cc80040cfc6c002a5b8a8000ec08007730067e880041a736000c606f59400140800ddb01a864803a0811c3f000348803008005090af60880140822e910001f0805408006df7b9f28804c01cef0002a08004a307704c8008082132b001594807c1673dc00d20800d2b03e73080ce,
  0x2afbb0001602c8740074054b8c0016080205f155f7081d6085775500031c8030083234000a080017f46b9f0802a08044ab024e4c8042090abbd000018803c080157d0039c0800e0ef474000a2e3710001e0800bb900d71c80600829861000264803ed48348007c094ce0005008007ed357e808040080a3e1003900802c08422b3000088830a0807255003ffc80143ea22400280800e5d028884804e080986b000180801a080039702bc7c802e02cb5000c602946c00745e825402580c8c46f000004831c024a2c0050d22b0c001208005991d87f0800409d387f0000188012081221100012c808038ddac0010157a64001a08091c9000410801e0803277001e148030080775900662c80041ca9c40066071b20008c0800071027638804c080049300e3d080900824cb3000090805020b670014e6cd8fc028e081e6a100088881343fab10017202e02c01f8,
  0x800a21038be080bc080014b026c7881420803be30131f480621108a005d66f24040024080102500116c806608007b50446e0800a060834004401c46c00280803a51016e54803202fd5000182c4620003608001afb06a8c805e2bdd180002db1f6c004208007cdab1210800c1827f80070080017f00e5c880380800151168668801c0800f470ed2d080c0081467b000a50806808001675521008046c3a5240006080010d08002ef00dea9003007ef78000e0800419049fb4801608015cd0bb2c080aa0800269237b8c804c0800ed10051548030130c14024608002d70a18388020080bdbb000d28802a03d88c001208010f1013610805a0516ac001608002f9080058f00e2b10008082250d0001c0800a081e263000534804e4c05900230701930001e03b98404607804ec01040803fd304e9448012080155f004a08805a0833229000224800443aa0c000608001990800359018fc1005a1bad04000e,
  0x18d41000140802b33009988858c0800049075c90816408e4107000028806cbb90700016080283100245480140806a75008df4804e0800b030310c0802a36a4d4003601d300001c08006d300c1c8808a67d784000c04ba7400060804555001ad080185db8e0004e081a81b0005648012307860008c44c5a800ac617f1000c2080614b00b3bc803c2cf744003008586e5000314804e07efb80016080074f00791480564c19600028080010114bfb082c6085833f00011c822c08005cb06e2a482fc08006bb007e8c80f40304ec0032084a3db000038804243331c001019980c003c08000e901c4ac804208065a1005c588084080142f0cc0c0802608036610027ec80289b62d4006203c760003c171fe80010088d67d0000488014080083300772080cc756c0800420803bd700040c8010185d6c002a080016f4048b0801a08007570059cc80063213500058,
  0x5f9a001160806845001d6c80de0800c31005788809c0800239080041b013241019c0801ca30b35f881e2080067901507480b40812adb00268c805e0f7f20008c080064700a408802208054d101569c80120d43a0001e080082901566c805408003c700759c803808005f300a24480be98fa300158046ae0005e082eb4000c0801d63141dec8012126558002c255070024c08004fd005d988016d95534002a07da18002c0520a000a6080025f08003b9006e950128085f61100026c808e080037102a6a882a87e0848006602cb940060c26974000a08002ab0cdfc8804e0ca7640018062de4002a59641800300803be10012d880b00800be905ec28807e6929e4005a640688001c0801ad70143d080a20cbfdc0056080728f002f80806401ba08006c066360008c0a8f88010607e2ac00080bfee7b0000048034080d6bd000834801408038e102559481c6,
  0x817bbd0006e881d20806869004a7c801e1c21f800240c2c40003c02fc8800020e9c9c00be053e68001208000e502e734802a0806f9b002610804223af2400ce249250004208026f500b57c803a1801f800e008021130019e880fc0800923a36a00808802a3f000440800ce31381a880484cf5b8020a08024d703038c801c10bd14001e08010bb00663080260955cc0040084377b00006c803035eecc002a080364f0308d080240c3df8003c08002875cb5f0802a08084cd0111fc80685012a400f44d636401c4025a6c041e08328670000c0808c148f180058080823f008b688012080003b08c604800c0806cfd0002ac803e15b74000c487aed8000c080fee900012080960801e3d012b34801a42484000480800293404ed0801208042c5000814806077e16c003a05bf98006008016d900e50880140804ed70187d0800a90c18c007e,
  0x11b39000845216080006025ec4000c08242400281aeb54005a080031301cd40805c0803707009778800c080c641000430803ad88c34004e08000590ee7a0801804fe30000808001b700c02080840f53d8006408001a5021a50805608006f701895c800408024b5039114800e3632800046334a3400fe0800a81014e4880940d42b000680894a4b0001008216080033d02f02c825e0800a7f02cd3882040311f0038408000e5080018d1458990004020100003c1b0ac800183e5908005608013c3004804802e0801c3d001950800c080467f011ec8801e0827851000084801e080010f017c40801e0800581021e7c8026cd6018000c0800e572dfb60800a080202d00d35c803008039e5009a7480720ba858001e07ef84003c1c6e540008080060d1734f4800a15a410007e08019930f296480383bdc3400060800b15039b4880280acf08008c03287001d4,
  0x80003d0e7c608108b8a6700030082ec5b00087080180815515000180801206f5c400380a160c001e1e3df00004027a0800020c0ba4009c086836b0001048018089e0c004e083931f000160814a08015670035cc82b867803404aa03b098004e09d9b9d000014803608b8ba1000040804008000592b0ec080020803b11033e3c808a08004bd071d288046034f5c003692e350000c739ed8000602448c005a081ac29000258801e023c94000c08023b10064448078080be5b0078fc803c01a8d4001203bad800180c946800380800347241e6880c0b6d1e80030186a7800460806b2300236480121ed878002025f6e8000408006f7002b808012082a27700024c800215a588005e45b64c001e1db9e00048080015b30075080f802bba0067c0802333006be881e00816ae30007c8801408009c78ef10080280800283056b508020,
  0x8004ff119fe8805c0804d8d00109080461ea17c000e500a38002808004bd003468803c08004698d1e00810e0805c7d00f0e48050085195b00005c8006080c6dd001658800409cb10001a14d494001e0800061080022d0e36c10094084018002c0808bdb004840810c080003505d4f8821e080511700677c82da030c1800120852d6b00003c804a4281800018173b1002680800b9317da80801e08097eb000d2c800ea53b98001808574bb0000388136080009708001df0951fd00b0ad125c002a080047f0ac05880b20457ec0006092810500001880fe62bea4002208165ef0002b880080832855000118800a08009250203dc8014080416b004c7c809402729400149675ec00660803b2d001040805a26db6c00280745a4023a02875800848285400330080098f0688e0805c0808fc90110f8806c43d2f000280e760000687d6e7000060826b7f00013c801e085bb80064,
  0x8000a708001250204c1000608002f9035c1c809c0800b571580f48038080092f01e974805e08018ad001ad08014080800300bfa8804008040bd000648805008013bb0018e880660999ab9000014802a0802275002f18800a08ef14001208046c900fc30812008016db2369108002233584000a0811bfd000168802c023800004e080090708f9b480a2081c6ed000b2081c6da766c00680a7bc404f8086c07900002c820e144df800080ca838002245c654005a080df9900489080b405e608000c0896407000030800e08072b3000784803678117800343c3cc000960825add00066c800821a66c003009c98c006608083d7001d088060289f18001604d09400da4b5db80028080016105f62880140803f37000440808806afb0022e08000a301c77c81c825a07c033e02300800520800cf700675c800e07cf28006c080215b008530801e08052970006bc80780805bb1007a5c802e,
  0x29f5801084c0f08001a0800f0b024ea480060a8a0c9000008801c044f10008c0803b450105c880240498d00010089b3a1000030815211d22402580804339000ebc805808002e70205bc8374439b7c0010080017f00981c8032080016f7e6580801ec6a5d4001e0800761538dd88052080d77b0003b4804e080006d08000c1055cf9002658d4f400a20858307000118803a08017e9001d64802a080028119f9b080080b67a00004209d78000c0800239050f40802c0800493057ad8804c043a70001a0810e07003aac805e0801e710017a0803c08122ab0007c88032080006b04e2fc80ba49fcf0001c080008305fec8809c202860006008052c7001c2080660778d4003008003131f0374804808001f302172c80300805d400321efbe000c601b214027008054b30025fc84e408068c50044c480b008002cf1cc1cc80040800fa702205c801a085b2d700019080040806d2700415880ba35d75c002a,
  0x80675101132c82460800bb90ddc2081d408027af01337880665cb4e4009008f47e700001c807e3f6dd000520800e5768e08c80060806521001920801acbbc84006008091bd000a64801c080010142a0ec80420800e5d00a8f080f03efcd000120804cfd000e94803c08008ef30a62c805a080007108002d70d2601006030bdc000560805a0100b00c80100800017133ecc80300751bc0006080353b001e1880546e3460003c0c37c800240803c85000ea0801e080fd85001314806208019a3007660810c080004f5e3f088020081196f0023188010b2e40800cc4eeb5000300503700012185e740048031d94019a100000b6eeee880044a28c0027e511dd4018412681c02c60907c77000050800c08253390008a8807e0804453002d9480100b628c000e080dc2700022080901da7c00088080061f02aa508114080185500cd3880240801cc9047f40803008009f70de1e080380707f0007c,
  0xb99058006208046c700259480460804d810038b8801408053ff009ec0802804ffb0000201b1c4006c131f8c001e0804b070019288072405424004e08010f3006c58811a25f66c002803891c0006085458004408001cd0127c0806091c600009c08000c51c9cd88022072c0c00300a410c00840da874006207f83800a207d09c016c035fdc02de3ec9800010080016106c9608060225120014a08932770000cc815208030230057b8802808031730087188008080aba70002088022656574008a08036230221d080c6100001d20d12c801206d500004a08303df00004c808ac21fc800a20803419017f7480480237c4006002b8a4001e0aab1800701759c800500807dd50092d880161a2af40006167010006808011a100100080b408948650000388064080043f01d2b080f008385cd000090802c0800593048e788276,
  0x800067029ce48040082c10b000054806c08017f3001374800807a72c000c02b3f40036080b983001420803cb9baa8006a0800191028bcc802003c4e40042b4e0300004082b17d0005888410080366b00c1188088019d2801e60a0ac4000e01bcd00078a67d80004208167890001ac80c6082ea93000a90800c0802867032a3880e419b430001c080137b030408805aab06e4000e0850a2f000088806009c0680040080521301fed8800608002839b8aac801e08034af001e0080140cd4d8006408003a100a9b080140802ce103cde8801c0800c95001dd0801a02ae6c007e0811317000280801809522f30000108022080640900a5e4802c1bc69400345a90b40006080079d00fb40815e080098f0351ec805208004c1009ae085001498a0001208002f502121480701e2e74000817fd2c00280802f45002184802c0c7fcc001e020cf80006080bb690002448052,
  0x801f9d003e108078098e8000e0bc98c0007e080078d002d2c801e01a30800588e5d6800d80800e8f00d8a8801e04eb0400421a2b4800320804e790003ec8072080fc010005608016080049d0666fc8048072e640048080d261002b2c824e0807bd3005a68824c01d66004564f3d24001208001670800581022971000a1bbf340062080134f00e318803c080013902f780806604f844005208420fb00021080020b94dc00100800aab1bdadc80cc08078530002f480540801b310252e48036080052f01a1c0802008013690065008054080285b002a6880fc1c08e000a807b1d00052080017f08005db00bff5003c022d1c0084080f58d00027c8048080a65100017480a80800119080022303fd5d00060803577006f0080242be588008697391c0244081297d00072c8132080042d0705c080da4409cc004c239cac00ae01bb88004e08025430b8efc802c32962c00100805a0d0056f480bc,
  0x800eb1001dcc8028021d44001e080103d0021608030b0ff40004e080028d089004801a0801a2304a4d0818a0e4e04000c0eb9ec00186c6294001865e3ec000e6ded48001e205ce40016080001108000ef0e5b61008608003ad005144807c1f71b400620800b5d056f1883d8081f139000748800a1918bc00ae108a6800a408019ab0e3090800a0800d13001a34802a9237a8003c080127d078d50809e343844001c08191dd00012c804410c12c008e3a0bd8018e0235e400220c0498007a79388c011208020ef09f0c080380803ee1003910806008018b900163080161299e40290080016108001b7025b8d03f408001bb01a5a4802a080006502c568801408000e50106a080061e40ac00640833b9b00005480482f0184002c080029504752480720a39c0007c0896b8f00001880b61000053c00b3cc03665975000105d4050002c082ecb500038880c4,
  0xdd8a0002a2a4814002e0800043080098f036331006c0805705000c78809c112fe0001808005d10089708060081d82d0010b0838a3bc8ec001208007f7026208805a08006c5002c04806608020e7003a98801808011390fa038802caf6d900054089c48002a02d46c007e0829baf0002a8800c0ae5e0000ad47f0c0060080065b9817d4804a01dae800880800c7300fdc88528080011908002cf03e62900142d1e1000220802dd3008184804e1da51000140805e45000c588072080089f00ab64800a1b2df00008083620000c080013704df688024080b6e1001900803c1f7318006c2e8c1000180802c77000e80801c073cf80104080a5a90008c0804608001df100dc4808a08688010000608066044e44011a08005a70083a08128019810000c08003a101a608800a08002bd1bf2c480200c868400420800925799d60804808016390cd73080d221337400c608054c5023ce083ba,
  0x80058f3f84c0807279c95c002445ef4c0218cd694c00405ea994002c054ee4000608013670212808034080954b00c828815608091d9000624815e03b53000280800af302f2e0800201c6940022100001d63943880020855c7300008c803c92f39c009a03d0380006080089b00cabc802008087f70005cc80ba8a4ef8007208c5f401380804643001d0c802ed33128001e080cde50013748072cd38d80008037688005834a1480002087329700012480940800425741954811c044bf4022c0747fc00e60800d2d023d7080ca0800fe90050048006300a500074155bd800d606d7640002744de80048080102100519880c00809c01003968815a0800e7108d93c8018c3750c009008020fb00de9c800c08699c100003c803e0800ad9013210819808000c101388082ac85bcf800541905800072cb07a4001c080015d245bbc8002,
  0x93113c001c02e38c00320802b6d00125080a808002ab26354080220800445096f8480080804f63009bbc80480801fd30040cc80c608001a300c5508012080134f0012d4801608005cf006a80807419805803360800a6709aa74801e0511300054080009d08001cd1aacb9000a1370c4007e08caebf000078802a10248c003008003a9281b44807812edb400d20804a4500249082e8080006b098460808a0800a3d03bd84805019f0c4004c0f435c00060800e950079c88006037d34003e08008332f18c08010080cbd5006a208158080646700d55080300802a1d089b70802808006df0030c0802c0802c6900dad880180849e01000188800c0808eff003520803c0d35b8004e080994100031480ca080008b768108812e08009250440e480a872e00c01b6053ba001a80804903003c30801a986f44025807ede40048080030100768480280802065003624802a026ad8005a4f2ec4002410a604001e,
  0x422b800320806ef300034480180eb45c002e08e8a8002609d0d2300001c8064178f5c01920804601003e708014081aa41000548810c0801885001710806220e0cc00a208225b90003b88066080082700246480f0080848300775c800408001df02049c81b2c6a1f000dc080c8e3000678805c080003d080028d0ec781003608082330037c480460402480014019ae0004c08010390093d882a8a5a5e800d808189290001b8800a039774003608001fd03f528800808013eb040778801e33e92c001c0801c4f1686cc806c08002f5004ecc80c807e0c4002e5f220000246f8178004836e2f80192080610901706481c8080058f020f1c81fe080025706fb588002084becb00041c80101d8704007e08018b926bc9880683396f800062782dc00120adc4a500000880a60808d9100039c80140302bc00180800cfb07550c805281441000620b87b4004c080035b02a2948344,
  0x81d19700064880021cea94022e08e4c804ce0800745003a4c80520800265022d588012081723d0001bc800e080011b08001e70357b90010618fd8002c4a206000060800df3085454802e0802275108a08801e3f31ec006c022644000c080229d1088048030101b14001e11a8d00020c515b0000a08084e30104c48018082a3fd00009c803601ae8001320c3a440006083252b0001b0806c08004930c2898801a01d7c4006adb6ed0004408058802b008003f50062e880440800af1713440802a10d68c001608ea40000608008210039cc801808280b700039c802604c888002a3ea70c00a802c5c400b2047c10000c080f5f9000e88801e080169f002d3c800c0c645c003e0d8bc801d408048e5000b2080600a64e000de08d9c91000014820808021850ba1bc8012080043fb196f080240874e7b0000488024c1296000121555740222,
  0x800125021930800c080159111008880322a847c003c08014b1000e548028080444b02afcc803c08103630000e4801e080296500d3388026330ff400ae080132d1476b0800a08014cb029604805408035c3012b1c800e0805f990019b8804818e7b800a61f93d4005408005810e3fdc80240800d2b0f1cd4804e05f4f0008408003d700caf8801e0800083080009d15e76d025803fcb400a2080571f010cf8812204866403b80800823004884810e08000e9012768805a2837ac001e080018d0253f8802c080ff490033a0804201ba640006080074f023ff0800c081b26b000188801208002e3052364800c6ca9cc006a7560d800020800bcb006a54807808012791cb704804e0804be9008a08803c44e0600052080017f080035500d8cd003247b8280034080ec6f002f7080300f3750020c08142c900215880241cfb10001e0800185c1e2ec801208008bf053e108046080021d192ccc80960802b4b0738a88056420bb4009a,
  0x43e9000320800067449cec8016080161506b8e0801e08009498855dc803208000e908001b719d8c103043103c800240810d110000f0804a2adc9c0036081fd87000890809a081cfdb00009c800666d9500014080473501aa2880040807603001f80803802d170001808012fd0020208456080663100ca3c803a080a2a9002940803c0800295052788806c5b27b000022cd56c00a808035ef004dd48028080023b080034703a40500020801dc5012db88064080022d0de30080a4196c58015c01f10000a00618c00024080049d007ab8807e0859dcd000054801e080051708e7408038082241d000410803c0800805094958803c080023b11d4608094080079f001e18803e09937c001c082b3c00181a39f4001409cb54000c080b5bb0004cc8100080092341600481220800a3901dc90809608001c9009fc484c89cbfcc024008020ed05754480040801a1100261c800e0800115080017b0114d1004008016bd00c930801a08009eb002b4c8016,
  0x800ddb0014c481340b155c01a2080976f0009d880a429e1c00166080009578d254801e0800f4d0e548880620800455808234800a080007f7b2460804e06ec04005c084e5400300800b5d0123d483d0080023912b3dc80500805b4b00729480b82c502c0014082508d00010c804208003ad0047b080280801c8107ec00803008004071722608024080103d001ff8802a02ce5c001808000a308000e50f19a5001a08023830474a0801208181250015d480a2711cb80162080094d063b7481b6020218001e080267b000ca48058082043d0000b480a808051710007d48074072b6c00d00ef214001206a0e0001e0816cc70000b4801e08ac5d3000078803c01e69000da200c44028c9a43f4005c30907c002e0b8ad00038af7c20009a0801a0300d6d4818c3ccd44009e5666d80006511b4c00240805245001d3c801e080763d0004488040922428001401cf6001d8,
  0x15f140002a080051500a5ac80044457c401ec08045f500828c822820b884008408010f105331c83f6080ba53004848802008aaf290000288094067da0000216d26c004808001eb01aac4800a08768bf0000a8801408002778e9850800c518af80054582350001e0802cef001c3c801813ab0c003c08023e300068c801c03c834012e0275c8012a080059900cef4800808056390279c480b8080123100b0348066d31b38011402b11000aa081bd2500085c80be08000491ba440803c0b5e7800aa08004430bedfc817408687f700007c809608173a70014e080ca08028bb00984c80aa080048100654881300800d8d7429c8808603d3fc000a080334700b9b8803801acf8018608002f500bb54808201a8c800380800859071f38800408001cd0eeb00800e080085f07892c80160802f45000b28800608023030c993c80261003a000340816f3700232880120804d830003cc801a066fa00136,
  0x949b4803c217d614008a080245f057bc08034085f25b0001f8806202d26c00fa7265a0000c120af8000209a1cc000608000bf0376188040080195b03106880868456140024ab0484006c2ee584010e110a50014807dbe000dec2724c00020802831001e2080423d967c00044f560c00060803a790162d8802008006a1084cf8808e32a5c400249dbe9400140be7e4007208b048016cca19400204a5286801580801e13009e788196080292304ce9c815007f04400320ee95800823aaa840002057b30002a0801607001c9c803601d2100082072a8c000e03dd3000c60800f4707ebe480c65917d801140803b5f0011f080580800d6901c800806e08025cd004354802808b10400a808040bd013614803c0800283054bdc8008080057700485c801e0801de1037e408178031c500008,
  0x87975300002880124d788c000c2216a400c608004b1085b20812c5945f8034c0801edd00a47081500800ec3108c30801a080156b001a5c806008017f50213f4801c10365c000208000e3011c608048082452d000250801c0860880036080110b0010bc805093685c001205801800340805e9f005d00804e35a63c000208000d308002dd024ee100180815a570020b0808e080023900a53c800eae39e802440801675005f1082600cd430003a080013767b6b4802637b53000480802e0d01c16080b40800a31001b58800c222e20001c082d62f00007880a80306a801d00801229048bf88070121db801fa0957ec500001480e4bb276c006a08004490895c88006b6789400182ec02c002401e03c0002024640006407b018002a2800007c21fe4c04208006410a4a60805a05bd4c000808020a1016654801e6c076000522ae25c00cc08852cb0000848006,
  0xc81e4800780db158002208097d9000f5480ba1c29c000120802a6b00132c80240800d2b001e9c805a05c160002c6ead18001614835c00748bc39c00640800f6700be8c801e080011b080089b00f2d1005a0248c4003208005950800815003c29001c080059f0085e08050080358d000ec080100800481aee760808a0800a39029754802a08005277321f880120800313b00124800208ee7b100001080f60800e2f006d4c81560752c80106230a8400240eac54006201c8a0000408026350292c880200803bf501eaa8804608f694047008deb4002a135b18002e080076100c8ac803204bb380028986d78002c08000a308000a736e9510010080019104395080cc085d7db000108806616c9bc00360808335000c008086080b98d0003c481d208001b100a770807e09aa3400120702300006208d4c0038965174005e0801f4b13e34881620f21cc001a0804087025600800c,
  0x801b910afab8800c0801a03000f30801a080316d00e254801e0ce36000d20800bc30253b480660800ed11d6950808208a414009827e60c021650ca70013008008c30eb89080120fb2d4000caac0f400080800f2903631c805415fac400220801391003b28800e0805ba30042dc804c08084af000684807841ae6400680801f0d000fbc81d20800e2f00cf6082ca086d61b00005481700800a579160f480fca2cacc0046081013b000df8800808212770001b880280801ead005d48800e080d247000af4801002da8c0170045c44007208003fb030ec8811408004ff0a9b2080040803925011f8880f608008e11af49c818805206c002808017bf0012fc80267c9e400036024ac4003a11e0e000146dc1a8004e045fbc004008006a10109748042080023922f24880380839f430002188040080a76f000408810808130b700013880783d165801a0055aa801da6b7c940426,
  0x8034bb01cee082b2085a09700005c813e100000d080006197360104a408006c505267880902063d8000a0e3d9c00a24530c00074045998000a092d07b00003c803c100000dbfeadc8012b74938000c2cdd5000140800bb7004588801c4f49100002545344002208047c3034998800602f5bc00300805c0902a2ac802408052c7006774801a080035b00cd00801808370d5000790803a080026b0b9d24800c203e8c001204032000320801633018e4480be08064390015c0802608015112a9824805e1d0dd80248086942b00008881c6080417b00cf8480b4080122b0011c484860801ad500214880685097e80004080041b016b308054085f335000228802610462c000c0804e17000b8c803013c0cc001802c1bc000608004432fc3a8801c0cad10001e87630c00247ead94000e0804681016730802eb237f4000e080321d0186f8844e053fac0018a26aec0012,
  0x7a9ac004205287800c80328e8001c0c5ac002ea080faab00275c8120080371b03fb44807608005b3005dc0808a0212c400060334e00050088693300008080d80804b1300131081440bca8800b208003e50e76cc8008244fb4003a476be00024066d38008c080091d077000804c20eab800180556980032080049321c25c80103dfeb400d4a361540010080139f0051e4806e080e017000a108004081dd5b0004f8838c080043f00d610803c0800b4700575884e41eb610002004b8b0004058b3f0000e08022e1000d6480b20804b6d02085080960806d73000f3c806208000490800071287981003c076ce8002240ddfc000c4e6c3c002608045f500fee080a601de44000201bdf0002887474000081466f00070022fb0002c23ece8007e0803c65036ca4800c08024cd05bd6c801e80a6c8000a080041b0c7764819a,
  0x80103d01138c803432a144004428f474030008000a307217c800a0806085000900803208a741100001c80ea0800e17170428808e11964c000608002bd556860802c081bb830005f8802e4e546c004e5b5f30000c080163d000ca8809659192400f20f65d800d20ee1bc00ee0800059042c48817c080052900c8f080fa15c62400a22867580152080a603001b4480e408042730032cc80100cdb0c0018080195b002eec803c0804e9b001c14805a0f86d000c808002cf09ca0081fe0725fc006602fdc80004213510001808010870a2f0080240d54c800600949080098080b0690002d8800a0813919000eac80328a9b9001e6082031500016c818008016151757d4804608085eb009d68807808021a1000b28803e080313900095c8042036b7800d60801a1701860c80240800107143b74803e02ff68008a37a974001608040a3023778804e080074b002f1c8018,
  0x582d4004c3c780c0008068a34001c080044902da14805008289270000dc80300800115080074f01183501000812e4100134481d6066bb0005e74bf5c001e23b3c8017495c31000360dd33400a47af91400040803eb900b73c8002025250002208000490800443095cad003e0801e0b009a1080540800595013888801e080143b0039c4804608139f10000c080600800013080011b305701031e08001cf1a81ac806e080028d0fa29880280800b8d00b5c8801e08003e500d65c80500b8abc002408005771e45dc800aabc1e000a808018e5027990802a14541c001a0845bdd000118806c0805b2b000890801e08003d70062ec804808071fb0002bc80040803437001ee480544a56a40068036a34025e080e4d3000ce882b208aab4b000034802205430000260800b3f001cac80a208006830027d0805808328310003c0800e080353b007f5480282d6624000e080015b0a5038801605b7ac003019b4ec00d4,
  0x4086c002c7ba33c005e080002908000c119e2d100480801915001680804408d9e37000038801e340f340048080011500cd6480400800b3f00e7e4800808977db00004c801608098c9001110802c1ecc580144085ff750000b08394080010d080042501c00904283c6f280012055c1c003a08030b900648080329854b4001870a75c00460800409604f208116362b6c000a0a19a000140800f6704de188016080017f03caec807e0837f000602155b0002c517b58003427d530004806f6c0006e08003f5080048100a395002a2af590004c108a38001e0367a4004801f32c00380db7640024080004f1ae544802e293ad801520802f7d002eac807016812c0008044a04002a0804a5d0059b08018080037700ad0081f236ff2c00dcb5dcac002a0800329608e50809c14566800620b62dc0096080035516a8b8807c19509002ea,
  0x342eac00140f358406f407506c0008080357700a214801606d920003e0800ab5055a6c802a0214f0005821c4e0006608ef599000024800817cc14004c1b5a54000c68822400140ef77c004e0802b3f00101080360801c191d4af4804e4512f800180800aa98b63d8808221e55c00320801933007610801c0800115080048b01300901e2347c5c00460c3d0800ce12541c001204415800101e1cc800440801511010fc082c21504bc007e0800101080025903b7c1048808012b5262ab080540800529004478802808002f900f888800e456c2c001c08073c1010cd480aa052fd00070080357105e6b0806c08035c3005118802c080017b08008bd00c981002e,
]

theorem S0 : RSFrame.seg 52065447000000 52065447999034 0x410404104110501115001154101141414414154510144105041040110005110044104041544005040044510045500404014150105100041010410504105401054100101015014150551104500455104501145411004104140441004010004500544515045110100105414044140101105011454114141540014410104111400504005114411144114040144111441114004144140045010444114050140100404104541505015054154140541004400014400144501055010500105001454004150504115045140050000110015114151141504404144511005114040144401144515505050511505515554155545145515555115555545555455154155554555555555545505555555554555555555555555555515555515514555555555555155555555515555555555555555555555555555555555555555555555555555555555555515555555155555555555555555555555555555555555515555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065446991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52065447000000 52065448000000 52065447999034 0x410404104110501115001154101141414414154510144105041040110005110044104041544005040044510045500404014150105100041010410504105401054100101015014150551104500455104501145411004104140441004010004500544515045110100105414044140101105011454114141540014410104111400504005114411144114040144111441114004144140045010444114050140100404104541505015054154140541004400014400144501055010500105001454004150504115045140050000110015114151141504404144511005114040144401144515505050511505515554155545145515555115555545555455154155554555555555545505555555554555555555555555555515555515514555555555555155555555515555555555555555555555555555555555555555555555555555555555555515555555155555555555555555555555555555555555515555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065447 * 1000000 ≤ n → n < 52065448 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065447000000 52065446991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065447 <= b) (hhi : b < 52065448) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065447 52065448 RSData.cov b hb hlo hhi
