-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065389
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:03:32.972938+00:00
-- url     : https://prove2.me/submissions/77e25a4e-bd57-44ad-9a19-7de4b5532c7d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065389. Every even n in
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
  0x142f5000140800371087ff880d26c6eb40024080cb0300052480360802ee700bb9080400800da3001410805a0805dfd00276c8002080645d000268813686997c000e084041700013080d608049ab002d54803267382001a2080063d002ea4800e2b60c0001c08000e903358880ec080546d000a30849806ce0001c60802ce90081e4800c180000b44703c805408287fb0002f4807405d32c001c080ddcb000c8480380801bef0248b4800a16ec30006c091d580020187b68000601a284002808affd90000b48050b9acbc001e080005308000bf057941007008005fb0b7ae08048a4013000aa08003fd0078c48028081507300138c801e5ddb90003c0809f7300082880a809c166b00001880560814011000e6c8084093be8f000014809a08016af001d40804e0c2a84000c4aa24c002c0801e2f000bbc801e126e3800360b5ad40024080028d78b0d480280807bc7006dbc807a080a1ab00e3809604,
  0x80457d001dc4801808031f700324c800e08003f1ccc028808e036dbc002c0806f1700f68c80dc092f233000024801a08006b9002788803a0f383400aa08081df011090802a06cb9c006605323002ec0ccc1802c408002e30108f0807a08019511cc064823208000350562688032557f84004e0800265007d78801876926800040800337d93e00802a0801c4500cf6c808485b42c00140819bad0000f480240cde640048081bb2d001054801cafbe94000202bd18005808088ed0131b880864b257c004e08001015985d08028323ac0004e080dc610002c4802a310470002c0800c5f0029c88028081239d0010c880f008000ad2e5468c1160807b2b001e7c82c823b05c034408005951645f48082295e0000960800bc3023c1c806e540cb8003a0801e4f016c5c803c1cd5ec004250e9c8006c080199305c6d0801a080711500430c803c080d7a10065bc8006080079d0d85788004,
  0x235440008080010d02281c800c21b02c00280800061042a148452080029508003a9027d0100ae080011503673c81a2080173301da6080500800761133e40800c08053b9008ab88058080170f001f688012080016700adc4801408012bf000fac804608030a9000ba0800e2e0804002e080358001eb7306c00180800dff005844806e86d320003a08002a10735b480267d7e20000602ddb40186059ba80100080129700e9e8802c110e7000040825b37000828803e2565d40046286fe0013e08004fd052d1c810e2b43e804d40801faf000ba0818e080b4f700902c8024080023b0077a4801608000112dc2108002080181d1daa0c8012025eb80016084a20100039c80146b785c0012311870004e51434c00364e92a800a80806737000758803408005a7002eb080a29ebf5c008c1c466c00600801f1b001b44801608055f3016278800208f1ae900001c800a10000e933fc308006,
  0x8315eb0000b0806a080a32100908480020833cf1000118802212ec0400544cd67c01086538a401a609b420d0000108090089a1000465500bc00a4080327701f64c821c080229f032944803a01cc50001208255f500027c809008002dd026244805c145bec0028c41b1400380800dcd0c4acc803608000b3080010f062039002e1254e4007a08038dd000f8880c40809d970003f081ee0800059080006d0302a5030008057c500152c8016573d6800120800959578fdc8018080016108001c902262d0018081d05900033c80660822c55000078804a080015d027184807208004ff1b60a0813290934c000a08002a5012648801e2c4b1c005602bc00001cdb1908000208000b508000c524bc7500520805e75001ce0805a5fd6cc002a50b308018602dbdc001e0801f4b000f3080084cf3c0016001d40000f603d464002018f32c002e0802a9700067880320800b03097e1c80460844de90001c88036,
  0x5ffdfc003c092acc00440813feb0001dc80ba080586d011540800608039cd00079480040800377083e2c8036081d9b70000c080e0080034704e080800687764c00340824421000ec4805aa6bbe8035c08136c700136083ca0804e17000f3c802c58f47400728d9dd000160801085227f7c8090080092331611c80080803d730005548060038eac0048b47864007608001eb01324880540d521000140809e2d00f56880580410280002064e34000a1a4120000c0800679003be880320a94440018021f4400ea080095f9d48a080ee07f6d4030c0800a8101c3a4815c082b3c00f0a8d7dc01620800f5b007b3080089f86c0000a080010f08001c901bfe500180803e5700ab0c802c09877c0006080098f00a018806c0cb54000480810b95000d3080720c349400481dcf2c00de081e761000080804c3adc8802f006f1a80004216f000008,
  0xc1a82006001c1ca00014080b867002d5880b408003cb0146508012093107500001c802a080084102cb18805e75174c00380d9564001e0814ced002f9080103d30b000024c3214002407137400180de8a400de01ff480028080c203002598801801e4c8002008011c3000cf8800c0fb200001c7a36b8000204703c0066083e4430002c880ccc67de000520d9314001201f8780066035214003c080076101190480324c013000deaf592c00700800ab50d7e44813214ca30025808001bb1296c081ce1787c40080080005306acfc8154089bca500003c81ce080acd9000f60808c097ee8002408007bb0c4300802a0800bf507e43c805a08cf41f0000288034080042d2afab080020802e250471f4800a9c9a38001a08008bd0221b4805e3ad7a800c808002b3006f8880124cea0400ac08a072300008480140801f9d0117f48010,
  0x83360500005880280ab918008409192000140802543000958801c063840001a0800463007a0c801608002cf3629a08002043f540016080359903b250809208003b300d08480040f7524007208001e78423a0803c0802ec30148f8805c25a7b000480803fcd002ce0806408000955a99d880300e9d18026c080042715a9a081980801e4d003370827c01a0080300080403f00aeb8800a082b2f700020480120800d8b029400808ab78b2c006e378cb0000403dbd8002408014d500b9408018080616f003a50800655ffd4003c080065305a66c806e01a4700006098264000a7779900012d8bc340006080013d019020807e0800c5f003a2c80aa05e5d0001c0806731000f18805a0b925c00205a688c003c082996f00013480c602d4a0000a3c63b400a2080179f003e8880ae080042d06e5d480060e00a0001e03dd04002408003f500a26c813e,
  0x81564f0003e8804e077c9c004c081bacd000b1c8006080406d05a25880084c28780004080183705f2b0800c5e9848001805758800183c667800204abef8002e0804be303431480b6027d70001c154a2800b6080631d0072f48028080564d003ccc805a148e180032080048102c48c82ce28ce1800020d85b402e6092122b000018806c0800125014040815c08000610800089643909417c2d1bd00004d57e1800aa08070ff002984802e080ae4f000258804845a2d8000c08007eb0a9b30801415de28005401f7e00054039118004e080baf10001f480340800aa90047c48014080ef2f00019c800c25b33400cc08014a117daac81ba028ed800de082185700009c808c0bf32c007608402f1000168802c08126a70002f0839408065530008e88284098f1f30000208076113ae4005008012cd00142c801e0806c9b001228801c08122ad000d2080140ebf7800c0,
  0x31b8e40066080023b027dd087081234a00058274710005008038d50010d0802208093dd0091a4801a5bd548007c0800871042060800c08000e508001d30c5ef90068041428007208009a90ece24800a08007db548340801e0dd3f4004208fa0000065eaae400140803e2300ea5c809425d3c4002608045d9037d98803c08007ed094a2080280801327064b90804e118e0c003808122ab0001e480100807a4b0022ec80a2025ce00006089e14002006f89c0016080067f002358800802d848004608007d3009b64800c3b07840020080054001c0823687000fe4801a086579b000128804041c47800e408000f149e300803c0829e9f00016880ae0800859030b64810a0802e2d0111e8842c0800c2f15814080fc08016751fb2d8803a01d034006802621c0058080021d080023b0160bd01ee0800cb36200f880cc0800133080019903032100720cccc400344296e40054d8f6540002,
  0x80c8ef0042148046080b1730008b8802a08000ad08000b308334d001208015d701a970804208001fd080023300d435001a081e305001108813007d0e8001408024df01ba90802e021714010e080ba410009d8804a0c688c003a0ac1100008042fe000720800e5900863c8078b7ca1c0100080010d07abd4802a15af38003e080007f0468bc827a06c1f802b8039588028e0de12c000e0800827bfeae08060096fe000040898f80026138184001e0800b2d005a508018082f60004c08c0e99000078803003d6c8000e1b70f4001e62beb0002a166dec001c1246ec0062038cc0001c317e68006808013d51ba778800c022960006aabffcc00020800ae5001f5880b4080e2d30003a080300fa000004604697400020358d00006bf47b400540801e0b02eb14801e080010f080015b046881009408010252987b8808a08009a342414c8104,
  0x80059901aa9c8018044e2c001a56a1b800cc08007cf0141a080520800595194694801e052e00003607a4fc00140393f4001e0800241032390817808148c30000c081ca17cedc0016080000b6da28084e008001e739f3c080200805eaf0021808082081f26d0000e480060806ff1006450801208037c9000e6480324da2f8000608001c900a15c8060a935940064080089b0641f4801208028df0ddc10805414ac780026082349b0000dc802808017c911844c80320802225051dd88016a7f22c00080800bc3003dcc802a0800ad900153880c0080004f0800119454a09003c0800a63012d00801808aa9630000d080460800cf1007f2c805c0800ed500b6e48186020a800004028ae80044422210011e62043c001832c844004e0800133080022d066be9003c20a5d000802b9eb004ce0805d130160248042080b2690027d080100810e2b0000f0802a080031d106be4801e08003a13b99a0800801bdf0004e,
  0x4407000480795c000b005b7e0002e088a1c00c608001eb029328807808004c1012948807401e860011208018fd011b74801a0800b9307b74881500237980022089a84002c0bb2f19000004808457a05400c602b2b801868d8eb4002a0204380010081bda900052880a8080243d00076880c80800e7d00180882ca02ecb40094d85784004a080035f47bb6880280753a80012080314b01fc14802a08114a7003000808a080708700bdfc8006137be0002408001cf050c288014080004708000df06e591002e080009530116480a2080007f0800277025ef100b00a26c9100001080be08000618d4b9c8126092280d000018803208d2ec0042c24f4000eac197d402fa7cb6f80286080058f03951c806608004b100a7a080020800139015ecc8004329e4400a495d59c00760324600014c81068003408006fd0052b0805a9f831c0032b21818002e,
  0x8008db0c6f14816c06dd4c002a0bf0100012919494002608001f74b2e4080124e934c000a082d0a70009a8800c0800a9900be5080200802897000ef08034bbb7380050080c767000ef88022096097900000c8048361e24004e08015912f1438802c098320005a22f184017207e46802cc632d70005203a94400720800c0b060eb8803c1fbff0000e0a039c00186cc6c4006c11e84c003c080020b106abc801c080155f0066b480600560dc035008089270120f480949a958400182648f4001e0803e2900127880380800c3100228880940830e9f0009f0804206501c01b2080130d009e3881780805fe7001848804408002f50651b0802a44035c00120801d7d001438800c080c95f0023e0803c6a7168001e1b1a3c004012f4a40156080072708bb0080de080032900a77c80ce2887180060088582f00006880304f9aa8001c,
  0x8000ad0a4d30802c080092b0083088058917e3800020320a400d004c5b400081090dc00720800829b3daf08036d7fb9c009008002cf00505c801c061c7400200816a230000d4806039d1b4004208007ebaeeeb880280870d6f0000d880120803bd700aa9480120672f0002a052524001237ae38005a17774400f2080118d28174082380806c5f00f2d080ae0802c2f001a4c81f4d85d2c01a802118c001418d54c00284c07dc002a43f8f0005a0801a9304aa9c808ad1425800de0800251085494801208269ed0008b880725fc964002608242b300057880180889bcd0000b88010081c529001ba880e408000e9036a80801a082a347000b0c80280800083080010f0b22e5001208008a508d07880080a7828005a080238f081844803c08001df0c3fdc80de0273a00438071cb0002a08007b5009094803c099064000a92a99000080802db30018808312,
  0x804549030498802008013f90185d880ca020eec002016f3fc003a3f5a00003e04344400580802303014f04800c08030b9002c0480060800265165f3080500802da100299081ae87b87402960800c9500137880521c296c001a080227f01a09080b209ba22300000c800c53c6040062075af001d8080082700834081340a71c8000408001c1034fb0801a080193109539c806402c64c00a2080076105e0b0800e080b7cb000484801c2cb7640030087702d0000b4803608004ff0054f0804229aaa4004e071970003e357e24001e027088002a063d34006c08089110079cc80226f1758001a080032b00d4bc805a12a34000585aca500086080298f0026ec808850ed7c00f208012b90019f085461788c40004083963d000444801e080023b00c3c0801808143470008d0802a08b019b00003c802c080028102179c81300809eb300018c80664dd07800b4,
  0xa3c20000208974a7000064801601ce900014b20478012a085428f00021c802a0800f6b0b2da0801a03e794000c080015b00abf480ca0800029080017b221881012e174aac0004113c7c00c008038b7057e7c803e08003370251608094120048003246e68c00d20800287016fd080dc08015370ae58882004a7ad8003a063f24040a2dd8700006080cf7900042480180803f59000394801008017b300120c80020800fef42d990802acf742c00180801efd02bf6c802207c938000cba4590003c2e8078001a0a6f040094226aac004a363398005202133c0012084272b0000c080a895c310018e34a6ec02a4080266903acbc806c0807af5016dac800808006a100274c800c0561ec003a080980b001f6880aa4fa114028e0829b550000b882560813381001254801e021cc00030082477b0005a0804a031d840018080541900038c800a,
  0x80b5af001a3480c608024790011d080a40f6ae8011e080116f0014dc800c7e092400a2a5381000b04e683000ac68af1800260800abd140a14804e79be3000660979ccf00001480b208000491792e0813220bb8403e4085e4ff0001a480f20800125025250800c1785e80018064b98007c0895b000300800059048b70804808179f5000720801a08003b901328c800c01aa040030025ce40226bf0fe8002a080184902d3fc807a08ac2000880800293005790801a0801843044dbc803a0800d8727ffa880260800737aee2dc804831843c0096081248b0027208058080015b9e4b70807236285c01280802f27009c2c806c08008cb07912480960811557000f6882e008002cf41dfd8813e0805723000594803e08017cb05644080dc0801db304e3d88012083ad7500018c800608000ad0800209056c29000208020a1002d6480d2080223902ee5080220de1bc00b0080087116c2f4824cafb494000a,
  0x8000c50244c08034096d98038c0803f6500134080b411dd18002a94ad040004d07ae4005408019c701ef0c801a0843cc70000e0802808286150001b0808a0adc1c0012080e5cf000348800e2faadc001e0629c00078080202d023ab080306412900082445c2c00300ce4b400da0805597002758843e080220300269c800a080064d008da8801235dec4002a446370000608a3540030080b39b000d2c800c08755e100003c801e0c0d50002a070df4001e02b500008a08240bf0005dc823015e65400be08005fb0595b080c208131dd0018ac806a05bd88001e2d1c5c000c080af33004cbc8020080a4d1005414804e085c0bd000098802a08078d300c8a4806c4bb65400301c325c0004094bb6100000c804a0801c8b136ba080400800fe904cf2080260950a91000014805e04fe18000e080ff7f00280c801608001af2df69080e60e49440034,
  0x6226800e6374f2c00d050115c0032080510b010f48801008000a7015b28800cae7590001e0804c210004ec800c097896d00000c801e01bba00050243e0000a0080006b02f34080f0a44ea001ac080975d000758801c38bd10004a1fe314004e0800d87140e608066073fc402a0019f84025ea1d088006405433000900801d950027f08008080e8eb005ba0807808013672e08d0803a595b3c005408160730000fc800608175510019c880983ecf68001601976400680802ae300a91c807208000430afee8803408001f3211b30803654dc2c0054329034007e02afc00002085961100017c807c08000ad21acd48018029dcc00240803ee1015dbc801e080445900c8108024080512303a098800c5890500048083fff50002a080f0c372c0004275e7fc0048080455500338480921809b800520c3c6c002a9ca8300128,
  0x6c4c8001a06a8ec003a081aed30014108020cfbb100054080bdeb0003388096080028108008230077cd001079944c007a080af9f0001e8804293116c000a0807d5300045080de080be7900083481220812eb100037081ec0b2ac8057a2472e400500801a7b0cbabc801e730868001c26e110002004a7b0000408038cf048c488104080015b086500802a1391ec0004075e4c0018080100301fcec8014080108733e444807e0800e6b0035f0801c0ea618004e073f8c006c08018d10082a4802a08000490374108134042f98000a0646ec003c083fb7b0000e4803e0818a3f00172080fa08021c702817c80d415a60c0034081d42900117c809c0800a9f00ac4480442db45c016e40ebc00252089fb9900003480360808ac100c5f080160ba0fc00302e233c007e02f56800960b9c7c0002080076d2bfd18808e2074ec00aa08042b500261880e8,
  0x8001d3041194800a080922f000570804e08919c00320991e6d000010801e0cdcf400284c4ed4004e0803c4300070880180802b6f032d78801e08056890005c480862d6050000c0800449028618801608046f9034584803e0801a1704cd9080a80807385008b0082380801c27000c3080a239d65c0434273a240088c775ec0026080228501724880ee0808fef00ab5480da306698008808086e9003b58806c57bd30001a35c17400047ca6940006080d20d0056e8802078a208001812c2c8006a08001cd030624803225166000400807dbf00102080140808341003fc8804608000e915adac815008008150601bc803e457c10007e04398404d246aa900042080576100129c8002080030108004bd005b190040081a693000198806e080095f01c54c802e0800355094e308138023e80000608004a336b25c8038b1a0cc006a3adc700030118e300020d0fbb0007c,
  0x85790d00011880c00b6be6700000880880cc5580006d64e8c000803eb3c005a081942f0008a880460d3e0c02305a50ec00466aaa00005a080008b078f2480c001b8ac0036080247f0057608182280e1401840800529027c84833c10de5c002c0fd4a400960800737003c38808a08a2fef00001c8012080020927a2e0801808338110004d080040894a53000018806e31f7440028101d84005024c53c00ac596ba4000c0805a0100606c80480800287009354801abf5f180012786ae401260a0af79000008805208311a10002f48018081e03b000fcc80140800bfb003f2c803410a694001e080078b274278800208006a10087ac80482acecc00727f63a0019c0d2078042e24ff2c03b404402c000608043f10164d88012043bbc003a08000670adac0800c080c4b7002898801e08023e3014964808a080ede5000f7880180800c5f009eb88032,
  0xf5fc000480800017080015d255e91014a080070911231c8082080067900e26880c00800c076be458839e6e5894002a0ae088009a64b60c00440e386c001c08412f100029480620a77d00034782aa800e40805a5b001f208014080010f04f7f8800c079ae000640af0c8002a0b352c000c01d43c0012090564300001880240bc7c0001e080016702427c800c08000250a6c5c8068047cb400060800419006a90803c0815c1f000118801c0800139414ea0801808003cb08005cb0083d1003c0839e8003e039e5c00be080045d08004fd00984101aa0800be104275c81ce357510021e568edc02e008000b50be80c8020080f9770008a4801c0363e40054080bf710012b4800e080038b08007730074990096080149f00175480840ba6bc005e080047f0477a880122572ec0050080cf9b0006dc801208000471906408018531f70002408005bf318aa88034080285b0437a08038082fe61000430800c,
  0xdec0c005408011a10ef214804e73b2e8003220095400160800c0b0089e880020803ea103d1ec80d60806ee300022880561264cc0042d95c3800120809ce300145c805e1551d80078080010d02e6c8802408000a3029c40802a0802e6f0800ac8032028ca802ca0802659034c348010080002919cb8480020800b15007610806a855edc000244fea80172080013d333c548048074c640578bca9dc002a081c5bf0002c0807c106038000227e69c000478234c000614f370002008018710ff6d0800608016e5000b5c8010080034700cfb4801e04ca280054080004703396082ee0802e7900096c803e080914f005de8805e08008e10034148006080933d000b4080680800c11015df08012080028300fd6c800608040b10066408024082a983000658804640cbb40026b5e260001e080832900034480ba1f75d0020a0caae40016081b227000150801a0801bbf0008cc801e,
  0x1d320c02d0080015b045154801c5f62ec000c2e10f4000e080011908002a102a72900780807ea700b3f88016505dac00140801369106ae4801c08017bf042174800c0817d2f0000b48036111498006008024cb006b5880e408029e900aef082be039f6c01940800119245564801c08d29b90000248048080085f0048fc801e08001eb080031301edf90014b7d0c0004c080166f0ed378800808006ad0025e880900678e8001e15808c00160802275006b1080740801223010658804e08012b3000ea4804c1e8724003c080018da9de8c8102064e1801fa08039bf0129d4813208000ad080015d0525a1024008000a312106080340589380030080120d3fd428804409e21000060cbe4c009a231e10007a75d064029ecbb1a000fe08025bd00d4fc801c0821e8900026480025fb678005a0808ddf00027480100803edb006a2c8030085cec000c0802da900c7ec80501eafb400526b2f680006,
  0x8001af020ad8801a08009f52b05a480360dadf8000a08075f5013dac802c0800d855abf4480f624f9d0004608013f9005124810803bba40006080158f0aa08880060720cc003cb344ec000608003b30cded880d43299f0003015a6d0016c08030a90015d8806e318b6c00a80353fc00d801f31c019e06a82002c46f62d80028083137f00007880540801d75000de08090080201111d2408060203b8000060800abd0015cc808008005c9057014803423f064002006830c014a033b18001008004c116da48801e05a09c00183562140030a66a94002608212ab000100800aaf179c00560334c000580801edd0018308030080001f0d0e3081040800f290043a883d20231ec007e080074b0050688004608b80005c0803d430591288028cc5178001e080005310a4b4808acf883800380af50430000088040b9ef98010a,
  0xbffa0001a08040870005b4803a343f3800060805cbd014ea48050bc621c001832c02c0004db3d5c0012acbb1000020936140006080063d0096e0802408018850488f8809c08002690159a0803008000d30646008016080172300120c8014096285f00001480283ee914021ea1896003e80808fd501281081100800c5b12edb081e00807207000d10802435ec88009608090430105048012080046902cc7880ca04293c002a0275d0001e080082108487c802a121da0002408004070543a8801208002f51c8bc480422d2eb0008602770c0028aecb7c0006bf7918000e0800eed00194c802e080001d4b1050806c08014b1001e48801e87bb2c00621c7708004008012cd00c768804a080443b02215c804808069b501e104805a08005294bb360837c08000950592088210080392f000438803c081d72b00069080720817d290003e4801e08022850051f0802c9ea9380028,
  0x80127300258c80180800d8517ccf48122080018d1b9fa080c04ccca000160823e27000984806208337eb000230803c08081802c40802851001e7080405fc9100062031484005208010af033e88801a0800b2d027b54802803075c000c080bf5d004e848084082e1c50001ec800c0e13e400120806d7b003948800808012470bc3188034087f78f000030803e0800c250044bc800a05b3e003964b024c00301b7bb4004a0800cc701828080240800101026c78806c18886000fa4fee4c0164c8b654026207a6a000e01c2d60007c1186f800080801e4f0bbd78800a036114003201c2a00054160808000a581acc0006135c18002602479c0028bbbdd4005a0aa358000e27ff34004e3df6d0006608b334021408017ff004a7c858808002e7006324810e080003b08000e5040dd100cc080006712bf288038084f580004,
  0x801693004e248002920fd8005408032290094608036080018d080028301ea25006a0800233011460802c7b7148005a080098f46250c8222207170058c19eaf8016a029fcc000a08003590604508018080243d007aa0805008784ff000040802e0820fdb00021c802cb3fc8c002208139db000a9880320800e7d0a161480a008015b5131de4802a081212b0000f0805c0988d80052080043f3e127c800804f0f4001208000bfb58740801208a0e6700003480162953b0002a0800e5d13c3d480446e963c00c008017bf001534800a08001d3206580803808002e706e3f0807c0809739006078811618284c02fa05a47804e0080404501b14880288ffef800629d43e400a6415518000e084e27700003480044c632c001426789c008e08010c1521670801a14b43c002808219410008ac8014080bc03002c2480346b4384000c080048b0065dc800e1e4048004608026cb01a1848024,
  0x9cfa2700000880d20c03ec04680815e47000554801208f3a81000050801c48c1f8002a08063eb0030fc80022b0b8000160800935003864801a314660007605234400aa0804d33000da08022531354001e0813b89000120801a0b780c00723237680060188cc8007c08001990549f0804e08006850029f4809642ee38012c71c73002a6093107b000024801e0fe4a8003e08002ab0c475c80040800527306c6c804208039b3005fa0800202a40c000a0a8d0804e00800a31295068805c080170903fb30800c0800f4f005888804e080014b08001fd088cdd002801da3c00320801ebb0713988030080050900e6788012080033b03216480467381f80038083b5d90002d880303083680070080486d00e868806846a1e80066be909c002808046390008348030080150b11b6bc8042080ecd70014b8801a24f6940018034c1c005808530690000548026082ddeb000a788016,
  0x808ff900347480024a7d30002808006650c5a00804e11964c00320800d13007f00804e28b70c005a08028d9003890803008001b1080025f02e7b1000c080008b139228801c0a5300000e059834006c21df7c0082080007f08000c10b1829013408001331bd7208426080034701ff5483000804b07007154808e0802383048648802c0edfa0001c5ad1e8001208026ad003e1c80660801ff306ba188012449e2c006e0812c1f0002f8808203b844002c0800a8b00235c8006826630002a08190cf000e44800604ddb0009a0802eeb00129c80020b66a9700000880763241a4002039460c00220b4378001a1a83c400460800eb122582880180d885800427260840024080063d2617a4800c080051758f35c8024080035f01833c80420801393173b388036080163d00f8f4803821223400be0e3370006e08008e1134014801008005a7b8e44481620b3a9001980833a0005c,
  0x8002e70146b48070193e6c008408125650001ec802068a87400100857a9d00021c804808028ed01e93c807a0809f7d0035d8805e08000a7080069d02472d019a080085f0029a8801008094e10020b8805a0800fd1000edc8036080e16d000198800216d2e401cebacd7800343e1a50002c1215b800100266b8000e08ca1bd000074805e08040910586e0800608003dfcbce44805a08011a50071a0805608022b700d67c862a080008303d460800a080061f00a4ac803eda10d0002e08001330438b4800c1afea400260239b000120808b07010bdc811e032130005008000f10d8cb0801c6268980024066ff0002a07803c001e3c7bc000361ab1c40024531b6402c6080002941b180808e16afac00c03fc96c006e0633b8001e0802e03004dec800608002810080c0807219a32c012608002a138b070823e0f4d4c006008029bf0922ec81681e642c0018,
  0x8dce4d00007c818a055d88016429a70001f60800329004c2c8134315964000c081e67f000f14803ca4da1c002805051400140800959006f2c801e080017500c6e8804852c148001003556800560804e850125b481cc080014b01212c8086080baa3000238802a7aa56c007608003fd02002880180809280006084ffc000203e968003c083633b000050803012e5f00108080006708000a311bf0100340305880126080229d005b7481c405b16c0310026fc400180e62140042add690005408016e500136880380804f49002908804c080934300dd40802c4d2108003a08028bd005634800808b211700006480540806db700fde480180c7b1c00be080008b0403b0805a08012bf01ec0c8024080024101206c81466650f800169ae5f4007e9dde2000aa08177dd00104c803606dd20008a0808d5f00033483ba083955f000178804c01c9800026,
  0xbcb6c007003f84c000601bd50005404d1d802340803481001140800c9087d800020801b59000f048024080281f0a7e9480cad4afa800cc0818b9f002610800e100008b061334800c081de130002e480221739580038080003508002571d14d9001c08006a3019650802a08ad2c002a07c848003e0806c290005e48054080020b00916c8180082ecb50003dc819682f5a8000c0800035080004fbb08010020157f4000600da900002a08003d138719c8054080843b001534800a0801e070007b08038080263f000c80810c085237f0000a881bc41001004020800b150df794802a0a16580020133b28006a080b4e5002604801a04edf0004e738cf4003a0792c0002008077d5014300800a38f4840078234264001402645c000c08026c301e1ac8036031e10000ac90dd40002080366d028438807008009efb2fab881320805e0d002d6c807208000fb08004b1011251001a,
  0x80065b0061c0802e08002ab9fcf9c801e06fa08003608006a10e5764804893b0ac000208ae085000088808a080a1fb00337c8082080045d00d4d0808a080092300294c801801b4bc006e0800a7f019bd080241926f8030c13d810066005d2f0000408000b308000e302bed9001a08003130ede548094080668b00081c8086050560001c0d99680014080689f006b80800497d598002c5dc0e000220802c2f010a4c800c1f914c00120800f310206a0802a14262c000617cdc000080484d00016802794006c027bf4003c080052700804c8002080064d0c04908018080004f070780801008002090162608018081f1f9000390800808020e70089e0805208046c701014c8126445a10000c0802a550016f8803c11ac60007201e8f4008a0806fe30002b88042080051100453c80140204d4006a218c5800300800649811a88839609494402de08d9de70000208012,
  0x812b99001a6c80f608006fb1b5c68806c08003472196a0801e04f4cc0070080016108002b302723500260806bbd0002c880ca0864ff900009c829c094f64002802fb44009808007cd003b1480d608000490ef340833884f470004c08000f10142988060c113880024b69310003e2c86dc000a080064101d3a0804e05fba4000e08003f1009e6881080864985000248802a08065b900e36c800a0800fd1585cf080304ab770004a24d49c005a2e37a8008e502374001a084e68000a080a1a500cef480080806ff500029c80283fa3ec010421d4fc039052597c04e0023ee40034080015108001af047875006e8695e800046bd5d0000608005170c579c8086080154901668880100805d95020508802c08000e91c7e408010080220f018420802a098e14001250827800a805e818002a020d3c00080c3cec0040080010d0114e4801408cc0c0006,
  0x22e18c005608004c7732fc8809a0f9f540008d6e034001c2ce11c009008009f50025a4801a0809517005518807e08000fb0f8c44801810000bf1a189c8040083998f0000e480387e2c0c00ca08009a90406c880cc0689d00068080403f014ce08048085cb0f000190802224033c006e080019900d6708082080062b019fec83a808ba4c02a60ab1b000148569180018081028000c651ce0001809aaa1b000010802a080021d008b24801608006f7025a70801e42c59400f20800095066550803c0800c770040b8804e02171c007e08008a501a480805a08006a30bc24c801608007519c0720808a0803b71000ffc811a800e08000808009ef06f9f8807e0866f0b0000ec80220801a2300694880244d37c0036c2e7ef800200821ab7000128801208660a900008c804654c978006807ee6800240800d030c6ca0803001ac80002a044ee4005817256c008c,
  0x8133e70019d48006080e0d500715880240806b0f008700800e0812707003a1c80ae62175800e202cebc00f608051170016f886920ab85c00e408000a701e4c480e40800371016c34807e580c18000a06d9740032c24310001c4406e800500e39d8003c0800b290023e0801008004b10126c080180800e6b01a370800c20e4e80008083767f0001d8800a026d24001406ce0c008a0803983000488800c746180000a0ee704004e01a6d0003e4d558c0084082c94b000094800a04b048001e068f9400380801c8d0126ec800c5cf384008e08064db000c18803c080204d0008a08030051480003e0800971087b24809a0373b004080f7bc0001e080458f008a848098080317300890c82762eacc8017802a2e8001a080092f12c3bc809a07e330000608024190008f4801e08001cf200e38800e4df194000a0800fd34cec188072,
  0x807859000b94829002b6dc004c09bf3e900000c801804a70c00ec43ed6c001c5ea3c4000c0800dc7318dec801a0801f1b002558808e080690d0067748020080015d00ac5480b80821905000e64807890057c003e083bbfd000050822805552000e8081e4eb00183080060816e7300288c807208002e708002f90386a1007408035bf0428d8809004d5880036042e84001604d940000c08002e301d0e880a808001fd016ff88030035508004808004550800595003409000208007b5024d84812a18c270003e080014b00be24850a0b6c0000240800053033788802801a3e80042211854004e082072f0011b8806208014e30010f4801204c0a00046045e7c0002080026905df7080a002931000fc0800a6310b168803c5851e0001a1f036c00100804135002a9c802c08009f700163c80340800949002f9480e408007370f58ec8032049ba0001e080013d00bbcc80180fcdcc0010,
  0x219c6c018806ae14005831cc2c000c085498500003c819295a2280006180000ba2d6bc816e08019cf003000804e1f839c00142c638c004e8db9e000340801b25001bd8844a080c499002f1c8002080010d0800139011f61003008001b7062840804806a670001e08051d3003934801c080006771b8e480c86f953c002808003a9248c048020173864006c080a3c70038cc807c2800003565dd4c02c4a2034001808001cf01dffc80d233cfa0000606158c000a080009d08002ab06120100aa33390400240800a3d3d30fc800a08001b1021ab080920801c2b0134d480640801d95000ec4803c0259a400020821f3b00056880240800eb7006f208006080397900d4cc82bc080188f01d1cc801a08019ed08ba3880340781800048080229f006ff0808a080019908001df03a6d50044080425b012aac803a0800ddb30ace0805654d45c00ea0802a010513e081cc0801a0502db88807e216c9c002c080121d0103848004,
  0x70fb800060cac7c0024330e9c003a080052f66edc080440803dc9000488801203b66c006a4bf5400032023b64004044e94400380bf2201000004804e080966500b5d0800a404a9c0038082e8cb0004cc801e0811f7d0022d0804825a0800034149a7802f412ddd00050ac8fd0002a0800edb05cd8c8022217038002604fb3400ca0802a13007de8821208dbf8500007c82da08a8f1d0000c0807e08007db013e0c800e0805b3d021338800401e660001411a688000c5686a0006c0802f4b015c6880a2552044003008006a100e88480b8073b2400065c72280054039fc000440858ca300020881f81ae41800b42857a0005a080011b077794804e0559d0000a5b221c003c08964b70000548014088279f0000ec800a080028700b4d8807e08343e5000804802c0e46ac001c100002f4bc954804808000b30cf9b48024,
  0x8006df01051480ae0800af33adec0802809e0d0002c080159701046880580d93c800200800071042de880300fb6f800400541f800d208e19400060800259006b58800e1a3bfc004608e05eb0000308162bc8b24005038948c01780631ec006259072802461e53cc001c0aa5b2100000c80441cd6e4005a086832f000028802808000b5020328803e0863da500012483b2229038000608036610004a4800608089390098d0802c08052c70008f88030080160f00cfc8807608006a166db54801e06bdf0000e04da640042080467f001450801204ea24002e1f75b000180804cf10007e0839008001af08002bd045241007208001bb08002330109ed005608000ef0800355014051003c0e51780016085462b0001ec801408fd7b300002c80a008005d10233f4804410eab403f4499a4c016a080143300aca080246cbd58001c0800025080015b1bcde100180806a0700f21080121c05840002,
  0x1a54d800102530f80032080076147c68c80601ecb3c004208011d101d510800a155acc0026442970003c0800b29574418802ecac0d4017a298f68001a46413400f408005c91c8abc83ae0801ab120f37080742d4c18005e08010a31bd7dc801a773378001608000f10dbb1c818e60ec300048080c9050028408048092c199000010801c080b07d000a98807a080019900e06c80103e637c0096035c2800d43c2dd0002408046e5020e78802e2dad04024c03d0bc00086b95f4001801abfc005e07642800841a08b000085aa1c000d861ff10034c08003e500433880a4080198105f810801c080048b1e2aa8801e05d26400780803fcd000384800e08000c502c0508012082eaff0001fc80160806539000ea0802c08052ff0246e88004080721900060080080e60f003788545000064041718001e2fdedc00b0,
  0x8006fd4ebe80800208001f71427bc829401d084000a1b4d40001801a9d0000c68a85800087fe508002e0afe6c001a4ce8980022108b7c008c0811791000434801c0801697000cb4807e08011590117a8813a0835c0300027480be08201b30002288084080222100699080e02fc2f0006a07a28c000608004cf5b293082a618cfe4000c0801d3503d734800810ba7c0022080f5fb000b88805045c4a800e408006df00d610804ea94dac000609881800be43c17c00ea01daa800060800c95002f4c814408003d72c3fdc80aa0317f0000c01fa68005e08000b5080010f5345c500380800b8900148c802a19d7f8007608173330006548518bf03a400c608010f300391080342aa098003608154ab000c2480b44166dc0002057a30001e08002e708004430058ad001e7d11a800342ce830013e0aef9c000e5429a80030,
  0x8000ad080063d033c850102119e20019a08119750003c4829408096d100592c831c080352d0006248030080565d00948c801e080042d0f8f1080260810033002b34805801c104007a08001a5057800800c0801ba71953288028029058009e082dc1100008c802a08002650063f8807e6164cc001808026ef01030480120807d4d003598806603a2d4001658ac40007e080205101bbac805cacb664000608002bd0052008004a21d58001e080b6e30007ec803e080017f05aec0802e080004308000c5118a650138080477d0027fc811a0801b6b02c7c0801808009fd644610824848ed800292ca380c00020b0f480066072464006a0800eb144c5c8804e2fdaec002a086e980008080004f080059307e7a90006558094001220a8f800120803d97000dac802a2279b0012cbaf98803360806ca900272c803a0804d81000768803e083ef8100052c802e0802ba306f900804407ede800100b8db8006c,
  0x45c38014208014b70c6d8c81da080435700f99081942701b801de0f891c00a20408d8005648973c000c974a64009432889c005c08014cb0036ec803055e89c001e1c9ef8002a080092f2c69ec803cce5aa400340c0b4c000808076210003d4803a0523b000360800047080004954fda5007a054a90012a0802e0303171c801a2f16e80186080e72f00128c804608024190fcc90800e0800e2710befc805858d7fc00f2055b80056408c4b8001c0802f83025080801e08002390156e4802c080062f0151648036031a80000a1b07a400cc06f63c003e08001b755cb388010080999b0088688008061fe8005235684400541c51bc00360d33500018080029513c440809c0800de519f5d880363e3de40002021a58008a8f9bb400e80863ec900023480186c2a8400de08001af7e2958808c032b900046,
  0x82a16f000bf482c010fb340358080aeb900198c81e20be32800520806b390044c4801a080077302cfb0802802d3c0000c08002b3080037701996900080845bcb0002a8809608058ab005c6c810806146c01480800199033444802a08108c70001088006085e07300003c804a7b4748000608000f10c75748012080ae9b0001a8800a03102c005031ccc4004028a5bc003c080a1110002f48030046c44004e0800fb342918080b60804b250003d4815c12966403c007870401e62b00f00010080786100f8708008080c59f000b208064082ffbf0000a8801a08018350193948004060a5c00320801ab9101a8880be07b81c00020835abf0001b8801c0816f690000c08086080013d4025e48082250fb0000c06742800420dbccc001e08002ef019398803008029ab0761e8808408006d9006db080320800eb90038cc8028080025107830c801e5be78000f22b5424002e42abc0011c,
  0x1787e8001e0800119055e9c801e08002b3195ff0804a019f54005e0233a001f80809fc1006ff082c40802d4902c808812c2870d000c008096c1000270802a08013ff142374800808036050009ac804c072f54001808005819739a48020039fac001c0807fcd0014948044019dfc001e08240d70002a880180800f0d41727880585d1c38002626d4640036080b3090012108058081a0a10007e080aac65adc014a1618d80154024d50004202ab6400200804e3d00517c803c02ba0c011208001d309dfb080c20340dc0208080228700171c801408005abcd556c8016080ca4b00511880de764bbc01a008000e901cdec8090a35db4002e994a70000e0800a7f0ac1bc80300807a9b003b7480b20818fd700051080360810c6900381c803803377c000a080082953aa80802c08263d70005a8809c0800449a7f8908052081ca7d00012c800c080042500bb2c802a0801c1305e7a08042,
  0x11803402280803a13053b24817e0800d8d00ebf8802410b27000188a3de000200800d8105f3e0802e080001f08001390942b500541750ec000e5d0ec00006080662900be84804c2caa74014a30a728002a083baf7000084801a226e8000461f74b4005a08105cd003b40802008016d3004600801c0803b89046428802a4066a4004a0800a3901b220800a0378e4005a4ca7a800080800d2d0013e881ea51ecc402b405243c024a0801e2b00bce8812e33e9b4001621f810002408001f701dbc8804a08001c929c77c8028080f341000264800e0805d55000748801e080046301898c801e080645d0026b0805e0ddf940056080043f014ff8805a08009fd06bc8c8034089c0170000b4801803e2d401281b8dd400160a1940002a080010f02049c808c13b07c0030b7d664000a1ae0200140133220014a0802e9d0006ec80ac08076630129b48006,
  0x802851000804808008019b502a55c811806332400c6344c7000261ae324000c0801ce1008f84803c15fe14000a081fc1f0001e080786191d0008008001510171d08046031bcc005c600004017e0800b650019b0801408007ed055b088006080d1c300056c8018086265d00011c80840803565000f44809a088f7e30000908096080010f0d503c870e331908006208001df0fc86c8006082e8fd00009880188b7c38001209338c00180800281006de480102800003cbce74c054045ec40024cabad40066080064706efe8807e52a004010a0a42839000008801c08241390002108008080134f066800801208000f1db1dbc803c13d70400060809c9d00e698806c029080001c08046b10462a88036c6954c00380804f0900058c80700800da302679c802603a840003c080064d00a708805a0806a870009748342100024101b4d0814402d8c800a608003c7008cf480064b8d900026,
  0x802f1100096c801401e74c002e0802027000c7880260859f0f00004c8076083cef90000f0801208257a50001ec8006080015b00c660800605eb3c00020802fcf03427080840f56f80030080215f002cc8804c0800373005790809608011f517a15c800c08001f302e4dc802a080268f015078802402c4f0001e08c1207000054802c0ad9b402da08136db00013880020360dc00760800455540be882be29180402b8083d25300003c811008053db0042ec80244794bc000a09069a3000030803e080002f1f8f4c800c0806f9d00145480060371f0002e0800ad90346ec801a08018eb0024e08070080018d00c840804e9c6594002008046d300ea3481006c69b4002a0800bdd00c5d080080800305785e00808403b858000a6dca04000c0800a632df0fc80420801d35001b78803e049da402140243fc01c4b1373c021a0dfd58001204f7040026080f1750000f880b40e599000e2,
  0x7dfa180074100001708000650c9e0100840ac048020a08044ad0498c482e2994f60034e0c96ec00240920db500002c803c092deb300001c802208000c527c780806e4cdffc002a0812e41000190802889ee000072080059f03cabc803208003fb8f97f8801c08055510013808006080048100750c8036080060d004c98800c08069b3000e70804210f2fc001803876c0006080059902823080480bade0003e31340c005803228c003e0800713145748825e080032b0ddd4c80d0080078b062cf480a408001e728516480fc0e771c010e080014b080035b0310c10310088f5870000608054080280d003648801a0a6bdc0016b49fd800120803775000444807a1c5700005e0800f5b00aa34803c02ebfc004a08c2905000038812604cdb4000a03a2a8001e4a439c001e1f9260003c08093a7000a0880d40805ed90005c0808a080025101de5484a43227ec00b4080a60300166c8058,
  0x64db000063d2dac0040031eb4005c0535ac001643f8c001ac07d07800c6081066d003e84823e0800db70079208152080052705dc64803a0800b5100883880a210d5ec000e08c0311000038803608107f9000a04805a0255b800360804283035fe4801c30690c00980800551003c44803408045ef040b6c8030236a9c0060080013908007d300f51d00ce08076b50003b080a808002a5015f80824408003a11a0cb881340d81300036080179f0013cc8022080ab0d000a20802a1f1f94006608000a32c7fc0800808010fd000d70802a0803c6500908c803a080018d08716880f802b0780078836ba80016080a71500614480de080b5a3000360806208006bb048454821408003fd020e5c817a08033fd01e3c0800c0ea3d8001408027b9018400802e715ecc001808001df00d0bc8038085c551000224805e080079f4352b8807a1ade7400b808009773375e48006795eb8000808012af001d188070,
  0x8026d50019b4848c080094d021274820e080175d002d7880860802d3b005da480180828def00040c8022089648500010880140718c0004e07c18c0004188c1c004a08005ab537518800a08019b50d3a348006419e38004e04c95c002008045530035ec8030081013b00388480520809a570002e88044ca8e80004808161650000b0806a16281c00fc081a1e30001d4816e08725110000a8803c0b57d000020f5a8c000c080134f02c42c804e0801877080908800408172390006308170036e3000584ae980005c080bd6b00014886060800da300a8f4800a08006d3040578800e50d364006001a2cc008a080cdc1003e988010226cc8002a0800649005064801e0800679103128800802fed8007008015910225d8804e09f8c3700000c806808659ef00004c8012080181d00a52880220845c0d00006c805008001e77d78d4802412a3cc003a34f608022808002cf007b48812c0c42c00008,
  0xd8725c003a03bd4802244200e000220801da700c0fc802c0801a2101d17c80460ea82800986741980012086e4c0060a083c40046057d38004e1b126c00380d804c004ccba74400560800779d63be880120e0ce400160848259000078800c039ba0007427fb1800364b433c000c0284e4001004f68c00320920900018080016108002ef03134100a6080ebab002f94803e0b3022300000880b20801e890013748044308c2c002a0811cb3000118822808054e90067b8842c08020a1142b7080729a80dc0076080067f0195c080480800511003a50808a0800eb110c8b4813e080005308001bb3fd4a1004aaa30b4006c080065b002a8c800608003ad297d888004434520002a0800f7f1c314c809004d75400060825ad10004e080140800a1f5ffbe88030080470f03f2488010448d2800420c9abc00500811e910032748028080c8e70010d48074,
  0x8001c13d9f44806e022b7000520883740032177cf8003486ebc0008408051890007c880080800ceb00f458801e15164c02bc0ee92c001a46a9c00036569abc0010c1257c000208019310758f0808e025d7c001417dde40016081068b0045c080180543f000060341f4009208004c1003f2080d20800593004cf482b00845cf1000054838008023dd0384ec803c08006bb02e514801e0acfe800284435380018133bd8000c0802b33046050802a0d1ff4002002bf54000a1d497800ae100004f3ed8c48144080749b0072e48044062764002881a9d4012e081336900247080120eee1c0034080205f009c2480020800827044440802e0807f6d008cdc803208001c90800301019f01003408001a35ec848805001f088006a08000c7080031d095f1d0360080d0ab0057cc82f408001cd00c3fc80142fa154001e0800db7215b58805e4953840020,
  0x833b0f00026880060800d4f00196c815608008e1004330807004b99000aa080048b8763bc806008017ff034a5c81fe08005930031a080f60491a4004c08017f304de2c801416acec001e2a11d800164531bc00d832496c005c080274d0044fc819008004a901bfe480f208004fd0039a08178080048b06831080360806c67012504802a08002ab1703d080563c0884012608001dfc0f5388004082157d00009080060ab09cd00000c80140238cc01145ca45400b8026e8c02d80451f400e80807e9100ec34801408012af0074748012109c28001c080003d080017f40b5a1403203005c000408a4740032096a04b000010804c082c38300043880302252e8010a0801565007cfc806a080075556eb9081a6081514500088c800a02d45000420801237004d34805c081e34f0000dc8162080224b0172d080b80801a4d1408e0805608021c700430c80225493f000f607701c01940acc1c0208,
  0x800ae7732c2880065b066c0064080031d0151bc8068a135cc00e2180000508000498cc401001e0801d53004d94821e03ff5800f00801fa501fe58830028089800e80814fe700046880443c91f000520800e2f1d6f1c809818760c001eab71c0001e080049304db04806a0801079034cb0800cdaa28800662b21bc001408083d5001b7c80040fba2400560396d0009a08035ef00518480240823de500035480300801ef711639482fa080002f08000490db8a100181355700020056db00064080118100e9e8800808005fb013898800602457400360807fcd002b60800625bb2c00580800aa907ae74816e9ef11802f4080263f0016e0801a08026b3003b9c800c12cea400060801625001b68800c0801da50084d0800a0800bcf005604800e4f48c0005401ac380142081eb0b001824804808002f90354cc8002824500002e5871cc00ae084738f000048801a02bd2c0066,
  0x132ee400580801cb516fe54802c080095902584c8012862af00064080048106bc28805a0430740030080481d002db4803223b3100120081cd1b0000d08340080142f239010806c0800373049fc8801408015370108d080ae57f73c001603a9680012080078d00b394809c05e974002a27fee800023bff5c000c080170f002b64807234385800240807db70007708018080039740c0a0806a01a094004e02e9b000841f2be801500cca38002c080366d03d93080189f5cc0002408027b30007d8802239b934006e118b980036d17adc01cc080007f2b383c8002096350005ab8bb9c0112082dfa30004f882d2089ea5500006480ac0b5bfc0104d521c4005a01d840004608000972104a48066080450502ea288012a604f4002a098b50002c08685c10001488042082a137000be4802e2104f8002a03f204003e,
  0x8009d92d237880720f3c7c00b2080800f000ba0810a0803413000964819008053fb0009cc825a0903d410000288148108f480068031a68001c01c02000142528f8004008000e9080038b01b169000608039a70147e4801e5e7e50006e080187d26d1e480660800abd01661883300c12880078081b00b0003288016080b1d3002f1c80260800a7b0f52408066c7e82c001806b8f400120d496000be0801a17006804808cc14924011a080026918c1b880282468b800140804291004b20805e08006470e58cc8072aa52c0003e02089c005808000c508001010219cd007e0800fb503f498802a080016701f7ac801808bb559000024801e080463d00733880743603d00154069e8802760c923402483de764001c080042d1147ec805c08223f90001ac8042080bee70021988004108c3000380807f3d0029e0800455b07800bc080013d01b52080461484dc005c6c7fac0030,
  0x800373023fc8803030aa3800103df308001e63777c0132142b4800dea99efc001e084ce4900030080080836fe90003708030080b599003190804c066e5800060800607209acc805a08001330163c8802608016f9000e0c802a06e9d8010e080144500cd3c80461a9af0000e0802e0100430480580b3d0c005a01c5f0002a2fa39c0128ab7e9401b07c1c1402281fd804006c1197bc0106167868008c08003470479e0803004fb4001e00800d0307880080825cf28c000808004c708004eb00530d002808001bb02009480188b12ec001e08007db0d851080c6083049300041480744aa944008401da4c001c267ef40092080d76b00036880881aa5b800480631f8002408c970001e08009550052ec8038080065b088594802808001cf09f00c80240916a4000c080028100c9e4802408014b100a2cc80ccc11dfc0026,
  0x8033a100059480a808176e30001a4802627e4b00004a69128004818a668005408010a501bdb080380800fb50046c080241c865800160274740024087e34001a442f1000181c95e0000408092c3000c18800808002e300a208801e019e74007608007d3032ee0803e0823a6500062c803a69a2f0047a08003f101056c83960809fa30010508198734e20001808004cf00ba308038164e00000a1e828c008c06b31400300c71d4005412f71c006608104cb000100802e0592a400080801b2f005fec800408000ef57b6f4803008013430d7f64802c0783dc0028174504001208040a30007e0801408002ab08003f100e87900421d35fc00480a37140030080b56700167c80240806cb301aa34804e08025310396a080f0080188506190081ce2b417403840800cfb087764810208131ed0015e88048773ae800940829dcb000ae0803c081aad30004f88008,
  0x52e9f0005a080013982b93c801e0801f1b000d20801e08002cf0a41b4803c14085c000c0800e95021bac8062080127d004510808e09b5ce300000c80120840ad70000f080122177ac001422624c001621a548007a0a2a3400161eb898001a08017230184fc80e4080332f066d3480220800d851669c88020080c2ff000cc8807e0814dbf00233c845028f6fc0204a6f39c02bc1bc2f40014080076d0a26ac80484b9fbc0024080062f03f1dc800a639d08003c0804601001110800c0227b8001e0817daf00189c800c04a82c00ba235e9000d2876ec4001e14a1b00014a59e680040527bf800380800eb11c6aa88024080366103cc1080301729f0001e0800b470a5bec800a0800a63002400801e08066eb00147c83fe0801a51000d2884e0dc2098000a0732b4005c080564d008abc800a085be1f00004880120800fa300e9dc801e080018511a6a8801e,
  0x3f2e3c00040805a4004a080008bd7387080dc0807d8f01738880563d8f8c00160816811000b408044080132d00134883d008009a901c518810e08b677100006c806c080098900a194803c02be0c0002b3bcd800128750e4000a0800c95699030800803f02000460807163001c5c804a2a6440006a08004d500344480c244da780010a6f6f804dc08027c50006b08036088a3a300001c800c08011d1399c34803c023d3400340808ba9000a44804846904400440806efb001b8c822802e9340024082f4290001f480303cba34000c134f8400e8080035f013fbc802a0800a850029a08024080009708b7b8804e08009ef00642c802404332c004215ced0000c81a0980096024ec401ac0800fe900c724825211801001140973d8013e08050d5003434809a080079d12d278800c080007f07e00080360803f37001344801a27c620001e08024d7059fa4806a,
  0xe50a8005e0800a99001ddc805009dd6c001e08c290004e22ef34005e08d7383000048808a0800c73007a6480b62ac898000408011d10018308048080184d06b9408014049d680004c38af0012204371400461329c0013408008f90ba058802e0800347004a64800cb8c4dc0002080215b003c20800c2fdaa800f407776002700800cf769fc0080f00800c11017fa08044080051107d708802a0568cc00340805fd500f09c80328220b8002808eeeb3000048800e09a1d40010193fec0014170014005a3f9430000408028f70ac48880c0085908016a08641e70001dc81de0800655077358810408004ff0034d0802208026cb00d344802c0800407007fc4800a6dbcc0002008001c1062c0080220800b15002cac800608001672da410804a0800c0b062c8483c608007c9009a10819c08010e7009378808a07cefc001408003f112a4e48004d30d340014,
  0x8178f10016b080243062b8006e0dd98c00220801693062bf8804e09e0b8700000c803008003df03ca8c800208002390f6938802421454000ba089894d00007c801808005c9068d7c804808033070012ac811208121cd00013880c80800e7d005908803a080738500b7e480c00270b401520800a31002840820a0346dc024a08001cf00e718804814ca7800380ad2b8003408009efbae730803008003b32f20508068080149f01d200834e080275f0025248024066244001050274c001401bddc000a0800de7004740810411d2a8001802bf880022029814001e046ff800543c1e600030080004708000612a7b01002a79a82c002a08002a500b68880140a7150005a0800f250010ac801008009770ebadc80b608000ef31771080d8478cc006dc0bf628000e7a2a3c0040080001f0af4348024ba7e0c002a5347b0000c04e3d80026122a140012,
  0x24815400621eaa4800460800191077c94815208032150052588162081f4630005fc80960800d85165f288078033b38049805a028026a8deb84003608690bb0001e8803008007cd0ed6e8800408009f762d9c0800e16f744001605935800360802da900339c8012080006b126198802a436b3c0036080d7bd001458800608771fd00015c80180c4f8c006e0540700066080440b000d34801629d138007e0a2654004802187c002a08059f500b868803c08014cb346ec0802408029830015d88006083d5d300057c802608001330dc72080a00802e250029a0804e06c2dc003e08005030ad168806074ae480006080150500815c80dc08001d308a60c803c08003e50a17b4807208099410001c881a6080008908000950b95b500b2bd29880336025fbc000e08003ad0063708168080a8fd000520804608001f30c8ae481fa0801669008b608048cdb230000a0be374004e019aa00018,
  0x8005f31756c880620800a3d1e7a2c800c0833d3900052c800a08005ab0268c880e608003977d62f48042082a743000118800a080002929f9dc80a2086133f000120802408000c50d489880020800047076e94800a08000e9014280802a081a12300153c8020265184003c0873dc001c080fe9b0001748026b252f000280805e2d0032a081b008065210057c08030db1aa000c09ad16000320f358c0066080013302591080e2080028d006edc84fe3b0c7001a60810ec100260c80180cf0a4002e05d7c8002609418db00001c801003575400120806cf5005d78808a080016f0175d4800202399000240800355008c3880180803833001358801c080041946794080680616f000a8080da59000220808e0d722c0032120fe0003008047fb000f40803ac818c400360b9b2000540f10980042090ce40030080addb00057c80200807a69002d04807872c334001808072c7001ebc80c4,
  0x80065b030cec800c087b99d000134807608007f7003b588024080002f2e3050803e080025f00e5c4802a286240008208058a902b134813401ffcc0084081b163000fac809408acb4003c08001f300f12c84e0082e3c10001ec805615ed40005e2e8a8c02b80438fc000e08202af000088804c080151701aa60801a0c2a74008a067b28002a080017501668480040818cb900036c801a080044f0195c880042ebf000080080bf39000400800a1d48dc001aaa8f280060080402b0090e880120803923002254800c08087a900055c804c0c2a9c0020080125f003c4c80e2080083f04faa080600821bad0004e0803808200e1000730805408011d7002ab882980802ba500c1388054084c7a1000030806008009c700e85080b608009eb004f4c80c6080243d000b0884daa6af2c00460800e3b086628803c08038a7001e00804a01abf4009408d3097000054800c292f8c00240800463159f3c80300807bb30008948006,
  0xd910300048080166f02b2408072087bcef0000f4804c08004c700d17c801e057d98002c09e8300072080040703bb34803a14cb980504080033b0c7410801a0800a8b019c1c804e0800805006500803408018f5000e88804a0817940030085942b0000448016058d580008080038f009d48804808002811e873880280afd5800e60800209080023900fdc50018080016753f74c802e080009d08000e32b3e310086080bc7700013480c008015c1001cac80782239f400e8080513502dd2c800201af60004621da1c008a080048101adc08062080008b06ea64802a0f7b08002e50d7bc001803b60400441e4ed4035e56983802940414900014081538f00299880460807fc900192c808a0ef088003e0803469004e1c8184080af4f0003fc802a68697000300800d850773d08032080063d91bc34801e08009fd283cf0805a080035f0c5c248018082242100145c806ad8880800260ad5f40018,
  0x80009712a7dc80660a2f1800bc08079cf00a820803c05a2a8004808050ef039f68806a081d98d0003cc806608023f900ade88048080110509574881be080cd6700047c810608003d1032fa082a20608fc006a080092f004128809020abb801200ae34800140bc14000760805107000384802a080004f0ae0008008080059f0c26f080406bfd900018044940002003bb00001c080019108002ab079f99001e080092b003dd4800e080b791002c9080061ec4840010cb484c00263aabe8015a0802b550009fc815054945c000608002510800295006f19404a024a340018ad6b94002e0807993000c18838a0964ec00ae06e718006c05b4d00038080045501ef4080363b51ec001e08000bf021f28801c08002810596a080c808096ef0003708016080051500417c803e080561700b66880243d77a0000c0ec0c8000a0800529154af4801424a0dc001c080a7b9004f748002,
  0x35de70009c5259480018066f1800200801253379be88040087cf81000048807e2f79cc0012055068006c0800067080008b10aa91015e7def4c028c36759c004208001c90adc8881da0800eef00179481b80cdbd4000c084e541000314804221a22800e40ae490002a0c86cc005e081609f000300801e08014cb10833c80120290a0001a0800dd50027f480100803a1f04d91c8008080574d027c94801008007614e5e8c803e0800d3d296da0800407a568002c53b0c0001015a0200050080d44b00088082cea93aac016e62719800fe080098967d51c82622e4a18003e08bc31b00004c804608006df28b3c08008080319f004bd0801603d4ac00420800029080003bc2bc810036086b74005627a3a8007c0632d0002610dd6400425151e000ca2244e400f208006fd00e438807e81956c009c1d602c003a053280004e,
  0x80138102bb0c80682d44ec005a11b1c00090059e60004e0a72c4001208028db026ce08042080076d16444c801008192a70010a4800e08008bd007220801e080360506850c843c080048b08005ad003d8d01880800eb1182e6481a8081b1210017f4801a062bd800160805a2902d75c80e40cd17c0012080051b0800713002f41009c5e702802104523e8000219877c00122f4ac0004608009a306c45c803e2f8cb80072a0306c00042216c4001a034678000627e17c012608001e7240d408004081aa4d000378801208005c9034cec800c08000c702f0c48002c70b68003635092400de6001d0005433d1f8040e01e074012c09089c00a80803ba500184c80460800133cdc3c8802a100003b080009704ca65002a083790001a0801b6b06f25c8040080446501c1f4806217ff1800a8080043f01ec088040027bb8002c081eab1000250800a1df9f40036,
  0x8023bf009c20805a0f9fdc00060858e5f0001a0808808000430800071694d71005008162170000b081020812f5b000a0481186829a4002a08039010196f8804408164ed0000e080580800481080048b00f0f1002a599dfc0042147d68003693e12400620ff5c8029405c6c002fa080406d00b7ec80160800bf502c22080120710c4001a07d098004207cce400220808ebd000300800c0803373000f78804ad9dca4004e1a1da8019808009ef109d4880be02a15c00503923bc001c0814c230009cc8054084581d00032480740807a5901265c801816ac3c000a0805dd30028e0808a0800427518cf480f0bd59ac00de0810a6f000bd0827c080cb3b001038812608008e1004134800608019930029a080e008015cd004d60804c066df8003e04e91c00121b29d8007e082ef030000c4801201ae5800160804db10003e4805a0dd508006806d568003c08009f7004fa0802e,
  0x8c5fd1000030805a06fe1c003c08004450053048122080f871000d6081060801d21003f9c8092cfeef0008e08003370918b48062080006d07ae90857a08001cf03c42c806008000655a033c803602b23000aa08030df0009bc80062d293000220803fd300f45c804808000b301e00c80060801e6d0a23f08012080245f0024fc8014080052701d03c811ab24f3000180803335006ac080363eea44002e0d8348002408071ad001b308008080003b08001cf040de100060804549040c24800a08077410009008078080049d2bec3082d8080004908000a359cce1000a56fa840006080084100bac0808c080566b000c988016080083f00864c82a8080a83700a99c823e6bb7d0010a05a08c0016080003508000b51623f1001a081268f00046c8034080063d280adc80200453c4002e08011d7035b08809665eaf4007a08086d70002a8801c43b720003c5e5f480002080121f000e7480129eabc0004649d4cc000e799268003c,
  0x80181d0026f880404261f80030080061f00ebc8809002a8880126827acc01ce08026ad02a3f0800e554bf40010065e14002c080050b06242c806c62a7ac00280591cc005a01e4e0006cb074f800183bc898005408012b335db7080028350cc005219b0a800804d6f98008e38ee54007421ca6c00240801583002e24804e0800757003ee0821cd50a88000603185c005208001df187c988036080044301e3b4800e0810607001cd08040080637f0206d080e60257a402e208055670123e0830006532000040412c800600802bfd0009a8804808023dd11c088802c5aa75000460801b83002e8c8042082fa1f0001e0800c08000ad016818801e47235c005a080024b017f58803eadd8bc000a3983b800240801df517afc08002023dec002e845fa00006080089b002c0480624c3d90001608010fd04b51c808a,
  0x80c137000128801008173d7000618804e1d3a84002a0812475001338806e61682c0052160248001a0801675062bb4800a080006b820200803e04f90c0106208e480044080016111a4908030080067f08c6b0800401bf180042740a6c006e031a48016893dd6801e408001cd0105f08042080035902129480200803b23009ca480a8ba545c00180802b97023ad48006076cc000280312f002b40736b8013808000e908000ef0130b901de7cf0ec002608f49670000108022226e540002085db45000058800408004d50117c0801408003fd0122d880340f89d000fc184f6800024cf2c40010080058f0041dc803c14256c00660800529002e508092179e4c035437b3c4001208058a900202080100800071029c408018031050000c080298f00e268806e03230c010e080004f039080828808025d9000b5080160800e4b020814800c080010f062574801a,
  0x93ad4f0000288018081e71f0001a8807e03ddec005423c4d401d49be58c001e0800301388780831e0803a5b0008d481bc8bd08c00240805a1f003d7c8040080b8c7000144804208001c91e8e80800c08004a320ca48803801ead800480801fb502e6a8800411e02000ae09c3cc00065f1f48009c08006231eb040800c0803701001758800c0f1170006e02ac04006a01f8600206080ed55006ae481000802113000bc480540800fa1040ee4806608000ef490f2080206472a0004c08056d50220c880207bc2a80018080164500cf8880b205052c007e08002770292f8800e72b8b4008a08000670255f88096c8cecc008e080008908000e39a5b4100960848c4001413cfe400a602dba0002aa0fa640108cd65b4019a08e00ff00005881020801e4f06220483b208002931967a080149d3f180024780e30000a263e4400c616ff50005c,
  0x1c79407e8074f24001008023510094a4803c080077902eb9c801845ffe40002080028d02433880049185d000141ebe48004003ab78001856b6c8009c077b800096080349d00207c802c0806f1100034480281817c40014080072718bb1c802e0803c53007f38804a03530c000a16608000080800617018b50808ea747bc001a08002c5018f2080060d778c0018227bac0052080e3fb000b4081920f7eb406d2887fb800184c1ec80006024ad4004a1784680042a0ba9c000605cf38003a085501f00008480da0800493197d50800a0800be10038f480020802c0f000fe8801c2a4fe0009035e38000ba0801aa700902480081cbc740054747a24001e0801241001328800c080015103fe008046080022d9889d480920803517076d908030737db00054080546b000f0880be0d8204006608000bf1a43008164,
  0x8030710463a8800608638ed00005c802e1dd570001e08593c30001ec802c40b85401920800d85003368802813b8e800a280b67400300804681012da4811c080028341302c82f4082498b00010481da01fcd00058772980001e069c9c00060803d0d0003a8800c081762f0014a0803c0802c57013128802a37730400d243ffb0002a036294001e080094d0019e080380252b0001c08001fd08005ad00e959002a0f2724004408024cb007de480521c4238012e08004550035bc81325347a80096080130d1ddd6c800c0270c400760803e050025c880360966fc00de080241905526080120802ff5064fa480140804c2d006fbc807e0800a93017c98803408005c9211a1080302612100078080a6cf004860800c233d1800025623640016080012502d91880060800b89164acc8036396d2000380800a990101308084aa8fb800240800be103542081600801997086e208036,
  0x2498fc004808026f500ad44801c1e477c00cc0972ac500000c800e0802033028b08800c080013908003cb02e721001208000b3080018d01586d000a0805c89023928800608041cb002fac8038108524000a080c24b009768800208030ef012d1c801e08016d316b848802e13b804004a0801871002308815a0800b8d004014808c080384b002ec480520800ffd074838805a080041b01287c8032080015d00b86081c6080438d0003b480320801f6701a110807808016d902b600824a02162400121e7cc8002c332330000c0800d8102f7b8801e72f49c00540800e4b00287c803608011ab1e3ab88184029b8000c6bbd634001a08060650004408040c5a5400086a2337c002e080355100b118809008004c7006c18802a08008410ec6ac809e84327800880801feb00d78883720808acd0133bc804408005090fb4948006099643f00002080880202b0004e08b9365000054813a18f08000780800bdd0012d080280603c00014,
  0x802a6d0471348022894510000657c8c40042080001108000fb10cf210030080163300270080180800bb9804ab08084081399f0014b8802607964c003a08000953dc09880080800a75208478805a06103c01800801f0f000b6c8006188f7800520802a01099e94803c0347c4000c080021d01545c802a32d5d00050080050b011930821603a74406460502380014423430002ea3a124003e080035b00f81880284979e8003208008c3480aac800a12b5500006080070900570c80180800ddb001f74802403b97c0006080b3e1000600804208021af0823d480680826f410000bc800603002000a2585bd4002808003e531a634803202600800160e5f8c001808010250010bc802c0808f2d007f4c801e082a145000068803008016b500a348803c1bab2000460800233127014805a080089b00b9a08050030700001c0825cf70000d885100800419005a4883ba1745dc0020,
  0x7beac0030080327b019a64801e080238f00ad70807a08000ad01f9fc801c08001f762a00c803208008290028a08030082ebb500010080040914280006080373f0378cc802c08000df0800199052fb5000a081d8af000180807408001eb02bb58802a161cb4002a162670007e08422ad0000c480340c132c003c080019102360480b608000c51f1f1882404f41f803ea0806c970118b4802a08006d90049008016236d84007257bb500038021680004c24c408002c08004071168d080a60831d0f0003fc808a0800bcf0fd7708066117024002c448fac000a08006f10029e880060803e09005f64803041220c00960806ae70035a080680819585000f7080300800a8b0077b0801601d8a40002bce40000120607cc006404715400c8080775f0094e481ce5a7cb801c68f453404be4e6460001e03b50c002e08036bb000c4880383551980046039384008c,
  0x80a4ef00221882d00800e21235238814a363f4c001c08064670011c480120800f5b0016f88012040374000c080078d064f8c801e08004690ecc7080300811e5d0003308084080022300afc880cc37dcd0001e0f1c7400601174d4000801b26c005220e680005c0802467056368800601c514001612aa700084085d2bd000138803851bab8001608001752cedf48048080a6ab0064ec803c835bcc001e0809517001d28802a080149f00423c8062c8a850006a20c4e4002a3a29d8008008165f7000ab880a066c1f800b4080a0b7003b40801808011e7051750800c0803e2f045d38809280a6c4003008004b142e534801e08009fd002e58811e103d4c00360802597001050800c080015b02dbb88020022418010c0800d5510c0208332bc3ec4002408075910001fc80402d503400b608045f70007a881fe082b30300058c823808001d31f36d48056169c1000b2,
  0x80217300d0e0803c1f6668003e0801a2f00134c8030080025700a90c80286aa2a400b6100bd000ac02e638008004edb8000c08009eb022820800c080e1770024988004041340001a6b4d3400d62b4ca00014080b91d005c38802a081a7d100067c80700f8f94001e080011b04aa18815c3f2550030c08000b5014a78833676ba2c0062052cd800280800ceb11e7e880500801cf30520a88048083cfc50001588028124de8018c039960002a08012d1060b1c8026080177712dac0802a09f8fcb000014803a082cc03000678802005ce1800480801297003298804801d648006c080b8750013c0806a0800565664314803c0811cdb0000fc8006080acbd00ca98808643c75c001e080122309bde0813608007c300206480504083f400600800a8516ebd48102051370008acdb694026a08001a5032288803405208000544c3ed800421dd774000e,
  0x33e9c006429bfec002408012970a2b64806208002699e4040808851b37004b60907059000024802c081000f0003bc80040800ef900264c8038080ca09000254805a5c03c0000a0803d7500eb5c80241d20bc00620383e000160801ac9005f7c801808016e1000e048006028db8000e2615fc00900810bb30000ec804e080083300d6608018080006d08002a1061ed1001e080ebed001834801c08829c049e9e730000420800265080050301881d023a07915800028385440012082460000c081e41b000b98805a06f79c003001b1fc00ae021038007808031b1013b58803a1a202c0042080040700507080680801bd70167208048027250003605d874000c8f1524003601a0600010080002f080015dc54901004408001df03c68880546ce690000c085f3b30000e8803001a3f8002a4b3c94005e080227f0ede58802a0800623032d8480783a46ac0012,
  0x2e5b88001e089e3a50000cc801e0803d7300bd00801e081545d000e648020080491f001a5480340c3dbc009c086fdeb00006c80860e171801e00806a8d000538800a49a78400060867dc900004880320804831000c64800c14bb1c004077df9c01e808099e50001ac81ec22fa8c0010a8b31c004e08030cb00130880020836c2f0000dc80160806899007ed880d445e6c0006a6606840050505dd40040d038cc024208bc783000038808842d9f80006170364008a08011a100328881160800aa900484480581a5314001e08003ad470700801a080b8d500072480d20800a57008f08807808006cd056668800405ee90000c08099bf000438802a03359400060800e5d16a628801a0824cf1000124804e0803b89005a08828c080d715000db0813e099f3c0020074b7c004208010bb0073f0807608a4bab0000e480240805afb001404801e08009851c39e080740654c80012,
  0x2ab85400305a325c000c080c3b50047a480187657c400120801d1b0008f8803c091c0000340800fd10057488042113dfc007a08012c1022220814a1cff9c024c0804d5900094c800a0230a0004a025c8400100803325000b04802a027918006c3bf100001e08002930d6d1c805005369c004808001e7011f5c80a8647f4403840800c0b001504801c26bfd4004a31465000e89539a0004a0804b5900a1e480be039e100024080653f0010c8800608008dd007f44803e0807e2b000740808e9932940090096d64100000c801808023c509ae6c80120c8190001e1b4d4c00361d62680042080023903878480a408001eb168d04818c08016190023b480ac03d1f400ce08202c7000bf0804634962c003c080187d02738480840800053080042d03933d006608006a341a9188296080ad0500232c801c080044f41dd748002081d5a9000b50802e7c53e4004e,
  0x8003ad004d9480080800d4f013d14805e5680c80030086721f000078805c08005ab004030806c08000a308000b364a939000406aa10000e08013d5004c0c80be01b4f80068108698028808002cf00abb8805e0acdf3d00000c802cbc204c005a080062b01a570803423d9a800d40800649ad9540801264652c01260859b250000d0818008000b30893b0813c37c18801d6080010d080095500e7c500e2b19d38000801b178000a01a46c000c02a0e4006e05401000280ade80008a4a124c000c043a94002608021a1001358805e08022250c8bbc804e08281150000f081620802c590960e4808c02053c0072223150000a0800ddb004e3c805a0800607bc3868803e080159b0053fc8016086c5fb000180807a86c7c4007c01bd5c046e080003b08001af0527e900a264454400ce080568f003638801608141d90018fc802408003a10159e480560321c800ae039284000c,
  0x80006b02a00080382ee1100004d1bae80002b8e31c00420800757003700803cd31968001608003cba9e7ec80020806a6700b6d880360806a75005f4480666c44e000163df0ec00c80858b8b00002c803c04e2cc00340802d610017dc8012080089f2cb5608078c9dd10000236ad9c01d2080436903d338804e082549300101480200806f9b0008d4801e1261f0013004983001dc16f648016cd47840008a1956b4004408002f90699c481c008004eb0c789c8020080a1ed006ff48054085026f00002c8012043538000c05d880001015c66000141716c8002812c61800483d01e80002080064100bd1c806c03d00c007666f3f0000e0803d1900b71480100c5ea400a4380ccc00d60805135000420837476a258001c08006d30ae9c0800808008cb0019d0806602024c003a0e4b70014adc10c40084,
  0x801ce10e5b94801c080013d028794800e06d76000180806ee90002f0802e0800b1541ae7c806c081122100015c80a8031ca4003e02587002080801c4f0580e0803c0532f8002408001070469e0800c2ef2480012080093503254480360776b805001332c80106301824000e554bd0000c0349b8005e01fc4400bc0b984c0034082dd0d00006c81460f7d500054ae2b8800189296f80028080bb1f00130880aa08002770232fc80707d33f4005408017d50188f4804a08007c901fca88078084d2030000388042080ba0d007c6c80101008240014080139f01bb0c801c0223140018100004f0d002c800636b2380050080017b08001bb0488d9005e47706c020a465ee8010a08002950800427009345003a080085148d53080140807b7100aa38803c080055d175b50801e080a2c500034c8112081923700027083960800083037d34817a104d900014080087100b3188004,
  0x841db50000808070778620001407eb08003c2e1800001c080d71100040880c2029c2c00104719240002080001fac1de0c2c4083635b000538810008013df00b1788398082f95f0001d88058080003d0e9fb88042080b11d002b14803e085ba9b000028800c2b40e0004804fc700024876dd8007008004cd038a788024080006d0d6aa0800e0c022c00880803581009d748024081c40f0000e480063ce6a000960800e1d00cf6c802a0241e0003004b3c0003e0800aa9001e7c80c6080024b0fed58801e083df430003d4801e08001752194408048561070004e03058401861bed38054603050c000a074dd80048145608006c080065b006180800205fe84007608009f507e090806c4963c800ec080c173002a2080c608319e100040c8030229714003016fe440016080002f301b788014193ac000520800b239e03ac80080819e89000244800c,
  0x81e8a5000abc80c0080144500f0b4803e08001b702621080a61d661c00200820d5900071c801844ae2c006a08000970249008026080062300f39486100808341004e848032141c70003c8402d801740800d1300ac7080460f20f4002a08128cb00027080184521c0001a080006703431c80be0801ab91888b0809651d8240072080d58b0006008002080004708002ab095d4500760805e7500075080724e1ee4004408005a7cab55c800401d7240056a81d30003a0c3084000e0805d55011a20801c02e068006808827230001588040547e18008c1a24c001080810957001250836408905d700007881f8080beb5000b588252a362fc004245b6d001020a2cb4001a08046d5000d2880781064f8002a0800e35000f8c801e08001cd961bf880520802fdd0457448014090b4f100004480245c4dfc0016319278002c0801795003b80806c0804973008fa880be049e9c0056,
  0x73ccc0082098a3c9000018801e052a4c000e0803067006500803449555800187ff57806500249e8001202467c00ac098c1c00240372e4001404d0e4001e257ba0000c11891800ac08012c107491080440834f87000098802435bea0002e0245dc00380802921009d6c80300a948c009a086700000c08018eb000f188006082de750000b4806608021a1003150802a08e05c0014080c101001c7c80180800a57008b0c802e0803b59004458810a08001eb02c95c800408006b9002dfc8054161d9c003225d02000042863f80120ce1cd806dea6b9b40114026ab40074080009708001a502fe0500660800c9d055600802a893644001808005fb17e3f4809063e6bc000a08042e3015eb880080800edb005668801c080001f080005321780101500c4b6000140807dbd001168805e06225c000208735dd000028804e082642f0000948028,
  0x346bc0072080064d003ca880360549e40008080153d01861480d008016750027e4802039fecc00760404d000140b34739000008802a083a4a700026c8072091a485000010800408002e706bbc880180800301048768803008016eb0dd0b880780801c7301141881c408002c5010340806a282eac007a080025f05ca0880700813b8f000b28806208000a70178cc807208a3af90000b08040163ad0003208200c004693c900000608030290031a4802408005ad00a53c801808002770bb6bc818c08b00d700003c846a1fbe9000361be7bc005848a02c000c0804a8100059480260368f00064cb1258010a03d45c006a08000c7022aa0804a0e644400220802ac500e778809e08001b705a2e480fa0abf1800480e28a80026080568300042480169ee9b00096cc159c002002a0ec00541e3ea400100cba540014080e8e1001744807208015cd18d1b0805a,
  0xcc73e002e20a5bc4f00000c8012080011908001910e85a9002c08192110011e08036ce3dd400420802291004d9080d212fd24012c08001b1b6d3ec8058080173317b854808c08000355c4394800a0585a8002a082865100009c804a081eb0003c1ab858003c080184d001c00807c0203580116795e14004608018b303fb1080a2277494006c080006108000b304ea5d005a08000290800283095881020c08017770015f88154088f4b50000c081f2086c979000114827e0804ad500e560803408040df0069a8801408055390044f0804c0804819001758800e08ca627000044801e080251302ce60800a0803d33002f64804e08001bb02fc1080308beff0001e08051170026c480ec59b87c00300800bcb0016c4803c0803bad0069f480248735240066158150005e08029a7001014805a080164500a26080384c789000b208001a50a8924805405aaec0200080336b0017b4808808095f900ad3483860fcd8801c8063518002e,
  0x8028f70072a08018080326b000610802a0801b83005c54813e08019330081e081200810963000460800401fb7800321a15fc004c081742f0008ac800c24b39400560804a03000c9880600802a650433b8806a0c32940054085599900009c80ea232ae8007a03320c0052080008b08000b3142a1100805c80f000dc0800d0f0a7e6881e208009eb488a3480f0089b6cb000034801c141b94001208014a1001b48804213ed8c0068098644000caf18c4015608fa6fd00002080be0804d3300095483da0f511000040467e80096080268f00072c800205a128004608011470016ec801e08005fbd580108030080013d11bb90801e0803c4f000ccc8060082224000c04dbd4001449954400360808ebd007a488018068788004003fca8002608009070b3e3480580811ba50009fc8050080759d000d3c8046080657d001110838a08020ab15e2d480080800611003cf480c43f9f540042,
  0x8140d10005648008080157d1c6e9480220e1a680042082ef7500008480747731940004080bb090007d4802a022bf000860da18c013008009f522301480020802b7b004100818a18c69c0702080085f0028f880b607711400181364d400100808aa300021c80ae05a8d0000e0830d570001b48004080ff7f00078c804408025ab0030d4802a0801d5301687080240800e4b004528800a080f1070010ec80a20804be3001770800208017630019c4801025f95c00ae080004308001f7099ab1004e0817fdd0001a48012235290000e0800185080024102a67d001c0801999024c0c80a8093b665000024807e01bbd00050084fc2d000070801876b080005a080084100815c8060080103901552480ba080004708005e703464900960802d4d000dac80300a4134002410195c001e19622800b8539d480426080024104bd5c802608045bb002980800c0322a8002a08024410007ac8088036a8c000e0867c930000688024,
  0x8b5d801440800167039ff0801a0816207001f54803a08000250d96c88002080028138a784807809492d900001480e80818c010007ec811a07eed002e4080430f000ba881660822b970004bc80300803d1905d78c801e0801387000f0080c83243d0004e0801ead0035bc802a08001cf47f180800c081e14900077880240928bdb00002080180820b9700143080160800acf14363480c20374c000400800419024b4080d84973d0001a0800595002da4803ad275d80012084522d00012c800e02868800041721a0004a041144009c0374e400ca39a440003e07901c00d2097983d00002080d201edcc039608004bd14a5f0823a022e5c00b4080d7d1000e74804007a7cc002431923c00140bcf5c00460f9a3800780800e7d08ad6880020863ead00002c80e20f7a40001808007552e3d70800c08003732564e8805a081605700018c80140800923a60cdc8064080bc99001a648024,
  0x7336c002e0667380018d7f358004a0803565000c048070080399101d9ac80a208057af02c7f08096080122300f5c480bc08015bb04d9a4829e162ab002060804ecd004dcc81d808086a700ede48044208f04015608000250ded00804008006470181808024085396b0000788090c301f80042080029303096c800e09cc32d000008804e08005f3059684801228b568003a080010f0312fc80385045e4004c9a770c002c0296b4006c080fe0500097c806a0801369012588807208002f9131c6480d208029d502271080ce065aac039a0800d79007620802c08098f5001a38800a07994400120802da9000cf0824e390d5400a20800a210062908024b89e58005a6f3254004e085c90b0000f880fc080028701e6e08028092310000c01ae98004219154400020800049181af0800c1dfaf80010116898001e08002ab34e33c80ce394d2000ba821be4000a,
  0x8009592599a88006080da9f003b84800c080019901aaa4800c08004c7010c6c80524dabb8003008004e1006bb880321c946c004c0833c7100006c803226e0e8002808008210a2a6881321c6a1c0056641f680118073b1801d00ba638026a0801a17066d24829a030be0003c08000477a9ca880ac080037727d710804806354000125df2dc003c0315240072a694400060080468d016f80802c080296908c4c880120f115c002a08003f189db5080a0a1b9b0001e080052f08006a1002ba50042080047f06c9308066080130d0dec6c803c91ef0c00320ac0b8006a9cc3b4016a080006b0307a0803a0808edb00260480b43d335c02f008019db0079f4825215880000180800f670094d08072033c04004e080061f0fb3b0802a0800a81101d0480160849ec700003080240808e5100fca8802a080550d00c3e4803c0803ec500a434808a0803d75009678802a08889b500009c8020,
  0x8017cb00898880020800935011c448004080041b094884800e08000b5080020906af01001c08010b10440e8806205e3fc00c008000f10800287084725003a0800f0d04c650810e215934001410fb7400481aa1e4002a0809e0b002488801c08089db0013b080b6080179b016e4c80420415c0002408c0480010080025f08004bd0061f9005408038dd005b5080c8080038f042620804020e020000c0800779033b588108082cf2f0000a882840d5a3002ac080614b0035d8804604a9c400120848fbf000168806e08002930062fc8036080040705ab2080581d2fb0001204aed4000e080023b009cb080040e2128007808188ab0004f88014082c513000b30800655968400247fbdf4003408fc367000024830e0801d9902a0b8809c91870000280577b00168092d6000fe19872401f80800ac10b6df481180802b3d049fec80480802f83094c148086080380b03e128801c080032b1416f080e408043c7032f288098,
  0xa162c004202bab00076080007117bb0c800808002f900943480520f46b0001a081f277000074817e08007f7004ec080200801a93059a8081a40bbe9800dcb1e280002a08013af00c53480300a21ed900000c80780802683035f4c801a0800f4702fd88805207f65c003c114f54002c0800b8900f9a4821c080009502026c800408006b900aa4c804208001af02a870806808027a70021a0823a080f22300457c821603cd00002e0803cbf0567248084297d2c002008021af0c892c803a388c68000c08013eb04d5b080384b81a00028294cf000c80875800034080080f30bcb88030163368007a08002ef00ab2c8034083797300006c80a804043400662000003080007f5ae941402a258d14001ed2b61000ce0801613002e54800408001f7a1ef5c8036272e20003e0801d7d00323c816c08045770005f482ae080035900aaf080f40800557006d6881da08032f900075c81b2085fd290000d08064,
  0x519d80012084598f000264801a0801df9001c9080160800ac0008183a84007e080462500bc38802208db7fd0000248020080085901471c810e06e0c800280eaee800683006f800760a11cfd00000c80086b71dc0004067ca4001808000d3080013d022b6d004208219f100144082607539800526080166f0ec8ec8294080349d00eb14801e998a900002089482900007c804201dc78000a31a2ec001a080041906d400801e6f5f3c00040804541031e9c803204cf4800660802cb300b1bc805a118168000c0811ae50011c08046080077907c1c4804214d9f0000c0827707000bb8808a08053470018e4803ed65bc80018080e275000218804008002590663a880960800b6f00147c801a08b1f2900003880ba0e8e2c000c2742f400108421840084080016101665c80aa080a459001090801c080f8d700139881d008022a30063f88060129b18013c1cd7600266,
  0x802cff0042b48008545abc00940fca4400120800be9005f108074027e1800820805bd5006894804e08012fd006fa880120805b2b0095c480124d32e0003c0663d8004a08001d30bc21c80701bb514003c073efc006c08001a50d99bc83140800f4f00e2cc801688c95000240809d9f0013f8800c126ab00054110ec801860808bbb0001d480623444e800780801d210069f8801608002390e20d48062c449780184020670011627f83c00aed6bc980030387ae800b2060174000c08197bf00012c805c0800a490026cc804608000fb021d0880080802b2703e5588012288104002408005bf005c2c805e080549102403080360801f49013e6c80086501bc04e61b831801a208025cf0090e4802a1000035084150804e14e20c002402802c00140800dd5677674809a01aaf0001a0803eff000ee4804c080385f01f7f480920533e0016c,
  0x569b6002e608000c50229d48080083b3c005405fbac000c08004bd06181c806c039244000c08394210003048028afcaf400ce0800bb95ddbf880041e6b70004a040ef400426405e800461c8d5c000e0800eef002e10808208054fd000a2c80ae1171b0004208078d90002dc801a080e0d700026880180800107080015d0119c900ac080015b16887080300800f4d00c2d08086080658d01cd3c80b2080121d003840803008000ef08002f906b46100320800a63002cd48100083207100005480a408fca4063c519afc0024080020904255480163764b80006436254001a021428007e0808eff00035c80f008024df0016e48016080006b103980808a0806f4d001eb4801208012b92f8e18800c0800b8d0674d0801e022254000208071fb0003b0801c0601f80072b85a2c00087ad5bc00a00805147019ee48002c09380000a0227640018d428fc008c36b3bc004c,
  0x80018d0e718c802a08010c13a67a080c608011a1076cbc8006100002fbd6fa880e0080356f010c18800a080010100e874802a08008a5541560800e06dfac00220800dc70126c0801208109d5001b6c80da0801a17022e688018050638007004e1f80014662210003c0827cf50000b8801e0807bfd00dbac800a02f35800120476f400a87b0c3c04228062f000061e812c002802fb74001e01e3d800080814d79000158804c081ee9300153080ea06ac8c000606a9b0001a2cc80c003a0801763001d28801a59fadc00400814bb7001d04804e080142f0048a880b4285870002c080107b0021388024335450006c0ca1f8001003b388005a08044fb001a4c806e0e768800100802c350190c8824c02145001da0801f0f00d704807e1565a001320c4134010e080d8110034e0801a04a6140018080a423000784801208d6fbd000058809c,
  0x8114c100011c802208cb20000808008690528508040067650009608025010027b4801402a844004c84984c00fe08003fb0241b8804c5d4e90020c0803a2b000e7881f20802acd0807ac8058116afc00300805fbd0008c4801a080771d00a790810208016d30032748378080035501f66c8228023d4c000a0803eb9000b28800c0809a6100af20802c0800313005278800a082c3d1000abc80427122900008080467f0014208012192c74001c79b4bc0078080085d3b6ebc80026fe0f0001259d9ec00dc3adbd4004808004bdc4e38480480800c11122ed4808a080010d0429008012080551b00446480180800e570a226480781360bc001208004c703379880c008019311da52880c80800ab51642a880a80800bc3044048805e17f1fc00240dafac002c0689e40270058cac024a05c5c802ea16da8c000a080bb43000780800c0801241061a288030080028d171948802a,
  0x82d4390000b480021db858000c0845bdd00017080300800d3d09adf0801e090023100002c80ee02f9b800b40806b75007170816a0803991000f4481180806c910019bc812008004932eefb481bc08014e700365482900a16bc006c02e034002a0800af357df288004647be0004e01aebc006603c0a800620800cb90025dc801c08002bd149934806e080202d007ee0803c08f983b000028800c08058ff00833080580f41a0002a084cc9100006c8020081c3cf000404805a08000c1080026b02e4a90094046fb00012649254002044a3bc002a080a39f0087e8813c03174001882bc01005ec0bb338002090f3080016080d603000984806006995400360802737022bc080fc0922b5100004880081c817800162c690400aa080d1bd0003b880720835689000094800c08008bd145e74801e080002f05f00080120802573001ae48004081949900084c8006080b0bf003618802c0491500006,
  0x808c81003da4802a02c820001406ff2804ce0801e17000c04807608005cb0de5d0801e082982500030c80080801b83002fa4801e0801421019fd880522f51ac002c080e915000214800408001c17f6af480140229e4005a075f88003c080585b0012b08142080240b007bfc803c08004430675848026080229f0032d8803609a61c0010080c39d00183c803e080003d6ebb80802a0779ec002a08001df01fb98802808000a701fc38801208272650002f481f4080015102d83c806a1c91b8002c080312d000a7080be080092ba213bc81fe08144850024488402080ae9d0033e4800e26114800486319a8003010000532940b880c002502800040832fc50000c0808662936c00120801697020170806c72cd78001003e4d80030080135d3dad78805c08001c9a7cf0080641f5198004e080bcd500095480c0080006b13dfac808c0a5094001c021594000808000c10126c480120b5c280016,
  0x8003c703a7a88024080074bae80b0806008095e9005ff081fe08029f301a55480340805efd003f5480024d45f8002842b1a800720801f390df374801808032e901b624803217aaa0000a4f821c006008003e501a64c804808a66310000b4804e239160011a0265d4001e080582b00483080b607f7bc003a08000491cb510800808018a70c25008004080061f005358800608006650025d4803cae206400660c6b880026c7201c0018ad27ec00700800d0300b604807808003f500564c806808009eb19e1cc805208a2cbb00007880c6128cdc002a08003fb03eaa8805a08001f3016a1c80da29eb20004608002a1012a8c801411285c008e02b11000020800e8f02ed5c801601ef6000300803b7b001440801a0800acf05cc8c8138080107b52d35c804818256c008806bb44007855362c01760823f3f000fe080de0ddec4021a080013314fd90806208001b7043d1480dc,
  0x8d76d4009c08334330000b4803c085fc4d00003c800c790dac006e080609d004708803c062e10004e08002cf51043c800a080040703156080840c4b48001a080139300151c8010d457dc001a08004ff00a8708004500868005030def800040828223000420802a080a30100387c806c0801093281b5c80060806db10042a8804a4fe85c005e080f4af0002b881a008023b10009b880c038c7c8001c0804dc9000de080b001c180000408002cf5035f8802aaeb0dc000821dcc400160803f7d001608807213623c009c084e38300003c8152080276d000db88052080153d0e3db480501aa02c001608006d3003168804e22a04c000e081b2c5000e0081a208007452be18c806e081b7bb0003e08138102b30002808003b307ff20801e080023b007fa4801a08000a308004c704ec51002808012c11cce60802c0800641028678800408009ad00ba0080480ae6f000c008004eb004d70804408016db03c4d88468,
  0x8593440018080076d001e6c801aa74aa800a0080136702a3d880b0028208041e0800685003f9c81ac084b46d00007c802418e5940022080032903bbf8801a0800b6f00154c800408011471eb394801e02b8c0000c1004e8003c01c7d0020c082a5bd00087880880842e1500031880366a2fcc0014085f09500010c806a081573d000360805609b81110000148054080b6e10064548036080022d0476e080180805b2b00077080100815f7f001350800e12be0400a6080055700ac9880680205180016080131909f92480420c451800300800e5931e6a881c408003fd06cac081da08010910040fc85bc080046900bae4800c06a6a4000684b43000b4b471e8000c0806bef000570801a0800e350f51dc800a0801aff001d58801405650000480803dcf003c5080360807ead0169fc806037eca4001e080033500ea88805409970db0000208004020fb800600749880060044c280036,
  0x80023b0be33881bc09b940001808001f3019710825a216d3400ee26fb80000c08000d301576880c6080266f0f0d44804408013bb000d3480dc080095904da6c806c019d0400020391c0002a233864001e081ce010002f08016080312d03ca4480fe0864dd70001488054734b60001e1b2dec0016080204d042648801e08006a3562b8481f408060bb002aac80121de8b0008a0277f400b408012cd04b974800a6936600030082af970000c08006080605300fbc480241a4654005a0800905012d688014080ce4d001130844408018e5012f58809c58843001a426ea980016607fd40018080178d22c83c807209b778000c14bb30004a080359b06aeac81020800eef00678881b69933c400a2081cf150007e8800a34a694000608016970040c88006056ea40068178ccc001605244000300801d231a4ba0802a0e7fcc0012080008b08004a301a3590006,
  0x75c3e4003e6ee00000e4080305501b4b881c61e318c00f60800b290038408138a042b00014080015b08001a30fd0b9002a45ef6c005e0803c1f02308880240800a97095a9080500801837010d908010080011b0c9db0803201aedc005acc32d800340801b550af77081b0045030013a025e8c006008030710009d4802801b414001414518400180800fb3007534803c08033070068b4803408000e506b1fc80f206edd0003c080098501980880c00735e8007c10002a521a860817c0800eed002cc880ea2dbf240046080108700ca38802a08004a998291480540800c89003b7c805c080152b03406c801675c5e8005008002c5043d38803c080148d008c90801008118270001b081820802659016084801292c3a800a0080810d00097880260802ec10044fc80a22b55780012731cd400180802e250212cc803a1a3df0000801b26000f00800e8f190780819e07caa40046,
  0x629c40038040a440006080010d03e170801e0801b9d1930ac802a080692f0004c080120726dc000402d18c003006d5fc0062080d757000190800a7a162400a2261d3800021e7eec00f40806a0700d13483fe08018710018b080760b307c0048a32834003e033688006c08000c192b7608300080038f02f0e081e418c0a80012080a98500aa64803c080110501361480660802fdb049470800629ce8c004a0887e8f000070800a0807825007f2c80140802fb305c5cc8058233b74009e08fb42f000058800608332d700004c80820816ec50000d8800622cf2c001e080635f0013b080020475ac008a0803853000578802a080021d08003e501bc6500580815aab0000b480180800f59000f6c8044080146f0027d480280801a03002dcc80500800f0d0de494803c08003fd0188b4815a07b06002903c6a000036099d3400729d5430011e07854c004281b31000ba,
  0x8017c9002010825e08242e70006cc804a0802803009e608006023ce4001608000c52f38c8802a08248ff00024c805a080124719ce608018080050b02d3f080cc080193300208880083c8278000c0800e87004a90801208024f700535c801608002b323fb2081100800e7100800083d2080038b006f4c800a080004708002e70553090026ced4ac003c2d9b3c00ae08325c700009882d6080214101da4c808a05de1800b4080420700ee00802a18b26c0028062034000206807800100944880018385578002008028f7000628801c04ac70000c1174680006080029516f56c80543aec84004e03af08009c084afcb000030810820fca004a62e306c0012080362300a370803408000b5d5604880ba080067900a044802c08077cf001534807608dbd003ea08fc1c003810580c0006080004f08000bf06010100100547e0000204378c003a0800137017778803008bf131000018801e,
  0x80bd7100a65c801482f5ec00a008067e500509480aa0800f9511cc2080c408000a7080010f03d51900260258bc002208b6f800020ac2bc00dc08927b9000054800e0800ad90075b0805a081b4150002fc800a0c29b803fc5f7ab002e43b9438003c092ead10000108018088b22f000100801c08040bd0082c880900800c95351528801a08011c500db4c8052c90c3000bc0802abb00101880b808008e102d9a88122080a37300068c80541f3dfc001005c2a400240803a6700099c802c0970dc007623733000080800083080025903b9c1000a0802c1700c60c805a08004a30070f8804403db70001808058df000340804e2ca8e4001608001152aa548801e08007c31c0284803e08006530734c080e401d69802ee081e2c00a00a54eb700000c801e891d200002080014b00f944809a0850a490000a880b4398e80000e0804847004b4480703ddf1c004e03f1680060271bd8009c,
  0x80041900462c80140801d09087704802e063bb800381b6e08001208006070c06f4807899710c005e0802a4f000a3881ac0800097076840808e08044ab0003e480840801eef0cb394801499a5ec00a6022b780116080044f50ce6c82c808392770000b4800208026ad02a26880ee01d04c007a0806c7d0004b880240805c09023d50802251053400021ca168001e08000bf4f960c802e19b090001e02862c000c0808803000624809806a64c002e29f13000320800b3f4c327c808201f42800de08004e1d9ded480321d4128009c0825015000430811e080337f0007d4813402797c00e20e7fa8030c0661b001f808e0a67000060805c0800f5314dbf8801e0800b6f0069d48036177e8000063b65fc00360802353012788806408003a90114c0806e8619340066094c78000a085d5f90001a4802a0800a6f0560d080120800607003ad480020803f370035788016,
  0x132c9000023fcc2c00d00801c130020c4800808008a503a82c8856080169304ec90803c22ccf80060096ac800020821d490003bc806c1336fc003a08000fb035f28802c08880670000b0802a0801763001604804cbf66ac0032080cd670001408090091af8900002080120802cff000fa4803a08004c10325c8802ca5c050000a0800119080037700cbc50012673f080044027bf000041c1ce80018080006b1301b8803c080006d080010d32b141006608116b3000564800208003b30800481008951001e0839faf00040c802832d20400023c6b6000ae551a74005a136f7000160515f4015c08092a10022148356080d9ff000340855c0ca518001e0801bbf0205a48024039864002c0800611013f84801e0281f0001803d940001e08ead1300005c800a080144d0652b0800208002dd22397c802a0f39e800820805b0100147c80308a2ab4004a0805d05000b608010080002b1231808012,
  0x8038e1000b44801c0800a4939bb14804408006b91cc334801c0800cb36c0ec4801a0824faf000130804008006a100f6f0802c5d3868068208068ed0016ec802a0800097101ee0800c05f3880026080509300060480460803001014eb080300800a319788708042096374b00000c803608008bf00e9a0810a08dd1d700001c80a60801b9107ad0080fe0eb22c00d608002f50459d880180307080014087b047000100802a362a94000a2b0a580038080009d08000e9021ef9000c080024b00bad0800c544cd8001c7e6cc00170325fa0008a080a3e500d9c485a6157780004c18e2c80002086dddb000094802a08000f11fbdd0801c080101f32cfe880480804541005b388006080020b15fc0c80120c71e80054080059507b3f08048080035f00bee08030080003d161d00800608013f90052a480180800af300255c808a08003fb1fcc508044080a59d00596880280c4578003e0800a816c012480d2080001f0800049af6659000408b81e90000308030,
  0x8002ab01b4a4800e345790002408009233e5fa8805804a4180002080007139047c802a11506000600804969016520804c0976d0b000018802c759c1000c408003b90492488074d78e80011a08112b100122c8064096e5cb00000c801401a944000605cbd000789972a0035408311170000c880720800aa98a115484fc08005ad046dac8018080568302532c8018080edd900018c8066409890001e08002dd26f6c4802a9c40e0007408003b300821880480c14f8002a080080500329c800a0800067080015d0d1ac100020212e400404c37ac00320b69c80028124248005608c4273000034800a032d1800a49bf600002a0800dc700184c804818e924001008000a7080058f01d245003694dfd000021dcc24001c0612540050080a5c5000e6c806a080317f01ea2080381411f00046080505300b724806e09e73800a8c55b88006c03e6200072,
  0x97274100000c8446080011b01b320801608004270037148062074e70000c08053ff0323488040082a3310003788008081abcd00015883c608009255993ec80060801a3f03c6d0800408051e300109880540800281030300801e0d2324002a080170f13c0b0805a162f5400540fca14002aaaf640000201b41c00125a9da800b808005b3102588803808002dd22a9488018080015b017108801e01aa5c006408fd6c008a08164750024f0853a055adc00f0080159b000d5c809808002236d60f4803408006d983ea7c801a0803c170054b08054080045d019e28804e4e1244006008001f308003b90161e50046531540019e11a66c006008001d3024c9c80540803e5700273c803c08315f70000cc80080803cbf001cfc80ea868fc000180aaf90002e4a8be40014087281100002c80180801271349ccc80400800bf500e88c803e08002d73c5c208012301fb4004808013ed00736c80060800ed1003520800a,
  0x81e30500052c803a08007cf005a00816808000fb02ffd080660800223080058f00d7ad034a0808d5b0001f080d2080817d01409c807c0861edf000024803297fcd00048080064d01acc0800408000b302455880381ac7c8008472d340003a080012508005a700e7cd022a08004a9008c988012047d040012065090001c19c548005408277c1000150805688f1cc00360800d13004ef8808a080edfb0001f4803a44f910001a027cc4003a080096b1b823880fc080025f0ee77081b2b69dd403704017b4006808017b90362e4802408002230a5434808e2e83a8000c08070ff00030080328e043c002e081d7bf0000c08020b0ea000028027510007808006fd01a7c0804e08003df98829c802c08009ef0159a480c408000e30c2ab4800c129abc001e08189c10004b080320a7e5400041174bc00ce0802ddf036f388016080023b0063fc803839d5a40028020d6c0048034a940180,
  0x80027708002d7024ad5003e01fdf0009a0f458400d401ed34001e030368007c0800ec300300080fe08016690281148016080002f08000c7082a2900263eaeec004c9adf6401fa14230000ea08000ef010d2c805ebd567000c02000003947af0c030260130002c080d8fb000d5880760801ab10636b4801212a1e8002a0b3b1400020808ddf001210800c1d6a38004265dcf4000a080088300e6a0806611fd8400e60802141001aa88064080095501c8c0806c0800dbd0c8d48800e080142100f38c82520800059080013d64085901a40802ce90045e0801808024d7085c908052093d4bf000024803c08063eb00024c806e10d84800468f2bb401dc0800af10aea2481246804e401c20802f2705d1c88030080010108001bb041e39002c0a24f0003606ec8400060800a3d0024288010094db8004e01b48c0006239130001e22466400140280cc004e3be270001e,
  0x80037300b4c08006080033b006ef48024ca2ffc002c08085870082cc8034757e0c00d208001cf354a08832c0823bd5000650800c0879d2100003880100a075800d408000b502a790801e080548f01c9ac8028d207a4000601a058003e080009d0a06f4856409d60c0040133af4003608001cd046a88802a82ee34006c08006d9006f0c800210df3800127fb1f400220217b000120801237011f1c809e7b22f0009684f28c0004507f54000238b79802020802a8b033e348020080188500436c800a0800dd51e7f8080720800745103df4801425915c006408c1c21000024802408259f10007bc828208001eb14f8e0804e03da7c005c087aa3100005c80c4081223500315c843e080059f0275588018a13a18000208085f90028b480661ec0e8002a08019db00194c8012080082700a0108030080002f191270802808002594e5160800208006c515b4d4801e0d5e20000a,
  0x80013dd297e8800c0245500018033640000608011ab00353c80280802ddf004a6480c8b30854006c6b90740042059c48002e0805c750002dc80503f14a4000408001333f234c803603fdc80006c15a44000e080043f04a720800c08256310001588018124358003408091f3001950801208030790088d4801838fbd400080800083080018d25abfd00160d2de00020080254b0067a0801c0465a800200818221001be881320800445080ffc80460800a214fc6f8805a08234190007bc816235328001462a68a40342080ed3d0004f0833c03a1080046081468d0000fc8012080463d00a1b8800808004631620088040d165f8006e08fb76500004c801e1fb6e000c421d7880074080d98b00013080242f02d8000a0894cc00260800bcb3181a8800408014a1005e80802a0833e5100005480aea431f000060829da300054c80a85acad4001206dfb00048,
  0x2eb088000a0990a8100000c80600803a7906c95480840d652400120800d55583038800e01be0c002e080011908a810801815abc000d8080c9df000450802c08016330dbdb880120e752c001e08010af02f64880e8091ba8002a199af40012098e50000208059450173bc8012106b380042080364d0348ac8528bd7e9400ba080015d00c6a08178080206901d790827e8b3ec40028157e3c000e0d82f8004c0801253001830803e08e4341000014802a0800de700916080a6091224002a0805bd5001a40800c0919cf30000488032082367d00009480060fada8004c0800065058320800e080550d00852480340800061bdef348012474d68000231dc74003408020ab0062948002524e580024080efc3000140801c4af778005c08067cd0048d080040800b03004068807808057d10014b8842208023f30454c4845408015cd0670d4802c08006fb0240ac803c0b8004008a,
  0x80010708003970168250012080114502b980806e2f2934004805c61400c002e474005408080c9002aac8034754374005c082293d00092c820e0c9b70000e054674000a020e80003e08021b301b3ec8024da35cc001e1baa800054238f58001e0800eb1029024802e080244101e3c08018080020908006f700bbb1004445434800a0456a38024601d7e4036209f99800e8080443b013ed88030080013908002c503b53900200800cbb006698802e08015c1001764805c03b6b4003a080067f7ee7008036080cca70001bc80300aa15400080333dc00baa34050002e01a61c01f20800f4f020910800c0541c80008066fb800362a2cd4000608005e708006d900481100243ea488001e08070cf0116a480400ec304006e516f10000610a03c00225ec62005420801a69001f1c81deb1bb2001340800223008228801c934ec0002c,
  0x215f001f21bd30c0048080b6ed00127481064cb750007e0808e7300a884802008027c500b9ec80129ed8b000220804b3b00678c807238c20800d4080008b08000d301aa410094080038f061f988024427d10012814758000160801faf007c5c8060081708f000e94801aaea2a001980800ec300265080160842b8900045c80bc070ebc001c0815ec50000b4808a449c40002439961800420801e3d0fe9ac804a080059fb19b20804208008ef2e38bc812608005f30e7070836008079d5019cf08034220f3803980557f8007c080007f08002cf06bf41006c0801183005868802002d838002801b5880012028914001e080273500b7a8800c08032b7007c20801202c4b400b60a3f900022b527d400322cd748009a097e47500002480500814dcb0004948010081819d0002c48006080076d02c32880a408135af003320802808004451f2330800e0803e1100dc34800a08003d16dafa0801e,
  0x73a08c001c0839cb900009c800608015430be9208018080044f090750802c5866a8006408029e3002c70801e164c940042084690002a08000615b773c8002080098f074ea8806c6139600036081e1bb000df481620802af10093508004080a3fd0002b8806c01cc50003604ba74004a0c6a10024a08017410c92f481fa08f818000c2fe670000c0800049080011504b129005e0819bbf000534800608131c50004508060080015d080017507f8f1002008029e901e5b0822c08007c36ee4b880d408009d9d228f080b40800cc7018448819808004c1120b7880040803f590037b080067f661400369dfa28003208b14a500002c801c084b6c500012c800e08000ef026cc080ee08004e1038a6c81a021dbdc00debe7288017e080134f001f44804e0595b000720809f370035dc805a0802f4500d608804401ee5000b20500dc000c23a9b4001e080f48b00031880aa480494002e0800a97001908802c,
  0x10ec10003c05b5080006080183b00ad8c802e01da900224301118016e09b785500001c802e01ef900032080022d77458c801e1565f0001c0800167080019909a2d9000608010fd0011c4801a046cd80088127848002c0b2b50003a08ffae7000024803001f89c00480f2874008409d3a40014080038f45a994804c080571302f09480801af47c027c0808f8d001a3c82b8313864025808e011d000064804008019cf00372c80a8080873500399c80300804a5700b3c480080284e40010080050900f3cc80061b44a0002a080404300ea54800601a3400006157074006214bc100010049530005c8131e8002a549eb4001c082cedf0001a4805a41a528006808006dfd02ea88030080d37500029882da08043ed01b11480067284d801ee0801a510009d4802e521010000c0d4508006e0808b9300242c813e087eccd00004081ce,
  0x8001b7421468800c08013af193420801008008590b6a00800e08004eb0c8e04805a08000490588508048c024a0000608013eb00a76c800c10004c0012030778005428ab3000886e406000140800493009718801c0ba2400020400000279072ac00c080064d0033e8804818e1f800040800c772493f08048080094d003840809e08034d300196c800a01e5d000f2026bc40796081c415001b60806e0802e93003cf4801c034d640030080095f4152fc80b60800ffb00b180800a080da3f0003fc8002629b8800ac0578d0005008dde130000708036087cd4002208972190000c0802a0b8dc400240c4a7c00021625200028080038b121f50803008001a3020df080020485d400301d2b4400400800e7500807c803208018350129b88036080051700f7b4809c080003d43fd9c80ea0642b0017e1d658c001ecb8ba8035a080ab01003294803e24c728000c,
  0x595be80030085e88010608000c7013f4480c208016c30030b881b00cd98802620805c7d0015cc82843e84b4001c08012b3001e6c801e0800595012ca880e6026d1c001c189624000c080358f01125c80241d50bc0018080147500377480c608000e30540d8800c080253d03ad1080142554280042911674014e292428004208001c9256284803c03ec64001a05fae8007608012af0339cc8026bc8d60005817571000180805e2b001500800608016d30018e480500807b350001e4801e026be80036086fbc0060080425b002bdc8054066cac003004fc540028080083fac1ebc80181445f4001208007510f8f40813e08002a10aa1cc827608000a3282eb88252080033d08b50c832a080470f0020a0804411cde800c0044d98001016e798008442c630005008097cd00f6d0801208005fb002d148016080f773000540804209568e90000248002,
  0x80035fc25b7880200d9f7800ba0800a1332a95c814208001e709d170806c0f9798003208018c102b77480400800bc313bc9c80020800ac100379080540826fb3000ab88042080a21300471480060800557012a48805e0800eed006d14801221f798000208024f702dddc803643982800881498c8004a01b9dc004016860c01c2097aa000385f8c70000c080637d001798801810ec68009408008ef026b808026128554002a080e0b9001ba0801010000e50438c080e00802047001300811808003b90c01b08242049fac0018083c1ff00004480c60800a7f017990801e0ceaec030ca2ccac00160800b93239af08018023760000cb16e58001e08002f5005eec800e0827f950002f0801c081c14b000108806e0802ddf000d3c80425f7b080070080003d080006b1066990018080183700ae78801498906000040804e17001008802a083b0ef00003c803c3391a4004e0810bd70003f080ec,
  0x8034690024e480026ad49801c608008db08bee4828e08008dd020280801e9eaccc002c315ff4003a080021d12d7e8805c080040f3982c0802a1b883c00540c0b9c000408000b506aefc80240801fb50b01fc802408000a76e4bac80ae080142f038bb0816e0800277006174801a0804b25002e40816c01c848000e08073e500d6dc8078d2f694002e080068302b68080801e9e80027608004c700961c832a08016d300c04080beba378c00421d97c0005008026cb02a3e0800608012d100e824800a0801a7d1d898080120800dff00417c80600aa274000e149a800042080035900a52c801e01ab40003c0800fa3005af8801e0cbfec3000004808803fb7c002c1a332c00248f9e1c0064b40954004a01d00000040800a75609ee8806c08002c500c8a0809008000bf02a60080302ab76000240803341000648852a04d7ec003a0801d530052b0800c083fb990000788078,
  0x8045b4004c01a6ac004e080a033000ee88134080892d0031108136080c49d003534808a080021d08005990075910096110a24002408003f1666f6c800e03d6a000040c0ca8006c080008b02f9408002031f1c003a08009ef0133088080080a2b30001d8807e0803119009bd48024080102b0f292c806c08001670c0a3c80cc080a62500bb04802a36d7c0003660bb240070095f4c003c080273701f98c849208002330709688048035ce80042081918900159c805a080325900e910808608002d708002ef00d90500a2032e400024140438002a080019900fddc80280807d3f0026948014a844b40006180000b939460c02a06690400160808ecf0016e080020930f6d00002c807c7fa8bc000208692000a21695740058081a4f10013ec81b20800d1f00689880d204bb9c00f0044f24000a080c6eb0002708122080620900c8a480060800161080089b00c9e1007c080aa8100649880740802717083680812a,
  0x26460007809f6900018080f763000a80803c080b3a5003258802a080078d0a5bf480180804b6500063c804208005cb46c8008086553a54020208024bb00db30801e252264003208430270000b08004da278800f00800e9b24e448806c01a6d00030080122b1ee430802408021af0171488008197e8800660d88bc016608007458139c08030080b66f00636080bc3d6d18041e2891f400386d2e44002a0801edd001798801c0d7bb0000e0800a9300bcb4800c09d6c4003001bbb40048081bd6f001d2c801e084e473000070802846f080003808000a7080039701c751007c08012731577b880d208002ef00561c809c080003d080005918c9b5000e0808fb9000d60804e0807f33006cdc80fc080075508ba2c800605e88000ac080186713b4c8805c1462d002920801aab000c9c802689300000460800e35132c0c800c08125f5000354802408007db005c4c81742386ec016a08011590a25d88006,
  0x8008e1b5b5a08018ca50f000020aea4c00be1cf890002a2511fc00389fc104004608a021d000060806e1b3e0c005e084eadf0000a8807e09696c001a0819c8100021885fac938cc003608fb53900003880100803e87002c288008080119b013c28806c024ef000580800397305580800e091f84005a057e5000280800b47011e20803c0803995001728800c0e2c5000800809dc3000fb080be35f7fc000208000f10dbdf080422853ac000a166ea800080e1308000a080beb10003b4803e083e1290000c8801c188ca0003608003a90069fc80a8d7af3c0084080028d0ee5548020080177b001de481260800067080024b03a3f101f808002f5005420821c01fd6801f208c73af000064812c1b01ac003638d1c0005808031ff04ca70806643482c004a73a530000a08002f9008154800606d170002420bea8004e08005030a12748006,
  0x8054fd0055108084083042d0006b88034bedb800006080119b00adc4806e08006f1003b7882280800a6f003958817408012d100646081fe080d829007edc8016080030501ba3880900801511001ed880f2080051777a22c81f208021dd016130800c0804d3300d4f8802a04f4e4001c100007f4861ec802c04d264003a08003c702bce080061b7ecc006608001a51d9a48802065c018003a051dec0048085665700018c801e08009050086588024080025f2451c080ba08008411c095c80ae01e5100002080826f000244803608002b383a500801008000bf658ce080080800c895d04f0804608001df24ef7c8054080022300c26480f20c0bc804d8080079f502a888008080c46f001f58806408005cf2c57d0803c0344580092080a0fd000b6c806a2e0140023608066cd007b34801216507000100801345108990800e03571c00106fea24002c0c7c4c012c0803be300d66c807c8e90ec000829d074005e,
  0x80006b064800801e08b81ed00006c800e356378001c143d90004808003d7067ce0806608010e7073914809e2b35f8000a2f649c00060e4ca800860800805004b2c8010080002908000bf0dc23d0036b93e20003802bc9000dc21ea1800742a31f0004e804e6c0024667e7400aebdc11000784cdea000460800139069edc8078037a04003026c7e4000c0843405000114803208001f3079e5880c44ac70001b20a1dbc01ec080673f000e3c81f8081ba0900010c80be0800d850040f8801408007db0157908034080860f0063d880183a933800120816aff0003b48038078d240034048ef400120bb3f80036063cfc0228027e04004e080004708001af18ed610006080028702787c804a08ba7fd0000808012081c80b00008c8004080e8db00072c80320802cad03b4b0802e0800d3d15048c8020084f6bb0000748088080220f00221480200800fef00c184808a,
  0x804eb3004694813608040f703df2080bc0821d4b00084880761000d4f001dac807e080001308000e33e2801006c16f8a8008a01a43c00300b643c00240939d8d00000c800608000c7015ae0802c06603800a80803379009cf880ca14b854047c151fcc002e4ca5b0001a09b8a7f00001c800a080dab30008b8804a298fe4009c0800e87002ce48018139fdc004843509400a82514c400840803419000dfc809408000833ffef480542aa50c00382d7414004c88b4ec003608010a50d27208002346a0c000a1ba3c8000e043334000408321a70002c480860cdb88008208001df080025704a455014c08172990007c4811e021fc0006e080007108b5ec8124903d7402d80800281035354816235480800a6049c14008a1c6968001a030bbc004628d17800904c9f98003e0800f6700454c803a080a8e50003a8802cd379200010,
  0x80291109e5a482ae06c260026e080087100e9ac807a08002810800577007151011409b967300000880220f159c00605db82c007401a14c004248492800220800ec35a48fc80da326c00012a37cb8400800808963001184802a08000e92034888016087e1f7000054801e080045d266c70800808b8ea90000a0804e08870f700007c8040147564003c0d0cbc003c0803a63008e2c808408003b305a7d48006485940006c92f628001a0c6b9b500000482080800c110016a482d806b204011a05b24000ea08221ef001334820a3f518800280800fd30037c8802a080122b0ef2ec805a08002d75aa38080421254fc0066051090001211ba1c00420805deb0171a88030ae9948001408015f7023600815aa1c4fc0056061e20001e080080f00205c80a613b61800200808ac700035880a2150134003c0e543c001c1ca1840024085d86900006c8068,
  0x9167400b0080023b0800313010c8500580782dc00e621a2d00024aca75800460801f5100084c800e3106c0001e08004493d6444805415ae7c000a04d74800aa0ef2ac00d0080013701d84480a2080732b003b70804e0c0c9c0014081c83500010480720805f5701749880b408006bb056b00810e08032e90059cc84e003b734023a065e10007e080696b000d6480104db1f4000608000b3080033707e3d9004a14914c00040ec4fc00140801e2f00cc44805e8fc8f800420800923001b248072a1cbe000bc080037300a7f8801c43b6f00006080e3830008f480060802665008b38802a080008908001d308f16d0026080017f00c5f8808e251ff400380836be90000bc806a0806c970002b8800808023ad02fa6880ca08000fb08004a30136ed4006080089f0e75b8801e4eb57400860800b230fe0e0803010000356fcf808064021af8000c61f3e000a84fb75000de090d711000024806c,
  0xa566880010081c3cf000108802a08037f100047480c008021f10b7dd4800208016c3003d1080420a4074008a0817527000cb8825008000bf39a788802a7f566c00320804faf004ac080660806c7d00075480040804f2501fbfc8014377ac40004100000d33a52480b408031db0026f48012080009d03bf10806c08000d3038ef8804a171f1c00820801d090071408674080ac930012f880ae240ab400100816cc00123a420800260a0d0c0046080012508004eb017ca100120323c4002c9802fc00060861dd10001e880240918dc3000010804e08000fb0ba494801e4acfa8003a021624004e046db8003e08012d13e75ec800a08012b500a758800c08532cf00030080b4080072700b2f8818c080006d03a680802c08015970ef2e8802a131ef4002e038298000808028c100081880880626b80012080002b2239ec820641ac0801c208005d10d339c816c0809ba700069c81da080bc23001c388006,
  0x4b01ec011609aacdd00001081e0db3bb0000a020b14007a0800f590047088022080b6ef00048c803608073bd00022880ce05660c004658f650030807952000467a325c0008047e04003a0805beb000690804808002f900cc0081c2081b38900009c80269f637000345794380026baddbc000c082c07100056c80a20801a870cf46080460800ffd00e0948008b9699c00700ea954002609d1b0f00000880120800b3f233d7c81ae01e618014a3dcd04007a08001750f6230805a0800e7d21f844817a7f4f68012a08048590100d48054080004f0788f4801a092c0a1000038801808433df00009880a80d9a08001808000350800097053829000a01db2c00b4080083f113124804a080267b007c188046080254301de8c80187e56f4000c439df4001e080017501cff880c20800f7f00ab5c853e08002230371b8812215c124001c0801a110164dc808c0c879190000048036,
  0x80018529dce4801e08005950053a080561ccf5400520800d55005190800e7c58b4002808017d517b89c8038338ca4001c326ebc003e080413b003ac0801c11011800a2a0fe240048034344001a08074b7006c808178080234512aef082fc31b7e80192209cd401b008002777658fc800a0807105005d0080020a309c00460800407003ab0802c080004f05ffd880529e5b24000c028b84001208001c102938880540800e7d010a708014170c180004082d6c1000120803c08041150059e882a008052ab0037c8802601c14400182efd14002a044a88002e08006830eaccc8068a8065c003cc625840226080069d02164880f80a03d80118080022d06f37882f408012730b60a080200226a0001661a2d400020a2a70004e08006fd00e4ec803a08000e91084208002080433704ecd4800c0808209002ffc801808022730038d4801e0800065076078802e,
  0x1a3ac003001af04004e0541f8002084f788001809312d3000038800608000e50136dc80520800c8301c308801a14315c002e080220f00a6f88062080abbb002c5c8006080078d002018829e5e3c440240308eec00561f34c00066025ed4004609541c9000018812272110c001e0205b8001e68a41c008408003a1291df480b80800c773c1614805a08f880003608015c5006d148060080006d6433d4802c0819e670001e480b20802bcd00142880b401b21000120800293007a648074080b4e5000184804208008cb206b6080220821eab0000e480ce0818bdd000140846c042e580092036494000c080202d001c0c801808033830016dc8006080002996a0f080be08433c70001a4801e08002e708004bd00c559000c02ad20001a0804031000f4c8010080c88f00116480300c8544002a80d8e8037e100001f991b24805018695c01620807a7d010688812c088502d0000208082,
  0x8bae38002a08055fd00047480120802ee70010b0800c0801c550a8e5880620e0774006a0868e0002c080124701c7a8809a083e7d90000548300080047f00e66481ac08020fb00088c800c04621c002a067370002a0808777002b548076044730005c08051e301bcf880100812ef50004388018080013305b54880cc08020e700e130805004a23000900804c4b008ef0804c69faf801500c4398000e0800e9500362c80340a46dc006273aad0003c0a3628007008820b7000078804808000590464e8804e0800dff001b6c800817d574005a7a6d08000c1b8c3000ae03aedc02260e203802d60811bd500030c80683248a40018235e8c00182401b4001e085e3870000d08084080e2fd000248801e08029ab0006c4801e0439f0008208078dd0025ec8056080011b0678e080585f1ff00164080b2f90004a880ee0ba0b4005cbb59d40058,
  0x301518004204965c003623bf0800a8085c62700007880023d8f14002a021320003008053db000b00801c02d9d800300811ecd0003d880ae0732fc002a387588001e08009f7095c948006103290003624f4bc0012080056524e76080620802831003a84803a4b0198000c8de370004408002e39c38c8807008000b30a3638801208031ff02610c8086080569b0008d88042080b4b500400480421938b0014e0801aab04de8c802a0800011483000818e06059c007c080326f000b4c8026080323506c02081600804e9500af20801208ad77700003c80a23d1478001a0a5b3c00ae080012508001330277a90160080118d010818815808002a100788880660894b9b0000dc80760800445017640802c084c3bb00006881b408001cf11f70080021c28d400540894e890000f48028084c0f10000fc81be0801079346d188238162af8000e930f4c00ee0801517051ae0804a082f39900004c8022,
  0x8009254fa768805a23c92c007208066b5007b10808a01fa8c003a0829daf000258800808003d70a07c8800c5c7100006610a08c0082045d5001860805ae502886c80c608001f7080035f007d29002c085fb0300004080a008022910b730080081084300334d5d3c803e0ac93b8001c084325300009080840800de50bcb98800604d3dc000807bd34008808005bfd96104800e09c4c0000c08002d701c138801e0800f47013dbc803c03b86c003008003cb0802f4801007500c00c2080153d001610802a0800d3d09b0b4801c09cf17700000c802008001150d780c803403819c00d2080039729c8088050151da8007e080169301db1c8004044e74001208000e92a1e30806cbe0b48003202710c006a08022f706f840800602169c006808a757300004c806409c137700000c86140813edd0003d4808a0802e3f000560804c08003df02a4f880064374fc002a0802cb300dc988078,
  0x808c8f00bbe0807808000291996b0805a080990d00b82c805a79cf38000e30bf8c00101451c4003006dd640012080014b2b9698805a0825bd30000b4803c08003e50698ac80ae05f58001d00358a000060dfe34000a9dadc0003208936c700002c836a022db80270035f88003c0801afb024ab080122ef554005a080c857003408800205710400780306040042080701900e1e0803c1397a8005e080227301029c807a0ea50800543709300078b9dce0002208002e300f1748020d67efc00180cb5e40036100002989020080880800137045f308162080a4e100179480260870a0007c08f1480024121ce001380802cef031710814a0815adf0002ac81c8080a52b001b9c803665622000265cdb2c00360806b87010408802208053ab00372c808608044170365a88006024ee400480983e11000014801c128364003e,
  0x80013d050610800e024ecc0010369b64004a0800ddb0059c0801008535fd000120802008012b3003b608054080173300578881a208002c508003cb00cb1d045208354130005b080180803d9100b1e08042192ca40018083f7430000ac801cb27c9400a808064a300240c802c0800a67003c04804e08164a10027b08058080015d08001611c38c100540802d65075b288042186f9c0020067e940018cf4db4001c3afe24017008308c30008d4800c080753b011074804204327000160800223022d9480180800515335f94804a08012df429e80819c3c7788001e1eeb14002cbc836c003a080119b001ec080501b7fa007560bf824003a08002e34f758080020982017000014803001ad64007e0800727017420802e08015b50104dc80180821721000114808c6fa72c00040804bbb01d43c803e08021fb001f18803447e3b0001208000ef022b3c80122920c800541da5a000b01e19c00010,
  0x2e3e1c006a7febe8002cbae03000360438d40346c02da800326f9c44007c08018fd122874803608184eb001110800c2d598800320813f6d00152c801c0803ec900125480c091bfcc0026080d8670001708010080132703d71080802a03b0000c090d785000038804c0807dd50001e0803e023714042c13bb540040d53864004208c5237000078803c0485d00020080594d0058d0801054a4d00002122bf4001c7a226c006e08000c7013ec880100800e8f0076688140d9f5c800460811f8d0003b4801e0800b0301a5b0805609e98ed00001483f008007f70060c48154059724002c080052715a99c80281e9da4002acc4b0000140801fff000b48812a3638c4024c080089b0644c4801808023630022448036081ab2d000930803e080138701a11c804e080629b0023a8809a0800c6d336234801e107bf8006208009059756bc801e690a28001c,
  0x80658d00091c807211e238006467323000082aa120005e08080f50007ec80d2032c4000b454b53802e440463002864d385c00301126ec000e77b3a800066899d4009a033ee800320202dc00120805b1f0008c0800a081dfd700012c8008,
]

theorem S0 : RSFrame.seg 52065389000000 52065389997746 0x410400000110500114000114100010414410014414104504004505151414510445514454504554545045551551451555514515514100445555551551514511414511155015555551415454550454514505551551555454515555050414555455555555550555515055455555555555555510555555010550511555555554511550555555551555454455554551455554555555551555514455555415450555555555551545454555514551551110515415555555550551515515555555555555555555554555454515555155555555515555555514555511455514555555555551514455555454551554555515515555515555555555515555551555414555555455555515555555555555555555555555455555555555555555555555555555555555555555555555555555551555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065388991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52065389000000 52065390000000 52065389997746 0x410400000110500114000114100010414410014414104504004505151414510445514454504554545045551551451555514515514100445555551551514511414511155015555551415454550454514505551551555454515555050414555455555555550555515055455555555555555510555555010550511555555554511550555555551555454455554551455554555555551555514455555415450555555555551545454555514551551110515415555555550551515515555555555555555555554555454515555155555555515555555514555511455514555555555551514455555454551554555515515555515555555555515555551555414555555455555515555555555555555555555555455555555555555555555555555555555555555555555555555555551555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065389 * 1000000 ≤ n → n < 52065390 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065389000000 52065388991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065389 <= b) (hhi : b < 52065390) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065389 52065390 RSData.cov b hb hlo hhi
