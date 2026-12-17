-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065375
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:01:19.697779+00:00
-- url     : https://prove2.me/submissions/c7f2ae4d-15c2-4d6c-bdf1-8164de64bbc6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065375. Every even n in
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
  0x80060d625b60800c0802291016908801e08a4a1100002480020800a49ae8fc8805408034e1001b2080700a7580000eb9ab6c005aa588d00046d3af340026080023b00c158802e08001510157ec807e025c8000600873c0000c080020b0093d8801e60fffc00780801e890c48b48012039198001285f86c00c80800551668fbc802ec04b4804f208067c100c774822808009f706c48c817408008e90068348038bc1a4c00362978300088080001f56d9c0802a07a9dc00423a60980006080064900abfc8018078b4c0002081123f000118800c01c090000c0805a1700821880780848f80096080625100036480300802eb700f52c800a0857b2700004880260800bb700521c801e0800035483460c0120848e3f00005c803606c83000240800161911c18804202d584000a08028db0d0290800e080300d0287fc80360803383000d58808402c12000dcb0c3e815d8,
  0x801cb5011fc48092080004f2f7b00800a080116901bc24804e08015c50016b0804a1234cc00a808012cd0f4024805e080312d002f10801e03255c00329a2af0007609ab54000c0801b550a4ae480142f4934000404698c0086127ab0000a08010e7065cf48008080078d00691480360df4c000180813c690015b0801e0af984000c0800fa301327c80461338f0003e1e6ddc01c008010af004524820002d5fc01740805b4b002c54814a0800cb30d8938801203eb1c0222080240b0092f080a0088f86f000030803c08005650d2738801e08139510000e4807a675778007601c3ec001e080d823000cc0801408011e70039688010881a480030080029303c4f880b4068bb000440288e801e008039010137188052080069d008f948014020ee4002e0800329017f4080664d0c4c001e081b07700016881020803bcb00093c800e0800377006a48800c080038b0125808010,
  0x801d95173cd480fc0837c6d0000448024077294005e0801d4b0015a88012732684001e0708780030080017b080052701a95900d28d7bcc00849bcdb400b6080dc49000560807002c1c00086292f7c008208002bd01ec90802cc3f0b800520802c69000ef4800e0800209c12e088048464e4800ee51c3b4007e08106510005d0852e02187c004a080038f00724080720801241078f94806a080040f022fc8801408047390072208028086a32d000030803002e47000060819111000cb4807e080004f03df08801808a81ed000048802c0800101073c608006081d3f50004948066080606500cff88004080eeab00054080900dfda0000c08003d718c3d88066080477d00a6ec806c08001a552191c803693d548002c080198121a0a0801e09acdc00605b87340012080033b005e00802417fba800660816a6b00015481020801e0100aa08871878e1d8013201aa540008081f2af00010c8010,
  0x3d89000120803f4100420c804e08006853a8630806802ca80001c035208002408000b5028b00804a03dd440016a7b2c000720801597039e4c801e08002f500b160803c080010f166d2880200808e1500269880461d1b7c000eb821c0001001ad6000080800c6d224dd08004080064d0031c880240d8b4000022c1104005e0a2780003c07e228006e0d3de400720221d8004c08016c3002550804e0800b1b004a94800608fc205000048801e08018d10b5a34802a0801c2d0af578807263861c012608035d501195881380807105013f388104c267d0006408000b52adcf8817643e0ec00220800511080075500415900060225fc008c0847c7d0003448006089b765000028824608001fd00dc7c82500800d2b0b7bac80186e448c00320e91580016080804b0002948008024ecc005a082fe510000e880220817d4d00110480620801d71011030806c0800b2d468a788192,
  0x807c81000344802879e06c00ba1c9230005c08017d5008188800c08132ad0005808006203e0c000c08141d30002bc800c3878d4001e0292a8001e424cf40046738b40001205ace401b2080789700c598800408009c71075b08020080006b080011903575101920bec537000004814208013ff07eb888012033bdc008a08003c70098d0800ca2ff7800200863eab000038803a8b0d7c001a1000035926d70c0fc080019100c5f881f84727f801c208018550140548150a1179c001610d95800a2080246706a86c80360800223006ac88038575f18008208029d7026e8c804a557020004811e09000280623400048080271904b5d0800208028df077ec480100bbfbc000c0804ccd01770c804286e1d00074080095500b94881d408013930225a0812c01b518002e088510900008486560800c612636808022614c9400620800493039118803063a5380004,
  0x881de0001c0d1718002a2674d4001ab2b460003c04d1380046dafa5400c09c9384014c080a0610001c481ba08001a3010e308054551238023a18b6dc02cc1063ac014a1000029677308804c08d630005a08e74c0014080c59f00274c801c080119b07c9ec801a08025930123988072b2e55c007c0d6fbc00020808dd9006ef8803a99752400081ec63400120d78a0001008004a938d78080262c714c005a0800b6f33c380805808004b10069f0801208001c100897c805a0813faf0004f8802a053ebc00540800c8906621c804408057d10006c480ee15691800440872ad50000d080180800f5b01d0e080460a420e900000c84747cac34000c028d1c0464080648d01820c8018080685d00074c8034a86e04001a08009fd0ce540805808004091b2310800c08000e908001eb01a1a900aa08223c30010f48022080015d01a4608012081d57500015c8014,
  0x43e9000200813b250006d0809408016250070f881ca07b7e404bc080080f02b0848076ceddb0002408002cf0b24b8801408005a7026e6080220801acf0388148048805f5c004a08002ab1982a88006080027728d71480be022fb000ea08004b11c53e4800602c5b0005a080019907eb94800c2493cc00066a46e8002408009ad4ef8108006080017f0321cc80260803fbf000928806408007b5524070801a450a7c0022080281b0099a8801408001df00bff08016029cac01200800d87057b04802008009550c740c800a14db100032487d6c00220800e7d01fa888014114f20009a080aa17005b5c83e0080006d09a20481ae080300101185080e60837b650001cc807808038210004248004080a0db00036c808a08267d1000dc880206ffa48001002212800120639e4003863bfd40010d64e4400d202d3c0002c08004c11edec8807e0802861000fdc805e080036d02fb508008,
  0x8e0c410000188324080006d044a6083ea277e3c00ae08003df0fe2b0801e05865c0018080668b003eac8056080074b01bbc880460ac5f8b00000c8012372d08002002b028007234d38c0054b6650400244b0d7c0066c87d28012608021410354a4801814711c0018080179f003614800c081f4ad000c5c803a032d90011408000c508001c10c5ce900ba1b2c1c002402628c00120805c39000b28803e09f6dc00a2091978053e080017f08003ad03ff3d01f20218e80008080132d051248800c0800a57021f40800c1f0ac8006c0c3310001c0800cf7002c888036080143300d89c8054ced324000e081c0490015f880429743e4003c0800a3108d76c806a11941800300828e19000b58808c8b4ce0002a08000e50a105c809677b520001e0825d65000fac80280883a9d00005480300800dff0257dc805c4d270c000408016c00140b7904008e,
  0x8002818137ec801808008dd002fdc800e8b9ee8004808039bf004678803006594800165252c4000c0835dad0001ec804e474bb800683d9b98003a080760f016ee480e609bc45b000008819208000ef08002950535650022080906d0014408018080091d004c5080960232d4001a080008b09131080160800277075c9c81160800ffd002a9880420800ef93f15dc81260211b8041463c3e002260808ad100027c802a0845f0d0000c08012080094f00564c80025e91a8003a0800fb312cf24801e08a1680008c7d1980018577be8001c02ecb00012047acc0012576768007808316310002b88068354b78001c144ab0002c8fe028002803dc68004e0801ea1051774803e080bd9b0001f080100804613029e5080120cf7d4000629fca0005008000b305bd00800608004fd31487c807cb2f56c00ce08912000360800dc9037b1c80100801b9d0014dc8036,
  0xcb1ae0000c08036af02dca8803008511a900022880380339b8002e6b9f0400480731ac004479a39c00d2082d0a700046082522771ec05223a1bd8005a08082f100142480040800be10014ac8048080159b00e70c8042055a28001e0800f31019f14808a08019c7010938800c08092830003c0802a0800b6546c01480500800dc7001f0c81740800ceb07f82c80100803cb50026ac802006fb2400280800ddb0806ac802408025d9013b6c8098080077300ae4c8012180e08009a080023300656480960ec3e8001e080c55f000f0c8020029d8c00040800dbd3ac59c800c82538400181b717c00600805f33009a7480ae08018c100453080442cb6e800102e74d800b654937c02e208eb8801d8080094912b178813870a1a800d408000b5080010f734711001209ad84022885b784000408005990096e4803203cb30012c0802ff5002f388010080018502df488042,
  0x1e359400140bf104003608000bf157c48802a08005b30496c4803408054fd0234b480fc080b713000594812c0806839008eec80bc01b14c00a0080006508001671809b502a62027b800f0180000b5c0508800828e9c80070080094300b0b8806e08003718b8f4480288dadc4004a080bff30005a8800608080e70089e4803030169400725c3998006c9c5720021608040450022cc80b8082bb0700041480ba080094f00d8f0803c080022304b588801a0801ec102399c800c0829baf0006ec802a15e318001808008511aa2d8800c08363a1000190800c08006f100297880342ef8f0014408175730022c882c6b8ad8c011a08092ad0001b8839a080746b00033c80142eba9c001208012fd000cf8803008027b900086880362e835c002e384600000e0802275028144803008003d70066bc80520b3760000c08019b100a2d8806c080170f042570802a0966a8100000c80c2116378005e0806283002064807e,
  0x3acf4400141e1ef4004e030758002e080018d053b148302081b47500026881780809737001488805a0803df3007b9c80fe765928012c100008915d5e080820808ab300354c801a086114b0000388088405d0800321c82fc00523056d0000c27895800c2080075702ab8c80d8bf40a401d404f6f400122e74580004086232d0001b0801e01cfbc002408000df02b944804408137c9000374804c080040700d0bc8006080009d08003770c8641008003824000700808f690001e081e008000e9080022304a2e1012e080ca93006844828602815800aa3d80dc00d808002d704303c8096080041b05d088805410fc6000160202ec0072214650004a056b64000408d7ec0032083256300007080522c91b4001e08002e303e430800e08001af00f6dc80220800e6b024c3080380800773794c6080780813b0b00085080468c5df40294afa3dc001e08036f705f4c08042,
  0x80003b08003350b4ca9002c0800b1100f2b0808208031db008db480080803ec9001f248082ccd6f800d40d6610005e08013d900a0ec802c0277340010b44f8c002a080006136f5888078080145903ee688096080002508001850f5155008c0800c5f19a8ac81f8079dbc006c0803d1b062fe480160800a390020a080060382d4002a0802a5f00060080a808000df79b210808008014e7000dd083cc7dbb0800cc08006233b54808010082320005a7911fc001e0800007903210803c048198005c127c4000700803d0d015420803036f900000c0b13d8001208031b10089ac801402359c001c5c0f1c00de08000435123288002084951d00007c80281d0bec000608028c10532c8801e08007cd01de5c801e14a4b000ea0804531004d7c80380801e6d00141480be362e50003c06448801166a84e40024a66f4c000408000e301a58c807e08005d50737a0806c0806a7b000d088066,
  0x17e670001c728358003c0800a6f01b5a08018459690006e0a8ecc001c08001753ed294803002c5a400020a4ee80052c74ab40002054eb000364721d40042080356f00e2a0802e081db7900099c83b614cbe804060259a4008c0805bf100051480340811d4f000b9480320826a01000508801c08017b303aa7080020578a4004808027ef036fa4801cb0448c00020808003001ba080220817249002574811a09094800500809f4300417880180801bc5135a58801214e7ec001e101ca800704cc788004e9d05cc003c083998f0002c4805008009c7017dbc800a089e9b3000030801e0809a8b003edc8386abd8e803ba036b7400fc0699ec002819d124001e0800a7f00b6d08012080130d005364801e2be69000064a5bfc00120800d85279f0080060816fd9000a5c80200d6ed400040846b4001a114f680028,
  0x2d57b40056d582c0000a080049d9836048036081052f000540800e0d2214005401c8dc00460801675037dd0805606a0dc0004cc79d400080800e09017584801806e8f4002e08001f300906080200800a7b01b32080281e88b000981301e000a81ca95001608e1790011408073c9017a48806808528804c00c7b7801740812e390027f080240800fd1009438801e082745d0000e4802a08002b315d30880140800d21003c5080a201ff64001c080606b0022ec8014116e94001e046af0006c09fc51700000880180801fb5001c888012024e8c0004080017f08001df0a728d00120801ab10037f880420800557db6eac80fe2d98c8001e0801a2301d8dc800c19c99c00720c8b00016e789d0401aa08000bf080018d042ef100f012ed5001060800dcd07a66481ac756d040144c7ebd40088080044502699480180d989c00f005c6dc010a,
  0x801e3d0091948036a021a80016084efb300003c803c08004fd00e844800e194bd8002202d714001808009ef0105e4803e08014b1002518820805e0f8006e0813dc90003dc86ea08021c712a35880580824fd30000a880e6080ac4f0001b480a8050bcc001658f140000c078b88003681dbb4003208085a3001be880223ceb2c00240bf30400020805dfd0257d8800408002230dbfc0801208000650800239074a0d00566735b0000a0815b1d0000e480020838bd9000118801e0803c2902374480640802fe7002f1c800ca0bbac003c08013af03ffe480120809133001c2080c003576000de06cf9c001408001d30cd364829208002ef0b7af886980800ab50032788076075264002c142aa4001c0801471000d5c80a2167c58002409dfe0000e156adc0010080078d060774800e73f64800167971fc002406b63400140807fed000e9c803c0800e8f0033f48004,
  0x800f6b02c8a4806eb56df8000a4bb094001a154f00001808032b3000cb08004055f98000604f7c4001e0800a97027a80809e021fbc000c0e2dd4001002f1fc006603aec000600ea780004808002a1121650807808002ef4c4a00804aadce1c006a08032d1006108801e27b06400261e7a5000180800aab00cc2082e0080002b08000b31484a100205592e000640809f6d002238800c0add00001402cd380016060894006e0802ccb028f108414da7658023408087dd010840802a080103d0059cc801c08004272881bc804402f3b4001608000c78a120080120197940084062e2c001a0822d090000e080040800139080015b056b99004408007555bcd908052184a4c002a5c67d8007e080121f14eca4804a4136f8004008007d3003ac880680805d7900035880160801c0900089480a811d54c0038049894008e080003d08004cf06a3b1000e,
  0x8218390001f8802a080132d11c184800e16fec800545932000076080152501be0480b60806713000598803c1524b00058080016133e28080140803653002558806c6f598000182dd510004e08038c9020e7c8082081451f0000f08068080d1950018a081b46e3ef80008505f88005a08006f75db234808e080099b4bc738800e0802113003484800a06f678002c0800251148e50805e46923c0122163cf00034067b18010e08004090048b4807444a28c03042ad5fc003c30c024001a08227cf000ef080280595200042086d1a10001d4802408172a9001464803601efd8005622a81c000c080217d00709c80280800ce5037fbc801a0801ca3045820800a01f8e4007e08002ab0113708092137fa401a2081b1790001f880ec794d10003c0805cc3002ca880cc08aba8d000040821c1c943800de1448bc025008197270001d4803c0ad5bc0048,
  0x3a1c400204285b4002408e7aab00001c80ba8e0f1800307904a8002a0bf704900000480a07bc15c0116082f6db0004288058080e4af000258803e1998a401c00ccd44003208001a57ed9488076b68614001e0800043695d00805435467800c62fc394003005b3a4006808000b335240c804e080024b052300808203690c00501924cc00780800f59051dc48118a0d03401c44bf25400ca08001c10ca0e0805a08000f179f584800803a5c400d8083df2d00041c80240bc8f7d00000481440e9e2400220365e8002408253000cca144c80348080119b0020e880088833a80018054c980078092e18001c064440006e0825b8500106c801c0801c45007bfc80aa08000c5080023b033429001c4069e00110083ef6f00050082441fee8800fe0805615007a8480880800a57001f2c8012080c5d70021a8800c6cc2d0000c,
  0xc5aac000ba080ebfd00341c80b808009fdb9e134803008001eb52e27c807e0802d1f03be80802005fb40008408004bd00d32880be0800aed001fd4815008016c301134c82fa080e7fb003048811608003d100b9548108083b3c01ba0bc80800e0080c2d50001d880066cf20c00180651dc008208005b30af7e8800208016eb037ce48016080031d1b2dd88062080003d03a5ac801e50b838000a7b2dfc006824805400943daebc00480800b1b1cd634803261083800040801c271d1cc0805009a96004660801b8300440480309292ec0008d7977c00220800757049da080420800115018b6480140343dc0018087390700004c8024587fb400ee08002a1012ea081ec01b198003c0800503005af0802605d704000c1b2894003c330a7c001808d759700002c80400810ad7003fe4808c08fe640172080108700268882be0808eeb00b1e48032027a88000a,
  0x69414003e16976000be2ebb4c00ec136654004008344710000e4800608002bd02e2c0809e1ac344002208005f30389408030080095f001c20853c0af348012c0bbd50005a08000c58c062c80523229f8007a068674003608008dd00216880100802fc3004bd88068084a0b7000448801008000c5080010d2a4a29001208079af00096c803808004b100c62c80160805b79000528804808000a3442ba880bc0801f0d000a0081200831b610001c080060810979000374800a0800e9b13ef60810e145764003009b4fff00000c80303b9d54003019c3d400d208009553996c0805cce907800ca1f9644038613d51800e2080031d01bb34806208009c702246081ba0800f25001374809e166210000c2f74480046080086900468c803e0a4173b000010805a0206e4004608013df02e5f0803e08006a192c77c800a080008b043ec08072080184d000cb4807a0801bbf0a92b8804808000711b8548800c,
  0x81a0e100096c801208069df022620803008001010412808048084cfed000150800608016d300153c800ccd64dc0002080a3ff000388802e4a41a400064ce3600090080055d005ac08020080116f119900803a08009e337a8bc811097d7f40298080d5350001bc82c40804eaf0008948240080001f1acf7c818c616c4400140800665c2a16c806a0800ce326dea08026080df73003dac8016080016f00c198800c080480700cc30803e07c28c001808311330001dc8072082faef000100802a04c73c000a0803f370024d880307671a8004208000ad08480480060800cb300f1c880c20805219001294804226456000180805e3900d4508048086ebe10000a080de0801445000cec82940805f3b028fac811a0820b5d00026881aa0800d69001f548120080011b08001331a16c5000657d8080040368ef8005a094e5fd00000c80661e8598001e081e7af000384807803c5dc006e182ae000dc28f398000208005510bf2248064,
  0x81191b00060480a008006ad00567c806c08004cd002ed4802c45789400280804aed0381b480da08002bd006ce880180725c8004c08005d549980080080801e3d0012b0804c08008f50804d88060080510700e628801202114400ce0808d0d002d9884cc08001fd031a40815604d8bc001408012230080248072033e48005208107a500459c80080800607016d84800c0806f8500251c815408003a102ac248002080214f00143080242c35280024057380000a659784003c08f01c012034746c009202b85000460803e1d002d6c80a42187dc010c080909b00594c803604f9c8001a0800bdd676a9c80820800067565e00809808004a30800599006891005a49781c001c08004bd02b23c819e082e477000b28817ccfc590029418c00801d4183be000840813caf000458801c3a4e2000023a7ef40042080011501a518803a0801e1700573c8020633d3c005a21c05000d6,
  0x12d78000b20800649262d348072080138b000c18815c181380001a99f77c002e08001cf11205080380800977004d8080640801ef7006108862c08007f71f2f20802a4fa044001c0808851014d84809614e3f8001e08000670c597c800c02939400622fe45000360288f4001c08092410041048066080855d0056a08014058d4801020801583060fc48052ab78f0004e08003d140ac1c8038186bb400100d59b4006c12addc0002080c9df0007b880ae5cccfc01ce01f13001561b7a84038e0800c1100cb2881700a5578003608130d9000644800a083032f0000a8802c022070007c0804159001458806608d8ac002c08001c1222cc4802808032c9084b0480f6538758003c03cc000042080010d00d2b48030ccc30c005a89c83800780581e800ce37e4540064083d3730002ac800e0812e47000d288034080082102661080aa,
  0x5664340004081756d00252c803c13eb7c000e08020ef000c2080826ae06c0056049ab00186081afed000e44840c1645ec026c2909cc00360801ea10aad58803c0801ee3005ab080460a2070500000c801e2ac0a8008408000c7080010702bd410002137044001215d538000c080020902c6808082052a340060071ab4002a081825d000e8880121349dc008403bf4c008c1c217c00a0080040703f084802c03c3bc000408ac6fd00006c8014081cbc00be08005d10026a0817403c258006c0800e6b0f34e082640800fa7001428813406dd50006a1eeb44000e08017631ace00805a081a6090002ec80420834691000058808a28a3bc02460d4038003a08000c58b58c480140800dbd02ddf480347098e4003c080283f00081c800e08000890407f0803699491c000a08001a309801080260802fc3003c8c803429a1740020080a8fd000184804e,
  0x80029531457080ee0802b4f02c97c802c5aec740010080009708000e904b1ed007e08008ad01e84080a808036530026108042080063d00cd2c801e08039830017d080aa0808c3900036480ae080738d00068081560821ab700106480d01f263c003c0804a6b000594806e0812eef0003a080a24a8a3c00be080006b047b20801e081f9b5000b64801a17935000720800b1100202c805e0801e010093f0800c080071f05da98801e08000e508c58c802a080a355006948800608001b103722481dc08f773b000044816e080cea700039880fc080629500eb3083700882f67000030806e081ff8d0004ac80b4023054006c15366400f0c2e00c0016100003b118e788030290fb8001e080074b02f45480302828c4002401b36c00120801619073da0804e08029c3001374802008004bd00dedc801c08007130223bc807808016bd0ea09c809608004a3011c108050080110b1600308028060cc000440365c8005408144ad00323080121497f40018,
  0x80038b008a788014276880004c08000fb0df66880123daa24006c080004f02cf4c8012080052756eba8801a0859b43000134804608046df00f768802c0802c69015e90855607347c00b00802239002bac803608020270008c8801e03461c003a0800a490575b880422fb95c00320801f0f003b20804009b3a0008a08002ef1418c48036080015b2767e0801e2a6774008a99e01000e607fed40292080486d009f60800c080cea50006a8800c080319101c290802608298ff000274806028501c000408002f508ba34806e08001670800199020241002e8b6e84005610188800189ff39800f4bf8b600050080004904738080be080511700230481f208001fd1a23e0822408023f9029198804008226810000a8801e08019db00471c805c04637c008204eea00038187f90001e0802333006be48016cbb9c800d463896001f0080076d002d008048030210015e6e20340012,
  0x9daed400184db71c0036023b98001208059750003fc805408178af00018c8006080f13d00096080300ea00000c00800089021480802007f840019808001af0af55080160ac62c00480800097b5821c806856e4840042390100002855c77000140800dcd0651e8808208ab35f0000cc8150080009505cae48102087e14500006083440822cd9000c28805a0801a0307893480640f8d6c000608003770044708030074610002a5a6c0c000e897a00009404e3a8001a08001013fa064801e0802e390004e88010080b07d00424880f82b78a800100d4fb8001e08003a9141174801a0819927001c888030d5d238031e080184d00ab7c82da1889b800264a4b5c00160800029080011b09e70100261054240264080481301f4b4800a08002bd0d6038802c080153700ce80801c699cd800c80801db70034788016535be4002c0806641009514802e1978f80018,
  0x8019b500100480360e3108015a080164f178d4c8134080060d0035ec805a081761d000568800a080125f009ffc804a08000b3242300802e080058f076cec8150080078d00801c8104080ba6100083c81980800df30b27bc8150080011b080035504c425000a3bea58007811ff280002285dfc001203010000280802275004050801a163cf400060812175002f3080b20800761002a54803c594c840002bcac50002808002770800607008ac1002a02bf44001a146ea8005409264a30000108106080011501cd9481dc08137e300053c81088cea0c000a0801807009ac88018080015dc892088024065d30007208003d701fd34801e08002bd4260f080720b38d4001a0800065147f28802a080023302141c83fc1a3ca401c2080023b03eaf880180800409060868804008002dd00d398801a08035ef05da6c80100afcbc021e0d322800300803cdd0123b8801608004eb0030e4802001be6c004609485b5000030801e,
  0x8369d1000234800c08034e102360480a81a17a4007a08021d70020f8804e45a15c001e0821a0f000560805408bdc8001c0800cbb0f0000802006df40000a08001a321738c8032598fd800de25154c0004080002b05cc94819402f7d400fc0801d5d0040dc830c03f65c00a80800067cf3a84811402f944000417ea040014080a0ab002b4c8058082ba81000474800c3e2d4c000c6f67bc003208d6edd00002080762bee1c010e081d3cf00013881f40916489000010801211150c002867e2c4001e03a5c0007808003df006f90801810c1a0006c119058004208018df03d65c802a28000039e7cd0807272e88c000608002570096008138b50470006e446b0c00480800bfb005614800604ec2800280a21980054308fa0003008115570018c0824e080025f28b2a480700801655024024803c080fe4b0020f4802c1d4c340048,
  0xc4fdc00360802e5b001790806402ac7800060387cc002408000ef107034801e080077902a828800208007c90066dc8070080201d006f848056396778014817881803f8089e9b900006880b20805411007824802a02c910001804410000480804997003b1080801019f0010e1ff394001608046c700a0c88012080021d08002e30087e5002a080718700c5d080a808000490800241084ae100ae034164004208097b100018080180802d070333f08032082ad2b00070c80781063e4000606431000aea8ff94000a027780001e080062b002ba4800c080154100393c8044080283f000a4c802e080062313d028805063b9180054054200003408007610b6778800e9dc01c0036080125f05de5080483bd98007ae08005fb09a59c80d20800133441d8080a808031c7004cb08002195adc003a08000ad026148802c080026900dd20804e08012d100332c800c08019a30456bc80240221ec0028,
  0xd7c58005c023650003a0801b2513653c8020045854000c083f8ad0001dc8004213f0c001a922478000a08003b300a41c800808011690f16ac8058082dbe70003fc80ea0db480003027eee0008c03494801c208000ad0195048256110e680066080058f0060248096080380501cc2080e408008dd0602e880c80807f790037288036033ab4006008010a34322a482ec0803fbf03d74c80060833aeb000048801408002dd02a79080360805873001b5c801009cf6c002c73be5c004c08059f5001254801e0800e4b007188800e1409cc005408014750135a4808e0807f610003d880240801051004fb0801806cb4000300803f79000420808008021c701f720801206262c00a608010f10026d08038048d0001ae08233c300021c8090081c03d0014f4800e080629f00797880104e65e8003808002b300c418804e052804002204384800f80800065080009d06911900fa08e999f00003c802c,
  0x800977004850801608082f900189c82f008069e50018f484840d3c1401a486f9c4000c080013d279bc4800e0800443012dc080180439d0005208010bb008fac800801d05c004c1bb4cc00382cc48c0030ae4cfc00040802cb3007a4c806c08088d300030c80320802f0b00e0b08012082537b00108480100800abd00177c80322f77d800060852e23000064803c080058f0800a490028dd00527581600026238a5c00124e87b000220803109028b3c8074a08d0c012c021fdc005a08004cd00dc588004083cc8b0005708012163f14000e0815155000170804208007b505e40c80700803ee10513cc81d60800f6b31c760824c080018d0bbe6880f03a7fc800220a2b1c00309fed9c004e080cb17008b3880a209c8ac00020803cc701eca080b83242d001740801feb007d2880200c2f98009685972c006a01bc18016e09cf33d00000c801408022ed0dc204802e,
  0x1add8003604290c0086080a9d9004f408006080c1ff000164801205d830005808231af0001e0803208000490720ec801e07864000964cb10c0012080097147c27085aa0bdf84006811e154000a0822a930000d8805c0808e9100160080060823f090002e480360520880024080135d157ac0804e04f9540016055de800182cbe18006e086f7f9000134804c92f3c40014d9fbd400160800d2d0f5880814c08008e12bf1f88042080013308002dd0889b5003a0801fff03cf308006080767300cf9c806205a560001c08000f108004fd0145c90090095979d000018809c4a3fd0001e062bec004a1255400256080763d00024c836808021e90006dc813691324800120805cbd0037d480301914b4000801ad1c003c080686901ecf48010841cec0062080107b00aee880c05e2c28001055a89800300800107031e78803608025310067148048080121f000dec800e,
  0x863fb900008c8004080013d01afc480260800a49063c70808201f3a400300800b8d9ae5ac807205be18008c06811000a60800fb5004164843a0800557069d90803c9c8dc8029408001df02cb908030080b82d0005f0801e08007bb01309c802a0800025080025965ee41004808026c3001fd080580800097080028d095d010042080b249007ca4801e0852c000ce0800c2f02c62c8060080028712a0ac8016159eb800961330d400b4080003508001f70550bd00120800685626100804e74ca9c0048080118d157674801805ee54004e2a7a2800080801df9004628803c080001124b08081a801a3d003620ebf3c01d808011d105b3d480200804b2502d4f4806a080047faa11f880080e96c80070080004f0f55c8806e2b1dbc002869b16c02700801d6310c8fc8006036ba0000808001cd00cd90802e08002b304647c801e0801b55000d08800e0cf62c001e78d220001e30bb9c00040806c2b00c36c8012,
  0x1697cc0064080065b339e94808408001510f848480a40800bb900271480160800f9500160880c8091ac800a0080587b0043088050080144500138880040b22300074020f080004092820005a022dc4007e03ea30000c080041b007758802608167cf000a64806c0800da300145480160802681002508801408000a3080046906dba1003a04788c00cc3e2e6c006c08518cf00029480660803899005f1081d408003a942574884fa08b442500003480040802af1007d4c800208011a103da688054123920003008025ab005bc0802a0805e4900f494800a0805da9007fc8807808029c30050b880560826cef00006480168620b00012030e94006e08000530550f0805a0bc584002208063eb0004c8803806128800700219d800260805c5100e77c8036055ed00060087414100005080163c843c003e084b119000248803a08054e90008f4800208002b34af4d080060800b57008a3480120813d8d00020080de,
  0x801d5d0088c080940802ddf00e268808014b6d8005e080017f06cc6c809e22e52003a00800df3016aa0804a0802d49074674800a946f08001a0647a4002a0824cef000410804808001e7016e20808208807070000cc824e0800335063a0081240801d9f087768800e080181d26667480040221ac003c1dc994002619f370003c08027b3001838802808000350800083178ab9000c085a10008c0808da7013208804c400000366bf408054080016f01a958800c08014bd013980800e73073c0024060afc00780802f41044c54802e080004f050370807808009fd3ef3a0802608010e7403b1c82d608002778eda8882da08006bb0045e48096db4a28005008000ef025688809008001bb00989883f608000e908c2dc801208033a3022088802218f15c0032080c9530001d080045c26f8001408000830aeb6080041144080006209634000c0dd3c4001208001df01c7708054036438001e0800065028a348050,
  0x8006b9bf1be880260801f510232f480340803e09000474800e08012791d25f88072028a8400040853ec00120857d4900007880f203b4dc007658a0e800082a0b18008208017ff08d1d4805a08bb135000060803e08dd173000014804e0835d9d000788802e578cc4000e056ff0001008010e70046b08006080037306a5cc80143071cc003a0800b1b06a788800c08013bb0546f080620800ddb00617c80dca05f24011008003fd0042f4810c080dd3500039c81460cc2b00018080a207000e008046080468d028bfc816e08000bf080018502a4f900aa08098c02980800fd90c197481c45f1eb4005e03a59000248a1038001427c5e0002a08006bb003c04800ad2ba780014019f10005a723e84009404c55400a204b9f0023608011d1023d44805402ad9c002e080808d00204080960800b9300687c8032040b100018ad9680009408000e30800313088f69014c,
  0x804faf008620802a08009f5006b0c80180240940052080013301d44880144cbfd0003411d10800320d4f1400305dbca400d60802add00127880800800b230046d8845413dfd0016808001c907f440801201c4ac00140800827001f6c800408009231187f4802618be6000041f86a8000e02e534002e080b413000c6080080616d000420b9e263000004802a1f8da80030c26888002a6b347400520803c11035a60805634d81c013808000c135f0fc8004080187f0449f4800e08000d3039aa0807e080042732e7d4800608000433568a8801e24494c00360802429000ef0804608583c003208016f908a580806a080017f0800281062b75001e0d2ff0001406aec800d062c778001808000671643288062080113900141480a008001cd080035f04167d00de08007d323d8e880500801003152ac882d002b0a8033c945700009ad071fc008c08018e50068e4802e,
  0x8027c102d0ec809a08026d5000f4883800a47a0b000008803605dc2c004608028df033480810808029e9005a90803811bf00000ac8631c002408909d700009c801408022a3000814803c08e8fff00001c804674afd8001e520cd4001e083bc890003008018080006508000b304773100068e5ad400c2080050300f9408060122180003c0b652800ae01c394008e02b1100090080a309003e70800e082b440006080433901cd4880ea311594008408043a900418c812c101c240036991bb8000a08035e702d90c802c0809f610077fc802e19062000aa080623b003e2c8256036720004802c0700018080014b0157e080660800649011a6c82b40bb7fad0000048094130ac400c60a52e8005c049480000498c1180042080094f6a395c81ec04b26400800b5edc003408000170bf124c02a760320006e5de794001014a4740002,
  0x809a4f0071d0800208001c105530c8034887d6c00b608018d100ba08805e20aec400b408001850800265025d1d00025bdbf0001608022db0576e480620803be102a4408066025a5c00240864039000034804035eb9c00320825aa700071880300827ae1000cf8801228d7c4009c086cc8500002c803a082c6ab0005b8807408007c3004f70800a0808c5d003b1c82700bf274000208001c9007bc8801c7f6080004e08006c501f98c8008080576100265480ea713b0005ce04ca1c00aa080eb850005308006d836440010080127d01b9cc800208000bf1e30e0801250de4400280803841000d5c801848309c0024080052f00353480688ce084001c0803bad0018b4808a08002a5078bb8801e08001f30b82cc800e9b6480004c0d6308006c0800101080030506efd10002405fec007008013271e91d4809e08561001680801faf0047e080780805c33001310807010000e307af1082c40801a2d038478800e,
  0x6438400ae0806bff00720880b8081f3bb000138802a04e2640054080a6df004f5c803854bcbc000ada4558003608462410002f48044022b04006403d2cc001e0d7a60001e080033b3503ac8042080f4990061208312080011508001eb0afd7d0026081ed630016908028a4c760008c0800f53670888802a0876ad7000034803c0816a750007fc82100472e402a63ce470007008277d900075081ac08003a9021728802255d844001ac7d4e000041a4fd8004eb3c2ec000c03d35c0008080134900da54806a0803517000c00805c09959800160a95fc00025ebe0800b8abc43801b80800b890019b8801008009070060d8814008000d3080012503ffb90022080004305e2e48042080004f080011b061591004e0801f490007ec80201aa92c00580800ad90347ac806e0827f5f0000888160a7f0e801463720bc009408028f7000c3c8014081e5590000f4826802f2a40126,
  0x8000d3065718805a08001910a113c8036080015d0c4038801e08039b305406c80240801115003a8c80060520980038080009d22049880280599e8000e080275f00334c810e04b2c0001e02428c009a88ca1000325df3ac00ac0801223024b94825a080064707a2a0800a066c3c007e044fd0000e08486b30001348042133870000640d05c0436438be80044180000734c3d0c22e01b1f40024089745d0000ec80400802443001fd4800208803c9000028800a08021b30029f48032c25c90004008005db00651080ae01dafc00420800bb919833080184ed380005a7bd43400680ca215f000004807008356570004bc801808005c9835d9480360800e5708dd80805008004fd972aa08268080004705bf50803e44e15c00ae15185800be148dc4012c080cea70017948032238a0000ee841d3401c8081c4930002f480180de96c0014082a2d700061c806c,
  0x751950002a080486d00750c801e08007730818408018080016f094290805408009eb0aab38801a085281d00016c80060805d310067188006193bec001e0852a0011808081c7015bd080480807a9f000ae080b017cec000340800fbb0025f880080801835009958801e080380b06d444804608017f3056e808212080067f009584830c3e0174007e18146800960ae55401fe0800eb1030be0801c64cd88000c080b2ff0009f08018080012502cee0802a023f6400360801e17014b2080180837f0006e080052f00f184806a08005f30060008024034b48008c02c060000406a908003805a6b80034d9efc000421d6c34002c7c9fcc004c2d72e4000c083f46100003c803c08000fb080022d04a4fd003e030bc0028608000df22bb34815e4224c8001e5b0b64038808011c3002874803e080230901f8d0815a0810345000294803281cbf800400835f80018,
  0xbc6ec004601be4000684ecc10001c025158002608006a303eabc801c08001bb01ac04807208080ab006b10804408117ef00110881180236b80036081b0890010bc817a080002905fda8802658ffac0066080089b004fa08060080092f00d06080040800d8501fa58802008010f117afc8803c0381a00030080023304a84080280804067008490803e081246d001afc841408001d3080078d007c9502c8080013d0cda6480727e5b380006825b04004a08006df023e28801c08001d300f600805a02483400420803067020ce8802c0806d39005b70800a080bd6b0007d48026083e401000050806c48b648000c080015d0800185027a610018080065b00be30804e0801af30b99cc800a081dcab000540805610abdc00780cd2c1900000480220800eb901eea0808a080b9390001a4804a08176390007d88202080008b03557480740198dc004201ca4801bc08028f7008a1080dc05f77802340833bed00045081b212b5cc00be,
  0x80013902c08881b22ecb7c00d806197c04920801349001540810255190c000c2105fc00120803707000e0080220801499003e4c801a08020ff0173988016080006dbd8ae4802a02f7a8006020c1480056169fc4001208000f10444c8808e0804e9b0011dc806008002930122dc806c0803e33008754807808000c7252c8480063a02180054080558500dda0803c080337f03e538801e080277300072c8038050d6401181e732c002608003f1003b80807040e060000686af9c003c06b97c002003b9a4001e08036f703abe08286858b340018080927500063c803046170c00e00803a5101fc1c81a808009e30067148174117dbc00c00800fb301ca6481e60837f030000c081440800e6b0c688880a20800a7f005acc805008039ef03c8e48042022010002a262414000608050ef00079080180803ad5008a40808808034bb0150f08020da7370003049465000a2,
  0xaa51e800141b9890003c08029ab001eb884660805c05011d9c80fc0801b47024144806c0800cf7079b84800e08043bd00e300804e74629c0054090f0cf00002c80280810bf50002ac80428f7d980084080060d09b52080740800f7f0048388022083a9c006e08fef8f000038801c08006ad6bd1e0802c082278f00095880720800101010cc480d208001d372374082940805ebb0196d8800c0814d37000280804608009710039e48008080071f010384802e08016cf00aba885e2020f1c008c080060d00599c803a0803e870038e8803ed5e56c003a08005b35657b880360803cbf002b7480380f39040040082607d0000e48002181dc8001c08000fb06b610803e83d784000a080011b044760801e05385c003004c9ec002008001cf03266c80ea0800ffd1c667080cc08311bf00024880640803d4300123080380800b65932da080960800c2f27c56c8018042bcc003001e8d4003a08000b3035c108036085b1390002ac80c6,
  0x224168003ac3f2dc00603a5e4c0060248bec001208003ad00f6f08074977a5800040fea0000380478f0005208037f3003da480320801c2d001c4880ee0801e9501ab7482180607cc025e08007c93e954080840836f410000b88058921198005408094e70019208042b33724001404d5e4007c080f605000234800e0ae0e0000aa7b1ac003e08020110009b080540801639184e38806a66867c0302252f1000667cc88c004803eccc001c04341c009e080a6030058c08016081dff500036c807a0803bd10036a0802218c4d4007e08006b9d1f8e0806e5d9b54002e02ce9801c408001b100a6a0804ccc31c8001e080003b067b3c806608004a33fde00803208000c108001f717afad00840861181000074800a08002570aa88080a80823dfd0000f080320803a15005384803c16db54000a2a33c000a20801a0505fb5c801a080033511745880b8,
  0x6010800080802ee7005d58806660287c03d215b6f802686cf82800ae4ed8b4001e080010d080097100e341001a4601fc00060802ed3029e00800a080e833000e4c800e1107d0001c088c12b000108803c080016708002a5050a61000804cc70005409ca7801300800e87174b588018b1eaa8001e0800199100aac8002080614b020018805a0223ac002e03b178003ea6319c00460833229000480804808016ed156ab082480dbe6001cc0816547000c1880922f4e84001801ac6c003613367800480803eb9002c68801c080001713df40801a082d9af0009dc80040801d5d0011ac801205f0a001f217321400e0080943f00a0e480ac08007c9164d6c82de08076b70022788022080134f00180c809608025810007688006080334100062480ec0c0284006ccc281c001e839cc0000a036dec00120800071080051b021d69011c069790014820dcc0005c,
  0x969898000a08010a300732c80060f6fa8004a0814495003634802e080010108c6588026067b9402b0085c8d900003c8036029d90004a0969dc017e0fc4e000c203917c000a0802c81002cb8800608001153e5eccc05c088097500003480300808021001e64805a0a3250004008003375b0530801a119284008a08021e50053c880f40843ba30000c081aa085717b00006c82160803bf505ae40822e080091d2839bc8014194e34005a08002ab037f28806c0800347019b7080040802e33068bf8807e080074f002d6c8050080316700c394800c0803023000c44805408067850007848006c88fc0009056cae000220b199c003c080062f02a8f4820a12f1b0004a56ff5c00360800ed10018d08010745cb0002c0bc9180024ba2e90001c1765980014086fb95000170808408012710021b880065ec004001e080049399a66080a2cae764000a08560e30001388030,
  0x82710100009c80508119f4004c080015bdaaeac80961c39200050080006b08000a712af41000605263406600a5be4002a081557d0012e08076036594002408011e700309c802c02603c00062c9798007e819154004e5c5e70005a0801b410011ec800c23d25c00ee0804643002a18800608002930800443005b450006080017505e2308044082646d000428801c081ab9f000690806e1c9544001c0804229008154802a08498b5000078802a0678fc0098080e3110021a4801008002ab006f54803608001d3162708804208000a30352148012236f70000604d69400900800c250446648006350808005a0801d5308da14809608495c10001f8809c0800529d9f080830e08017bf1f0804843608011630093a88018059d1800120b154c0042338220003e0800071020d14801602f3e8000808002238170b8801e05d5d4003c0d4b0c00120801f9911ab508028083df730000c08014,
  0x800511021ac0807608039eb00093c80480d5624006c03f9540386080017f7aeae0803408070cf006ca8806601df04006e0b8610028803e9c00124aaa558013e080a0c900020480440c6ebc000a03a7a0001413e90800220bdedc00629a1210000c75dcb8002408003977549f080586995a00006c09f24007e332868000e1d020c001c1748c4003808d4cc005a05dfa000c4104dd8036c08001d300a8c082704f7fa0020608113b70016dc801e08009a9003538801008014590665b8800e0659840052080e951000e2880120ca32c0008080a805009434801e08022f700b7e88018080269f0d3678810c08009ef0ff480808039238000b802dab0001a080c34900454c801ebd32600052ae219c00020800f59466ac8803008006d35226f8800a01c0bc003e01d8880010080011b1278488012,
  0x80cf0700014880b80803605003888805c080085d00614080e4785858039a5824d4036008004690363cc800604ab68002408008dd17f250804a277bac00100807dcb00029480260800e8f312d9080360808bf700356c801208020ed02116080360814f810000d4800407abec001e08000d30ed930801a08009d9015f7480100879ae300003c80c0036e6400502ebd04010c08013af0016bc803008087c701320c800c38f1e4004402761c000c08005030b827c800c04231c001e3765080006026eb40192080163d0c5378803408c91f700006081f2080052f011cc48014a3690c019e08011ef11439880be0f80f4028a080c59f0009e8806c080018d02d17080d80805a0d004580805e08000a7050f4c800c6e8a7c00561b8f00002808012710d197080121000035b779448068080158f106a2c8010047904005675c8f000120800be9a032bc806c080052711da3c805208039790423f08008,
  0x800d4f03a624805e080038b0186a8807e487ac4052808008e1012354800e080010f3422c0801c080062300286881e0080010101c6f8805608004b1d2f82480240855ca50000ec803005b5c4017208085d30010b081320813ed30005f4802a0800f2900bfb88050077948000411f190001821c60000020831e6d00008c8012080253101a2d8801808003710062a8801e0802f45001bdc80340800355a5addc80141d9fcc0018094864003c2d68cc022c0330b401b808008c300677c807e414dd001ea080128f04eb4c8050b8996c002810cf5c0012028ab80014092fb23000020801e1d407c00fc5e0754008408001f3009e8c821c143d4400e809544ff00000c8060059f4c002a08000f101843880240802ba3003240801408046c700e938804c0cdb00005414e068005a100bfc003c871c1400b6080169f06b6c0801208009590c2b8480420804e85005db88018,
  0x8000670a1ee0807e080151700791480260805f95000f68802a01b424001008f28c00d2233e8000141d337807b408016e50246908038080006d094a80800408005cb0955c88026080739f00067c803a1ca5380084080006b08001eb3b6af1002a0865fc9000024804e080007f08000b3116ac10008080ae05000a90800c2b33880090080048b08006bb007499000408016931406d0801401e50800460369e400140385dc01da020c20000c0861ea1000098802e08477400180569c4000602b6b00048081e557000a20832c081d2800ea04d87c016e08027170070b8839640be8c000608006d3003da08010080204d1680c0804e141b4c00063fc8b80018082c497000468800c02b3b000300804a570054f080127a3424002c0d01fc00220800d030ed75080420a6ca400360803325001d40802008030b900640080a846b790002e080152b00be7480140606a40024,
  0xd56a28000a0800101c5d264810808005c913faac800208001670437608082087830500012c800208048b9004468802445a21000040800557010d58801408006b98fc920800a063c0c0006080031300a9808024026658007e022e0c0008080040f034aec804208001a5030608800a081c8d9001b0c801e08002395b4718801a080ff0d000d34800c4858e4001e0746b0001c258258008c0800fe9041780813607ea2c04400801ebb05b844801068fdfc00140815b8900059c805a027778000608424c10001cc812008134050002a480c008000bf1ff1bc82700800df3066ab480300801bef0641fc802e0a1a30003808aec00022080855d015c3c809002166c001408024a100460c8010081b29500039c800e1aed08000a080026b019d9480240e1e7c001e080483d02bfe0800c0884b71000078803031dec800060808e7501107c8150088ce2d0000b480b616ccd000425ea7940136,
  0x804e050023a8802209f796f00000c800ec9ec3800a0080161b00c9a8801201aacc002008117a90000f4802a04a8c004fe1aa1cc040208005ad28ae40802a080091d0055dc801c037cd400ae084c6190001388044190a50004e852fc4004604fb480014080107b00c680805ea0b9e4001a0806c9b001bb080101fc05000300800fa12b5990800cc45a980042080c95f001be4801409ec3c70000148028888b64004808026f5000d2c801408013d90184948012837160000a67221c00780800529b43ffc800c08010bb134d848006080067f311b08803e0802e6f002d8c80120800c61026248800a08e64400240297e400e0041c3c0136029670002a0806fbf006b94800e0806b570008e080400293a00024115a2800e0080066500504886221e1d7c008c08003c704c81c804027eb8c00500ba332700000481cc0806ac9010164800634fba80038,
  0x8004cf0043a48006080b8b7002da880e0042008000c649c90009008004450042b08030036610004e4b0794003c6486ec000404aff4001a080022d0633808064027fd8011014604800d00801d7b0183a8806e07063401a80800aabb5a4cc804a187bc8004c0817fb3000660800815b0900016080a12f008c94801a036290001c08010fd03cb58802c0800c950016a0807008100c1001d40807e0803bcb01b4a4803208412a90000a0803c14bdd800ee080222b027cb4804208011a103f798804e08578ed0000e4800ccedb9400320ab9b003c408000e9030a68839e306cd400be080c1e7000810804a080096b00a31c801807eb54004e0fbf900052081f825000204808a43cf3800260803833002df48066100000b08000597ada01007602a0cc002c08d7c0900003480a00802bfd061fd480a805a5dc001208363590000a8800208012c1001e8c80160808e1f0005888020,
  0x845a250001b080380800251008a20829e08002f5018c5480680800aa912b0cc80300806179013cc480783d783c001008002dd0527ac8054080012500d7048060080066500608480a2098b98008a0a284c01dc08009f77d662c8046080014b342de0808a08003a100cfb4803c0800c89061ca4809c0800107080035b060c2500421f94e800720912855000024803808070bb00a72c80300a2b6c00660801a03015a488064080198101e8d0806e207d34003091505c00240800335015754801804d4d4006c13270c00360829c0f0004e88024081010010c0803af300da8880ec023da000e4080416b000928801c31236003981928f0007203978400640801343222354800e43be68000c0804d29003250800c2eedd8001c192300003e0bc8c4001608035810150788030080074b027e5880c00805680006081925f0002948050080013915fb4480fc081c79f0005848184117c54024c,
  0x8001850ed27c80564c7350000c080039700593880901901a80060092f1cd000028830008072a3005c38816e02e1a4010805cf2400101ad4ec00960815b29000a80801a043c24001e07cd30000a09db0c006601fbf0006c0800dd341cd78804a0965440042080057704cf4081201c4b000144080004303be18805207770c001e0806ffd0027a880080802da9010b888010ce3058002408000890d2a20807e03f8f400c00800c071a127c80d803e40c000e08009eb021fb880640c1d70000656fc7c0068754ae4007602cbc8017603d304000a08029e9002e3880680801acf038708803608007ed57005c804c0804c9300048c8110748eac005231dcd000f0312ab0000208000e301b254824c0803401005df4806c0807969002fe4826a080300100077880040bf280009c0821c31000108805669d06c004008002d704353c8006,
  0x25088001c0d64a0000632f66400780803d9100a04481b8080051705716c8352020970007808003b910506080021a37a4001e0802a6b0182e0802a03b26400103a18740078080ae4f0047348002092fad30000288018048ab8001c51e310002abf0d0c0060080047f00b1e482fa080263f00235880027ba784006408002f92349e4808c08006b9004f3480220800eb7001620803e0801ad7000b2c803a9d9e9000380807e55002f0080420800d1f001c34804609beb000021130bc004608136e5000a2080ce0805f770046fc80700800c1101b95480b60a6eb801ce080366b0007fc8210bb699c004e080074f011120809a0806b8700027c8014089c6dd000044800a5eb930003c080476f022de8806c02c520009e0b776400b208db4001ce5352b40096080151701cae880120897b4012c087a27500006c80360ea750003808200b3000a608022,
  0xed864000c0800cb50f303c80268f1cb8003008001a506b94880a008008830400c880660ac92c000e2810c0001c08000c70741d8808c08d73001cc091f047000018800c5dc6c0005a086b2c003209aaf8002425ac6000404120e0004e88fe0c00140b65fc001c08005d1083bbc80c8080228500134c80940801933004e54803208007790743f880c40f024001520c4e237000004803c08039af06c44c80e2080b131007e60804808014e30048308096635b14007a082ee070001f080c40809f530001c8806e080ec6f0050ec80a2a9aee800549c7ba0001e09449b900001c82a608136ab000a1881560800133046acc804608b8d2f000060801275773400240801af3012684800e0802345000a588016099338500000c80c6080e917003ae080300800cb9166980803c08080e70081d8802c6fa33001680800c4101952081080432d000ca080156b08b4ac81ac080120d0411ac8006,
  0x3e7b8003608010a304247c80160805123000870800e08008410e713c801e6c9448002808f618d000018800e0820f270001648018080172303a54c80840828c61000074808a172240015a05bdac0014100028301e7c48034c5448c00fe080163d000b008166c077c4015e28911800660806c050013dc801e1e29b000540802ab9001708803411ca6000625678bc0082964a2800021d3c24002208274c9000090803c080f0a3000a38803c10f1a000363b5854002c080028105e684806a105f7800680803b7b0009e881e0080164f01577881840822ac30002d08018048f00002408001a5080052901abf900ae08067e50003cc81d6080152b005510836a08003a900750c801804baa40002080119b0116788004082cbf90004e0806808199930000d08006080024b00ceec800a0da13000148c95a8001008002ef01fc3880360ace84005c063f740072080006708000710cd761051a,
  0x100001708000834aaf61005a0800445c1a5d48012692e980072080780700336c8008192d64005408273a90002a4802e0800097080036d06d831008c129d78005a087a497000064800c08041f3000a0c816603ba6004e203794c02bc36b3340108080001d08002833db39d0012080299b0047108032029974003c021284001c2a98c40012c9f678003808004b174dc8880425454d4001c0a35b4003c08022b7001c2c8018080147500327c801a0655d0000a0800a610196448038092179900002c800403b88c000e080009d070c78806403e7c00012cf90cc003e073ee000d801c270009c081a49700017880e403bad00024081aad30014d884f8a73b18021c08008bd12890081de080030103f1148006039d9800600801f49000ac8801204c9740054080345501113c801a4ef238000a0ec4fc002a0800161080042501905100d208000e3080015d0a17fd006c082aed500006c8056,
  0x8156c700189c803c1da5c40002084101d000260808a46f92404081f61b40028096050b00000c83f02111dc004e086049900009080900d01700006080006b4cec84805004bfa400640dc46400420802ecd085a58804e080317f004dac804408008f5a45204801e081a25d001c48801c842f40004208071c900d98c80182b3bb4000248a4180016080c5770026c48038091b51f00003480ac19d28c0012081ede1000150800c08000a713846880020806d2b005d14800c2ec664002202a2e80002082ecb50002448028080ae6700065480442c0a1400de0805aa9005320802a080263b02e7a482b8190c9c001801f4ec000602ea20009a601944001a08008690444e8802eb6e08c006e1d8cc00006080050335b2a4805e062ce8001808b67c7000018807e7c6d7c00540809a2500165c801e14e938003c082c1fb0000908036080e5750000fc8012,
  0x800151080015b013a8900362077d400140815d73002e348010085d04900003c801e08074dd0073c8800c080004308000bf0bfd01003208606c00ded14fa003b40802ddf003c0880060800fd301673c801608009a3067d40800808013190097d0802208005a700c0fc80d24544b8006c080040f0b8830807224cb0400d208026f500fd3880300bf3b8003e04aa2c00a6080020b050640839008575e30000608012b3c34c000e08ab99500002080240800101080058f0195c9002208193c004a0f50c0001e080230b00469c80fc08008270029cc812404599c03a4a03e8c001008003d11005cc806803f20c000684aa800030140b60003c2077d8001006f8b8008a44d204002003f4ac001859375c00643c0b4c0032085538008805dc18001408003730197e0801201a9e4000c08003010873c4801c081b93700039c8026047360001867cb10006a,
  0x80092bc39b64817015b4740106c45db0004e08026c90146ac800214cad0002208298250003cc803801ee24003408003b9008acc802008003cb0da17c81f00c590402de56dea8003ccd8e0000120801ab1210434808208027ef003fa88102053304011008869c00100800a131fae4480f2080052f0ee43080341d0d48003e088d0b90000348024080045d00e1dc80580bdbc4008605027800160807f430007d48030c46fec0038043c34001008079f7016944805006df7c0018046cb4005e5d1020006603090c00601892dc009618850800f80c9848035254b91c004204bd5000741df58800120dd0d400724c7560003a08004c108abc4804a0806b27000748805e08021b513638c80d2080070902f208803e0d753c02fa0d75e800d80499d8000c080006d2eacc080b804d8b00024,
  0x263810011a029e940222080590300e2d8848c10d780007eb0553401b40802a2f00d5cc80bc038e940102081ee4d0000a08012080d1d7001a0c800a08022ed0297d880180806c350012d88078021af80012b9f9c40014083ddcb0000dc800a08004090062e88072080033d197acc8026080dcdf000178801c0807dad00618080123235a40042672648001208007eb00fef48050080edc5000374804c0607bc00020cf508008408005f30050908184080144503f9a880260802d4d01fb748046081ef1f000210825ad9c27c04080808e9100211c8198023834003403bd3c008055f7bc0004cc2b2c00180423fc00020801073028ac880180b11c47000008802208008db20c19c8024080e32900435c8012080015b080017b0bf9590048071c88004e12660c00562fbe400016080076138c8a4801410a2ac0040a97f6400c20aba639000008809c01bb50015a,
  0x80189d12ea788072080012500ecdc801a0801cf905017080040a2f180092083b61b000044805e0800c11004428800e0802bcd0029d4804e08003b9b0f95080ee081fe610000fc8126776a1800c80801147176f68804c0833ddf0000c08032080050904235c80480805deb00472c810208008ef02634880360824d6100050c806a07ff980038080026b0c2558808808003714e81a880301558680060080006d137e08853a099c46900000c809c080058f018a14806e080107930c9a0809c3089380042047414004e0801d1b1ade188024084881b000340801208064c10002d4801208000b3013bc8803408005571a57d0801208002331cdd24808a232ed800600809e47004de880864457ec000a08002390da5f8805c08000f1294140800c028d080016080009d316d94800e8d88a000400805c4b0002a0802608c9ec0018080358f0018f4805a09cbe53000010809a080658d000c54803608b21e90000308008355c000072093d4c50000348006,
  0x80006b03e1188026082e2f10007e48036275fe0004c0800eef2710c8800808dc88f000058805a0800c41011f9c80900807aa100644c81ec080064902845c836008094a50017a480a2032c08007611c454000608000c508004c10417f10072c816fc000c0800137014c9480840803b2301676480740800c5b5320c4800a080ef4d0008108002655d2400582a933c002c080d98b0018ac8076a2b1d800020800ffb002474803a08dea000b4027858001e0260ac00960800fa31b16b080540670380024080005308001010857a1000e0b8947f0000048022080073700ee80800608156f10002dc808a0c65a0002a080480b00098480440b3df400d00803ba701fa04800208120b300016080940803b710036d88014025850015625c174026e113b080090080002b0817c88018031f9800420802cff0013bc802450924400061582e000120812889000264806608005ad022dd0802a136824002a,
  0x800e8f016b9081ca0804e5f00416c80c4b1a644002040c6e4000c27de5c007008027b30b52cc801a080006b080031309e4f90034078a80005a080028706909c801e080028d16443080923d948401f808005cb004334821a039dc800623651ac001008000ad08002ab06afd5008a0806faf000270800208192a7000d3c803a08002ef08003c700f3d9004408000c5080021d043671003a065304003208042d300335880e29f69fc003011c3f4004208001c9037b30807408020690068088076080264b06e9ac817008018ad05ec7c8012080059f03f808800a088179d000054821208026d50038c081f004002000e6080380b0044bc80dc02ba640092982da800fc0802fd1052840807608039b3000f3c80bc08068bd011efc800a4ae788008c697010000c08026c900219880160801993028284800c083b23300036c800634a1480072c6828c00240804a450404348008081ef0d0011a4800605990001ead76a24008a,
  0x118ed802480828b0b00014882e005b068013408d7975000020801e049e64005208000430800223123181004801cdd0001e08005b300660c80200800529202ff4801e0855f85000328803c0812fa30002c08006080433300175c805862e98c01460828cf7000c388030252a4800660839a4b00013c80280800b1b03467480720800265139f08804a0c548c00160491b8015c0800089573ba0804806d1d000185cb4a0009008020e3015240817a08013df30e364823008002092447e4800c046354007e01e8a801120809199000cb4815e080b587000748806408003b907623080080801529002da0800c01ff88007608333ad00012c801404e0ac0018189ca400be0965abd00001880180800449005f88811c08017a500a7e080460800dfd0cc41480b014d814019208001510543d080040800fb3012fd88018120708002c1b0dc000e82c3d30010808001a50088208128094ead70000108190,
  0x808fd5006858804a0805f5d0076f480ca080010f08003fb015ea10224080a4c5000748814ad6c39400c008048b90010cc801e081c54f0001b8805e080069d16cfa481028e408802543474a001440809025001468801e083afc300014c802808011fb02472c8066080032900d2c0803c02c118003808002332604f880482425b80012c2ed54001e080028103fdb8803402220000ba0816a7700033c80480813799000d5c803001d7b400060801223300450801e08000b301da3c80ae0801eef0742f88066508df401220801d71001d38848c08007ed004670802e08004eb0800751003b4d002a3d52a0000808b2fcd00005080580800a9f51f8a080500804bbf007b40804c02491800261dd78400482a95ec001e3856f000221648a400d815e04c011602bf1000460d407c003008523a300030c8018080317306a434806e08e1a510000388010080051ba177c880b604d254004601b72000e4,
  0x16f124008220944800060801279168dec8030570d2c00920800b8d0080388070080026b427ea884dc8f59700288422320000631371400360800989002a988034056ac0001208000c1080028d016fa5005ac427f8000c0800d8b0223508018083d73b0004e080140fbc78006a03a9a4004e08172f1000108801412af60001601d27400f0080aa8100221480e04a2e4c004219aa70001e08d83c007c08018850599f48024080222b0032c4809c080b875001374805a08024b50018d880e00804aef000e1880f60216ec022674b8f0014c7a97f8001eccd0f40070080107b335ba480440800883002df4801c6c72e4001e08114a700348080502856e0001c9d09f8007e046aac00ae03a230002c080001f080031d0c93e90028080c92f00067880b4300cc000301cd220001454ee58008202dec4002c080259701f664800a,
  0xcd5800006022d2c00463091380150cfa1e8006204399400ca080061f0101d0803280aaac009a080011b0158e880385857280004080002908001b1066de1002c080002b09c2088004508c800020080564d00e0c08024081568b00282880b808094e10046f8805a0800a9f00a43480aa08001f300968084a2080020912eea48078089863f00003c849408152c900032c80f03a03340028080af8b00078c800205e19000040f9a68001408005d530c7c0801e403f7c0036074ea800463649a4001403129400100af494000689fb38001a3cff14003a4a4810003c086cc7f00013880360807b8b000a2c809848b2c40022080e003001a28804208037f300063c802608003a100a0e8802e0802beb001ddc81400231ac002408000a304a48c804c01e99c002a080e143003b288048080006b238ed8803c569f700044081f2cb00008880ba0b579c003c,
  0x3e8d40009c8b4c28000c0800313095d90803202d52c0052080ab050039d880180802417003648806608001a50dc71c809008001df129eac80fe080071301b9b080600c5b9002e20803db5000634850287bda8001e1f1394000663858000120800e6b04a7e480aa04cf480022080155f026b5c80a808038990558fc8002b397b0002a0800c4107130c803aa6c1b8003004a268003208011fb2cb2448052080050900e040806208027b9027b3c801e390bc0000c0806f7d00ebe88028080052f0776e8800608100b1001bb48038080235905d37480b20800a4907c4b8803c136980001208005d100d76480080802f27028b8c80f02b8a3c00de084dc6900023081cc2de26801d089252800040800989280cb0840a02774c0096080057707ceb080280d8a20003011f5800018950af0004408035710083a8800a114ce4000608005110384a8800c080042d1cad908008,
  0x80063d2e73748082080f4850004c88026080eac50001cc801e08006cd4f060080540aa878002e41f85c006c27adc400720243c00008080755f01757080c630d28c012c0800c6d0275bc80c0026ffc00700265ec00de0800eef486510800e01aac4001005d4a4010a08000e501b9e0801c030708005408054d100a80080ec080055d009de880900800a31068f78800a31afac0020080bd9500207481a808032350649a480f2080008b08000b306ba8101840800d8d015fa88018d49448004808005cb005958806e08074e1001664804008040db02a93c800e23074000c4042c78005c080007f8ea80080520830ddf00015c82120801aa7002488801e04f1a4019808009f500314c8046080041b04c2c0806e080024102a27481aeae517801580cae5800120801d39005be4808e147e5800121162bc0056080c0190014a880100801a93001c6880240800649024ea0804a05281c0046,
  0x85817700005483120cb190007ac7c5f4003a0800d4f04aef880380800287006938806c0800b99020f0080060804d1b00070c808e0259680030060a08013a080be5d00281c805808136c7000b048098019c24002a1fc8b0001c081135900010880a80800a93a57b488188099e38001c2a120000aa0a2bfc004e083d8710004d0803c8092280022a4d1a4003802537c00ac0800dfd052bfc801e0802a2f01e4b083c012291000262a4abc003c0826fb300054480640800ffd5943248002080004f031c40801c091ba8001808017f3002f88801e0803e2f01653c80140801b7304eaf4805a08008f911da4081c80950f9b000010825c080017f9b329880f8254518008e364d4c0032116de800640800b6f585e4080120c185400b6106e10005208006a1008ed480c8080037300730c804608855f100003080440800617002d88808a26168c00640807dd50004748200,
  0x809bdd002994807203da580002080048b080083300409d005e08003fd08005e7007cc9006808073c1013f7881ec080219701775080ac08069d3000288810e080368b02340c80060804d270183f08014031c48007008000fb011e68800832742800040802db30150308026080471700184c806c08017410028fc80480809f6d004e5c80404f51440056309cb000c00801855001e1080ca046df40186080567100309080a408059e9000328818a0801cb7000cfc8030019cbc00da3852e003ca0800b8d8a741c801a08026290125c880103715680008081304b0001788084080028100a5a080b209af5c005408000e301ae44803c08ebb35000024806204b75800040801cc90009f0808c08006fb04ae288060081ace10002a8802a08c985f00005c80420842e0007e76f33400460812d8700073881220803ee70004ac8004080033d06d73480020737f8001c081187f000b70802a080187700443481ac08380d700004c809a0801bf7001230810e,
  0x80fb8f000354801ead6dd80050260618005e0800445009a5c804e047310007a08339470002748010080025900c9b48006080100f05c5b08086136324019e0f6c8801c208008a5aa42b4849e0cc728001808029d700f3588034080089b003cf0800808005270b6200806a0801eef00efdc8042080062f280ed8800808055e700798880340800305755490800c0805d3d0175f8800208026650104a4804602d91800c80b63e0b000008801c0829de300024080020240d4008208007db0a1ad8800e08021130460cc801608071ad000a50807203183c001808008dd0022bc801845cef4003c080028d1e02f482180af9ac02e008021c10029ac80440801271000d9484ba0800577034ea880244f0080007408008f500df8880040800cfb0309f0805a080011b0294cc802c10b20c001208008833c8f2080180433d0003a1d589c002608001bb01a81080281b5ee0004a080652100755c80041670340024,
  0x3316c001208013f30063c8800c026b1000220805e45006594801208001cf05b78880783d1b38002a10605c009261544002700803dc1001d20804c080014b08001671530d90032026534001c1296e400323cc658006a02e95c0036080025106c7388084224700006608009fd02f1b4841a08005dbbc820081a00800fd9161e4080160340bc00260804a41019328807208012df006fec806c0807f5b011e54800c1114fc001048ad7c009001b30c004e1ea9380002080127d049954806608132b5003e18800a08080ff000f9c800e08001cd0dc738802e03a644001a22d788000c082f19b000130804c080b6e30001c881a601c994021a08001151244e8803c052b60005008d296d00004080d208000e901409c811a0800e3501542880b80800cf700f048809606d3a4004e03fab0011008f8d00040d306b000320800ae500610480c0080539502317c8094,
  0x800d2103191880ca6093fc005c0802b3d05ac14801c080013d24785480903247bc001e01a058000ed90154004c08001fd5c298c803808001250553fc80307edce4021c08092d700070c81320800c830643b8800a080018500faec80c29ddba0019e0868d6500002c8318a156c40040a749cc0078028a0400064ceb2800c80f3da8001c12b73000020802ed30320d4801007605c003e0837d000120803a0302a8b480226bb6980054080006b08000c5163e01000c1250e8000c01eb1003f8080243d05b8208114898888008a08006df037bbc801c263d9c00183510fc0030080052f019524802682ea100064080091d58c2a8800e0800dd52084a4801008080950024cc80180eda2c008a106548020008001eb0800209012929029ad0ca8c00122e1930000c1376080022074994009608080c9001728806c368b500062,
  0x80007f08000e5060d0900021b3c1c001212c3b00024080100301be3880360bc06c0118026bbc03300831e8f000054830c08002ab281754809e0819115000188802e080111522100480681b19b4002a0b0f52300000880060800e950064b4801808005f319b50c801e0801c81004280801c08002b300de788012080009d088b6c801e1d9b38000808013c32a9f0880fa03b124001408089c3005c0c80282c2ac40038080119b3c55fc811416033c00ae11ff68009c080015dcdec4080d0053fa000020801ec101e154802253faa800560e3cec002a080151f2f6798806630632c00be72c870022e01c77c04867654f8001808f0ca9000018801a028d84000a080031d2c99d08138080dc75000fc08038080159b0058d08034913ea800200800abd6a3ac8801e0999ec000c080052f514844803c080a4630005ec801c48c2c4001a08005514a3b90801008029830009f0802c,
  0x3324800dc0800071c2b230805008038c9018f1080580cd3e0003c080008903a128803201d6cc0022080010d08001b1093601014c047ca803b408074dd002c00801247fe3c0082625cc8005c080ae490016a08048080017f0c75d080720828ea900007480102c0d0c00f008018a7033eac8054047dcc0024080025712ddac801e08000950f1f80801208358c004e0809d01001a4080180800137011d30808608d3dc0022caefc001fa08006c5003134802e0258300042080152b003b4c808ccce87c00644a004c010e08003f1080061700a051017608095090037e4842a08246dd0002d080c00800e2f014e508008749960000c080052f012e98807008009070d15f8801433b780004608025190020348074080116f013844800463db6c005a08029bf003bd080621250bc004e080040912ad9080480800a49001ca0802834a5b0016808007db005940815e080478302fd4c801c68dd8c008a,
  0x2a69000180802cb30006608008080087101b530802a45c6a400be0a7100007e039a14005a080002b07d670800e04ec2c013c0801f491207d480d80449ac003215c0f8007e0f184c00b40c998c005a084868f0000508028160bc000480a563000480aeea0001e08145070002ac804e08003f500c978802a021b1c0018080cb530039cc80ea08005d10616b080140804b3b040d6880d008002d700ebc8819a1b6e6c0054057934037801a9bc0024364a9c00ac08176a700021c80c608016a9000ab0800c08002a108003c700ddb9009608001010835a480360801f750268808012080b80f000144801a034ec8002ab97b84001244b870004c0800e270526c88012b171f4000c0b1ccc0012080013702b33880423ccc0c000c01a6940026321a7000224fe38401020802b550029b88026c3caf4009608008db0896908174,
  0x800083022b2880161aa954001a7427080028080247d00ae488018080029308005d500e2c90024329d00001a0b4fc4001e2b06f00088027d8000a408001fd441bd880d201d1a4024a04560001587644100064dbc3a8008c08002b308004a900d6d1001008018d91d03d08002022654003401c7c4001a08006490025d080462c44bc010408011f50043e480760802ee7008130811ca1c168006043ca1801bc081851b001240802e2f910c001808060790004a48006090c17d00001880560fd3ac0036080059900b39080dc81c0d8000c0800047080016f14f641005408420730001088026080013900d84c8204080c4910001ac808852bccc031a080c7ff003d00802408000610543c88076a080e4002608107c3000280800a080028108004a300f0b5001e08002bd2368b080540801b7f0141d88006bf4924001208011fb49c63880b4080044f29589080b0041dd0002e0892d4f00003c8012,
  0x5e80440094080b393001f44803208077b3004a9880180800397052df8806a199404001e07eac80020075d2800760854d79000174800e080898100664080160822855000234805004849c002491c2ec001e29ecd00012113d8c00240dcb64001e0800f29000f088012479aa4001203728000e40800e8f0270f8800444367000b602c8dc009c06133c00a0080010f04617c815247955802d01b3aa8040c0801f4b035c708026a35fdc00dc3b1324003e24689000400232b0001e295a4c005a081b7c7000180804a44ef84001c08000a35141f4c04e08137c50018a8800e0800e1d001bdc802802eaac001a080240b000a48801808005ab00c658809c082eebb0002b080400800c7301f11080606edb70000608009ad00ab24803c53768400180351b4000e08002bd00e900801e1a61ec002a08031ed017e108024,
  0x8026c9000c10801001e81000e00801bef003f508190080004f080024108c97101d4080210d0ee7288020100828006608004d5723f64802408059f502dc448282adfcb00048037120000a022f140008b90b3400160801ad7002970807e2b832400360802597012888801e7dd48c001422820c0018798c34006403b3ac016808016eb1df2bc810808002c508002ef00f81d01880a28a401aa081232300435881de279fcc0006019bc0000e8fc41c0040a2d7ac0026030778005271af9c001e379ab8002a080027700969c802c080020b08004630259b5000c2ca40c001c0ed9fc00840807207000a8c805008025270448cc8052080009702721082b80237c0004a02d9a40028c6e70c0020080087100280480d2080009d7743088072d419ac00c4082ab8d00009c801e02df90053a08e434002a08020e30039188014cc7a200006,
  0xd1a10004608132f10005dc801208003371b2580806e087147900016c80460801d950398b880362fba040002080c3c7000188809a080083f035184807408077ad00b1c4803076d204001604cb0000325678b4001e01d260005807ab5000c608001c11e7b0c800c08029e9006bc4802a080d0ab000468806c08013f900d9e081be0b5dcc0100080861700171c804e0ba588002008054f7001148808a1ad65c001e0801c55029ee880a8338e48016001e5b8003c0801c090051f0805c7577c800640800409023e5082e8214aa001860836f7700018c8002199d3000460810b2f0009248002080b25b003bc0802a0801115039a4c802e08004d521ce10802042db70001c0a85e8003e153fdc0016429570001401cf2800245f3980000c01ec980082098e113000024827e08047290024b8802a080c80300103c807008001f7c9e214804e08095390053288014,
  0x1a2f8c016a0800a570272c881bc080009d080011506ca3100220443dc000c080545f005b44801e080ce4d0010c8800e0800b4706846480540814c2d000a6c800a08013430013808038080741b0014b0802a08019b500579480d00801733000e1c807ec286e001f8080076108bb30809c07513802040800049080013d88815100140801f9d0256e88022080139f38ec8c801a08011a50dd81080700800c6d0069908050080110b001190804c090671d00001880ba08078770002348008080006703afc48024080464500a04c801e0803cc7000790800a09591c004808035330048e4802c349bdc006003c244003aca50000006080110502bdc4806e08001b1017398805408014a1002a50804808001911ae820804808720cb000070826a0807e9b00eeac85641c6114000a08002833f0a208068080010701819080100abdb0006c08028f7025f688018075ca8004e08002330177b4800c01e8f400020800c89003790801008000bf080016119fb9100120801a210060e4803e,
  0x8003770213d0806c0800f0b04323880049a8a5000120d9a04005a4fc27800300800649c525d880360801fa507a664802c080013d16412c802408008ad02365c8036bf3fe0008408006850b28b8808201b24c0332576c10001e080075102cb34800c080312d0132f4800401f4ac000e046be80046080b885002e748036030e4003c61000025935844820a080f0ad001c20801402997800120b9b9c0010080625f002b2c804214a870000e02e28c00400815cd700089480063913980032080e2870017ec803c08332590000ac805e0802527003ab0801a08e0b7b0000448030081ae510000bc804e0809e510026c0803618e2cc000408003ad00f0cc81680800a1300983481be080006b08006a303e201003c0800f25085f78801802f438027c08093e500b66081780e50b0000802d260008408168df0005c8800c072dc0000a031aac0008496f24001c08035e70357248054,
  0x2b6e74001864466c02dc084ea401bca92dfc004c01fd4c00a208170bd000498800c0802f0b01a85080380804337001400805a0802da90005b48016096ea0000208003e5080047f0079850058022734002abb6ab80060080048b0173b8802a080e2c9004eb4801a089decb000070801e17c90c00a60807e010001f8803808006fd02ed3880b222305c0014080035f00747480046bf0dc00ce183e48000a0a9a7bd00000c81620b82f0007e080094f0048fc801808017cb000f2480920b28800172083d7c3000144809c4c797c000e080038f008ab8826808026ad0006a880541e4cb000140807ce5012128804208003df15b3ec8006046f2800120863a69000044804c0800d8104ae7480385d9ae400480821eb90002ec801c0800313005334806c5ab5bc0066080001319668083562b97cc02204cf2b4015804d23c0012080052f0071c08046254acc0002,
  0x2aa6c000040800dc70073088008167f78005808301e1000258802a0824b6b0004d48024080f2b9000354800e0885765000040802e080007113bda480020ba9a0001c1e64f8001408000d308004630201810010298e6000b0080003d08000a74943010016080025f04fa1c80020800b2d00775080402af75000180800a21003420800c0800047080004f28501900fe08384a300031c80be08009772ea67080381022e0002e08030fb02b6ec80540813feb000cfc80260809f3b0021b0802a13fd8c002e081a4b30014a08002083256f00050c806c08024dd0013c4815c03e36c038a08000df080ab880f00bf61800040815f850008d0805c477bd8003401b6900030080005308000e50b2e31000c0802eb704d388802408000a3023f70800208022f71103b480400348fc0042080c22f00052880267c684c0070035b7402d8095a14017e080240b0744f0801e0800b2372a68c80022f30b000101905300024126fa80032,
  0x69f3400040854640048082f1df0003b4800e08004cf00cea8835262646c0042080045d00d770800e080274d02382480160801b4f0047b88036177c240024044c640078087fb400320807d8d0046008054080083f0075e882760818e9b00021480d8083a7810006a48016080109d0ada9080aa0800185057f74801604afd0007808579dd000060818220821c0144b58d0c004608007553012a880120aff2c00060800a5708fc88800623d7740026062c80000601c61c003401ac34001209f468001e08819370000848020082e93100062c805e08001b710d7f0801a082328d000104801608083d7000330802a6a4bd400540813f6d001f4480060802be70018a88054080ec4d0011a080140806fd3000dd8805475af70036c0acdeb9000008802816bd0804e62f7cfc003c0808ad70010bc8084088922700009c80741ddc740012080810d0019d0802e08025b1023bd4801a,
  0x915d4700003c812e021cd00028a02ea0000208180130014bc8058080045d0665f4808a062a4800140800853004ab0803c08650110001b8805e032a6c0038080463d043c9c80662aeb000066d5ac840054080d7db00040c804c03a53c00bc913d7400280802e250009b484b0141c3c009208016e50758d880700800b93002e6880849f1a4000785f35b0000c08013af0354d8808c080472f0456208024083fea70001b88040087a680014080309102953080c6080033d005d64804e0f69280066080090516ae1c80340801ebb0010bc805008070ab0042dc804208002c5667790803ca7564800460801a2f02fcc48014080568f0054ec8112080153700bee0825408b6b49000028800a1f19f40002080aba7002f60806cb40c0800280800edb106788804a030cd40036080d6550001a8802405ec70006c0800e3504d10880be0805f650020dc8050936bb4015c0800449003aacc06c,
  0x7448e00076023d6c000621f438009008000a321aa288042224c94001a0803a03004f308010026610002002a2900060685df000520808fb700030c8012092ecd100001880420805f99005c6480aa0ffcb00024082e9a90000c88012438e540052080001313fec0800c080755f000a0881b0080538f0063a8824c08010f12e13d0805652e3dc003c2ff2e4000405f64c01042c4e84001e080229d00c740810c082678300007880080b4fb80016353c34003208f1380058080685d001f38803608004c763ee14800c0a4dcc002c082acc70001c480608cf4ac016e01a4a000181fa0b0024404f96803561bf0340124080026508003b302009500200309dc002e081d741001188801e0451bc001e0808bff00eee0802c0802ce1002318800c0359f00022080d8bf0003b480b46d10940072081af17000120804e314a0c003c,
  0xa55b6800980800283005878808a06bbac00840e5b7400ee0800d1f010ef080a8080137b023e208002080006d080008307c18d004e01cd800022098fcbb00002480c60be5f0006e080035500e9d48298143ba4002408287b900021c801e080049d3d7ca080260654ec0018080101f001924809408025cf054eac803e053500002808b41000e40800c0701d53880123127140018b4d434027216199001c808162a3000fe0807e6b2fc40120bbf04c004c02def400a41730fc000cc5c204001c5ba85c003c059214000e08124450032e0802449ba1800220c02040096080800f00031880069b41bc001808018b30117e4803c08472a300041480062ef638000e08003590ad21c8058bf65440080bb6634019608030cb0059d080180800a6310c08080ae5667b4006e087ba800b406f2e000d00c1d4003b0,
  0x28a90c060a08028df039558805017342800125a938c001e0803e110003c880280800bf500fee8800c08001c9018ab0801208083a7005b748066081a9bf0010e08012088aedd0000fc800e0800d2b6e4ee08010080086912e2808018c2e5300024080004f08001e714eea9006e1e5764002a02582800961d2ff4000a748a88002a2f03c400320cb860006a0800ad902166c808c1a6924001059a0cc004a0800a81092240806408017a5000a3880360804ce7001674805008001e70a3664801c08219f10001a4803e0805afb00155880a60b25e4000e083bfdb0002b080f618c2b401f8080543b00058481c0080c2930004748044080127100173c80a003227402660807bc70009a080de43f6f40076061338001a0804f91016994803608a6d71000038801c208e60000e046c24004c080078d00df5c8036088ff170000c080180ccd500018080004708000c73b88610096080060d47b77c804e,
  0x25868002e08116ad0007a480380800551117fec801201c9b8009608025b1034144810e5524a00070038b8000f2080010701306480c4080026b019dc4830816474c0018080467901b0048010080944f00239481260801fa500f1f8800276771c003008079570006bc806a081895f00051080260801bc50ab14c801208000170f85c0801608004690701dc803c03dbcc007808024dd00062480f0080064100acec80d40681d401860800fa10096b882bc0800c7300f420804202789400720801a7d00190880144494500010080157f02fa30815e39f1ac00280808131000474807a0800949456bb080ee0802cdb02f79c810808062db01661480300823f6f0001448080090074000a4e2730005c08052a50007d880342bc2f00018080017f0219c0804a0800d87001b7c802801a15400bc0a63c4012610707800c435bbf001e208b36b1000074801003a44c00983877b40018,
  0x475d800780800ae7487e888030442e68004603dee400060800185175260801a42a06c00120803127000a48804608003f1d0455c802a02827800aa08005cf03b29c87e008004ff01750c802a181f40004e01be2c005a03c9b0000c1205a8001c08001910b8920803c186bb800320804c8d012fac801c08503bf000084800e13fdb000480fcb6000060f7d14001c0981f3d00000c800608021d7015ed08060080201d04eed0806ca6c8d8008495a6f0009822f540002e080298f01ca64804a08006d301c370809408000a308003b3031e49006628392c00480800df300228c8144082b97f00093c83c0080017b05352c8336080010d25e978801e0802d3b00102c800e700f00006435ed880036080f73100171c80142916dc0036271748003451a890001a74cf84005a6db7a800360801597004424800a082122700019880320811f3900433c8036,
  0x1f73d0005a080292300243c801e0804b85032c408036185304003008000ad0800161049aad003c0268a4005408001e700ccb480240800265773bd48012371da8005c0801b470729708022080d3150034ec803008011690039248026042a40003c0801bd118c1a8801e080e8af000794806481cb94018008001a308001eb0092dd006c0801ca504faac802655762000126643fc00b40807f1300eb0c8054080016103aeec80348a98ac000e023c6800040801a2f220da080020802267001904801c08021e5004b9c801a0925f00048080085d363ee0801608128cf003a74813808009ef00174c80540857c4000208000a3080017506551906d8047f9800060c3f7c00340800e5901d7cc804a0833e5d0002e0800608151130015a480940800779013494802408008e18681f48026080509f03380880600800af300d058804813ffd8001208001fd08d1f480480e3fe4000c0800d8100212c80700586d40006080527300753080a4,
  0x43f4400263f25600028081ac0f00009080ce021d3c007e0801bef004cb8805e0800e27000ffc801a081e58d000578808e031a1c000205a0680024082c8e70000a08022457434002602c450000a3b9d3c003c0247bc002a0800511495c90803803a840003a08035bd008ea4804a080c197009388804208005c9004cfc81b01e11440462080102b00a2b082460b52bc00220795c0005c0811fab000208800408001c108001cf02028100302a5520004e63e46c002c0810c9f0016848004080582700b73c807e4c50780008081d86f0002d880ba123c1c005e01c6c8003c0c80d0003030cff0003003159000320f77a4002ec63e70004208005fb008304800808009c715b77c807008e6edf00003c8062732398008e080009508001150ad12503324adc6801e0083265300014880040806d31008e50802408000710a7b6880360800fd300a2248006,
  0x8005bf0352e4809c655ea400ca0802479012390800c074d78003208187c900046c803008000a30710d48034124fec007a10f4d8003a0822df900023480aa08c461f000070812a083235f0006cc812208037a3021b38800408009fd001d70804217730c001e0813adb0002d0815e0805c0f00330480c0089e34700004c81a43d5ab401f208de5c3000028808430e140008408039eb033a5880180859153000038802e08002ab677b4480420800241018d08805408005cf5a51008012080006108000b3032cf5008a020d78008a06ae84000608000e903a1b8804e98910c0006080037308003f5007201001808047b10017d0803c57a3980026022f2400040800071b445fc808c133cdc00760808249000300809e0801e7101318c8036090ef800280801ddb1b07c88108085730b00022881627a14ec0092080d0a30001d080a640316401f4080cd9f001864816e04d300004008005d101a280803008007c9002460817a,
  0x80069d005848814e0801343000c9c823a0800257d3c038801857e80800200868663000118801208a9b8300003480b4080058f0079fc803608008830482908006080b4f7007f04803608046d5007258802408007b5002230809001e47000241e581802142196c0027e052d440052180001341dde0802a08001e7017694803c0800593004a1c80600802ff900054c80681f825c00960bcf3801025987ec0012535490002895c760002a83796c00aa0802ab90007588034abf210001e0805cc9004f1481be06a528009c01e7600006080410b0184fc821c08002ab1c251480dc08855400120800371016500809608064c700066c8056080151f002de8807c08001190800125032e51001e08002a107401c800608003370046f8803608000ad08001013a4c7d001e08016d30516c0805c0800abd0112d8816008040f900049880201784f800a009145a100001880a80817c57000588819247d99c00900800dc715deb4802c,
  0x801c4509a06880ba08190a30001a480145bf07c0078d1fd44034c080668b00147c8050080136701f42c8132080133741591081ead131840030222a4400380b779400222a89e800140cab800046080340f0027e480425f7e10001e08184510000fc8026081702d0012b8801e39163c006408029c30076748308080044f0748b48006080276d0054f8801e81a274000431fadc005408127f7001794804e34e540000e08039bf00098c8046080771d0012788014248c300046034e9c00f00a5054050404a10c00c00816d350010a4803c0800d3d07cc2c8018126744000804fb4c001293ba2000180800a7b0682108030080cbd5000530800c3a20980012b4398c006c043774003a0800821024198803c0800071245cd0801e6cb21400140807e47005ddc807e5e0390001002b4d0000206c49c0060083798700029c80a2,
  0x57261c003c58bb9400ce08070ff000430806608002f50f959c802a174590000a0834c1b00006c801208008ef024798801208004fd27d71c801401ab640028ca3a7c004208063410005e8809c8417a0000c9c580800120a7c4c001e1932780014080028d0c2d808118081cf010000f0802c08034ff003838812c398da0004e233a1403fa0800c9d00c9908072080a475000264801e0bd93000120801b55003a8c80d816e42c001e080877100192080b60801ca30583cc804608008591169588366081112b0001a480505e5a9c00580811617001e84800208233230000c880129837340028062004000208000a314d9d0801808c6a4f000020803a082a9e900033c80020d17f8009608047e100856480100c0a440026087cbbb0000708028080fd0f000840801a6a2604001208005d5004a98804c182cd00032083dbc00060800151010ee08042080006d080068304874d0112,
  0x800f431cd414811a0800e5d018fa08132080353300197c825e27200002bc0802ce9000798800608002c50312548014bcbd6c00700b5ca40078314154000606874800185d508800020437a4002e08036cd000528803003c8b8000e11ab54008807398c00320800e3b001688800a0229ec00183d001400d2d86ed0002a2c1c3c003c080092b00228c81220fef000054080023307f3588130080048171c4788032d4e2c400a84fe124003c0808dd90003d4803a08001070e8158801a06d99c000408019450042e480540804c1b001704802601bd28002808000b3068088804e14063400361be73000025751ec009a01ef180132c0771c04404c714401561f9c7800180308f800640802e9d0064b0800e135604003436b55c0074507ae400e85ca204001439dbec0064,
  0x8016f7025e90800e22c69c0004552bf4004808004250800551004d9500140800a5703d75c805415875c003a080ab4d0033a88030298308004803b2f8001e08028df002c64801e49df10003ed435c4002e128bf800180a72080074080031d2feb80801e0820bf100010480180802923006f44801c73f82400300800b6f0016bc80180860cfd000054801e081bd01000f90800808002a5007900803a9b83a4007840b12c004a0262e8005808001cf08008290081490012080f66700030c802c08103c3001bc483a6080048b01e21083e408009a31d5ed880320882db700004c80248afdcc00280803d37031d1c803008003f5008e2c805408015cd00149480142af3f40034d0babc0014080024b036d04800a08153fd0000a88006080fc73000f3c81160800aed00a6c080d2080384b01b4248016080015d00f4b080021cccdc00760817d0b000f0080360801a2f0816548018080a49b0041f48014085f2cf0000348174,
  0x14ac000060080b6570003c0801474a658001c08001bb0149a080420800b031a1c3c8122171598013e1fdbe405a60810ae90008f08016080c2a70092f4806e0e2fb800040a134000300838e7b0001208006080058fb8f53c800208026c3016f308022081a1c500015c8080081a7d700047c800608006f71da580802e0800ffd1d871c80720801a350bebc08032a955540016026f7002303ce65000220813f07003bdc80120802fd10192d8803008001850f1e788012080083300324c803c0802a2f0015e4800e080b1a900353080340654a80050b8ec68002801de68004408000b508b2d0805808001c11e21c08036080d9c00bc3ab85c014a688cb803e40805387001f0080342af2880044081a0c50009d0802e08000e90800167028ca5013e6d1cb802061b20ec002a080ef9b0005388064077730001208004eb0124448018080125f340c8c807e081a3b10003c080680631900010,
  0xb308800141b2b00000c087d41d0000f880b40800e27063680817e081ce61000c3c8054024ffc008c0800b891680bc808208009d9046ec0822808121af000a50832008005930497f080dc08028030009d880261a1e5c00400805ba3008bbc80140800d5503a7fc8048243fac00240c128c0022811008005a08016b500390c801ac5be80003a08007eb00426c80020800dc90a7558804e08a425500001c80043415a400141bf4b402c40812faf00193c800c3ee364002a08480800b808012d13974b880cc6c06c00024080010f16b768800c0806079002ee0805c1b8c78007603ff840084610e6c05102d7074007e862db80024080051b00c03080081afe40000c08087b3000b6880220505d4004a08692e3000070807c0804eb5010fc8800c083a8a70000c0800808068710002b0804e08058df0008fc802a01abc000de080a5cb00019c80300801a51014f9c8052,
  0xc4c57400820800bcf0036a8806c0801b3b021330860c08001c9038388824608000e3080010705b52500380809d5500067480220801c2d002da880060800a9f032124803208024af0046b8800cad8bd0001c0801df915cdf880020fe6b4000c0212d4003401fa4c001a0d3cc0003c0807a69009088803c1f847000120826fb900007480420828487000098800408000c103a1a0800608011d100a7c48054092cc8300000c801e08081df00e550802c08024bb000ad880300d158800ae0a66cc00940804cfd0276e481c408039410030dc807208001b755e868855c0397b000a408015111ca288802e08008210e822480441c9f9c002e0801391000e588008019a98005208001eb5e1fac801a080249b000e60805402b8c800ba0802921033d9c80ee080028300b9b88002080b6b30016e4801619fb48003c0804bd900a2c0800282cb04011204081800b008c05470000688046368bbc001e080078d00fc908024,
  0x8002b3019f388018aa75b8018e08021130009ec801e08038e10122f0803021cd10001835fba000340800b1b24efb8803c08016c30a1e80803206c514001e088530700002080ba0800e5700c7c4802a10b128006c620840000c4a6828001c080155f3291f0803015d950022208030e506ff248120080065b00509483e43e514c01043000f40016080017f00fff080020801a2f009be48012031ad80004080075501a0a0803c0806c2b019638800e08001910a840c8054080336b00127c80120800bf5012e80801e085142500006480a20800469008500813608001c101140c80080424b4004807b94c0046d27f98007ea332cc000c01f824003c0807a7d0056f4808c0800167087ba48054080071f021ae48006080021d00a0f0804e3b7794000c366ab4008a01d878001e062a44005408009f7278c8c802808065c500d224801207d19000023755d400c0,
  0x723794000408000e3071eec800810bbfc003a08044db001530800c0800a31155568803008039230008b880b6082899d00076c8016091a40000635c2a400fc080134f00b52c80c80804bdd009b3c80a00805a67001eb4808a08011270350b88054084d33f0000908012053fac0020074e04006c08002e701ab1c803005ef04000c182c0c001808006530052248090080adcb0005ec8060085b64f00028c815a08001c100b56881020800851053454801a0800281ba8080810837bfb0000a08010930013448072080016703d2a88074080468b000b508016080156b0d0f5c80ea2e06b000e608028c100b7c4801208003ad004760803c06c518003408032e9009b40838a080115f065e148032ae7a6800360803127008ecc8096080c2d50004d0801e0808861003fdc820208034a5030810821603fd740012080033501f0e080140800949568da88066081a3050002148012080586d000a78805e08002090a4a84807408166a500076c8076,
  0x805fc50010c8801808042190022f8800204d9cc001ec6a958008a0800bc3094d44806a08039bb003e70802c0868b802a006281800ac0800a932f5ec0810a080015d054d9c83480813409003914815009074c001c100f740024039624004a080058f005a0880102be5e8004808006d99efd1880d2047bbc000c2eda6c00080800eb932fb7c807c03122400500800e2702b834801c0802dc7019e54802008004c1003e2c800404b33c001e08036b90012a8807e08038470273fc804208001cd4ad82880320d4d1402700cbdac003608006cd003bf8802202ae4c001e08005a78b66f8804208008410f90848018080392f014cdc800c080e9830025a4800e4e3800008e15516c000e08061130003088076080b1dd0057fc803e0800e9b3ddda0802e080008b08001911e1a050012080014b04f320805401d6b800806aa6f80004128f1002c00227b0031c062d78000e,
  0x80391d000a50802a01ff1400c008021dd034af4801a108e980012028a24000402d4140032a441a8006c4de18003600f14c00108080023b0076308016040f74000c01e57c003009c234000e09d190000a075bdc0014095fcf100002c801008e6e7b00003c808c0803745000ba48028080008b04e96c806c08138950034d4807a0824c3d0008208022bcdb4c001e3f7560006e08317dd0000ec806a080404300663080aa08d873700001485520809a7f00e558806005fb78005e372564002a05e488001ea985640060100014b09036c802c39f8e4001c0803a2b00051c800c0802e01028ecc80061b5b98003c08003a90119408096080027706b97c80660804969002448801a08005e7016d54809a05be60000c0850fab000108801ac5bfac00046a6794009c14823c002611fb580004083020300030080620802467002ddc809a,
  0x8008bd10093c801e080149f017840801208049e500541480060285700030aad590010cb8d148000c08089ff00a380804808000b389fa9080248c2698001e0803db5002904800e17f9b0001008003d10c34b0809e8ebb2c00d822c90401440800b3f00938c828e08012c1150920817280ad1400a208014e700103881ee04d914005408723c00344d082c00180329dc00980b3704000a0800167025878804a33a76c006a08001c9336d50801208152a500114c801e5e19d000963eb62c00b6092e7800f0033298007208002bd08003ad01a86500100800cf708c58c808408008a5007d4c801e232fb0000601fa1c000e08076c300c77880603e5fd800060823d83000094800608000c5089030804009274f300003080420800a9700ecf4803008003a901758c816e080f3d1000bd080a408083d7000368826e08002e308008f50066e500080801c8b0122a4800603aa300010,
  0x800a7558bbe08018ae9650002408003476016b880180954f8007c218dc000bc2745e8001c0802831003030834208009a9002e8c805c089a2fd00002c807ece7ea80030080564d00420882a00801a170040d8809a0800b990032f480da09bafc3000010802a080aa47003ddc802e086b22d0001e0801e080188f010e3c805a0808e15000ff08126080c5c300068480141510cc0004080079f0e58b480540ff57c010ab110b800babacf1c0022c438c0039c26c358007e080c56b0002648002c6ab880162080935500829c806a071d90003c0816a33001d8880a4080b567000610801808000fb080018d01b501403c0877d55000178807208c9769000044804601abc8001208008f900bd24800808023b10016f4806a0e06100042080033500b61c802c5944cc00280890023000054801e3ed6480024080fbc50001e080aa41aadc009a0225180242081260d00010c801e9b3f18004e,
  0xabbec0012081638b000740806a452b1400c00802527001be4804405561c00220803cd1000660804208001070280d48066080089f1fb3f0836e0803445004d54802a074360002a08043cf0069c4802e080071f002f10800e173dbc00640278ac0032128f780084021a60002e9ed75c003c080078b91de4480fe0859a4d000170800408144850001988024080015b53580080740804dcf00183880c00ca77800a60801381019bfc80860806f5300a540800ca27348002208009eb00bf94800e45f028004c08001bb0376508024063e8800f8080065302c9a880be185ff4002a08001852ec69885d80818b650005c880040801357014070804ac0bfec004008077e100024c8002080017f051b18803a0804919002c7c80261c33d800300319a8003402c970000208002b300ab9480b2080363b031038812c08001b708001f305ae1100c0542550002011821000280462000050,
  0xad514001408007cd4fc7bc80460800101254430806c0801105424b1881620803703000f9c8050029fec00400800269012414801a0895cc9000080802894ce9000500807879000ef080060800841227edc800a08068ed017610800e7f3e64004c0818bcb000384806e027e200232080059500785485520800409450f188008080fd6d000aa88060080094f00212880345285a000324bfa3c001808420f700005c804e0804a03002bf08064080079f0022f880244b08a0002a01971c005006dbdc002a081849f0028d880240801837001870802208002ab01f53c806c15624c004418d8a4003c04d1dc002a15dba00028080510b00393081040800067080010d0ea3f9004e0802a65014e94802e01e750003815bc60002205eecc005608733f9000050803608004c700877c8006288e08005e4d3ae4000e08750e5000160804802b570006cae6f58030401c2f00086,
  0x800e6b02985480280cbbbc006c20f3dc002a086c9bf000108800801e93800404ebb68004408e2e3500001080061ccafc002849e3e4000c08000e5080015b06462d0012080164f01ffc880a40802e5b0137f084245f79d802361b4b5c005208000c707a058801408006f10d4710809a20b3bc00242ed40c004a26c02000220822b830006fc807825ba8c02e40806bff00069480340238d400120807385014e68801a0ca5d4002808006f700c4148032080be790001d080402e47f00042080c0f10001ec800e71b2d0004801b1c000041c9ab800080c5d58002a47ed5400a8080016f283a8c802e08004d5003a68806008001517fc548809c22bc3000a84f4b2000020802a1d0009ec806c08536530001e4810e08002e7127478832a080684d0008a483760818e7d0000d88014080233303af0080100800301070260807808121e10004b0801208002230370448054,
  0x8004fd0033b88048080463900d9e880280dc818003214c93c001e1e054800240217d0004609b18cb00000c800c080c80300369c80146425e400be08016690142088014080010f1d0ce0815670ee5c0010083bd4003208003df003dd0804801a86000a808000fb59389082d4080075707e85883bc0800e2f00fc7080340803001073cf8805c0800b7b55ccf08046080085d003ec480480806b2d00048c804208012af136f50804aa93de4005408007c96c7bc480221917f00014091dc8000c0814bff0013d0807c08003f1180318802a0835a770001a4817a0818325000930802008339850000508054081f46f0004e8804c08022bd018e7080022143c40012080193315e84880180abc5800040800a499cdd7080560c626c016608005f3055a588182082243300023c822c02ab9400ec180000b17ca8c802a08014d50088f0800a080758b00624c825aaf6268012a0639b400800f92540048,
  0x1a7540354080293f07866c800e080015d2652b880a008013870103c880740805b9702d680825208027b3001154801808004191c4f748024080187700d1d480040427a40012080036d033798808a0805cbd001e9c80f2961cc00016080406700080480f2375250029808055b7030300800c0801a89001518802c0801ba70010d0805a1b5e940100080b5ed001a7c806e08003770fb90080526c36cc001470cdec0028095f64009608008e90909d8810408013f9007ff0807e02adc400f4035694002a0804e190023888024065a90000c08001f7034278800c20c7000044229e38001c08002655d3540808c1c1df800040800059031020803818e93000a00827db10002d0807207f1f4031e080013d0490b0823606215c00400a3af4000201b82000220750cc011459ec74006208008f90203b08052080181d000ccc815e08000e90800287083711000463b0880098,
  0x3a7380054471910000abe79ac001a08050ed02ff7880540800b990013c0807008000e50af32082ba269ce40072992af8003abf8ca401c2bfe5f0015c01e3a801fa0a73ec000a13ae50001a0804f3f013de4804608024a10c3e1080664a472c00260802417032398809608001af094f0c8034080049d00597c80025d8b60001c08000e3027138801e45a9bc00081f5ff4003c08013eb072484800c03071c003a15a428000e08008cb071414805408012470427b4804008010e70039b4805c0802d65002fb4817816013401ca06f0e8001808008710029388088080188f0110e882220f176400120800bb7005bb0812c05fa18000c019ec0004a08014b7038fd480a60802ec10878a080086d11d00048061c40002401f978000408005e70046b080300390f00024538f08002c0403700028080556f0025e0805a,
  0x8301fd00063080140800bfb0044388040080468b0090a88074276d000004086014f0000a8800c080035b00bbe0803602195400680801d9f000a248012387e800004080e1e5000318800812e348003a080011b05df0c805c0800409a3af6c800664c730000c08001070dd2e88028080af6d00340880720327fc02a8080041b02515480e2100004317ddb0800209207401900803e0f0486e480260801ce10033e0801201a6a4002a087755d000028800404e960003806b530001c08000a70275588018326c28000205adf400246c703c005e0805aa3018c0080e03896c000be0800b6501748480660801a3f01dbc880680aa9dc100000880121f70bc00580863940302c3ca3001540800397192468817615659c000a0805d17005e688038080c8ef002a08803c0c454000b2062ae4007208fce80024080015d080058100dbf10024022938001a074c8400ae,
  0x3c45c001e913bf0003808000d302e100800a50343c0006a10ca0004234da3c015208004634029f880542f38d00010132d5000923b8574005a42d70800403800003d829c8805040ac38002208017090bf82c8170080d55f000dfc801608005991387c880060a605c00600800c890019ec800e0800373088640800608026290011fc804026ea34004208008db00aa7081ca0802029002564842612c13002d6084eb9f00006480820800653130ce0800e060124000a080090500a1d0803808014b100f280800a3f4314006801f634004208002a5034288803a02cab40060080102102a83480060807c8b0145c88018261b88004e55a2740024086709900018c806808005c9003814801c021ffc0002c80218004e084e4ff0001f480ac080038f00aa1c811003661c03fa0322b0009209abf4029e046e30018c23ff580054,
  0xac9e84003c080007f06e1e480027dd25000041ddac8000802b6a80084080042d003d70800a08002dd0e54dc803c0800a9f01767c813223118000e404b5e80024083cb0b00027081b61bd1ac01860800f7f00c978814c127ee000220e442c008c0805c47003d4c806008013df0e9744806c0ba754001e08083d50067d080e208000e5080016102b74d0014081ff0d0000f480fc1270dc01e40800d1f00d254807e228468003e0dc1d400300e9df40028080055d5a1f2c8020080041b0068e48064082ca400f00cdee40206028708000c45ab70004e08005e7003c8c8034080124701419c8084086249700023481aa430cb0006c080006508001f30d4bf9008c080023b4e5000800a03a65c002c08004e100e3ec802a086b400082080060706fec4804a080631d0009c8854093a1c800605c5f780034080044345ba00800e02f7640018080bd670088e48004,
  0x1a48400b008001750800301048d3d0046032be00012080094d8d5a6c806611535000300801b31003bd0805a02ed9400aa0859de30000f8825008013270025f880c0105d98007ab3899c00d008086990010bc82e2080034703057080a20805917001614800608f7c00096027534003e20e748001e13de7c000c0803d7300232c804c02f7e40068c59bac001e08115390012a080069c15ac006a0800337cafd40801e080028d0094a48056032f780004080325d000cf0801a0974a6900001480ea0ad58802a433db0000f80801db3003bf0839c475348000c0802665074bc0804ec6dda4015c4c69f4007c08013d900ec4c804a1c5260002a10159400160856200056086165d000124802e08025f701bb288030080002b08001190786d9002a0800949033c9c80121ce78000081800011413e30802258c47c0024080095935e1ac801e080028700ba18804e,
  0x800989004344801841859c001e0bc838002c08004250111e08022080af9900185480080a47040058840f9c00cc0800bdd32ca24801a1555f0004211296400a608042830021c0804404c738000408004eb02985080b40800d2d1912f8804430944006d642050400f01120ec00480800a750780248006080d1ff000648800e080c3cb00956c801e08005ab008a4080300814495000320801601c5cc00440c376c001e0417d0000c0c8d88001e33371c002a0805c0501518880060804d0f00085c800c0801c730014bc806a0b6910003e080078d001d9c80400800a4900239480720803d970009308284080017509f4a8822c08e59000560801999006cf4800641dae8002a0fb9a400420801b4708d500805e8a1a3400380517cc02260800b2d04beb880e61f65ec000c2d9ed400183a1f4400103d84d4012e0801b230f2b888016,
  0x721b0003008047ed00dc50804408ad25100005880dc081d395000e70806608094b50031ec80080805e8b01addc8028080013d080083f00ca8d00060803ed7000558809e08005a727ded4804e08020fb0038e081da5ad16c018a080854b0004988042965bbc0012026a30003c080006d5bb8e8800853bb28000408001bb1227608008080722f0078b08076090024002c0809cf1000ae4823a08013492c9e7881de0e06c400ec04b844002808026830d4c64806e082decb0000b880660d064c00342b5cfc00140877340010065754003608010910045f0800808000e504c720801c080babf0036a8802408c5200044929858026a60c8cc0202082f62d00054080aa080b0cb0001c4800408268b500006c802ace35b0005a0800e9b0d983c8014033d4c014e53d31803260f6fa40090d08e6c000a259b48000808010fd020ba88094080021db16de0800808272830000d08016,
  0x80017b05c1e4804a3969e8006a09fe640042080038f0298b0800808216ef0003a08046080d5130005c48014080345504ddd4801e14e8b000220806a3d000dbc81fe8b6a10005009e0f0004e0801acf051964803611fc6800042388c001ee08044ad00037483fc036cd4019008252400b60f8ea00010032dc0002c0800d81004dd8801e0608a4000a616248003c0cc5a0003608008ef01e8048002080a897000730800a3bf754003003ea0c00060f12300074086a2e9000028800a080328d048bac801408004190800755006cad00781fcad4010e080000d12e80080ea0808df7000374817808a3a4700003c80c00b84940008cdc4a40012570118000a0d0ca4002a1000071099660808002e3a00034080017f011418847601f4740024080014b13e15480060801aad006cf880280801127029118801a32ef4c000a083ce170001e08048,
  0x1d12c0003a0851c2b000144802402406c00062962980012033fb4007808168890006e4800c37dacc00441077ac002488e95c016e08004cd1a1e60860c03372800dc080161906e6d080241eb7780054152ee0000c790c38006c05d510008a9338340008080135d05a19c80361f05a0008e0801f49006d2c800602d618002c020ba000103000003baa7c08012180000b4e1494800603b370003c0800175419e088012080a04f0002c4800808008830135c480e808012310036fc809e173978001c08006470084608042080022d12189c809208dd785000028803008e2507000058802808000c1201558804a372e0c002a0800509068e60815008019a9105040870c08d1aeb0000188008349168003a02187c0002084a3410001a0800a09dc2c000201c1f800760800b5100252c80060806f4d000b1080026bf56c006408cf4eb00003c8054,
  0x2a6d4c000608004250fb290802439dd480048080222500090880161e504c001443f304000412fb0400d403ceec005e08001cf080033502605903920803139001ed48048138f9400660809c9d001f788010080069d0c58088060080052905e6f88018101fe800604ea2d80006080020b0d6164803e24fbe0004608005955457fc8008063934000a0806265000e108020087a100006bf6284002e7a5ea800180801cb5004ba8800c080013d08009fd00b7c1000e080507101e77c800a30f87001140806ee9000ac880661b3edc0104080370100140c83bece0fb8003c0800c7711b020800e080166f003004800608065f300b1088012081b36b0000d4804208002e700991080403548d0004a92553401ce08206270001a080d839ebd0009606f91401ea065310003607161c002608008f50047f88066034994001821ffbc00460344100038,
  0x74bac0006062f98001866be18004c04cc200078080052f026bb08048080002b0800053384de1002018f520004c189048000e0854c1900002c801e084968b00013080e20804ec1000b7c800240cf28010c0285f0008608000e908003fb01e7f5000414514c000c08001df04815c800c7c0c8c000208086090017d8801e0423a400240800a9f004fc48126189cb800c6080690b00284c8078080166d00372482ec46682401f20912c0000e1aecdc004208231b50003e0806a080202d001f44804201f9c8003608010f14bd5e4802c2c7b8c006003e86c00220802135000d8080926cd1a400dcc36e1c01320806d5d005640813e0801ecb0047948042080135d009e4080320a35c4007803793c00064ba0a0001c12f07800480817dfb00124880bc0809167000da082c8080010101a8b0807a080c03100059c80101a91b4001e0815e350000c08032,
  0x8000474ed680802c2f5868004cb2a250003e0840003000374801c0403bc004e663e40001e080026b08002e701b3e500a212bc4000544514e801f41cf910021c7e06980454080085931cdd080d434f11800280803091000fd8803c1192e00018022f50001e24536400180ab7ecf00000c80ce0b5d9e30000088024478720005e0a70040018080033700f60c80080885d8300008c80580815fa700054c8002d9b4d000160206c4003c2289240008026c3c00821270c8002008017f500099880300836b0b0000c880040816711002f70809c1234c800cc55e18000680e2b70000c780398001e080022d15d9ac805e71b9e0045608009ad01bcb4822a0205a0004008036cd04cb6080060a21ca500000c80540800dab19491c80620f9e480048080037702cb1880fc080085d003560806c0809949004bf880240e66000006,
  0x18ee300046394c5c000203e140003c081239d0001288016080090511c3ac8008080029362351c801008009a9005e2c8188080052f00d28c8306162a90021a080058100a6ec81c4080017508001eb05cf9d014401c92401360800167035e2080560eb844002883b2e4005a0dc47000069ffccc002602d6980048182d88003c0801145002ad08048080a29b000680801c080075703766880442cec4000100802345002160801208046430487a4801e080028708005170060c103800800185c44a4082fa08171130015a480164ffb6000060396540036130fc8004e069dd4001e08018490145508036baa0bc00a43cce9c009062dfd4003416e1d400740801aa72026dc8046037320003c08006b901c1888054080068503f000803c03e7a800080be6d80028080050b00c1c8800805606800723036f400d60808a4f00d6f8800e1070b40076,
  0x800a9f01c5248018080199708fa3c80f208711c70000e080e40816cc10007d8834608003a908003fd01055504b21a99780012316c1c00340800b1b01d8d48006070fb0001a6bb22c00220800eb91da4f8804808005950028c88020256da80052732c54000603b8f8000e0800a490017b480fa082b9d30001988008080abfb000788802a092ebaf00002c80060800f7f00f48880160800463975714800c080ebd500294c8050080aba7000374803c080364f001514806a0815aa5002e6880500801597002878803a081729900282c81d6080062f0321e88556080f3670003e4803008021af09fb3480020c7d38002e080096b025224800c0800e9b14b23c80260ce33801d8080004f047238804418a2e0002808001af00e3d0801e08cd74500003c802a080005908003050a0e01003e080c68500041c81980cb56400060805045001dc880220807b71013cbc806c1028f40050142ae4000a08009a32d6e2880020573bc0010080017bb1efdc8002,
  0x80771b00e180800a0809c2b0045cc814a08175910000d8802c76fa800054080191b0042e8803a089184006c02013c001e08012df02b230800603e22c00922b3360006608006f7bcae84802e0800ce515d728807a34c8bc001e08003d10a54888058080026b0062b88060082235b0001c8815808019ab1fee18801e1e5f5c00100801669014a54808c080606b0007348064a5f7d40038080d393000ba4804e08d80a3000020808426969805080802b6900166880060d769400060800fa704ba50809608003731c9ecc80320833e630006e080280287d000180803ae503a920802c08005db002de8800c08003c700fb9081c00bfb5000e0080457f0004d081a208008e909225c805c066adc004609d050f000018800c076470001401afa80024533c20003008032ed006d008022096f343000024802a08fe380086081bfd9000704809c08021c7052e8c807e1992b8001606210c0024,
  0x55d94003808008150923248012a1c498000a057a2c00320842989000070802226ca9c006c0800d0f00d14c800e29e67800640800bf58d6690803859074000460800a8500a80c802a080059900c1e080de641e5c008608006233b4f288016080010f149f4c80a4080189d0105bc800a07cb300056080398b02795c805202a24000560800f250022dc80e20dc170012603ed0c01da1bce1000f00800cf14c7a90850601fae40004251cac004805c3ac00860800097080021d04bec1000408286870004c8805c1f520000060805639001d24806402f6ac001e0866e530000f0800e082d4190003bc805a081a7af0001608012238abc002432f14c008408036f700436c8040a39e84011c0c62e400280c6c24002482890c00620a8051d000008802435c510007008006bb00627080bc063f08037c01ef0002be08077f3004a648002,
  0x38f80c001e0803d21039d708070080f2b1003e1080600801979226b9080c60a0ddc005001996400340811f5100056480200800e21001084800a08059e300226880260e4e4401540800acf02790c839c52458c0012083fdf30001f88044080db170005f0802a064d3c0012d645e8003c08005cb00ba40802a02b4cc012a0800fa107e6a8815e0f355c001808197cf001de480400800c5b1610048192080236b015e2880680803b5f000d8880180ac3b3300000880363cb18c00700803c5300204c807808104bf000894802675b00000124414ac001810cf2400040803c0101d6c480029ab820001608003c7019e6c806008015250562bc805c080357b005654805a38f018002208011ab000edc804e352ae800d408016db031fc086220f861c0008092bac0010bb3524000208000c10356388046080006b05bfa4808a0841a530002288098031088003c080003b05e1008022,
  0x3cad4003c0d13ac008608005090091408006080006b27f0ac8196060a0800b4024c60005a08004814ca3dc805028bc7c005a0c2de800600800bf50048f8806c810f8002260807f3900e73c835c0816957000c148016080009503c0f0803e080540d00342480100801b37001bcc807a08009ef02e7c08028500cd000020eaf8c0030080382103dd2480120802921007ee880400876e8b000048800207ab6c008aa0f5b0006c322558000a08053f501e29480660800649009b88817c040220001e039c0400b408008ef00abdc802e031c200018080332b0009f0804e0800a3d30b04c804809b304018e0809c670098f8836408dd49700006081741ad2b8008a080095f0d365c802008010c900652c804605863800682c795800580b278800320800ec301351c804e15fbf8002808001b105bba8800e1c639c0004080afa30010148020080007f1de804800c,
  0x108b58008c08001996b5af0804208007cd1981dc8010080009508001b705130d001e0567300054080014b014088800c01b7b000de0801d750a1244800208000e3080022301259101fe19195400220441900024080d12d00388880240800013080006d0bd7e100800800e3b3c2f2080240612e8000608d2d400b205b21800061f521c00a8080016fce279480240800515007fd4800c081361300047480083902bc001e3fe9600016080097726bd9480500613b40070080148d22137c801208001255028f0802a080288100ba0c810a309188009c0811c5d000430816c0697680072084a65900018c82720800581002d10809ac4f9ec0398088f52b00007c803a080052725e1f8801e47fd24001202b338000c080025103c780805c0adff800420804fb7007aa48036089e480076b3d2c4005c176c24000aa32120003cace438009c08003770169b0805008008bf0071f08046,
  0x805f63003af8800e99e35c003c08015cd0bdf348028080340100399c80027868800028080d23b0001b0804e0809fa30002dc8098080729b0007dc803a08dc900024080391d0005e880720cb544015c08017c9000b7c8012080035f004278807e0801ae3008ae483c608071fb006ea081680800061059010822408002d700a0b8809008030a9030de8800614d704004c0816ae30010d4801408644e90000ac803008196d300023c8016080074541f9d080080622c000940800949005e388002134c5c003a057120002c08005cb02180880be0824640012080402b02473880980b267800121f9e1c00c6080013930176880660820ab50003bc80e868c67c02060d4a200120686aa0001c021258004808001a5065ec880143a9fd003e808000df08001851e9421002c1e5a3800585a2c5800560ee1b4000a53080800aa08154ed000124805a28f4f0004c080031d080032901b97900a8,
  0x1bf48001408021d7094f90800a245f9400060888c9900003080d208314d10002dc80441ad314058e08006df750db881123272f4006808048b9000c0480b20801d69032730807a1025a4006c08000a3080023b0200e50052477d20000c0804a89000318800e080cee700020c80047da6fc000c0802fd101f32c80785dc5340006080737f0004b080500822ccf000230813609e0ac000c0800377263ba4801e01abb00026080073700556480c608017e903bfa884da3ed6f401ce08552550000e880ba08095e300127c800c0cdc6c00ac01c2fc004e0806c97001428803c031a1000140868dd10000c88028080bfad003408800c0808fd50015c0800c080006d080007f0669490030080025708007cf009dc900329fa724005808007cd05058c802c080dc9f001f84803005e474004608002930526b0801e08015411529ac80200800ac1002aec8028094ce5500000c808001ca8c003434dae4005601f1300094,
  0x86476f0000c8819212df9400d808724e700010c80a2074ae0003a08058d3001c8c80020802c59035728800a08003e508008a500477d003601bfd800240803749009420800c036138003c080038b00675080241d6d180068555f08002e0f32f402ae08089b9010700812a0800a630322ec8096080007108000830f3d8101b6080028d00747c824e0800161080036d0249c900481cf1c800100800883012dc8800e080187d01d05c807608000c708001cd1386c1003010dca000480800043039210807a5202d40028080338308b1ac8080036484001c3d6b3c0078080319907cb248032035300002801f350004a4e859c002a080919d00456880180802e9d0012c880280f9d38001a08314f5000074835808004eb12d9148050ba1594002a080059f0805f0807e08054e900103c801e0825d390000b8801e096cec002a17cb18002208022ed05793c8024080058f0c73bc800ca75e6c000208000670800133951b010004,
  0x84b8c8000e22a684002a0804c07004bc8800a915654003008007c9005874800209d5d0003a0803feb00e3c4805c0801aab005a14800408bfa2b00005480bc08da31b00002c80601490cc00061127c80100080008b08001190630d900e6080b8d50001cc801c31c6a400360801337000c48801e08015c1002304800c79edbc004208000e30800233147b710050081177f000370812608098870021bc811e080040700fe8880a239e724002a0c417000680add8000400bca000020080f5fb003640843c0446280194080b8070003e080280801fa5010ad0808a08020ed000ec480aa0aeb7801540800ce30549c0800c0864279000048800c21c7b0002c08008330039b8800c08000ef080062f01d1a10004d2be38009e084dafb00007c807601a6d000a401e30800a055c90800a4080008930f9e08096080d9eb000e44819c08001eb061044806c32e71c003208000bf042280815018de200114,
  0x84a10700031080220818377000e94800c1160ac00189b56740054082df650002f4807e08000a3696ba0803833ed70001c7f65a8000238f414000a080009d021de0805c0b1ef7700000880120ae61400160fc3d8008408015290f82b08012196bb4007440fb04004608005db0338b8801e037a4c000c0209f4000e0801ec7106d1880b8080019109547880781e31f8002052703800708363b8001e08046330005348042084f3550002b8800c081799b00069080500800c6d0027b080227b749400420800ae700511880c60802069030024800c95289c00323b420000be01bc9c001445a9ac002a12b54800820801d870793a4803c0801567000e1c830e08068bd018f508006a2ebe4002802ab34002a080074b1cf2c080d26b1b9402ba08000253f8d8880ea2169c400900800199072f5c802e0800e2f007638828496d1f0004c,
  0x884d4007e082e499000070801e02cdec0058083489700008480ba495e700006044334004409776c003a0800b99076cc8800c080003b0aa8b080740813af5000458804608022b7002e74800c0800139048fe4808a08003550800515007f5101280801dc5000e2081080ad71000b808286070003608002025c94002208007f7038ef8801e0a57c8700000c80f6080955f00435080bc1801a801b60800c5b00a9c481ec19951c0060363bb400341c34dc00cc080336702edac804e1bde18001a08000c5d46f6c802408250370000a4800a080045d87c58880128c87c4000c052f5c000e080025f2555f0804234fd7400b80803d7b0021b481a408000532ac26480fc080031d0060548086092ae4f000010801c151d58001206faa4001208ca900002080229f0222048052088a7510001388024020dc000240804a1d02c5f8804e180000708000c14bb755036814269c03960dd5600048,
  0x235fd400027b956000d608d9f25000024800c087db8500003c80e424bdcc0074080b96300b1d4802208117df003798802c08003d7011ff083b20806db70022a4800c8ff124008006f214000405ff040008080009501a32480180800359c0de1c80d67e98a0005454df68022408002c508093081f608003e518a8548008054b8c0028026fac000cdb9bf40080080cb9900017c8046c792000008080021d08002ab02b15100cc231d28004808322070000e8801c084ff001220801d89021794808808002a104659c80740804717000f7c81000802afb04d27480780800727002c4c800e8bfc48002e08098c9000744801e08002a502409080a203f2f40002080247f0218d88004080041b00792080320c10dc009008006fb025f8481e60759b00028081ace10000c0809808003f10a45108136080028701782c832401a6c401f40961d9700001c80060802da9062048803c13e4d00012,
  0x91da200070258d80002a0802e33002394801e0801d35132c908060031bf000a81aec2000600801f39097e60801a0800a975c7cf4802a01f918000a080474b00072c8062080025f01004080b2c50e5c00204e6ca4003439861c000601f30800020800eb902fbfc80280800e7500bb44804e08010af001008801808037a903bdd88020a28e7800604462b80028878ef80026aeb50c002a081919b000988803a08041bf004884801e08007570043c8801e0800af3a3806c805c7529fc010c4c1b14009808017ff01668481560800b9311f900804c0801459003a08805408000650690c080240d07e8009c0800101080010f0cf841003c0801a3f1044788050080a373009e38825e080031305a76c803a08012c1013f0880985900d8000a08001c108008ad009985008a12a0e0009c15e56800260807187001274802e08043eb005ac08018080050900993080440d487800480813a3f0014a8800a,
  0x801a03007f9881d61778140006436910002e07230c002c0812b570004cc804808000e90743ec803608001f300ef0080f4096c1800980800593003a488028080109d007ff8801408009eb938f508012080032b00736c809608063b30016a0800c084c880040080136d001b1880c6042cb4022e166b6002c40704e8002a0800c7310c0d4800e0d8098002408004cd42df6080043899e80062080d96f0007ac809c0805cd7005554803c44f7c4008208156770007e0802c0493880154081ac990004e0806e071144005a080a7450002b08012080006719fdd4803c100002f08000435f017d0040aeec040014080fb3f0000f480c409f89400680800dff00181c800a0283e00030131c40001e08535630000fc809285ae60002e0b165400aa0d70b000a80fa5e0011a8210b40456080a943004c00800a0800f4700bab480120ba76800300800083080020b0266890104,
  0x9d5f000740801877038b7880104dc7a800b00bf1f803b40cb120017e095de403385a0d1c001808002090a13d4800471cc0400060f03f00018080059349d280807e0808c47000684807e21d398001a08003a90414ec800c7050dc0012080017b04e9f8803c0bbee0004802ba30003a03c30c018640155000120333b400320801f7500ccb88046ae579c00840b7d2c00a208000b308000d3544e9100201154b0000a3dca4c00503f1c6c016250be6800660800551041a8c8048080688700dbd4809cb009bc001811821400d20ffa3005260e2fa4000c1fdae4005a099528001211a06c0048d8b40c004403baec003c0be244007c12af2c009c08000492e4d84802a86f6400002020824002803147c006c032ea4003c03990c005a,
  0x8a4b750000e4804408a47710000c480de621310062806e64000300811f330008a0801e37ee64002c0cb25400420800a67003b7881540800ac1168420800e0277ac002e4555c8003877f1680036904d8c000c03e9a40004c63c3c006c0800955103df4806001b9fc0068080db1d00177480120800d01058a20801c1291080074080103d258b00805a0f3074006c08009d900410c80600801aff0f40cc8052082a1090000f08008080574701a8008040080044908004eb00498100b429752800440739100490081e5cf00021083e01f36f0004609e37c000e0800185015c0880040801a2f02c40080560800bb70ba5848058080016f0c58448032080037301eac080645c9058001a08068d100e0a48018076094002a08003f1087f40801c0800161012168803c08002f9029a30801e53874c003c10cf7400140831cc300023c8034080191b0065c48014cbd9ac003a,
  0x1a7da4002a08033d30137d0804208005db003fb48036080018501c0e0800208001b10195948054082270b0002cc803c08006a31210cc80160806dcf002df0803e086d35b0000f4807001b384000e22f6e8008208008410fa914802071299c001ed0af48000a0b90dc006e08005cb2817e880408ac1f800cc0804ed1001a7080b00858e97000170802421e288003c64181000340801e490054a88344083f92f00004082dc0c04b8003c0802333101e9080180800529196ee0800a35edc400503ae3040040afdf04003e080416b00037080400494100054080015d08002330140e900140207e000ac02d7f800660800b891139ac801408cedb300002c802e0807759006bb8814a080105138de6480cc080496d036cb4802025679c000a0800ec30038888024051090008c317a6800040800e750198f080061a07fc000e4290f8003a2bded400a8080684d00684c8108,
  0x34ddc4002e081dd59000168800c08000890e09a08006080130700494480180831f1300009c8002aee7e0001e02a46c00580800af317832c809c080566b000d448014080008308007eb02350d02ee09906801860800815009fac82f427754c001208001f30149e0802a1b5cb4003a08fe680026a4149c004604f380003c0801c8b0015188002080e84f0002cc803408000b50476dc800e180580000a82c5240002080368b047a6880ac080024108003ad01839100f60807b3500669c80780800eb9007d1c801e726fd8006690b1cc002a061db8002408007b56b0c70800608001b700999c808c245a4c004c14d08400320800185198e30814815cba0007815fe10004808008717630e080a20800a8546fdf4879e0821f6500042080240800c0b10f398800608293c5000b4c8012080025f0085388002080259f0028ac804203a520000c2fd4780034a5b8e0004a0268340034,
  0x1f9cec0026080177707ce20808e081bb5100024c808c0810a11001a2480822290c800801e98a800ea140024001201c990002e9f44040048080340f00d14c80540563f402426ca11800e40804a89000550851c080033508fd38813202567c000408003b902a78c8018087ad4005a043218003809aaa800100803dcf002c28804208003fb09ea0c8020084712300028c801c0800083033a2c808c0800751003a0c801c517b6c005010324c00040800a313ea624806c0827bbd0004ec800e02e670000a080057700368480780832c7d00006c8006206ac0000e0800a750026e48054270304002a0801a21000898801c0ca7d0020a080011903e094837808007bb00543c80141ebcb401440800595882554801e08003df080042d007b8100162a96cc01dc082a2770000dc803006bffc002a0926f8001c0818413000cf08036080392300db84805008003f113484c8048,
  0x3cd98022408216f50002c080666e344404aa1667600042080018526e3b4803c0805921006be480b2082a40007e0829f8d00006c803c56de1c0032072488000608007570149ec8018d98b84004009c493f00000c80420800b8900a1288030080fd550014b8801ec4832400260801a6900e9c080300680e0000a0806fbb008c4c8002080127100287880760804db300144c8018,
]

theorem S0 : RSFrame.seg 52065375000000 52065375997384 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014114110411105501550105541104514144144144545041055044401505554105155141045454040144145104015455154141501051411144114505501044154511045014144145154541155004145145005015544154051144104445140544505055115054101400044541115541145540114151541105000554141051504115045001154104154154115151144404545144551005054145144540105505005051415105545555145541144111555144555145155155155155545544455154141145555545145441555505155155545555155155155555555555155555555155515545555555555555545555545555555555555455545555555555555545555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065374991808 0x0 D0 7617 = true := by decide +kernel

theorem F : RSFrame.finOK 52065375000000 52065376000000 52065375997384 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014114110411105501550105541104514144144144545041055044401505554105155141045454040144145104015455154141501051411144114505501044154511045014144145154541155004145145005015544154051144104445140544505055115054101400044541115541145540114151541105000554141051504115045001154104154154115151144404545144551005054145144540105505005051415105545555145541144111555144555145155155155155545544455154141145555545145441555505155155545555155155155555555555155555555155515545555555555555545555545555555555555455545555555555555545555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065375 * 1000000 ≤ n → n < 52065376 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065375000000 52065374991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065375 <= b) (hhi : b < 52065376) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065375 52065376 RSData.cov b hb hlo hhi
