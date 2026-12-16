-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065192
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:43.409039+00:00
-- url     : https://prove2.me/submissions/c6af2f76-cfaa-4dcd-907a-a611fab7ae0a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065192. Every even n in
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
  0x807faf001b9c803e080006135f6608016094edc500000c80740802ff503894480be50b1100048080048b10dc40806e0803f6700139c803008241cf0011ec80100a16dc00060802351001608803c080009501cb60809008002771362c080080814a6d0001d080e208000b3162d8c80200801327010c0c873208380210003f880160800653004a1c801a08007db2ad988801607956c001208051f5008958802c08003c706d6c0803a080e017000114801235c118001808001cd02899880600225d8000807f628000c0800089080038b04e6b1009a01e5340006080007f4193d08012080553901c2fc8042036e880042080064d00b874802a08039bb03e010801e084202b000054800c080296f034c2c805a25ca28000809c24bb000008800c0878637000020804008023d5000ae080561c4f24001c08000a70782c48014084a257000304801223f0500064066738001808102230001f880bc04a500003c0868ce3000128801608250f70005c49632,
  0x1670bc001c4bf6e4005608f50000182dfd9001b402a16800c0591258000c084b44f00003080f6080082706dc5c806840a714002e0800a57131328801414da30002808029690018c0801e72989400c208020b900808080240269c80004c6bbb000260926403000014805a087222f00005080be080010d0f93e4800eaf19f8000609051f90000148390080015b0186f4802a2823f800b4085bddb0000d080407e2c70002032ad70000a080658d0034448062080368f072a48807008154ab0001688012080062f1689fc806608640b1000078800c0801567005670802a86580c0042021048000c06204000b40801da700fcd88056080baaf000a5481264f112004bc0800a97001588803c135d90001c780af80008080fc79001a188034080002b08000f19677410006080812f00e6c4803c0801fe700b2ec80240b5e54004222d670006608011ab0025ec8024,
  0xeb77000361e681c000e8d28d80046073b9c00060b61f0000c08027370ebcf8800e081e5cb0005fc802433b95400040922ef30000248060024cfc008a59c2680002080106959a59c80ae08b37b500006880185201d8001852dc98008408009430067f0802474c408000c02cf30003c08004e100c7b88100081409300100880de056acc01980801763001974802c03f59c073008057c50017dc802a15be800014080166f00cc58800632f99c00483afc84002a02da58001008003370602e8802010000619f2968802808001cf0c7cc8800208012b90f6aac800a0806553003c60800e08000d320b294807c0800067080009dbc97850006080006502d180c01408004fd005f18802a08004b1025f1c814201b78000500a576000168b8aa400380282940018082874004c080029506e85c817436723c04020370b0004a075b14000c,
  0x460b800643cc81000fc0800d1f2f956880301ee6580006535e5400140856ce700002c827a1f1010001408020e702115880361a80040012d883f80004080010d0515d08018131d00003c0800053080007102dd39006e080051512bc8480421bfed8002e69b07c0072080096b031c98807808001f3080028301e949001e080d2c70002f4818e080f0710005608490080040f00438080200b1c40001c08064ab00f258808c62fed002ca37f54c01140867835000064801628d3e80006022d34001e080e5a50039c0800608008e910b654804a0800bb943f9a08010037800003c08005cb26e368804408002690b7500800c085e7ad000148801c080015109357080020800fd135146c80422f67c800340803bb7000e4080620800d690624bc800a08003292f03288012485f0400320804b49004de080042f94d8004208eb30d000054803c0802ba5037fd4842008002c5151074851023ee0c0036,
  0xdfa44005a0813ed30020c88010973e78002a1645a4002a9054000060080028316a7c080d40585e80160080021d06c28880021c18340024082bd7d000c1c806c0808f230021f4800a08030290064e0801eb8f26c003e0800eb70051b8801e35247400401b219c005a080ea4d00079880c22407dc01260802e0d05dde880ac08008f56bead080260800757d63dd4803a2ca8d00008d2448000041875a80174080179f00e5508096082cc41000054803c0801e8f01a49c80060800265051720807205bcbc006e080018d08003350090a100cc08039b30005a880b8080013d1efbe8814c167a80004e14b6f400a00800d8765aabc8048099558100002480d818b06400080802e57052e94806a035880008a10b48c0002039e08002e05f15400b623c36002b0080137b0021c0812208024171154cc815608000254f3bb0801c07348800cc080001d60588080a4,
  0x8000e508003a1061135011a0a000802ae01d12c034e3e203001d208dc0c006c0c5b8c0020800d7c001808002f900fed4800a4ad8d0001808059170025e08020080008307c060803405d1f800fc08eec0000ec9e6b40060080024100bec4800a19e9900024080008b01e258800c08e650008a08007b50040ec8002082d21b000878808a080003d080006b22282500580800469027edc82040a31f4007408009074ee8dc80e408066e30028ac844e08012730c8640809e3a9c7c00be0800be1063b58801a080223900225480125095d00058080004fbc340080321ab01c00d6967d7000149ce4b8005a1eabc400be93e358005408003730068d08056121c9c002e0214f8011608213830001dc802a039e680028080024b029658800c4599000096082c01700006c80980801aff001fe4809408012b900125480f008004c107124483f23d2e18001e,
  0x800125013e8483f0a4c4e400ba08061570004e0801a080049399d2d48004080022301d544805009cba40030080103f04d3a4801607fed8002c080ea8500022080fa0858283000054800e08005ad00c9b0804208026d50714d4804023f8a4006e3169d000480800e1721f4a080300800119416d808034be864800920800a7b02ec3480520800175064ef081ce080029302e704803c080975d001c8c802c021e1401d2080006b0b064081a40800e1d0186d8804a0800829023f5c80481de214000c44d7c4005a586918002808000ad0b13a880500801d4b0104988064961dd0000253fecc028e08023bf005ed0806640d74c017a0483700006080275f0acde4803c0834cc300007c80400805f6300359480182b8384006c08003e507272c80200808cab009f9480644881e400d48dbf14005413be2c00280800d4f1f518c806088f71c001432458c002408025e1001e148028,
  0x9b22e00054aa8fd80036082746d00055c80280801c3300213c80386e761400d808662bd00016480460808bdb00021080e00843d9f0001f080486c7000019e080986b0001dc818a0800c6d0bc0d08128080669b006be08030080221b0295008016080314300bb148032067bd0005808023c5024240802a08004d500afd4801a0800617089558800a0800e874fe714813842581400a807220404e203dd600036080050b00310c804058a79c00240800641656784800808018fd022ef480241ab99c003c1f887400700800185080026902b4950072054e88004409b7b000960827c2b00019c8030080110b19b8748028b3de0401220877da100005080540864f800227fe6240032080163d001a208070080007f0c210080080802dc7001ff08054a2ddf80060080279b00120881421346c401d6484388005808016bd0885d8800601e57c006008029030053ac8030917ed40084,
  0x64e18006803b5a80042a9058c002204c470000208005b300a8ec80360b0c8000ae3943fc002e08000e5044dd8803c04983000500800da3246b90800a080d6c004a05ebb8006041ece8000605a65c003003ff94001003837c003c08051f701556485f6080577d0056a8808808001c900b56880020801dd700086c800ad471b000082e522000f40802c090078d88042331314003601cf68005045d408000620941400840ace1c002a8275c000240801915002a08800401e8d000180807aa10090c0805406e328000815dee80018046e280012080085f007054809c0861a45000034802e5230e000062343e400620804a45035f508066080af130099348058080015d07c2fc806608000a30236b880780800283033b5880a22dcf9c015c080028d5a102c81a4080060d005604811a08651f70001208020,
  0x800ed50fac148018080127303ba8480021cd560003a080004706bbec804e08003371e3b10802a080006b0c855c801a0803ab7055738800a4a2b840086080aa5900026880760800305042c84800e4fc4200030084142300010080060800fa727c8d4800a0802f4101e0608002080047f199a748082200058034808006b9040f38826408000ef094c8082ee097c140048cf792c004a048280000a08009850022d480741d47ac00e20803367016bc0802c0c68380012080009705573c80100a803fd00000c80240822963000a5c80080216bc003c0800fd93a8cf4804820968400121c5260003a03bed4000e080022d0657b0801e08000471fc3b4807202eaf00018379040002e827ab4002c083a199000344807e6abf500042080102b149ec4807e0803c5b001c70800c08000f102ee68805a07601c001e4556f800600be648003408000bf3c7260802c0800b9993f5488040,
  0x1647bc001608002514fb330800808a380001c0802735031f38804801ff380030080023374f1a88032518894001c7fd63401b00801df90008ac800207520800061457fc00160800329bf2f20802a08156010034d4800208001e74403f8806008012cd00264881420800641b297f480060800d69032fe8800e051974012006a66c018a1852380018080065b014b08803c027d20000212e92c00340802ee7035dfc8038872a3401a80802d4d001104802a08784ff0000608026312afc00120d4ad0008a07bb8c0114101a5c049c2779740026080762100029080280800d1f0091e0802a05fbbc0068080078b037cfc802849eb4c001e080aca9003810802c25c6e8000a0807991007dac8002028c40005e251bbc01c408003df00a8ac8336085970009c13434800340801a4d10f3b08020a23470000608248270000f48028,
  0x80092502b35c801408419e900012480ba19b02800300ec228003408002332f09a08006100004905562c80501f075c00de386ac8000c01a260004e0806b9f00982c80c00b425c0012080027707bd60801e02986c00581da4d401d408005cf010e24804a08003e508004fd00e759001c080003b28d700800808000a3080033b01a4710054080010d080055700fd89007e080a2c500032c816c08e4dc05522a9d5000086814c0003008008050044208028180000508000c7550dd1403208068c500a474800a0800e3500160880180801073482fe8803608030a900e9f480020207380012081e9cb0002cc8028080159b135aa48048139e6c005c0248d40066080187f000c108088097c20000e5261cc0030074f7400300800853056324802840cbe40378223b54002008203e7000d34802a0802983010eb0800c0800dd50dba48807e11739404e608042830047f080100809cbb002df0802a08059d101062c8050,
  0x192f58001208000e308000fb08c44500467b8aa800a4080098f0017e08048169d900028080bfd5003180803c0826b370000a8801a406c6c001e0818a91000118815403b5b000fccdcfc800c0080016f8773988452080023b0094348106080002b08000c107de9900240800b5d69198080320816c4f000764801e0800c070247a0800c5a0938008e0800fa100303c8012083dfdf00016880440801ad5007f00800a08017231579ec80020802519021f9880ee0367d400fc1593fc00663f40c8005c01faf0005a33e46400b208002a50662b8801a073bc40054080c775003434801c0802da9003a5c808c058b4c008e3d67d002e2087fa0900012c801410bfbc00be6574f8006208003c708004a9004f1d00880853cdd00011480e6065638002408070390006e08112080115900fc548288080135d0e8ca4800808006a10375dc803c211dbc0028072f240062126af0001008001251285b08036,
  0x5f714400142c96140058310d4c0096a37f58002408af65b000090805008560650001f0823e08008532ec8fc84800805a95000354801404717c00040801d210744fc80361cdf58003c0800259080026500a0e1006e08019a304291c806a3cfd50005008032990006708028080079d062a00805008018f5000b6080820801b250128c4801a080848b013d48807e080019909563c801c19770c0020101d8c002a17b1e0004208002a10397348048080b10500169480480800bdd00173c802821f3240024080751f000204806869da9c006402d93c000812361c001c65423400e60eb4a8008808018a70ca848839c0d14f000ec0804ac5000d5881fc7eb22000b03ac100001608003df30ad04801414e20400169d4e8000200801df90029c08054179df8009a08068e1001d1c80083a285c005208002570270f0808008020110009b080a00eaab0008c,
  0x80cb1700054c8008080ac450003d4803a0554b8004a0810f730011cc80160800aab014e0883d40c88a0033008009e3204e00800c08001513d4bd880940802a6b0099c08018085d31100003080500ffd10005448323800360930c400a00803b110008c480c00e811c0026034e10001c080170f2a5e68805c08086f5000da0803c019e5800061a35fc000411cd84001208006a12b40d080120800713035f4c80200c3604005a02efb80004080003d3314708090212f7000683b2f6000160b661c00f603bbc8011c098650005e028854026c080d27900577482fe080285100aec0800e080501d0048d48006080203302dbd880180802173004d38802a0808a23000604801e243308001c0215a0001a05ca5c00c683bde0017e0309b4001a4044d0005a09c04f5000014809a0803445005ce880300803b0300fc488026d925740040,
  0x2d9b9400540d5ce4015008033a103621c804208826610000a8801a6836d4001208002f501dcf0800a08024fb05f934803608021fb0a1eb080d408037a3002ee880c60800fe900672480e408193df000104805a056fe000040a3338000638b7c400680800de50d83bc802202d408002a080742d019e9c80da0800f5b0b33b080d815140003a81621f001fc08001d300d0688006080022d00c99c80060655e000303ed6c0000e029854002e0449e800ae3fbc64002a1936980024080148d01b7b0803e080570501bc14808a06cac0000c090338001e02b48c0010080460102502c803e06af90003a02ee6c00540804b6500078c80122bd6d000a47ee5e800b81b57a8016e0832a7900006c80180800815bf5e0c804a01bda8002a1e0ee4003005c5640012083f05f000460800c8829e8001c07995000a2,
  0x830c9700019c802a08436f100039882d40815ec500039081760d9cf40100b392ec001a048530001236532c002402e40c003a2dd9b0001e1d0f64000c28f9d400060802d65077d308032080262900445c809a87c258037845d03800f608000e5269e14806602b4d000020804783000c14808a053e58001808008dd092468805e0800bcf00165c802008003fb1c889c802a0809d0100ec78800c0803865027700807e0801a23041794805a08040f900f55080ee08095090024b480ec833e9c00dc72873c001abb44500004080010d684e2880140800503198c8080580a653000028c5cb4014e080ac63003e1081880802185021f208142023f7c03a409d30c01020800c6d043430801c26f958003c0bf220001e1b77f40002080015b0187a0800602fbe40046080af4300022880020e0a4c000c0510bc00ac9cc2ac0090,
  0x8057ef000ad4805a5273400026080276b00cddc801e0800b9b54e0488018080e3390012288072080ca01001b8c800416f3a400080800b93002a1c800408006cd04f1f4812008035e700c12c800c0802267006b0480180801ee30007d4800c4f734c0054106f7400440800bf500268c82aa080008908000b3037861035c080146f01d87880100801faf00c648802a2553840024038364002a08004812a5c8880ea083fe050000cc803808d870900001480be0880e39000078803e2486ec0030080d715000244800c08295ff000134801c080118346c224808c080033d009cf4801e08000e50ae8f880520b1a8c0042080594d003c90818c831018000608002bd01287c80f21a058800061aeda4001e0825cd9000220805208001cd03f08480f037385400361a5350002462ed2800a408000e928ab608006080078d006554800418c00c001a080025109a8f88054080cb59001490803c086508300005881c80802a73001568804e,
  0x8066eb00336c8084086b140014080303700058c8076080207d005838807eafb02400143cf36400281cc41c001e080028d008e3881680c1fc8034e02720401760801b7f0630a080722cbafc000a080030108a678805a33bcdc0174080021d00d50c807808074890014dc803e08082070002e0805a2c55dc005a0803b230305a88058080079f01a74880800822d1b000068800a020ed4001a0817c63000440801c024408002608003470045ec80ae5e2e6000300800c7300f58080d8080011b021a30801e05645c0040080009d10e27c8014080491f00e6cc802802ea34001e0a0b6001be164f4403f60800dcd0017f8810e118634000608000530cc67080280801c8b06e88080182cfbb0003c08047bf000378806608003ad00ad94801a080043f006bf8803c08004bd00f320808e1d6fac0030080095f1e783c8012083c089000540807a0800115080015d050655002204fa28008a,
  0x19cf801041b0760001eda05fc00164e3c78003808070cf007fb88046040cec03180800025167cf4803c01a3c40062071b30002a0801f0f002224800c0801f4b00191c802408012b305f9e4803c080abdd001474801e080044f0253d8805401f00000420802807000ddc80540804b5900136c80a008017f31d02ec8230080326301078c800c080359b0010e4806a08056b1000438801e6a2ffc004a081fc1f0009b88060022cb80124080005310a9108156080028105046c8026081ca3b0006c8803410cdd0002c039b78000608e0cc000a1ec258008c080018d01df80809a0800bc3a5942c80480b8b3c006208007e100569880103c391801e81cee4802740804bbb01cb60802001d2a002e208005f306dc04802a022e0800ca186fcc000808000e302aa9c800c08007f720548c805a38f558001008007ed002f588014080035507eb3080cc0831f39000368809a,
  0x2c590c000a0800a930a7760809008049e7008100808604ba040034082f73100030c80022ab5d8004807d00800648846100140046bd000ae0823b7b00043c861e0800de706e78880240804a8700ac30804608011471744a4803e032c78002a2c04c4000a08050c90017a0800e3befe4004608029d502f0b8800c4e02a000bc151888004208be9a300001c800a0802077005df0801213d46c003c086407b0001148024ac401c00140802d65006b24800a050f70002a082b12f0001a4803c08f1c8d00003c808a189330001a0e41f400ee08019ab021780800c5709d8002410000b3013ce0800c0803ff1015c18800808003c70577d8803cb69180015408020c5009ee8808608a6bc000408027350ad3c480868b5b98024a08002392acaa481ce0806d61007b48803e0b4f34001002724c00b08b187c0072c95c3800220800c1100147c813e,
  0x80f0e90003fc8008090a6c00241ffd5c001e0801d7d0007788082080da090066cc817a08006d30025b0850c080069d8ca4b8803a94961402400a2c84000c087576300003c808a6be0f80060080312708b27880b03f7ac8001c08100150013208020065360003008597d300004080540824b9b000068801e0e7c04006446e504000c080027700e7e48068080dbaf001abc802e1000065575bb0801408001fd00756880300806bff0019a8802a319c0400100801669006414807a10f2a00012080445900652c80540800dcd03863c808a080049328658080940801ca506fa68835c080015b08002e301432100723f2e7c00060800eb1009dd0800c0801d39046eb880300348c80084b10a70003c38db48006001fc8800a2080568f00440c81540800bb9470f04815c08017d5014e5c801802661c003e0800ae5b86e08800a08003130079ec801a8ab420002a0d1a940066080041b5ac2c08006,
  0x21b0f801d2080134f0a8ad4804abd143000dc08016af002028800693dcbc0032080033b0800409012cc900040800397009120808608002b30589848004c5ec44001e0800be1234f90804408052db002698800c080015b020830803ad3a1e4002a6c72480258080095500b9b8841a080082112a73480800eae84007801c71400121081d0000c2384a800280820897000618808c0c37d000580e4b400066080011b080016f12e90500089f59cc000c081950700035c8018081f36300007c80060b9a50003c0804771001ec8800c08000e5026800802a080715f0070548022328158000c03e8500002051404002808074e100612c800608001af0800257032791000e0d2fd400a81181540004082c30900098480260851e93000250801208064db0002bc800c080264b000664807817ab6c0006062e780090080116f04c558805808007d319d778800e0802abb0022cc806008000fb08001191698750028,
  0x800a63018450812c08047dd01cc68830808009eb0917d8802406202000122ebb8c0060080017500e6d48058080058f003a44809c607fbc046208003c7065a9080180810bf50028e08074023a28005226309400149b7854006608000533b99608006081695b00044c805450365c000608000a308000ef8b33a1001e2276bc005e0b23f80024090ba0003694e78c000e08008f501ef8880c408003550ca59080320835bf300025c80a007244401506d3ddc010802355c00960813a570002108006080246b000bf4802608016db003b788040081a99f00019880740b023000186a1a20002408007db033028801e08027af0cbf74816008a945900003c816a08001f7080041b0176c903761f60ec00925e59c8007e080a2910003ac8048076d4400126bffa800280281b8000808022db00594880be0453840050815a44000a08e128002a0804f9100cef4800e,
  0x419388001422601000120800b3f01048c8054121dfc001c82b5ac00240805567000684806e0776480082036954008c9c2b6c005a21bc3800060b998cf000004803a08001b13e2f08800c080824f010c80802608076f100055c80064973d800be527b2c00140808cb1009554804008001b703095480261d2f180016081878d001674801a087e76f000058805e0c2604001a080038f005d5883e4080006b080015d089ba10414938fa8000a081ade30000cc801e01a3b8002a69003c00260800683039538802e18f38400302c162400620800dab00c6e88064080008304434080720d61f4000e3457c0002a0800de704441c8052080003d2b38188008046c58001c630000000608008cb03e8bc804a08005fb1006608004080ec51005c28809e08002810800883006b6d00580e9eec001a08547210001a880040800e9503f870803c6075a8008c62a8200028,
  0x518f402064f701801da20ce6c00b80800047080018d035965000608002571435c880b408000250c660080a4026678000c04a06000661d2bc400286eab4c000c0802cad001ee4807807f3a40042080007f08000df021229000808007eb792c58803c813610005a0801835000a94827a08009770135a8802621a6c4007613dbb0005a08000e508002bd011ab5005a0ecc5800322e5a3c006408001cf0ebe848066080012526a5708170080346d0367f080a6082a2c500015c8036080050b005cb8801e0800eed00fb4c804a67e15800460809a250029c4802408020ef0abec4807e0804f670067c8800808671db00015880420813c0d00032c80420802b69003c2081021288b401de08155150001e081b20802969078bec805e08001df3d4700804208004cf04ab44809207ff58000a08c17e900003c801e08005a700f618808c9a6eb002260a484400de1864f8002608003b90083a480a0080664700030c8192,
  0x2d0b4005401f8840068088092300009480160849ff10000788012080771d00020480cc21f98400060800a5700d080802008035170008c0800c3a259800700c430800249f420000a4081c2a30014d8802e0801a89191f0480cc08005c926abdc806e0a08b804ec0802e7f03fe5082c402844800420800bcf014f848028080037300bf4c809c06b64c004408007ed007754801c08000e38cce2c80260800dd3022d508022080587b000f84802a01c06800900814f57000228805c080001708000bf122f01006497cf9800080800c8902a80880340808d410003c080507d5fa00070065dc0000c080800b0005e8803608000616cae3c801e080006d080065b0280810006080118305e74c8042080074593a350809ea7adcc00460800823190098805a49b9e4004a080006b08000a308902100240a18580082082c74000c080108737e45c810209853800240954ad5000030804e080398b00b394801a0800f430027e0805e,
  0x26934001810c7340012080003d4850d080840314b8003c0801b7f0c7cb0800608036d10011f480c24ec380010c075dc8004a04745c00c408011270d89b480cc03c8f4002c083775700007c81ce0800b5d64924080280800b9b11f850800e059fb4001201c8b0001c080107321e5f8806e08220030000dc821658fc70000a13d70c003c089fcad0000cc800806d1a400460a48c80012080013700d50c8036080026b080038b022549003c6c5040002624f1540006097f58003c564b30001e0823029000c0480160803cc70263b8806c080036d0d44f080fc0800c610147a880c2962be403ba08002e30089c0828214e1b401ec0800e87001ab480100c83c4001a080b2bd0041908018036b200064080067f080d48800e0802e57070f34803408023bf04ac348018082becd000264807a1f4c30000a037cbc000c0aa13c00480802ec300126c8024,
  0xaac868003c13e27000380802cff008680800c08011a100cc88800408013c3004f20801a08008db8803c4800a0800eb700bfb8807808032f30048a8806e0939db100001482460804091021ec082c40813f80028100006d3154988018080018d4a4eb880d80809085000618804a1d1ebc01f808001a5035e3c8034080c3070006cc802a036e5800e61fc2bc00d885c4a4004608d3c0003602ed94000209261db000010805e08000f10e4edc801e0a22580036570bf4002608038c501a360830c01fb5800168548bc0012038928002c051da00028133290003808000e90267a0801608013f303639c8048c79e84005a081cf000180800bb724fd808018080b501000750803c08012b9002ad880ec544d0000340805dc100052882240800f0b001af08006080074b6509d4801c09f5b1500000c8006080001d107400800608010b100228c806008004bd0060cc80540293dc0054,
  0x80079f002ac0801e172af4001a0b1cb0000c09223f3000038801e042ecc00101d6dcc00180a2e4c00140f47b400300844ebb0002e48040080013904656c8038080364f003e6c83544940b4021a7ec5e8028a0801d7d0682cc804008064030005c48018047814001808592f700009c807a15eed00058080157d10ca4081380800d2d01c5308014042968000481486000181613100002080b86700016c806c080a1c300073c80063e1aa8005e02fa54000c080d3a50003e4804a03712000481cb790003a080153703be14805a05ccb800e01d700800781fa84801f209a7a400d69e749800182eb5e800aa085fae30001dc8348081939700200c815081b57c007e08003290481e881c6082dba70005348024561d140012080421f01a70080680800fd919f9f08042081b01f000e6c8004b3526c0012080001d323e80800c,
  0x8001cf007a7c803e0824e090003b08022080432500726c80c80809743008d6481da0801091016b3880f60213bc00100869cf1000054803607aaf0003208652f300005c8042081041b002188803a08000ad22ef548042080041b11211080ae080c1730095ac800c087b44500002480c6412d70016a0801fbb00cf14802808281b70000e4801a08000ef02a968805e0802285002dfc8026134510000a0800a8b06fb6480a201b13800d81c6998005c080ce650059f0800a08003590236c48156080ff070017d084a0080189d011ff080220801f0f17e0d48008080094f00382c8018080060701ada4802e0638d0002001c2100016080215b04172480440801b9d0013f4801e08002b32019a08030c4e280000a08008ad02f5448044080101f1b818c82940dbf7c00360800e211238f0801c08000351dbed88098d77338009608001e7072dac808208010a5022f68801e0802665001ac4800853e724001219ee78003408000fb59d8a08090,
  0x27b0200016ba504c00aa074ba0010808f8c99000010855e0567f4005808022b700af14801208000ef217800802a080dca90001a48048080089b0233f48048138a5c0018088ee4000208002a50053488048036688004e08005b30316b4807019899c013209f2509000018802a08028ed01cee480800f3cc4002e984e5800560806929001a5481020b0fc2f0000088078080010d030b98800609a9b400040801da50230c4805008022e50771c480821613a0005a1bdfec0020306614001608001f7087e408006080b3cb00035480780b1d74000208007510148c08028b874f00030080972b000330811a5feca4017c08001cf08006bb00a7e5020a2d64d0022202ef24001e080f7f1004370802a08007b5002684807013d91c0006080125f0027f080328652340022080076d0082088066080004001a0801e25007dc8806608042f1000a9480ca08013d50031f8804e,
  0x800481c51e84801004dbd4000c0808c1d002fdc804e080078d047478800c08000c705a930806e308d44001c0800cb50260ac80a40803ae100cdc4809608202a5000688812c08044a1007630809a0805d4f000534805401f05c004e08000b305dc788020aead380096081c23b001514804c0846bc50000e48002081d5e5000af0804608085d500120c8066080321d053058808a08007cf00738c809e10f7d800be080e257001c8c802a08004a92414b88152022afc002a0800c890041008004154f3800300abeb80228080092f002688836c08172810000f080d40b9368000a2ca234001208000ad08000df0a61d100265fd8840054082bebf0007cc802e080511700054080020806e930039bc806c06f04c00360f8978001c08026f50092408014030908006c085541b00004080900318e00082208d7c003c0355ec0020080722f00760480884b6dec00320800fad002b7081ea08001af08007d300adad003e,
  0x824c830008e8806809edf8004c08001af080075700ea61002002d3a0001208009894d97ac801c0bc01c005c0800a8b001d24801e080006b080009508edf10030080010d02f2f0808208006d304128c8236080017f080025900ac410114c72c9801f8080023908e438822e0a772c003008000e3080055d036a25006408062db00099c801e080033724a068801408000df036ec0805808003a90803d0801e391554013208781510000908008106ea000460800ab5099eac80120800043672e1080680720a0001212af54001e1eec0000120800e21002d8c805e024a200030081bfb9001740804208013df00135c803e08011634d40408046115e5401762209280118087d9ef0000d8808003cf38029408065a5007c70804c04e6a8005608037f706668c803a08000ad08001af041ef900780800cbb1d176880a2080045d376b9c80ae080254f0409f8802c08201fd000130808408030d1001328801808014cb000d5881360800185039eac81c40bac5c0234,
  0x80009d06d57c805e2b50d800200945e8008a08010255623dc805e0801c5500745880aa0800b930f5c0c81860807b77003f08802e08006a30d407c803c081cce500008480b60800097020008803a081aa37000414807a080038b0041f08016080557900107480080253b4005e08060530059e8811c22c880011e02c1e4022a42cb90005208002cf1c5714801e31ba50022e0a8035500000c80861392980048649cd8004c09678001520225bc00060800373154150802e080283108e7c48080080b4f7000344800601bf28000a0a06740032083d82b0004d0801c2e22880080c92b8800ac080753b003d20812208163610003dc800c0d65ac00900854afd0000348052080003b041640801208027ef02051484d4080268300075c801808079f7001104804a42eb10010275a63400040823cf50003e4815e02caf8002408033ad000460817e04125c002a0349b00024,
  0x809b9f0065b48016082f1b50008e880780800b89007e18804852d778001a02b33c008ec04e78005c0801567172660807e08002b301b1048018080060d006314801e0800293022598805808004090053e8804e08000e906ab54802c647bf400f004e24401fe0b3636b00000882ec082179f0001e0806e0d0a0c00040800a6700599480120815a4b000e588050290cf8000c0808ef70041608076080630d00944480307555bc000e08001bb00afd88094080038f006990800c0800eef21ba18804e3356dc004803c41400320812bbd00047880d8080757700156882260809a750013748018091dcfb000024803003603c0026080ab19003250803a080c719000144807e08057230019e08434080041b442208c00c2308a0002e4a7a1400c0080481d00198c800c080bc8f00561c803e6f2ef0001c0803437000a9880560809a1b00023c800a08096a700f378800c080195b0187e08002080020b451fac800c086599f0001ac81e0,
  0x9209cd000010802808778390000c0800c080132d003138801e08f8b6d00003c803639ab0000ec080bd67000a78802808000fb080037100f349001208004270145d480066bc7a800ae080011b00f9548024068afc002608002e3209ca880660992d4013c1800007b165ac80020800e75504a9080a608002f900660c805408a633f000054808a270fd8007208054df0193ec8054080153d02fcdc806805e58c000608214cd000400806614800c0162ac1c900006081810100058c8186959cc80234080167500c470809c5d7ac8023208018eb009e64800803954400401087bc0008082941100016c801c0810585000b7c803cb1f6fc003608005bf00376880543b44b0001a3ac31c004c77192401940de28400b80800329048ccc802a235fc8005a0807cf700acbc80c606cbb800680246c800a60f99b4000c080100f01e03c800e0800989027f288046079c2c0284,
  0xd009c0007c05a4f8001a08143690005a4800a08097a5003d808032080a0d900119c803c08099af0038d4802a1b0e9000780fcb2000400395a000ec08251dd00101880ca0800611002c1c803c08004b1092db482420dfd68005a081837700125c809001ca2c00280804e2b001a3480d20801271375d50804a0800241052c7c801608f07000900803bf50028b080ec03315800f4049dd0010a08004cf041924809408005db008844815e080011908001a3047ff9001e080022d01cf6c805208005e7059718800c0800599787b60801208003c701c6748020080970d001094801e2a2c800060080470f0344c0805408002a100e63883c60801a9300103482d003e8f4002208538390002e88048080169701b768801a34795c00040808ce300141c805a080010f080030507261900a8033be8000808000830468e8802a1098ec002e3e344800540a1970005a0800a756b639480080825fbb0001cc8016079c800038,
  0x145d30004086bbf000300807c69016710806608011e704d2bc81100857b5f00007484140800dbd0146b48028089a0b70000e480f2090b005000028813809f016900000880128aaffc0004080c635000a2c8026089960003008010911f540080ee08000a71a13cc8024080a71500032480060803e87026d9080180808eb100042080140e53b8009a080094d733c2c801e0800f47004428801a08007f70031e4803606408800f008835800163c44340012080c8db003c18800c0800167057c608072080041923acfc8062081e3d70000f880ee0803fd3000a1482460818b9900033082f4117fa800420aa28c003208015110484c080d00800dc90025e0802a035a3c00540ea174002a0800a1f004bf0812008001330749d0802a148c8c011c0f6614009c0af1cc0046080189d1a43c080080800c950017f0801608604c000e0801aff0075e88006080015d0641a4802a080dcdf001948801208012292542348012,
  0x80cd9300019881e85b1cd80414080a3db008240805a1ffebc0042080da09000b688022080064900624c806008009a3003804804e22024800180507d8004e080010d080016f033c85003e0800e7101622080e808011a7025d10803c0802e9d040008801e08009fd01305c804203e41800f00897dc30000788044833b90008e0800095061a1c80024993d0005212cb340024080161900567c8066080df5b0015d8805c080092f0044e0800401c2d8000e0e0674014801f3ec006e023ff00036b9635c001803efcc00b8035cac026c0a995403b40a74f400460812c25003e5880c06419b8000802b95800180801a051889d880102d17e8004822504800a87eca9800b4031470002ace2c2c003c97c29c001427a244001008000434f1f7c801a10c618007e175f8401360806faf000d2080e60476440012,
  0x12523c008208036d103def0809e19f88c002208008c30036f0805c3a113800dc10b9600096386b7400a80c522c005c7ab21c009c0803d030083a4800a080496d025da0803205599c002247a28800261aaea4004808004690532fc807e080031d01c2a080360873b37000044804c08021fb0062ac81040812c6b00035c823208001f3058ad081e808346910000a081e4266e38006201ed3c002a085084b00004080220956c40032080006b02315880283f04c800b4080017f063c608020080025f7950e0802208000c1120b7c806e080033d40c100804008002f90d12808182080079d011e4c803004f244000a1a95f8009c0800115016950800e091bc7900003480240806d3900784c804608005e70c0d208042080013d320bec803c08011fb0a97c481820801e4f048ee0800c0801ac9140318801e8d7d8c0028080ea19000174800801a7ac000a0806d2b004128800c080005303180081a4,
  0x8005e7003c50823e080042500465c8024440cdc000c4bd224003c085cbd3000054809e02e040004e080260f00943c805a0800f7f003d3080b80800065080017b02be01001408027b900f328801691f65c000eb8cab000400800fad022890805a080254f00686480200800b2900159480822cf5f8008c0801319000e0082880379d0002401ea58002e02843400c6024fc0007808004090a4610800c10dd48000e0813e8f0003dc81ea0800a9f0022f880e008033790019d881d84e07380026080084102bfcc804816334c000a0800c0b029cb8803056f1780066080017f64e59480bc11d8bc01cc30606c01be0694f0002e03d974001a080094f0053208052080051770368c802001dd14002e0c17a000f2088770100005c80940815ae100030c8008023f9c0052be1d60002c0800e7d010f58801e080402101aca481de0ef4f000b408007db30cfa881ca,
  0x1b32bc000a0800065039d50808c0776c8010c0800829027ea0806605634c002602481800242756c0001209411b500001c800c0884fbb000044800608201970001b8801684771c00240800e9b00296480420801a11009f008024083faff000078803c08007c9156e40805089eae001900802c69013380804e0803565076d94803806b02c004e02d0e800ac080014b080015100fa810180080038b2a078083180856ec70002d0802c0816e0700071880223075fc00aa16f36000240800377015268803c772460012602d404000c09954a5000014804e0264e0002a08010690011e4801849c63400220802a25095b68804808000f108006ad0193990054080c385004c2080500800029064c00801c0930d8001e0b7c240048020424005408000e97b7944803e080089f0073788202137364004a08007db026bc08054a0f19800883ab738003608003fd01992c815e0b56600288,
  0x52a0b8006008001df237dc88030035b9800660809aff000564802a0802d89035028801208004491362e4800217a82000282601900042137ed4009003d8b402a008001f3233bd4806e0807f190042b0808a024844008424277c006a03516000501adec0001c708c180018113e68000808018850011f8818401ee40002408000c555bee8806e3a81340076259230011a0801307036b7c80bc0cbddc007ecd6a08002a14c224000c936a0400880801051001ca4807a98f2880052080b7c10047dc8014080496300745c8052030738003008007c302aa68803c080013d00d5f0c0020915429000034802e05b1d0000e0800139080075100db5d00783f24dc00060ed96800840ddab0001c0800061080015103b53900d4082d95500031087a808043cf013860803e1729dc000a49a5b0003607dbbc000c01d8bc0014,
  0x87484b000020800a08083b1002b44800c13812c001a08002876f4f0081f808050e30201d082920912fd5000024804e08002e304f0b0802a087234002a08015d7014c288030414918004486b3c000483d0990000c322c58001008023dd07fb48801208002e7051ccc801a080188f007f60804e0800b4782144480488cddb4006c2158b40174080060708773c81f251f230001009dbf0001a08021f1001c4c8030080abfb007d5c80780cd2453000004803c1b983c003408062e9021834801e0801ac91c26f080260801fa503be9c804601d238002019aa9800820801ab104a0648096080041b253ea8806204934c00a80800f2942f914817a07a9c0011a08006a100cb8480e4080377500b354807e080748d0005d8802e0bad74002a8ade48003e2801d4002e080004908000b51944c1006c0801f1b057588801807c2d800301589e8006c0800029080006b30ba010036919b9c0066,
  0xb8378001614bfa4000e08407a5000040802e080075185bdbc80320801e8900140080940954d27000018800c080038f88a7c0801e73a244002608006470631b8800a72c4bc003c0801d5d017904803c291c540176080015b54b4088028080460903583880e4275d30027e07ed8400660803121017098801c080007f8c7bd0803e080101f0506a4800c080057700be1c800c13e22c001008000e30337d48032810100001e089289d00008c801e0802bfd00be788016188ebc0228a30cec02a832fa34003003e12c002a81b428002408002813d6e40801e137cfc005aaacad0001e037a8c016c72506400300801f4b11928c803008173ff00119480860605f000a008003fd032fd0812208001df00cf7cc196080020900ec4080442b7218004008012df000f4880ced04a1400340283d4005a02f58000443ee5980088080a7e30087488044,
  0x26d1f0002a02d64400820800259080025f008449002401fb30000208002a10d6b448060080078b00308c80a20f6a18001e09c89c00280802fa5002814802c06e4ac002808044c90338f48026081c9330017d88082080655f0058bc80c002b74c054046403400900809ab7009594803299e740004608010f100180c801a42f28000100801c2b00f7e080380809221000550803c023758001219abdc00429cc59000540803635005c7880341863c0000c28a748001402ca80001e0812be3000b14804e021778007603b4540098080154101a2848018cf64dc003a862b78008c0812b11000d90802a03610c010c080015b25d7fc81fabef6f000240800d03023e28809c080019157d0f080963723dc0082080cbc3001a40817621b35c0114080102158523c82a60f8f6000ae0801c730077a4800a0800edb090210802a0800133025974804a,
  0xbbc39300000481e60802d61003128801001fbd802b83b3aa80224114c80002e6eee6c008c9d026401200964ce700001c813608003f50067e0802013ae60000a0835aaf0001ec8024080080f0035ac8050080300100247c803c08027770025948048080059308ce04803085e2ec009608004d50160308022085ca400780802f270247bc806c080201d140afc8078080202d003b0480e608031990009288016219624004e2880000008080022d01b170802a080d11700056c804208064010045b8829e0821b5d00044481620803191028c98842002d9480042080264b013a348026081d3b90005d880240800dc916dbc0802e080c325005cdc80300800eed012e7c806208003adc1cb40802a082c327000094800c0804bd900af9c803a0800f7f1d68e0802608014590015a480185256f4005408005bf0141d480064f23d0002208090b90030cc80065b1460002c080032b01203880420800503adb78c8042455d800048,
  0x8003fd0113a080200800e5700d360802a0d892c018a080832100079880b07a91b801a203363c02b4080570700425c80a608001a301d6a0801208723bf00009c81bc418dac008a080010d34d55080680441a0002e180000b8eea2c800e08265c70000f880240811069001ae0801602e0ec006e56b43800e40818ffd000230809a0916bc000e0223c0000c061058002a08502630000bc80107f8c0c004a0803979015260802406e228010e0c428af000004825c0800b3f00230480ec084d6fb000034800a0802501036648807ea6d88c00380809fe500805c82620589080276cdbc84008408018f501b5c4805c2e4f84003cbefc640006080047f080061f006339000a080281f0022ec8008412694002e082342b0012a8801e080090701d9c4801a0c1c28005811c868007401ca30002208007ebb9cb8c8006080085100ac20802c102208005a0804ded02d37c8018,
  0x800107098c88801401fcc0000408024bb001788800e07a9e402c279348801460800067080008302a56d003c0808cf30036ec80764b0df8010a05cb4c041e080c277001128800ecdb88c002a081a1230005a8808a05410c003a2284e0005a0800db700918c8020080099b09528480344e891c01041cdd14000408001670101648032080068511da30801008005a7022c508006094b24000c0800cf10d656c802057c7340010080022301683c804408140f30011d480fa02c1900038083252b000080803c080175d001a38809008013af003ff88034046c80025abfc774001c08170db00012c812e752c3801de08303070000b48048080034700969c80ba0802e1f043278825804f9f800181c9ae800203c7478006c080008b62b180807e725944015604dd28003416ba500002081adef00011c803a080042509c498801a080f521000df48016084d087000078803c,
  0x80a2c5000b4880220806521000c3c802a08002932cbd708032c8e72c0154080179b004e0c82d216ed40043e46304c000c69f3d40012072e18002e080004908002872ec9ed005a18982800420801bd700e844805a0802033047f4080020800f0d0055c4805801dcf4000e0845a4300017080640804d0f009408804440922000be080003b080006d1386cd003e2f6c98003c080008b07dcf0800a02454c00305bf62c007a08005e72d45e881b4080002905b0e08036c5019c005a0800061089ac08018082a84d000150800c080015d00d728802c75d06000d807d4b000943657d8003c082cd110000908572c230a4002e080122b02d51080200570d0002808000a302d000800202fcd400660825a83000530801808016f7001100806a08000c5272fc4804a080958900077880100807f87005658805008025f7085a7880427d9eac00283131340032080098f0a8520803408005dbac8cd880a8,
  0x81ebc9000408801e080277f0008dc8042bb5d9800265d95a400a6080181d02a81082820800f6b03285c81ee08f0ff7000010805a080187700169c80640800107139ca480260800295018098800a1b92c400200815e0b001c24802e080016f0b8c68802004e178008a0800191080020b028425002a07e7f0001c02cbc800200801e010015c8802808015f702e1b8807828e828000c080009708001d3088ec100060cb0ac00500803cc70004248030080010f00e6d483900800e35006f2c84ae080025f0240d8802a08044ab00d05c80364f8f1800240800ffd026610802a5a2f4c00140800c311d882c8078080d2bf006bcc8028080430f00627c806e03a49800be02679c00262976b0000a056f7c0018081013b000bc48038080009508001a50711c5401c0808be1000774800208093a7005320808a08004c70a70fc8028a95bac0002029c980040082fb4f000978809e09f74c00580ccf9c00a8054ad4001a,
  0x812211000f6480460804bd900070880780ae858001408000c10263e0801608000530c23ac80060800425003a088038080415900063880360800515004e948028080017b080017f05d9b5004209246c70000188006266754012c69ea24002a1e468000ba099fe4000208000ef7d5348803603ef3c0022080346302e2d880b00fa6d80006080944f000ab4806608166850008e080100833acd00030082f40800cf107ef48801408033a30838908148080038f08003e50058e1005a080011902ea4c806608005d5005ee0809e08012df130334810e082eee90008f88114083744d000160804c08bc38007e0800c7701064481e808009ad0135a4802e7885e00006080020903b1b480a204e4b000420801e2b001ddc803e07ad50002a0809b17000374802e095d60000206f8ec001edc2b20003a1dafcc004a026498006c0800eef115580839a084863b000054806c03663c00260884f800600800cc7007cb88040,
  0x191df800d00730f802f0154238007c080004908000970b370101f4037f5800fc0803e000220804f7b00093c800608002bd020df080020c5084006c0818bdd000974803a02f280006022c5c0007401e6b800c608aac4005421f9ac002a08002a1080038f012851002408005ad048788801e02312c003a082cce70001f8802c59c00000880800727007470802008027530018b080400c3450009c080064d10de98803c038b8000d40800277080064100c839029a08007c90073c48016086cb8005408039fb018ff0807808595cf0002a082ba0812af90005d4804c4710b4009c0830037000114803808012fd03729480582de27400060a44300060080017f063ab0808007dd50000408004eb004ed88012081f90700137480325acda0006c04d49800040a284000082ead1000280800985003de0811c08029870006c8840e080050901002480c60802441006400801e,
  0x800dd30135d8802c08037df0019d0809004b0d0001e038ac4005232d1b000bc0800125080049d01e65900040801003001b9080020223ac00be05601000ea08004a301e84c803208007d3003c98810008009430047e882ac08043eb000840801a44aecc006405961c00441d2f4c0034080e2ff0002dc80260800ab5004c2880780817b93000ea8807e083a9af0001dc80c05dbf7400040803653055f2c801208000a708004b1043bf10032700fac0244202bfc004e080006702eba881ec0553b0007e0417b4003e132ab800185fd7d80136033c54005aaac478014408530450000c0831242369c001e01fb60001a0801499000c948012c7b3880054230a20006008e2c5b0000208016080187100099c8068080f01f000454801c08006cd80295c80320807f150028a880060826cbd00019c800c0800edb0605a4800c081a5eb0000ec801c1cde8c0002080314b027050800c,
  0x9a0f4002e08007790564008050105860000a477cb400621b84280090088d68000c16a470001e01ce14001c08021b5013cd4806e0d5800003a080136715221480ea0802f4502a4c8848c08002c5080035f01c0e101da52a9dc002a8a4fc802700229f8000ec3e624003c0c54e25000004806608fa44b0000388042031f24003008036b900d5c4800c044f0c001808009fd1afbac8058054ec400120aa4d8006e05f014005208257710001f880060801aa70cad1c8050071a14007208000df08000e94e9c9900c408046b102a9c081106c97600004b3c23801263cd08c01c408063b300628480c6086405b000178800408010931df370803c0800059029238801402aeb001ce0803029036ea483a008019a3004a048012080013705aa5080180858387000120801408787ff0001488042046bf400122ff5f0000411db2800084b00c80028,
  0x80079f1addd4800e0800133141dd080520800407480684800808032f300130480b40808d23010dbc80ea1e878002da97a7b4013808015f71b560480746049c40012253150004c0800eb70150d880180800fd3001de8800247f6e4000c609554001e30f050004808003012070e0807c080b11d000678810a085a61700002c816e08031450069c881f20c1c04001e0800d2d1478a880102fe728000e0806d5d0097c4806a08018d70542e880080804a8700419880160800029080015d4aace500060800e8f00bf40804e08007573f6e948048080082900ca448020081d65d001174802e081aa5b000858801e095084500000c80de0802e0d000780811c21140800040cf840003e6093340072080150b258f2082a602a7e40466080ada500037880060800dbd008d0c807e0210c00008080042504183080060d6a3c0024368044000abee0d80084080161b007140800cd4800800e416abe00002,
  0x34d6006f40fc4c8006008007510cc018802c0b97e000b80800a675d459080140803611004fe881a4080029500c8c080840818fd70018688046213e4c000e532a300040acf9b000380d73600010080004f53eb008026096ddc0070081023d00360c801408256bd000acc801c080208906decc802a0802e010265e080ba080303701de5c804a7955a8000a952a1c003008005cb023b1480380272bc0016080004308000a32502d903de251dcc05824d7c18005cbbf870001208273430000dc80700806d9900aa948008191324001e26d2c0002208007090f17f4800814d1cc004e776a50001808007730aaea0803c21d2c8006408000f1080044901fda1000e02dd4c00040808d0d002e8c803c0fde0c00b60806949017fc880b818f618003608008f9043dac807a5ffdf8000608005fb058e94801208121d90001488016608e5c006823a2840028,
  0x76efc025208258f1000060806c0804cf100106882940843c8b0001e080f008016e11cee40801e0800a4901773c801202b4a0003208071f500b0fc80b40ae3ec00360800509006bd8800a0805135000e64802087c58400c60805123001958800cbba27000120334240028081679300011480203899bc0006080013708001390185b1003c04f85800180234c8010c08005810dfb3086000802f27004c508002509e34002ac36628003c08007d304102080700812509001380809e080005308822c80420800a8501cb40807808000593aded0805e080018d080080500e18500ba0806241002be0807e08a8bf900002480260ae0f8000c0fa1c00010080016108002e3022921000c180b5800325fc08c002a33efb0009c08000ad1a529880900842ff700008880240912b1f00005080120857f7300003480f00d53740016080480700078081261ee2140032373fd0000a0bcab40008080044f15a7148006,
  0x8064150147788050080b1110003688078781738001e08085cd002bb480420694880078082b1990000c881b6080a0df004f84800442bf34000204e32000580806a4b00879080c02f9c10003808000e3010180802808003c7005cd08084038c88006208002a5080056500be3d000402b4040018527e440018080039700e3c4802a491b380036083cbdd00006c803608000432f66d0804e047e8c0120080ff490002048204081e0cb00060c819a02934801b6080034702101c802e08024cb00db3080140c94180016080067f027114805a02dca800680992f80022024eac008608244d50000b8801608005d10027fc80622aa76800160807d7500ae3c800e150cb0002a7923a4005a080095f00188880400227e800f808a45d900005880840800f4f0d26b0800a01e02401d40804c61008a9c80260812a4f00287880280800449621588803e2b16e400d208533f3000088806a,
  0x80055d02436080b4920ec8000e88600c001cc30f6c008c080d3b1000aac80120800301014fc8804608000174f6c4480505377e400220803121003468803c080007f82f800801a08000471fbe5480180801813003004800a023a18001e0a4a83100000c808a0805f7b004d28800808016f708798882e21bb4a4025e0602a8009608023e3008404801c08026270e798483e620a6e8000a14df840026022b080040a1c9b8000c077b80004402f1280034080146b01071080428445cc00542d627c00440efaf400d81fc70c002a73d22800160803605004ee4803008d8c7100003c801208026ad004f6880ce1cdf8c00ee0b3190024008004a300993080480801393012de080361f50b400060478380014080179b01db00801e08009490027c48048080153d020884807e08001e701bcb8803643abdc02a608003a90147808144080079f0079e88190,
  0x801d5d02fa58824c0815d730001c080340802ed3025e1880780811eab001e7880304d00b8001e01a9f400200405ec001c0cb9c4000c080001d25029c80200954f4000a08013ed397b18800cb4f27000724150ec000c36cd74009004a6ac00d2080031308005b3004a71000e06c914008837a0ac00321c490000360241cc005e080023310a268805a04c434003c022cec007808002c502082c804408007eb004894803c0aa8fc00360802d3b001ed08088080071f0c33c081b0080268300756083c06d5de00032080a87d00907c821a01bfa800cc08015c11de2908026124fac00120d91c0003c0800e09300548800c080035b028f90802a08010213b48d4803a01ea9800320823f5d000ac4800608000df1835788036080672700400c801e08010850891508028080062328110080d4958b68004c08001f730da40802c0820fb1000088803c0904a770000108088,
  0x2246a0001e080d4b1001e0c803015a2840054082ed1d00036c800e080521500d400800c0570f8000c05c3b0002a583aec0030080568f00250c804c081f6b5000b1c806e08022a30094a880240fe4a000b408006a3021608806c151e2006480833551000050812008052db001010804084f9f00012050ba4004847b62c000c03ad4c007402dfdc006c33981400340802c39000a8c8048080010124261c8002024728003c928e10004c0800d6901aec8800c080a04f0008a0800803f430001c08008290022f880060803a2b044b5c80bc08002a515d6cc801c01c23c000c108f0c000c099d70100002480540801c8d000e64807408004d504c744802808003710a7f04805008002e3143dec804c080199711f2ec80181c9ee4003c4453bc000e080723b003c7080340802ae308a228806805ad58005e0822c2d00024c806001d70c0242084cf3f0000988300,
  0x90bc4003c0ab4d400061b5df0001233225c0072535e48001266e34c002c15f32c005e03a53000667e9b04016a080095f006cb083960808af500044c82ee08006ad03bb78803408005d10e3100804208000e301d544801e085be610000c080fc9b5668002c1d9ad000100808335005cd0803608000830800097088c450036081be530000d88104080296f01e3b08004080006508000c10261190020080690b004b088010cf9b5800127330bc005a0801105002310801402ecb8000a787b6c007e0804c150048d8800e08002ef240c148084d91b9c001c17282400060788d0001a0802b5500251c809a07e70800323f89a400a80800097094b5c8076080006b1241e881fe08000c50aeaec801e0800e59009c908666080aa39000174802404899c002c08031d5005374802a08002e305c8f0803a02f604007a080031d020b4880a80a5ab8001008005a703d908806c,
  0x802cad006928805a080045508004e1003a0d0040081d8eb000204801208004eb01c7d0806ccc5088009824356800ee08028f702dfb4804808054b300734480140800db700e5b4802a08000fb084ce0814e0805b8700143480860b24c800a8080085906ba08800c368b9005aa08025310007ec80120800115238ae880b4083e1310000f0800208010e701e8cc801c0803a670053ac803c72f20400440805e270004e4800a01caa0002a08002ef00821480025bade8000c081ad310003d080040800c73004968801a08075eb00ac7c802208009c72846d080366ea4a400020800dc702114081e417b458000e0ce704001c080068302d6cc801e08092c50061f8801e0746940032080042702f648825202565400100818d73000dd4821208552000400800713017ee08090082be070000c0802a08010a30150cc804438f084000c093f69900001480165a02a0001465a9b80024087e9000041526e8002a,
  0x804bb30192188036080033b017f4c808a08001f706a6f8808a8226e4003e166e580072416ecc011403541c0370080017f0b56448176081286b0002e0801c0800dff09070880320802e9d0afe1480c404ef6c003e080008b05e88080120804e9b000b44801e080036d00b1208048080105101cf7080b42f433800c003b9c80186080295d0046f4801c086297500003c802a08009712b9d10805c0802a970021c8805e0800139080021d0690fd0006082e399000210801208001eb08003770296dd0030080082119cfbc80360808b570002a0801a25c2f40094081dea500045c80980549ac0078c20f7400762cbdb8012e024694019e0807781001ba0802e47250c00cc08002a1d540d482fc0875e9b0000348046032f880032080e76b00451c80220801693002280808a08001990a6c5c8012080031d9ed0a8803e080e203000244800a08062dd0160f8800808b8c75000068803408000d30c60c0802a96c75c000608000ad02f2e0805c,
  0x8000e50d9a54803605738800fc0802e85009a60800a08014bd0125ac80c6080c293004e00802c4c9ad8006ace7234003c56586c0002bb73f800280802abb0a183880320801aab01efdc80a808011a10095e48042052d90002208012cd00957c8054638ab4001407d24c00a019bd5c0014080090708c02480ac0801b31034bb480960802b4b00147085720815fa100256481aa152ed8000408b2627000090800618cf24000603b358004e080016711ba1c801e5bd82000ae080292100183c8008080ed9500071c802a1f20a0002e0802c170103a4803e173b5800160954ce700000c80420800e35070d588002053fd4000a9854400002080030108245c801e0801ec716d20080100808c1d0053a0803e08002810934cc814208002951387e0802a080023b0132fc8008266c1401240803ad5017694819e0ea3780002083220f0005b4804008017bf002964800808000b520a7dc802e,
  0x911a7c005a447af0007c10ea6800cc080058f009cc08072068d0c0012080df730019c8802a0a905c006c01a25c00d408030fb018bbc849c0801ecb0574bc82ba02ff0800187c95f8001008029ab0138a8800808002a101d698801e0800665200264802e08002cf02e8c08032028c3c018a712428001a080033d01b9948082040e30005a06acec00080815f2300119c808e06a0b000242d80e8002008018e5017488809c6fdaf0005e148a04001e08010690538c8811041a00800b408007cd020870809c08d8f37000028849e080ddc50008e480160800493539910800e6632b40016080028708c7a8803608005e7015c3c803c08004c1009d5c8036b96c88000cb8b5a0000c0dc9c8004e08e980d00003c804e080107905f97080b403e1a8002c02b690014224e13c002c08003c703304480a601a598001e0847dc500039c8014,
  0x8007c944da38803608a5040074021f8c001003516c00a80803fd301d694801a17a05001180a1100000208003ad1f4fb4802a6c3598000a0808f8d00e60480923f57b000220802e01000bdc80c830697400122c805800cc0800b650079a0809008016d9112cc0807c0806539003a38807a0809aff003a1c81260804393039b388004080080f0b62808032081209b0017ec806c021034027a0812dbb003c9080f002f190044a08048e5025e9c804e080008901e3c0800e0796fc000608000d34a43b8806c0800269028cc0808e080004f277b6c80080da0b4000a10c500005c0800481035cc880640812a8700078080080800d810e32d080180c7b4000b2088dc4004e08053b90237c0817608034bb027b74803c1376540024080773500390480f6bb6af80100bb72680044080074b530da0801e0290ec011a0809535001a90803008393e300071080340800d7983a9788032,
  0x8052c70082d880160800e7d007494801808675770000cc802091ad34001c080e917001b5480780809739005ae481380805ba3005b2c801e081c4930019c880320800c91056fcc80340801db3001b24807808001b70b184c801e4494600050b1f7c000100804e5f02916080b0080535d00b9c080fa043cbc002c7245440028080025900fc24801e01d5c8010a087fd93000074803a080001d08000493eeda1003005a780009802c77002b00800449092c7081ac08026c9002728805e08002cf00ca14804e08005990452408014073d48001c1703a00042081e2a10007a480265b56b0007808023e30027208084265628002808000e30183d8817a0800d8b04a814801a03d060001e080c9110052cc808408dbe5d000014816808000d3080011b04685d001e023410007c03c8580018019d580038c37e5802c20be1f4021008060ad019a7c804a8aed80007635d9b4019a0812619000460801c,
  0x296338007c0ed960005665146c012c2b1974006a087a5ed000078800208002810394e480420808dd90003408022080169f28308c803c020e44002a08052450012f0803606a6740036561228001281feac008a84cd2000240804c33001188803008a5f0b0000d88042063e4c0054180000b22076480e60801807047a8081180811e73002e5081160801d75023474808e0484c8048e045064003402a15c000808012df0033bc802a083bb9d000460808e08028ed003b94800c08024df0010bc8042082ec85000078800203a41400601908f40048bfe7bc005a0d02a0000a15b184001208115550001088024082df97000060800608451c004e0835d7f0002b880d80805c4700076881760811d25001ef482520808df70004a880fc841d00045c0953f800460817fd100210c800c08018b903ee5c801213a880005002576000041402980008,
  0x5d64400040800b51007c5c803c20c07c001405cf540070080056500ba84808008792d700002c80fa08056f3000ae08006d338cc000208013d53a2910800c0af48f3000008803c02050000060801b4f0f445480400800be911292c80201eeb9c00ee0821889000a088030080014b039558805c2e94c00064033b2800020801d71002f24808808008830549fc800e7a12380490080162500178880440b4320002a0800b470680cc80480806cfd00daec80280458ac008c080ac93006104802208c18190000308018520e60006e08446a50000c48076080cdfd0084a880200800ad95ee6f8c03408003350157b080442060c8001c20d4b000363caf2c00260800161ba8398811a0803b81026e04800a080020b0768f08012239514003c080184d00960c802a080098500d8c0801e21f9cc002416efcc0072080b855000138815e080a3fd00745c807e01a4a0046201eb8c00a2,
  0xa6ee4000c02ab34001808054550045e48042046b1800a84dc7a8048208009c70024ec800a1ac6d00002a198940060080be5d0063c4805a080044902960881121892ac002408007db00657c822a08003b3004be8804672bcc4007208a971100001880022a874400780324ec0022080c22f0049b080060b7444009002de04005a080163911dab0806288b3440012170db800f40312c000a408160570000f8816e0802773001a248114068eac0198080aa8d00194c8010080060d00b1848030be4f7c011608069970005c8808e080440b001e548014070da40076080015b4a7108800e0254bc000a083358000e08001616873ac802e0984c0002622d53c0010080c09b004aac80ba186c60008a081ea1f0003cc80d81521b400c002ec5c025201ee58033e66736400821998d801220de5fc00cc,
  0x800175679ca4801a08112690019a08046082d79300012c803c0802e2d04e2dc808004f5a40010084151500045c801a0800cfb013768800c08006df0033708028135ea0004208b26db000024801e08016a903e520803808030230016f08072080a58b0007c48010087c249000024801a0b8a38003c08001750226008094080074b9a33f88024b32650001808006070dc7a0803608004fdd1030480300b13b4002a01b5400026080f4bd0057bc823a0844df5000280801c08406bd0004f886aa080042d00592c800453ba1c001811f76c00027a931800b82693e8000e080035b02a9bc803005a49c005e08442a3000090800e1e3e14000409c8ac006c080005308001070af795005c6f1154001004eeac00060d4af0007808024670327c08024080002f08af4880081299880054080ab0d0016c08006292dd4002a082016d00032080180803e2f01bf70802409dbe80040080189d0f23888072,
  0x80008308000a304b56d002e6706380044039a600064080101f02a01880060808eeb010b248074080055183b8dc8022080078b0130e08006101544005c03bd140066080353b000b50804c08004c1033b58805c0361c00024546f8800b4020110002808001a501014080c2080a1c5000ee4802a0925d800040c2220003608002dd005994853008011ab0fe344807c0800f252fa8f4816e0800071080ac080c2085746100014c80180ccf8c00180800c9d00179c800c0604c400364444e800820573cc002a04c680002c080b82d000da88010080033b045df8803e36bcd4000608057a903208080c00c94000034061908001e080049d0a98cc8038290b0c002208453d10000d880080801c990c30288046080002f1f917c800214fa8800060801b410e1bec804608003c70bd390808c05a63800900804e3500044880820807051000d74839808011272668cc8562080060d0d8cc08036,
  0x8237f700068c8060122ccc001e79ba88001e03cfc4005401c39400e44fc1e4005e0802441004f2080140811129001da8806a080028d01f1948032080008ba067c0803602c12c0064080a4f3001a9482940ab7ec001e080697101b2e8801a080022d4dd3d4802a080e8750002608048060fb0010245ebe4003a0802eb700061880140803bf501ef50800a080156b2006348026080574d0081708096080f35f000404827a08009f508fc10825e082225f00024c8002080031300c490802a27053c005845a0ec00442d32ec002a79aef0007208aa7c70000a4804008000f18b7a3c8002080057700db38801608001f3561f2480321e2db800300c08c8009008001b7019be8803a29ce8c00ba01c59000180801d87008c40801e0803865001d04802402748c010808002bd69e1e4801eb45310020a080d2fb00267c803c3d64640008080059906f48485ac021704003c,
  0x297a8036e60d6640084080e6b70001e480ca1984e0006208040eb011eb4802e4e4b00010e08001a300e994821e080036d4eac28810c22e8700126032f4c007808015c101554c8032080844100301080060800841007dbc8022419220001a07abcc000a378e880002023dac00760653e800140800c5f0046c0803608411b9000094804e080988700174880dc080746b0034808194070978008a130b7c006c3afffc02c4a056940022657f600060080486b0061e080a40800eed4f7e8880d00800fa1021b88822808b8ce700001880c008001af0101e8801e09597c00a40aefbc002808044bd0003cc807e08ba32b000048801299423c00380d454c001e32298800480800089026728809a0800a6300903c81dc080052912dbbc800c08010a5000e2c801e0f693801962acb4c010801f92c01500801945000c84801a0249980012,
  0x34c58400720809463003cc08410cad7a0001008011d1005700800e042044004211f2a000d804015001124244640012080a5d90007c88002047c3c00422649e00012080020b0bd124802438d5d400060e1b18001601ad8400664f6d1000a80d31a0001e081e7b500009c811608021950f9308800a13f68c0048080075501df0480420805df1000630802a080215b0039e481620800059058c08826c0801d75002ce0807c09cfa8005c08003a9016fd08012064214000c9f85e4000c08000a731e68c810c080003d07cfec83320821b9b00026080ca5510f4000c15e45400140b1d24002a0801d390029488028b6b4e800180800e8f0375a8800e02866400060800971317050800c0800b6f011288807208002f901727c807e08038a700f9888028080023919507880540485a00056094e18d000014801c2b737c0048084f33300003c802a,
  0x80ac15000284824c08000a3022484818a0801d890020a0802c084853b0001288028103d88007a100003d2bdf548036080092b00c2c8802e080353b04dd3c806e08001151e6d60801c0b908800c20801c1901c84c804801bee4007608004550673388006080334700f0cc81d006623c007e0785c00022080083f01125c805a6d7028004e564bf4005a080159b005c588174ca917001dc02f0c8004896e9980022080b839000174807808171f500033c82480664ac00be080139101bb88801e08023ef0052a4803e080049308007730034d1001e08000c515a8ec80fa0203a000180804e95013ef0803813f600005437e66800603a72a8000c080730d001d8081540801d53003a68800c0ce3400092021c8c00ea08013eb002a3881440802a7301154080181258d0001017cdf0002a080000d9f360c80480802063000b64804e645a50006808100fd003820805e095920900000c8060,
  0x8fd1ff0000408048c61330001208001cf04681c807c080003b08000a71185cd02ae08001af08c038800a0e10e40020276a64001e08001bb100b58801e080e1c00841741540078086f0c013606784801b602001c02240800a974428948046080150b01c068800c080038b4f94d0800e204664001c089cf4005c0804d83006c7c8006163618003a1b1e0c000220b1600036080f23b00029c8022080058114d030802a0800c911a5a04806e0800f47001040804e759bcc022608166690000a8814608008bd23f284808a081be11000958800c08004d500896080100805789002d00804a080157f001ec4804c1f84d401020800551261750801808000b35e19a08002080095f048214805808d7ec01b0be868400d8080227300e8bc80801947c400040ef5bc00020867e77000110805a08d5b4000608064670228d080b2100f8c006e0fe0f0007e080144d01566480e4,
  0x18ae140240172f3c003608000fb1c2ff881200b8928020a0805bc90030648022474420001e080398b0016748042035fa0001a098004100001480300d328c00340803acd00882c803e0860ac300017880708948b8006eccb7ec00540d2f04001608000ef091488802a023cdc001208000bf0230a080a4080078b0037e880220800fef001c2c800c080d015000a8c80660800727c1a850816a039bbc000a094998001414602000a00e5e60004a08118270002b4821656cce00088081fae9000150804a9de4fc00460803b1b0097b0800cb63cb8001e0803127002a0c8014c7f804003c02bb04004c08019cf035e4484501d47bc001a0870f31000050801e4c8bb400ca080092f01254080200800a63001880803a080034703879c8038080028d009ea480780816d530000f480e208009f5003858810e06483c00120823657000c48805c080179f0310708018,
  0x80003508001d30458e5001e08018070074188028081092b0016f8806c08002c5052e008018020a900024080b17f0005e880140806ff700112080166f3c5400900800239589cd480441c568c0012025b98001208173710001e48072c3b8a0005a080224b0d277c80700c8a2400da08006d30059c882082c38f8004408027730d6d808016080015d46c89c8422080095f0043d0801c24acf8000e7d3474006c04b71c030c84880c007c038f1c000603301800129b48ac001408003fb018f44802408014e3004264801cd7ca24000c8c750400722f4000000608082850010d480144fe9ec005a0800a8b0fcae880100543a8004408009250047b0802415fc580094250b00001a0800c830029b480c40a248c00ea080312d02bb9080d8080017b038940800e080306700fe3c803c0504140070080079d01ded4805a5d775802240802ce90012b080f6,
  0xc93400010080112d00276080023eb1d4004608000e31089f080200809ac30001d0800602a5e4004821cddc00468c6b6800aa2fda2401c208004c1005b108370b219d00060080009508000d35d6b110038080b8cd0001c080547158f800340831a590000f08054085d62f0000d88050029768002e1f24bc005a08003d74e7de8802a0249840026c7e4a8003c0b914002aa236a2400b008013190027948052080067f41abb880500801349041258802a08001cd01c01c803a02b980001805ab1000140800c5f0026c880281014d8002408003770249f080fc0801ac90025c880140802fcf0007f0803c0e786800a208aa1eb00001c8042080010f0cc79081a801faa00198080018d045ff083c2945554014e0824ddf000ab0804808001eb4b3c00802c17e9480036080dd15000644806a0fd668007ebd054c0062080028103c65880180802c2f004aa8808a,
  0x8000b511aa80800e0bb3240178080062f0cee8c80c008005d11ba374800c0661ec003208016e1081398855811df98006006fc0800541828a000300800fbb395300830c02b228002801d178000c038e80002008013ed009f40801c080001708002e7633ac9001a0800de709c50c801608a1453000078800c5294d00026080049301651c8004080159b000a5c8036084d3530000308018037c20002402e5a8000c080158f02d3c0804e080047f01f86c80b64182c8001c04f8000048260430011c056ff802d0080429d001c58802e080036d0e667c819807787400aa02d098014202dbf4028e080015119b828800e025a8c003462ceec00501b7cf400be08002c5066be8801821b4a8000808009f50029d8802408000530b99f0806a080016f0800241025e250078084b707000054801e056070003889288000fa080000d22e53480303363fc0236,
  0x5769f0001a532a3c007802038c00180849c5700005c8004542ed40018035e7400060801a3507cb1880368ef3ec005c080139f0141d4800a080016f0ecbe0804a081e425000afc80061f2680010e06901c005805e4dc000608021c7049ed8803c63b6d00018085969f000300801e080064d02fb2c801208003fb2d32a0802a01d964001e080094d018a50801e0e96f400504c74140064080018500d71c800c025794005602cd58002a39c584031c0207cc03ba0de01800420c7ee400485c097c002022dbb400120801615252f108012046f340028080d2bf00086480780802d1d006d8c807a0800b1b0138f8802a08029e900686c80b4080038b006d7c801c8ad1940002353f6000120809e4700053c80780800e3b6c85cc8034027dd40048025f740054051924007401a08400240e90d400be,
  0x45cf0000e0801849067c34800c0802ae304789480306ee84c000c0c1fe3f0000048018080899500097c80100800761011d24800608002a5080033d0336a90014025580000c0dbd18002e08000470603e480020801ba706434880cc080b32700337080f6bede9402e8029ce400cc025e44001e08008bd02cfe08016080011b15dac4802008f7ac000a08008830adee0801e0820c6300060c80240800b6502b134805aa73cb8001e0808af500492c80020e6258007008048790003a880c608132cd000bf4804ecc82e0001408004250ec6c8800a080144d01341c802c10fbd400880806e7b0002ac800c55d034000e09050800040802861012600800c5fa078009801c16800960b30bc025608018df000960808c01d85800340544e0003c08019a300544880240800089080010d01b1e10068081156f0000d086ae01f18400c6040cb80036079ccc000a08001c1011ec8803c,
  0x800b11007168807208000c1080040701cb45004808041bd00157480ba0d007000820801b3708585481680800175080017f03a05d00260800c2f16ead0802a0ad32c001e080085f16d1e0803004cd00000608047dd00dc94801c0802eb10006fc80b00d432c009c0449fc002208325c700006080fe080538f01ceec822e0805e270005c882e6080110b0055ec800c060a5c0026676a680006082503900070c80100837b89000534806eb4aed000103fb5b0004a0564ec005e0801dc50a69e0808c0655e800a2088f75300008c8012023920003408000838cd9a88012086badd000024803208001cd0800623013c1100160814e750003848014087f4ff0000dc816608000b508001b7014b5101bcc5d888013e080157f00ab548008448a24000408002a100b0c48038108fa400180804ec1000a1c805a0806cb301ccd0801c08008f57040b8810e0807b8b00f83484fa0806295000cc880040867837000120801408004a3041be8805208000590390e48012,
  0x80254b054234801817c904010e0262b0007a0801807000e8c80360478700016097af4000837ef44001807f1140016090bb80018449898001e01fcbc005c080443b0420a4803c0803f37045b14809a080015b080030102ff290038030bd8001e49889c001203f308002a08017270028b4801808079b7002ad4801ea445f800f409b5b0003c0832b93000738801a0693f401fc08022ed03b09481b008058d30014ac839c0800083080008901cefd400208078ad0003708036080031d009b6c80540975bef00001c80100800313d7f3c4801a0808ba9007b98806401e3c00026082773700018480360e07c80016080062f1beb5c81da098bf6f00001881321bcf54008a021c30001a08011e70dc45c802425ca14004e08002bd08003df006ae900063978dc00185850940048024b2400120800b5d0c3088801208000e508000ef1a8f9d000a021cf0002a080544900537c8092,
  0x803daf04026081f4080004308115880960808d01003e8c80240803071001a5c80041a59d400560800c31006530801c08001d3008238803cbc15a000240801c55136368800e080500300efe480520802965001f08803cc6c2a000120804c3300543c806c080037369b7fc815c4bdca40042027018004a088f3c001e08ab08004c08005c90041408044b89618067008001df08005d100a8490054049b9000b01df3300012080690b001204807e5bcc3000180814053000e00802205b26c003e0802443086840806008000713c0c808016080293f00d3ec806201b67000526e9d3c004219f60800020806c050019b4800a08012290e7090806610000651c2e7c805622a8180040080061100637880060801ef700ad04801e0807861001350803608000b508002dd0cc80500960da80800440d4350006cd6b388009a0e27c4035a08137510015908332080fa99005f24815a082db65000b5880ae,
  0x80103f06e42480320800e1d098a808136080004f6725dc8206080526d026f3880840800313a8a700800a109dac000c080052950c61c804803a44c000808024f5002e4c80b208012b30298b0803c253cf800ea4116cc0006023898001408001cd0a10908040080c6cb0098708012080582d00abb480320800e4b39c4b880a20901540024080074f03979c803621b5d0001c040e78005067bd7801d201de7401fe08009f5425598845c0a3c20001404056800180801b65004168805a0e58f40112080002f86d570800208a0f7f0000ac80426f9d48002a08005db20d04480100800b2d276f6c809c08000350d3a34808c083777500004c801c98d6fc000c516ad4002c0812ca1000dcc800408002cf08ce5c803c3e8b0c00320e331800480803e57015358802e0800c830018248104083bd2900026c80300801dc04a808000e92845ec80f20800e9505bff080b4082f06900065880c4,
  0x8007c900f6a88114024d50003642ac44002a04d430000809d4c000160804859002124801e080107b5525b88080080605f002bb880d864d3c8001e0800b57001ad48016042cc000081987d0005e0801c73006dbc802a5ee420038016f4e003600ce2a0019e080963500021480228d6360004e0800e7d338b8c801e04e318005c14ad900016091a94000808002a100c9c48058368274006619f7e80024080010d011f70800c0e6118005a1fb51c0018b9c22c00180ed6cc004a08005270b1fb08010080337f00b7908002083624d00006480406a00d4001e080147101053080060800bf5058fd4805c3f755c004808016c3000cf4806c24c724011e080015b031b18800ec77f24000a08001190c90488066080611302249480d208000ad08001df047d490080080c1db000238806a3700d400540800ac110a604801e080223906885080c6,
  0x8005098242ec8018137e5c007808455cf00042c807402b2f40024d26c94001e020ea80012080a1e3001b6480160800ab503d788804e080024107286481ce08000e56bf4c08182145c1c0028080e9630010a480bc08007eb00a64c803c21cb3c00040806631010ee480620859575000050800a1114440030080095500294c803602b410030c0800b1b004248816e080181300107481442a3c3c000608075f50005b880200801169003598800a0ddacc00084eead40022080032b006d20805c0358e8001e08055a900082c80360803c6500d1c080a2080150b0828ac800c0b50ac00940fe4840098019cdc033c1052fc0040ac54d4004a08021e509248081ce08000bf017e94800c094e4c000a080a10b0019f8809e0fff8c00640806efb009ccc807807c344006608000b3046d58802065c308005ea193c4002c080ce99000f9480100800d6907e00c8126,
  0x8032b3000d14802408379c0042083447d00039080c690a4dc0012080025196ac8080780800f072a477080500803c43001630814808009070260a082042bc3c805100801997000d98802c7b5720002408000ef018f3880c608004cd006c7c804035ab64001e08000493dc530800208020ab058ff4806c08025190015d4805a08039bb0013c0801008003f5016e60805691fa540022ac6d10000c08013370f74b880540810c1f0002708018080495502fc408018080009d64881080020803aa9003a54804c0f2a6c000e022d38001c08001e70d026080d4080030107b5a880128e3a0c00a8d90274000a1a7ed00078080b567004380805c01bbd802a608038dd006c5c804e0800de5011fe0805410e328002e08504400560f7af001d403bd380468020d28000a079a040012080152b034c80800c100003534c0388048020b6800240800029076dd0800608002e30a998c8018,
  0x80021d080062300d145009a149a90000608011d7000fcc800c0230640008094dddf00002c80540c334c0016a4086800120a8aec003c284cdc00b6091c6000ea08003c728c894800c01ae64006406fedc00120a99c800247d52c000142bfc48002408018eb0ab950805a0f256c000a058098001e35fa0c0050080089f0047a48030080166f0018f480a60821d51000180804e0806e7700234c802a0802149001a10809208bf9c029e8117d0000c080123708b1588030080009d08000c509fb29002608048ef043b7c808e080100f167790803003657000241e0c480026585a6c00340801b910f24fc822a3ecd20014268982c000202ceb800348ceef0002644f83400120a99c000fc0801069020d88809c084f7dd0001708028049ec00020be7080005808031db0009908038080093501366080a808178df0001d0800a,
  0x80006d08000e31fd669001015d668001e339d2c001408217e7000644808233d170003608006ad0f5c4c804808092c30004ec81020dd1f0003608009a300171c81ec7856c405d6080903b00fc6080cc08018ad028e78803e08000c719addc801208011270ccb48801208c983500001480a2019cc0001e40b6d40012080044301bb208022087b9650001448018083cbf5000174809003c6b4001a080142f2f282880280800b5d00928880140848d67000260800a085691500005480ba08fc947000048801a19855c000c08c8e6900001c80060804eaf03014080364bba3400283a932c00600208bc00600801079000e64803073f344000815172400ee0800ae719d568801a239e940042080003b3eb70080120801a89011e84814435bfdc0082080008907e87080ec080013704e3e88162080428902a1e483dc171aec002a08cb90900004880bc16265000960800283098f4480180803ed7002efc8018,
  0x1af50c007c08080410002f48020080061f006a94803008003d7015704805a09db68000a5d80340030130f74008c02a92c0232082088500010881927151ac008c2ee2d4007c10000b53897b483860800151080061700b799001208066c500307c803c072584002208021f1004f088096212e44002a0800bfb06f198818c08139190004b080b4080195b00cdc880020801e25006a1c80281444140006464298003e08033ad01a234802a080152b0133e8802a080f6df00110c80460800eb90202c880080808131001cb8802402fc2000240501c80030081c5bf000ae880c003b9f801fc0d398003e401c9c8002001f018009406b250000e083785b0001e4804208003b90e14908052043134019a0801ab900516880de08f0da500001c800608005d144957080c0081ae27000410800a080083305058c806e0b1620005413f8e8001808002dd01d9f8800608036e900419c8072,
  0x8005b30028c882345cb5f000a8080fc65001500801e080541301248c800808037750014b4801c0801615001a3480b604141000820800c951de8cc801204af28000c0258f0002008011c50452f0800c067648007c02e0800138033db0024c08039b305587880323a1b54002a3974c0003c08002f50a20088052080134f0392f4804409c194002a100002f080006125a429003a040fec002c0803bb90027648024080094f016e2c801c08007c918aa3480aa03b528005e393da4003e7b649000420819211001aa48012150ed80046199b2401280e5c84000a4194d8032a9f1704003208001c910eca0803c020548001008006fd006888803208028ed019334804688795803060801aab002484823a08000bf392c888068084846f0004488048bdd238001e0803d7b000a3c800c059b1c0006492f08005e19b8f4002401f92c01b8,
  0x119500001208057770006c481ae080428500888080ce0808b0d00028c804c0824f9b000144801e081f9b5000270800658efe40012080004308000674375e1000604940400780803e330016a480b4080023b08004bd018f3d00ba021b8801400ff75800840820bc10000808012d14bec005408003b9008bcc819803c1dc008433e9440046080044507a970802408003a1143598804e0dded400061a6100003808001b1010f90802808004eb003840800218d66c008e080085f31dd6080ea86ca240054031cbc02000dc5bc00ea24355002f4b315d801aa01b6d40016080025700ea48806001dc58002423d7e00012080059500dd948008080bf33001b948034080071f04aab4801e7b8508000c065250000609540c003008006df2f17ec80069b01a8000e1b43e40072080081500f59880d0856c68012e2e8ddc00a242e9680100,
  0x8015b5096e4080500800a1f003e20830c080073707cfb88456870034000a0e6148002c080732100c4d080f0083cb11000070803a0863c710000b4800c08005db0040a4806c1ea80c00d41cc4d4005801c7dc00124979d0002a5ab16c001201c30800741c2a7000300800a93001690801609960c00a8080028117d77480203b8324001e080e6390009e8805803316800480800fa7012498804e094f2430000248006022530001a0804577000fd48082080003d4c3848801a080097701ff0480940b01cc0248085febd0000ac80ac0570cc005001bf7c001008019b1001a04803e08061ff0006e8800a024fe4004201ac4000540a8e2801be085d52100013481321f0a38010c031b60011695926400a00804e9102f88c81220800a313f27d0807202a6f400180800e3b01141c801008001753c8cf4809008006a3050f4c800c080cdbb001af480c2,
  0x801e130018a88014082309500065080247942d80010030048019e0800c770093548014087d9406120803dcf016b408028896fd0002408001f70476b880321e70b400420800acf002e40804603528c002001d80c007808b5d4002a1ec7d0011408013070132b8803408003c75541608014026b58008a0803e2301fa5480120807ded014740800427c648007a0be9b4000a08008e92a9210801808001c10bac00800c08643f9000078800c03bd9000560b8d4e7000004801608002bd096708801e0284c40026c6c350003c472da80042083091100059c8004020a0c003608018b90e25008066051bac0054080218500276c807807ca940006090dd0b000030803c0a204800241e11d000440800283080041900c849002208003f500f7d4802a080d9450001b080604353f0004e1ed02c000e670bc800661a96140006080015b14a46080d0,
  0x81715f0001c880da0811c710001f48018084915d00022480420800a67035020800c08003f140343880341947600242080787700021483ac0806dcf0007ec807808001df01311c806208003a1009f10803c0814731000578807c04e8a0001a0803c8900d73c8018081d05900013c808a0829cf5000058801c03f75000d4080ae8b0019e8803408000e5080020b08f22100506c850000360993640006080eb070013588004daaa80000608000d3027474803c058b3c005408001a37c8a5c809c2645dc006e08000b3072ac08004084c2dd0000d8803eb2bcf40016b86dd0003c086ce80122981194026e328a280078080a985000198818e3d8d9c011e0801cc9050c70812e01e76c00360800827036f08801c08001a3017af0802008005150044b0801e081af17000d6480100ffe4c001e038928007a0855ccd00007c8078096c3400a20247f000880800d79363120802a0a025400ba,
  0x8e1e9b000024800e08a1429000020806008024850042a0806408174010017b8800e083c2470000f48006021190017202eefc03a8080eab900012c817a0801697202d28801a0818b15001d6c800608d388009608007c90f11e4805805d63c00ae0806e9f00099080d8019ce0002c621bf8003c80c9f0000a080831b00a284805c080029308003d7006e250006080107b044818804e0802ab90007c4802e0802cb3056ac080560801ca5002bac80300803ec3000464806608bc6230000288034c0d200006e080016f01557480880801229029cc480b473d5ec02a808363c700005c80840800a93001c84806408005c90115bc80cc17ccf4007e080006b18b2f8818e27bc2402620800773047688800c09ab00005c290dc800d8080747b00047880100811ce3003918801a08009a3093ae4800c077ee40016080006d08000df024601005001e92000a6027dbc003e020cf8000c0800095080092b01b28100040801e07137f888018,
  0xa77a58004608031b10415bc80440801a110fbaf482be080457d0085a882f80f979800600805b2b019548809c094938900003080140802ce902c7e88012128744002e080259701a1d8801e0811cdb00096c816401e19c003a01a550001e0679a400a804860c009e996118003c107030008e0eae34003e2dfc38004223c87c00ea0800bcf199400805808005d12cfd30807208012cd00798c80600801e49027e34809008011d7001524805608006c502f26082c40866f8016208002e3018c8c801c08000b5080042701f55500840800359030924819a08000ef00fce0806008aad310000208064080033b00c2e8801802c2980026082677900053c800408000e3080051503146500060800e9b035b38800c0804a5703735080600846973000090800ead84a4001c068de4000c72369c000662ecc80054531db0001e080022d08002dd00c41500480fa38c003c18af4400121237f80156,
  0x1f99400100801bd710da3c8042414c90002c6f1358001e0850c0f00003480540543f4007807804c00364fab8800160800fef00186c80081851f400120805a3b025c88808408155b9000e50808801aa00003854c910004c0801fbb02b548812c024ae0022a987ecc014a031c480094080038f0081f0802a08018df0250ec805a2013d80068c4adc8002a23f1040030081d2c1000824804207b280000408003b364a1a8801a0800ffd00142480720e49e0008408006dfa51b5880660800017080020b0f173d003052c13c00f40800ec31330748012040c2000265407cc00460800049080006b0a5529008a084ce6d0001bc805a0813c39001c8080020800e5900150482f208047ed002598804202718c0030080149f00192c800208013ed0b6d50801201a36c00460948000068532f70000ab45c7c0080080005908001fd40d51d002893cb640002,
  0x802a4f00477c8140239f7405160801115001be88114080098500f8f0802292268c003006d2cc000e080586f000a308076080746b00057c80623299c000a008003e5680880801851ff30000e08050c900be84801808069c100ef2c801605cd48000601fa04009e0807fcf0001d080240607b801da08039eb001f84804608013df001de8802a01e12c0062096f02500001080166a6a1c00180802f4b0060fc803c46ce6c004e080016fc84780867e058224001808deb53000024802a080298306bd00803c08001193202f88020080ac39002338800a40e6b400080800db723fb7c800a5ad2f00050080089f00a0f0803a080041bb3508c808cb433ec002402170c00062b4f30005208072ef0025a480d40800da359044c80300c4c7c001c08066f50155f4800e0800b0307c99080180802ce101af60805e0283bc03960c91080002080e93b001b8c80460284b8001a,
  0x89de7d000090810e01b9fc00484843ec000e8f4098001e9a5cd4001031464c008a0808209009ca881aa081a21900104480560862b8003608059db00b6148054d7b294002a0833229000050806c0810b5b00323880ac08ca00009008001513862e0818c08003d1003c78802a122bec0026147a58000c080260f0a08b08060080009708004070717b1003457244802de036874001e1d8090005e08000bf08002c5024d15019a080001f080014b2e5201000a083be150000e480200412e4001e04ef70000a08067130014dc800e484b4000ba2d6e3c00b20808a6d00178883ea081a8cf0000b4800e0800eed02fb58805e08003f10ba09c80540806f61002334802a08000a7bd0b40800e0800a5703d9c4802e376e480038085e0e100002880186f5128004e08675c00420868d970000588006080038b08d41c80109fac2c00121f519800960800d136744b4803e080011501c7508046,
  0x91fcb9000010802808039e500264080606dce000212080452b01976c808e28a7c001460c6bd400180b7c7c000a08017cb000f90801a08ca4c004208069a301b458800a082ecc002608032ed003b188046080251300129c8084080048b00321c8134083be0300004c804202aab800840800b2d0117b0835a037cdc00820198d8000e081681d000284800a0abaf800240800449072d20802a0802ce909d92c805a080007f0800293081c19002015eab8004c082976d000cc080060270e400aed5c9780002761d940318148c9c010613cea8005a080f107002d6c80ec1000007c5501cc0480803c65000b5c801c16478400184aa684001a46e2e0001c6661680038083b483000548800454f030005a080556300035480140929d40046bd2bc80038080349d0068988006080ebab00035c80780503fc00a29d30d800ca16e3cc01da,
  0x4ac2c000760803e2f0123e480b008001bb01027c80f008035bf003e5c80ba080014b1b36e081ae0800a9902cb14815e080033545b57880b8080003b0800065239aa9001819663800180a34e8004208005fb44da5c80504a62b40072635f50005808007b5c56e8080261084540096093088002445fdc000a61ebff4004a19d8a0009a0aab5c00660800eed00f5a0801201b17403b04b3be40006315d7000d2221fbc005a080976f002578802808004e1488838801a05471c005e03d8a8001402105000960800ed10abc1c82085e878c001a08000ad07e8e080460801807000ffc80cc2ba31c00ce080ce5100022080101638c000320807a2d0004c48022080097709cc78802458b6f0000c0769c800f801f2e8000c1a39f0009401bbe8010e065f04006608030bf01062080746f92180046091af400ce,
  0x31ef48005008019b100fde880041da360004a096fc4007e028630001c049758001e4c3adc006c503d540086797e2800463c530400500ea32c0004429a2c003e08002b30153888070080052901da18808c1bfaf000700ae93000320213ec00360954b4d000020803408001fd00bb08806c080d343000120823a17ff6402660801f1b11bf60800c2e6028051a08046f90219e48032080003508000610a8d91000c464c980046230cf400060800239483300800c080187701e07880a4080500300052080060f9524001808040eb0005248058080062fa1235c80020f21b0002436b348005209f75e100000c80120801693010c20802c103e58006a0800a4902f814804a08016390115a08042080094d006d4c8004080854f00609c80aa16f00000ee08002c52660f48104080008b080013d3f26ed016608005cf005cd08030059730005a06fd8c003e,
  0x8000890759788038080033d0064d8803a88b7bc00ba08637690000308078080032b334f80804808001eb039210816a080a4d50006ac800627ffd00016080dded0015548018080082305567480060801d4b079d88800c0801fe108efb08002037f7c0024080017f080035901106d003ca8104c001808536110000ec8004080001308006070da97d003c080065b013cbc816a336a5801540800355049f208110081bf730005808262073fa400e421fa5c015e0800b9913d378805a06b29c0048080118d00dcf4802a7851200010080e80003c0824a49000ca8804e532f7401a40800cb900519c80d207c68000420807e010047dc803808000ad7b5d7c8004080064d0027e4806e0800985035cd8800a0807b5f005a6c80140801b9d01ebbc80405367b400140801ad5000a048016081328f0004388020080024103e3a880ba0a43a400ae0803cdd001628866a585f5400180a2886500000c803ed0a368001675699c008a,
  0x81db7f000808807603d314000c0812c4001414818c0018080c93d004414801e0800a67010b50808408b174500002880b266ba54000e0800655003cb8801632aef4008c04141c00120815f0b0001c08010080b56f002be08036080f877001a948060080041913b684803830fe9c006a263a9003600800493003e10813eda673c0044716bdc006606b5a0004c7375c8046408003f10fa6c0802a0803d75000494801808001150c7d0c802e08000e9080019908e6e100140806ebf0005d880240837c6d00005080120800557025eec80b80801537000f2480440802a1d0bcd7c802a0800ffb000e0080423bc7bc001e045d40002801f110001e0805bc900057c80540800359029574801208125990005288002081df5f0003dc80160f3dc800860802773004f04801608004a9d99680805408043270312d8837408027170137b081e4c71bf8012e0800a572b1e948132080380b000d48806c01ae300064,
  0x5e5d8003e080fb0f0000f4801c0800097032e74809608008c302a0a8800e1d5e8c0058069f24005013f5ac002a0806e89009db8809a080a4ed000594801404ddc4005404fd540058103e0c005a13bff0000e086d5d900004c806414675400308c0bd4033c6238ec00b6081242d00257880700800b8d6e503882843c34a000160801459000b04818808015c10028548016080156b096e58813a08044ad001d2c807808016af0be66c8022508fb0003208340630004b48070080bfe300473480540801381000f6c803c08001bb029a8480020800833002198805802cc280006b19444000e036cb00048080019902f80080ea05ea840022187a280020483938005a01a0a4025c08004251b210c830808002ef2f2f4c80160806187000600800c080133700b0e8800e9c5104009001a86c00ee080edc50002d082580807f870001e08018080078b00f5708014,
  0x3bd2400180b2b54005a0800cfb186450854808bc73b0000408324080193103d7d8802408145150008b0800411ed28009c0800fa303b3708012080130d0023f480204cb89c00102ce23c000208494c90000388046080098904e864803084bd540032080011508006fb00de0900220ebd7c00600801ec70026ac80302414dc00420800469004e9080189a9800000208015bb0072ec8034080116f01de14809e1e5348001c0ac320000e0800bcb0066dc8198707f9c01ba08006a300372080125c079c0014d4d80c0016080017f0711a88024088b60003809b71000240801e4f01f0b8811208319c900005483320248e0007602ca24017008015c500167c819608020890067f88024080157f0d5de08018032bb0005439f2e8001409cb6000a208013c30c691c805408093e5000184800a0800ce3003ba080260801d4b032c74803c16002400480802d490055c4806a,
  0x8001670273b0802e096888f000024800e08036070022e8800c0272800058047df0022e0c29340002061a90000608007793aa93c80a208009858c2ee0801608006f180445c807801e8dc001201f86000262377f4007e0da3a8000608b4fe30000148066041d4000100801d630013e080141536f8000a0807669000b4c805c26f78c002802513400322be5a80090aa2ca8043c080101f0026a0817c26b478000a080011b05c0f4800201d6f00048080135708e340802a080a283002b1c8094100000d2e4f1cc03208000c5022ae0812002e360001234895c00f612f0b000a8094f40001608a6295000024803008039a107302c801e4f063800141e665000060812947000acc8010080450504a6c4801e0800313036918801808d49b1000018801e0810979002afc801a686608002e080006503d5cc804ad267a8007c08001f30082208096,
  0x8bbd27000018801e18f1440006080bb4f009c00801808028970006308042158ba400420800e95047388801408043f10013608022080064900255c800827650c002405a61c003c301924002406004c00724122a0059a080004f0c2c24805208bb9070000188038022d08008a031d7400c0abea14014a08008dd2b985080540805eaf001e088024080025905d2008046080076100e4848012080060d3760b0801a0800ac13ba124802e75a4400072199df4001808002930076bc801a080396b00050880224c08e4005c08089ef011774802851401400300803a5b0017c48060080e177002b8c80f8080fe2f00212c804808f57c000a08010e71b33d880306627d8008c08013ff001700802e08001c103f8ac80d208003d7017d0081080802875002130807828e00000845c0b680168080058107486882424405dc00760800821687e28806208008cb00ce74805a08037070094408018,
  0x8357800d60317c400e60800f7f000e8080ba4499d40112082154b0006d88048028ed804327c191c02700806661003e4c8024c5706c001e0814ca70038108038080017500bfe0801c0800515061c68801408004250d57c0802a08013df004b8c801c388494000c2cb794002006e72c00660803d9d000430809c027268002208091ed003b7c827008009ef005d6c8014080c13700016480900d92d40024080268100061c804806a34c00040b0904000e0825921000350806408012310010f8802cd073b0007e080017b01d17c80780805df10007fc80720d7a800508081bb2d0004b0800c09e9b80062080089b0a6e64801209a014f000010800a08000df0b25b48096c4bf900066082f3e30004ec828208385eb0000608020080325d002b608024080001d08000b34ac889003c6d6460001808041bf0006708018184a00000c0800c910104c8803a830db4007408055b70006648022,
  0x89c2d500008080062391d4002205b6b0005a1e18cc005a9e93b8001208008cb0bf874801279ed80006602ccf4000c0800ffb022d04803c08028210a35b480420800017bbe5a0804a0802eb7066fd4806a0809733000e588018084748f0001c8801a03caac0042487f3000300803b530006508028080c3d3006c60807e249e6400de13e22802700804c5500a548800e02f6e400ae0800cf105e630811808007e1008460846202595c00080803dc1005c8c80280801d9f000abc807a0802bf90082a880960e64ac000412db9c005c08000c72adf3c801e9741e0002a08017cb00a26480664f2b000004c08238003c080003b03d08080380804955000310801c08b52df0000a8803c080033b0b7ba0801a106a0c00d671cb800024080007105a9a88068058e2800163a4f64000e08020270493a080340800a7f095ad8803e083175100013c8096911650000c,
  0x3f3538003418bd600036037a3400a4d200ac00d80e21740034193854002c0800c25782a7c804c080040948c36c800e078e78002808078590006d8800808020fb0037a8801002890800420803f9100090c80188090340036080cd5b000198801e08001e700af2c803003f26401400825e4900044c80f403e004014027c3dc04f60800a9301e3d8805a0800851075d2c8012080045d02a960803cda5cf801920946b8700000c800809155ef00001c800c08e2ac900004480b40816abd00029c800a0804a8f000ea0801a186514003a154458000c080011908007c900f5a10032081d8e700049c8048080480103edec802e08005cb0b5d7080142c4128009a04eaec00da0800f07018c4080a20801db300485c8010297144002a0801c190aa02881800800065028d58811c152350007e08219f1000fc4804c317c34037a7415f802520804c0d029ffc800a080064d0049b08008,
  0x6b5d400720803299004cf880020f0f44000a080ff6500066080902403c000c2080031309e864804c0a0652700000c80020800f5b0112608058080298f0995d080989eb240005825c9b007220b1a64002e44ee90003c04b7f80026080114504ace480060802d650063e08082080279503fcfc803829721400a00800dd500eed4802c090adc004c080045d005fdc80540b175c00380251d4000a080045507071080122cada400140803853007ff4801008402fd0002c4803608009fd006168802c080015d0191608010081a9a7000900809607d4fc00c818ce9c00a208000e5adc500805a081723d000a3c817418d48c05ee0800a61922d18807608005c9084a748014080044f21609480280800a490045fc801e08d43b3000048801808001cd2887f8801a0e159c0010082f01100044480140803c97001c6c800a2b5e88003c9ad07000d808003374f8300805a0af9740002,
  0x801b2f0b6034801429a86c004e08005b30037f08184080089b009f78802a56688c00260800265023b488006080ce7d00037480b2107028000c0800e3b012d20801eb235b400fe080f94f000508847498e0c00006080006d021d3c803c08195bb000a84801008016c31c0e6c800e70b680004034b900002a08d8e6f00003c804e0cb97000660560f4012221a70001f60802287000f24800c0abeb7d00000c801245bf58002046f2c80004024030002a0801567005a3c80020804c3301b2f8805214637c009e03a6a8001e0800cb34cc30c8006095c28900001083d608000c17a9e1480f20800805007d8080dc0857a4b0000a8813801d2f8012810bff800362aed8c000a0e31a8003802b688003c07ed60000c080705100588880600810975000268800a08634c0056080022d014e2880600800b3f001f188034080ede3000de0800c053ad80036,
  0x800a631553ac80121a91180002083606100064c805208092b9011280800e07bb5400280ce9f4001e77f0b801aa08787e500008483320974d0700002081f20802d43033e3c816274fb8800720c0e0c0018b2fb940016080026509e898805410e93000140a48c8f0000088046d80204003c1bdd7c00663399d8000873c478006408016af071640806608001fd080049301854d009e95fe78001008005fb0a58888044080062f007010801608007b509cb7c800e0801b0500104880340801d3f0cf8a0817608023030096bc8196080299b029bf8812c08009a3be0b90800883a56000b8cf29d0017a755ae4018008003f107df7c803008009ef003fe4826069d96c00120800269080028d007569003c080044901ce408018080164f124ff0802808001391be3408050080048b3b536080280a5810005608008f53062d480b8111c84009e0801dc5011878801c028ec000320800eef00223c8004,
  0x800e95004bc08012080005310968c802008002a508002e702a5d5005e081e1bb0011a0800c0800137021f48803609a130700000c80121241b80020211568005e06be14002a16f698003207b6c4003a0800805002bb0801e08056d5009c2481aa0804b1f001d40801e0815d2500023480900800db73ebdac802401d9dc0006080011b024090800c01b1c800b401ecf0006e08005d10184f482ec08000712a59048018ae68c4004e27cff00020087d3f5000130801803dba0001608005950b4c6c800e0803b2d00a83880360801fbb00121c807808506cb00007c80f693181003760a9434021e080005907a7c8802a080085f00b29c8090080958100d694800a08128e10002a0806e234cd40004080a6df00045c80080c8b04002208099850003d880360800f3100d644804201d208003c08016cf0039c0805408095750029588056080285d056fd4804e2388b0003008051710005f080460490d4000c,
  0x800049080008306010d006008278b300082480a61e2ce802ea084c07b0002bc800a7ef450000e430ec4002408016e107385c802208005db4295e8802c08006fb07f910800618487400a6071b38001e08400c10000b48098d6cc2400461d7d20018627c954023605ec5800280800b110023e8800e0d44640076080017b0800185031651000e01dadc004e1520c8000a02279400500801fe1004cc481ec2ba74402b6080050900efa0804239968400081bcf94000608000530377c08016080058f006b1c800e0801391004208805a0611ec00040800b150302ac802454c9cc0018a1ba64005413ff5c004e0a488000020438c4006a08000a3219d68802a08001df30438c801805c9ac000e0b7f0805ac0800905196e50807808007bb002bc0806611665c00d02b07dc0020020c84029a8b82e0000cc87ff80004,
  0x8025cd00ab48807e804bac001808192400bc0800761011654801226eb700030022bd00052080c253000a8c8020080057700df3c801e5d2330001e08002ef00d7e4806016fc5401da4c04e001b4080f2770003a8802c08036000e2080020bd0d0c4803202e32800ca080c49100021c80e0080094f04305480181a878c0004047f94002608004250082a080160d9f2c003c08007f700de24803c04a1e400d87fbf540414080016f82386c8044080051502a0bc801e08006d90033b8800c342050002e08000c508006bb018535000e14df880024089830001e083765700031c80160ac968007808009490028c8808a0800167087edc804801ed5c00a201971000120804c0702448c81ec0800ae700239480b60801c8b197728806c1e87100070080518f00459080d80803fcd003c00808a097c2f7000024800e0802683033850803401e798000e5bc09c0054,
  0x1dc8ec004e080417b008ad88038209548004010b258000c2e7bb000f80854485000040804c0a08180284022520019e080428501de5480be0462d80116081be690018c481ba01daa8002a080ae4f0012e4806c082c48b00015c80420802ea300091880660857b6300021c8002085b8670002c8800a12441c003832c86c0006080177b0060c8802ea7d6cc001e05fbe0000c08879250000d880389e0e1800400800cb30031688006080bee5000f5480b027634c00100d3b6c00680806c3101d97480602dc5bc01980801393000f0480f603b660007c74ad98000c08329870004b080960800b030107ac820c081aaad0001c4804c080004908000e90d26cd002a08b87cf000060814c9d49080022080146b03e9ac816abc3ef0000a0800fa31d9fac80547cc67400c2080993b004690813c08035ef03610880780ae5580018080e143001f98800e2c7d640052,
  0x86ad34016e0a746eb00000882d6082b6df0007e4812a037bd8001e024fb4003c0800b6f004d7c800c08058a900b8748018080035b08142c8014030d3400760ec5c801523203fc002247a1e00012081f7690006b48050043784006008b6c400160800607026070800202b0f40006042460000c08059ed010fb880a20802b55000a948024086780d000034804002577c0060080027708003b30186fd016e080151f058c2084c208016eb002d9c801208006dfb7301880082859c80060080a187001bb880300a8a7800600800095080062b0181a900420801c270046ac8202084f3ab0000c0809638c70c002a080007108000b5b886c10096081ef670018248054080079d079e9c800808020ef042b74806008001611135fc800c08065390002e4801e0801e0b000ed8805408026c90101e0803608007372da9f4800c080023b018c7c80d60833d13000450802608011f501d2b4813e02514800c001b20800420bf171700000480e8,
  0x800923002948802208000bf08001150379bd0006080099b00208880240800a39be44c080a2049e9c00200869240004080013900cc6c802008f8afd000014801c112f8c00425a0588002c344920002e08000e907edbc801201f320006608008c3001c8c8012473cd003980801b470e05408118080002f430e30815e0800425542cbc801e2c3e2800160cb9dc0072028c68003c47ac90000c0800e17005208801e08020a1039b3480c208001fd1881f881d41cf4f00178084fd69000060800208010b1001f7c803c0eb03c00400802e1f000ffc803208000f1015640802808087cb00033080060519b4002c17897c0076080aba700036080d4080313900cb18802408190cf001130801c0800c5f00154880240351300018080015b02f700803e08001a3021f5c80043e5b3c006e08008291d20a0800a08000fb047ebc803601aee00006030eac001409f2ec002e0800773139c50836e,
  0x8010a5002c80804c3cddb800140801499317cc0801c080059f01b5e8808608007571c417c8402080aa6b000188800aa26204005c0922ad300001480342fb71c003008051070030fc800e08029ed003c38807608003f104ff44807808031270020dc803808a466f00002c806a080015108002b301438901bc493a1002dc080031da689488014080b087000190802808001b1a5a50080140804fdb001478801e10500400fa0e0358026acb7edc002a08003711c458080440c03f8001808023ef0011688006067834002206dd8800600a3e78018c080085916b4208008080009506f0b08060080562f00275080ae0804cfd00031480347c1d5400600800527019b54802c08009fdc4357c801c08295990000fc800208001cd01499880642f9eb00008b117e0000c080159b00a4188012536a4400420806caf00e5a0809c0227a8008a0cb29c026a33a400031e080a5a7004d0c80901a04440066,
  0x8015c1000aa48014080917b0079e4802456bcb4002e01e30000ae08051170275948036214368000c0800f25220c20804201b3b400480815cb50030e4801e81e8b0002608005db00bcfc8016afdf28007408118a3004190802e0800e2f021fb48038b6af1c008e081ca7d000228813e08008a52bc014800e08042cb00065080240249c800940800251011b80811aa3661401f22734c802160800397003f2482c4080649300e4fc805c0800a67004ff4802e08014b10657608018083c22d0001508038080022d1e6100800604391c004e27fd4800300800251151328800409c6900018dab5c0004a082b1ad00005c8048082f7c00b40b41c400540800061080008b038885002a08022b7000758801e75e734000442f9e40036080009d02c418809821b2180138080170901d4f8812008371f30001b8811808b2ba900007881e219231c008e08009f50456d8804408000650249708048,
  0x81f46f0003d0808eaa2a04001807bbdc0066080013908cc5880b65d223c016808006cd00244482e017a81c002a2a39d8004e0a0f2c001408001b10940c4808847f5bc009e08c3780372174d4c00180802c81000964800c08004cd008624805e031f50001808000ad080024b0179a1001e07746c002008189f5000104801608001af108888801e12f33c00ba0801acf001488800208008c316be4480dcb04f3c001401cdcc00584069bc0018126e7c004208016752d600080188be9900014080036d16031880460812d510000cc80b0c0cf7c002a03ad680058080043f02b87880e01bd358002830f5b805a208dcc1900001c828808089630048ec802a08000bf08000c7032e010076098acb700000c8008096da6b0000148022080017f011f40801e084536d0003b480360801ee30431b8803c082f3b70002a080600274e0003c06d4580044645920000a,
  0x800f7f013970804e419c7400a20809995000230801c1944a800d84dd8b8001a06ffa4000a0809f530083408036083479b0001bc804a10dfc004e6021e8c003a6d0b00000c04f63800500ad754d00000880340236a00018080055112f150809c080013d35d49880620804d0f0011d48034080018dae9c9c80303cd884001a080332500344880042ca2d0004e08057e502556c80320800869028370802808001af2ef860808a08001758ec9bc806e08001c107be50803c2ab7b8004c080092b084d2080260802875069cc480420476b0016e080081503fb3c8028080630d002b14803c08003df00b06480420515b8002ab0781c001a08065a50111e080281283d000840808cab000ac8804e0297e4005a0803bb90659e8803e080d3870008fc80660800049612f508042080bd0d004ef4802e08001d3729f90804208095170009248008080177b01612480be068a000054089a0ff0000188014,
  0x1000017a2c9b0800c09c778004008b1e800020800f430038a4812a02dba0022a08c425900007c811e08008bf0133b080ba055344005a01990800240800065080010f31ea2102d02c5380000208019a9000e548096081b4d5000a70800602cffc00040800ffd003ec48098025aec001c165d5c02460c80b800a83894a8001a080224b002d948042084ed2b0000408090080293f03c220801808122b3001990802427f1e8004808000d3024568800c080041b036400811e08039bf00060c803c0809c650002348020a46c6c001c08008bd013764817632b7f803340826b67000480800c0804e2b015fa880b0029c98001e080014b013f4c8036080022304012080120e4574002e03a560001e086c9401f40590e40028100001d14493c803837741c004c080a3a900ad348084033e1c010407bbbc0076a702380008083a2a70002c88078027c58000c,
  0x805dc1013210802ad173d40006080130d024d10804808014450045a0804209221c002208005650646f8801a0801e3d000af4804208001eb080024b00fce10010080037700a140802a080217d0d53b4803c021fe400080801a8900871480547ccf640096080b8b70022f080300800c83677f90803c114cc800304a15c8004602dc6c003e1121b0004e0808f990008d48004080546102f75480867db6a0005e080018501056c803c272ba4003c71d12c000608a5dcd0000d88020179b4800fcc0799000a0036db000561aeff400061f629800240801d5d015a90807208017ff1bd5448148080479900284480f2080055d12e498813e0800a9f0407748046080048100ced0801e66e2ec01c40800c5b00122c80540810519000724804808018710e2b1c81723a1970001e08001cf01bfe48048073fd4001a080e6090003108018873a000012080010108001bb0410b5001c0801951001404804a,
  0x80ea35001324805a365218003c086600002a028a5c002408009f505a0d4801e1254b800340ddf40004812b310008c0800be9001ad88006067384004608698d7000180804876cd7000080800fb30018e08006080040700b01480a6080043f06d21880680817e33002158801c0800a63003d80802604fde4018608e1fdf00002880761b80f401dc080dac30010b48280355be401dc1bf2ec00280800a9902a33c80120803d0300478880740801319006050805e35cfac0074019bdc00100819c8d0007448008080017b11bb6480100816f9f000e7c800e0802f290099a0804008007f70049e0805c72c368001c08ce17d000090807e15aaac025a123f4000165e569c0032080a6ab002570801c08032c9035598804a0800c6100433c801008046330061bc8030080029334359c803e225038008408027ef076d20814203a53c052e0384000078019b900020,
  0x82b82f000184802e08010f3050ad8801a0800e2102b534800c38279c007e080af130040f0800603586c00120801e0700830080460800f0d00108c8032058e50001c0800a610930a880e008054530255688046063e4c00f8080a9d9009f7c801c06cb4c003c0800047153eac803c080aca900353480860f6f58013c080ff2b000ff0840426d9b800d808153e3000fb8807804b1d800242b0c000034778de8002a11badc002408001e7287364800e0a05e00010473c40002a080289f00087c800608c146f000060812808009257c0f308018052d20000a080336b00587480740d973c00280b28fc000e080229106b25880601d50180082228504000e08003fb13f05880cc0800593006100800a7ffcd40026100002f4b4f6080fa0804729002f9480fc08cd22f00005486060803df3047f588198080335f00e388800677f2d4000208002f9080038f005bb9001656130c0008,
  0x801525000b9c803c05255c001268def0004c08b741500001880a208078ad00a71c805c0805bd50050248756022790002808000a308001d31b24c1000c08098b10023b88002080148d01b61480760975fc3000018801206ea3c016a204bc0010e032af4007e08027c1001138800c0387700004081ef770006a8800608001331c5084801208028bb0005e8800208d30210000148028083cfa30001a4801811f0340012080d2bf000e70809608017cb00b58c802a0809c9d00033080140aa0c35000008801008005810331f8802a50622c00300800a93232a94800e0800d4f003d28801e104cb4001e0800745262b20804c0803c1f03d068800c0803d7300cdb0807808000970f8a00812e080191501ed1c835208012bf253b00801e08098150028bc805401ba5c00380801a3f02b4cc80100800469afad8483ce1b8350001c231768002608006650022c480705df2c401640802173000b5c805e1e7de80006080238f012d748014,
  0x800c1100459880225e389c007e0819345000a388078080047f011208801408006852626f080462fee6c00fe189508000a081d6f9000a448098080046308006550047a503040e603402420893883000028808aa29dac02e653f5980014d2ae1000340830f95000108804208016eb118a94804861a79c000c0800fd300291c8032080042d0104088066080e3570004b480040edb9400380e01ec00280800a8b06abfc800828d24c002408c504000a7e4788002a080050327eebc80260c88b8003408012d110f9508032188e5400eab9588800b80800409071e3881ec0bd15000c870b34000ea08039ef004f8485bc0feff40012b0e9b0003208002f50243ec800494e00c00140802363002024804c08d8f4d00003c801464a6cc001c08019970009b4800c08000671596548036515ac0001e080642b00183c800e0801f49003238800cd48e100072,
  0x2a694004e0809cc1001bd08022065364004a07227800160800dd318f984806c9eba940006084e9f7000138803c080060d0231308038080274d0026208040b7c7e0000608003551d94e48012cd9cb0003c08000430e0ce8c2c60863f5900014c806438e614005c08022a3000ba4800408010c9009684800657bfe800f8083544f0000e8800c0de490000a06d0ec004408d8dc700007c801608000590387488032080006708001b722153d005a034fd000ae0263b400543c6a3c0028080019104fbe4800c082ab8d0001a4833208007c9021fe0801805f7b00016080e40b000b4c800608040bd0071e8801e0833f4100030c80485e991400e60800115080085301322101f21ebc8401c0024e7c004a0801931001a4880dc0802a6b061b90803e08000df0718e480c608009d90e98e8804660c27c008402028c0014080e8e1005d94805a7b45c8002808007eb0099a8801808081310033488038,
  0x80006d1ce49880c8081c8df0000f880960c1aec00f4080623b00069c8014080023300d1fc801e080034706cbf0800608ce56f00003482440800c2f00d26c822a08018c700a0d8800a54aadc0072080a597002d90800c0e791800cc080011508002dd01fda10032084f27f000094800602d8f00004073b48003606ce6400c608001afda20508002080032b080044300e3ed0024080167501352c8130101c04026020e144014a09b870010808006550809e0802802d270001a0800011080041b2c7cad00b808000ad02b524801802208c00022f2c18002a0800dff0018d4802e090817b000018801805f718002a080045528416c8006a53c78003c910c800030080006108003f103fae1002c9485d80070080023b047118801408000470d654082d00811923000b20808a20fcbc00de022ff00022ad41440006080187d009f00805a085d707000084804208000d301c09881d0394468034c01c53000c2,
  0xdc55801ae419f04005a0801f0101a4188036a763dc0048080b0530003548012634cf8001e619e0c00080209a400180800209080057700824d002e02ac6000360801367002e7480180802195000a2c8002079cc000d00b00a000b46b1dc8005c019780005a082b871000064844473e7b400580801139001b6c81265c1498008a0678b400c6080006702d70880120800443003aa4804208004270d2300809c08131dd000bb880260801e2f05176c800c0839c89000064807c0800409096c248050083d52300010c8040079a1c003c0800bcb042b0480b40802b4b00bba4801a080045d0b2d78801e0801f0f017bcc80607d84bc00460800cb51a6df0804a08004c16a582c800a01b1c80038021908001c08000c51094a080060807d3f002c3480b40801ea116125c80cc31dfdc001e08003b330e0b8804208155b10009fc805a08001d3009360801233f594002a08009550220988078,
  0x8002395c2e6c801a08101810010b8807c290cd000a8080d67b0022808006080019908001f7039b7d001a06e5c0001c0800683053cb8821e2fd83c022608001b1033d8080e4083a7cf00022880240800d21003e108048080a11b005be08014113e880036082332d000074803a082da810002b8804e08002510921e48026080b9930022708034080657d002e688054657ea0003216af0c00060800d1f0045108054080cc1d0009e880040801fe1022140803c08024f502509880b608000c104e4e48028b6ed4c001419f94c005a0802c8100343082aa0802f0500456c802a08001a30800241070399023a0800779006ccc80800428a4001e0805f270010e8800c080d1690037c08040080269f00abc080020803d730461a4801c70a34c00a408b1f3100004c800a19b7080014080e17100010080f010fbe003e4081f2a90005d8807c57f7e00012080092f0210fc80300800fb301ca04806614f190000e039c1c025807bb1400ae,
  0x23d79003fc0801091304948813610bc3c00a408ba497000044800a333f3000321cf9ac001808704c003c364ba4003c08000e902c4f4800a2564880042080236300126c810e08037450008b8806e081000f0055fc802208030cb0876788030306498000c0806f650002a0802a0802867014e5c8038081a251000c94802a080c7e1000428808834cea8000608049d300033c804e0800de50017d08024080295d0009788192059ed4002a0811291000bd080748ce2c80064082405f00036080b008048970003808036080102b01bacc84f808585d7000064800a13dfd0002a08005ad234d2c803c08002773a062c800805639c0016064c38001a1f0b8c002a03188000540816ae3000158801c080303b0823e080c808000df02df7080ba080143301abf4816801f73c0096091310b0000208088082c50003c89713800307dfdd8004e0806c5500daac8078080877f0026348018,
  0x3405c007a08025e1006f4080400802b27023ac0805604b014020802dd5c0168040d1c0026087c280054080a2bb0022c0803408009896788e88050037da8004ec54ab4000a08099c70008b8809808005270049b8803654fd540010080006d03855c80148e8824000a0801f4b074af0801a0ba0a4003c046b2c03fa086a8ef00015080b606a0f4014e48df080120084ca5d0003188012080015b0c62648002080007f9d28008058080766901b990807274397c008c048c4400a0227b2c007204d1f0004a11cad40042403138001e096896700001c803c0540a40042080012501d2608012081949900041c8028080cae5007d4c80f80be3ac003a080003d55144880140801d210016a08028119790000e08042b500290c8088080026508002a1045c9d00060800bcb0ad7a880303606d8000608ac0c9000024802a08000d3038bf8800205eb740372,
  0x11497c003c5f921c026428603c026a30cd78002e2ad134005a0800d810074e8804808000ef080033501fab900440803a4b0007f08196231c24009c0802ce101316480321d85f8001c081178b0005d0805a300cfc000c021ad4001e0816325001518801408000b37b214080460e5e0c003e0802755008438804e08023f300067c80783375d40064218cac0012aa4540001a080028300694c809a085ff890000d8806ece9be40006082070007608009497e31a4802a08008a55d41d0824202011c008a08000fb0800137019c59022008006d309bf58825e08001bb007f4482344b3b34004a2fefa0007808042f10003d0807c08001e70076f8800c0249600014b46cf80018080011508001671a10b9000c0809ebf000230803a08002576f4efc80322e0f78004630360c00560ac1e000401043a0019e0802a730302c4809e0539f800348402400006,
  0x9bcc3500001080460801da5000c3c817c14801c0078080068551802c807c02a92400240815bbd0001748018080002b0676bc81a42def04006e0800cf70123888036b6b9fc00100806efb00183c802420a8ac0006088775700007880140800c83017d408034055998003885e6c800842dbea000460835fad0000b4802a305d000098035510008a08ce50d00002c8012019a780030080040f052858800408006a30ef430808a08001eb080033d00ac4500b4080009d070314827e08002ef204218803c080010102bf4080be080002b1e087c80840800283064b54817408030e502253c839068a4ec00ea0800049080011b076561001e0801c4f1648a4803ea8eb480030080521901fdf880360800c5b4f85a4800c20b3c400600a9d440018053654004c0802af1039c248008084074000408000e301407c80b008018c1002674802a3411b0005a080215907010c801242cda80022081e02900033c8014,
  0x1418ac00f81bc57400ea14d2b000280d95c00018080b5000420800a13005ff480260804aef000bc0800a70c26c000c08005f303df44809612f708001e30000035e48bc803014f43c018e0cca1001b608000297cd77c8082080f7bd0009c081d6080362300cd0482d60806ebd00f358801201def4001c08002f50c114c802a0827880042080029302bf148042280000354c3508024080121f35cb68809815dd68003a080e7470001a480bc030cac0042069928008808039bf06de48801202cbbc001e0800de70012d880020800871b7c514801608006df011838801e0a4a0c007e0802f0b05697082ea080685d00025c801805263c001049f2e4001408ef01d00002c800467416c000e080037100ab808028087333f0001b0801e0802cb701ee7c8056080385f00a5888016040ca4005408106390010ec80ba0800a3d24810080200828c87000440830a08000c701235481ee,
  0x5bf14001205dac80008081018700075880667f508c00488949440108080184303286481aa080510b000418801212da8400940383c4001e5580c001d4080052f0047e8806818de58004e04af74005210cb7800322163140010080008918e6dc804230198000540384d8007299167401ce941298023008003e50297b8802808098b900181880261f7a8c0064876abc001a0801c09001520807c0806db100f67880b61d92fc011242bd480018035478001a0802665000c348004174b1c0062181ac80016b1ab2400120800047075eb882e22468f4004a080062b02290080821b84b4000c021c9c006e0750b8000607bb9c0052080594d02ae28801a081564f0025fc8036084ad9d00003880120228bc03240802485001954818c2417740018080d745004a84801c081619b002b14803c,
  0x8114df00131083b8080043f075960803008002ab424c80800205029c001c081293b00210c80da0fa8b000ae2c6084000a080037308003ad0070e100420d2e94005a0802e37001098807208d08c5000084800808008ad02899c801207843000244f6f58004e0800493006bd48102080683900282881e42d5760001a080442300051480b2031368004a0800fd1012e5c8034080033d08fe14800810423c000c080071f0d9ab48094080762d01a184804e030a2000a22a342c001208216b300133880f808006b91a514880704abcf8030605a23401a4081a33b0007a4801e056c2800381bcd580034080033b007200806c082608700007880021a677c00060806b05017d5880220801565076a7c80026c7c100072080d4ab00050c802a08095b9003ef8802a0801855003fbc80b208057b501932080440b18c1d0000088072080d559000a1c81000236dc03bc3c668c004e3c9aa00052,
  0x80609d028b408022605a9c00267ffff0002e2b3c1400f08861f401be0800503143428801802853800a008004692ab3e8814c08001610164908372082a8590001dc8006080892700920080460801709154e0c80a2022dd0000c08071db000378801e08012bf109d7c80120802b8d046938800208021c1000cd4803c094019b000034801c080a1530042cc801886610c0038080440b00303481da0805e69000d308042080efb30003d480fc02f80c0106022ae800746f98c000d00a11600002080007f06e80c803a9ea858000c179c10000c0303d800c80bc5d800940837c000020802773002294807009cc02100000c80e0746a5c00160800a13007e90803c080655300b6588026b4721c005e08063f500027080080800a6f0a7c608034080110b008aa8805c080040706b140803a0801fe10038dc804e080062b4904d0802c08002a16679a8804003bef800960ed504012e,
  0x40bd800080929cdf00002881660316d400060801a7d008220804e04ae44008402d174000e70eda00034080040f62b4e8809e09fe4400060803c6504e0d0800a088f857000114800808001d300c8ec804c08009f500237c800608010250024788030168c48000207e82c003c08001f30800419018eb5001807b7cc0040085d87b00024c801408009250019ac80a2081d9f50004d080042c5278005a022c74001e4b2cb8005c08111fd0024408120337d00002e0800773a41c9c808a080166f220f50801208030c70015cc809e0445f0005425fad8016e0858b6b00003482d04c1be401ae080051b006510802a08003fd00e75480360800c910434108012082600f00014480020803a0302700880460814413002b2c808a0807877000468808c9fea10004801c180006a085f43700003c80f2080059904f77880640802113105c0081740841e7b0000d8808c08023c903c80080282cb5300038,
  0x22eb80070083cc8b0000488078037f08001808007cd1b3f488018080224b00c0d8803c098e8000480315f0001831b84000061f96440018080025f36c5c4800608013490062b880680804ecd001da8800401f6e0000c080658f0013088074080118320a3a0805e08008cb005e2c815e0803eff00d238836a08008290022a481140a3825300000c8072080017b0118f8802c0c18d0002a080c22f001f1c80780802f45003c44800a080183b005a488068085eb1100009880e80b97a800025eee74002e080018d01018880a2080032b1b17dc80d40aff9c000608821ab000020802201c4dc0006130890000c080025904ef488134080038bca3810801010d13000080800e356a44e08030080044fdb4ac080960800611002abc805a9231a002320804f8500122482d808003d102eaa481ae2b04d0001e080050b020094801e0be93800b408058ab00663080147e9ed80046080055700549c802a,
  0x8000a7080050901a76501300a9f51500000c807202b1a0002a0800377080058f008c4d001e08000b50432f0805408000df041418802008012791d5cb88048080910300045880120800dff00ab04801e08124ab000398802a08076b5001a6c808208008a5001b6080380a2c1b900001082f808016930d824080ce0b102c0036026fa80478080030102daf88198d3984800082e27b800060354040024a151e400701bf03c00302d2d3c000ed5dee800e25196cc000e45fb6800060804e5f014e4c80280816b4000801a50c00042a6cfc0002086b5f700008080220745ec0014b5aa14001008009850017dc80083caacc005255bfc0022a601b1403e450221c030008017a5001294800c080aced00111480788797ac009008c291700001c800408014e7005d3c801a08079010189408066080386f002cec8004080096b206d6c800608502630001e08008080b9cb0011508054,
  0x8047b10142ec806205d758003a05f334000c08430130003cc80120801727021228806c080035f00630080420800209022944803217528800a608003df02c5ec80ae084690017c01aa98001e08fb38900001c800a0800977008388803008011a101912880e4080001fb9fa008078080025724c930802c0b3886d00000880e2080919900047481e29b0b70000a70077c0030081412f000744804a04aea800040800281006420800c0f26e80018208db802480800e9500288881d80812b7b0008e88044125090001e6e94ec007c46577400560832ae90003d08028043b60003e08002770ffdfc80460810bf500133880c8b7a048003c088f1050000508078902860001208007511551c4800408414250000cc805a0a9200015c29c68800eabb761c00f61e499800c85214f8000c080074b00b920806c056158000c08010af00211080649ea5280002,
  0x8169970000a880c608001330af02c80080801567019d8480163423c000620951c55000014807208353a50000e880180873dd70001a8803c05cef000e80196e001760c83f2f00000481360808047006168822e08006df040cbc80fcb786dc02b201a5500014030358001808043270006e8800408133f70005d08038080c0910005c0800a0800b6f1038248002307348006c030970000a3f28ec000207f0a8003c080ace70026c0801e080637700076c800a0519f0000e080049d0421fc8018080031d00ac5480f6080f2ef000148800601d20400160804c550012008032080c3130005bc80a8088bbc003008025730d969481780cecf40018057564003c291ffc002c16b154004c08001fd86ca6c828e08012b3005c28810a080275507d224821c08004271df03c800608005b37606f08030535ab000480808d79011f00807e080bd5900094c81a4080009d08000b32e00f500900804459000cf48028,
  0xd404b00010027e70002c080066500ca18803a080042d2e82c4808a632a900002080046904cbd4800a074118001e0803be301308c801a01be4800480800f4f0185d88070080199309bad88422080153700b464810208032cb0010d080340bb3c8000e0804531000524822ed2713001740def3800c40800dd3006360801436c6580004083547300009080380800b8d111d408004080013d08f928805408116db0026d080b608092ab00024480400bf5bc0062028f600010031140002c086a4c50001d8805a258b7400066011380070080178d00afc8804e0800aa9006ce4804261b85800442758a00028030d50002008002ef06133080d60804d5900171c80ba08001eb04a91081da770ba401daad8548034a08051250004f4804e4223a800240800dbd3922f080060803e1d00284c80240b67c4000454d6a4001e058c9800620801ff3001a0c8016,
  0x800cc702f21081e40a3ba80054ac1820015608001610460148036080181d20236880601ebb08011c0807e290004308018d6982000240808bfd00092880060804de1009394800412fb04002c0f028c008402536401a8080259f01a1b4803619aaa8005a087d74003608096a90023e880b00802da1028bf882b80451e802ac0800a7b5471e080de08007ed001c34817a3960100004c8f388002a02f91c003008002a500ba3c8006080092f05b8a8801408019a30074808040080017b19650080603693c0000c0801813004b78803c0800175018510807a08001bb08002090118c501d80a1c6400260800bcb2a514080840800a6301eef883960bfe8401ce081028f0006d0800455d658005aa559ac002a080022d00d3e080440823fdb00042880180809a550005488100080f18d001458803c713eb0005a08306a900006c80480bcbec003e08003f50136108088080001d0f98a08038,
  0x803379003a9881ec438c60001a2ba8dc000602f4a0012a08000ef7bcdbc821e0803e0f000d3080ee12dbfc010a055de00042029314001c08023dd00c6cc806014cde4000208085cd000e60800408013af0121988062162404001008000c10800191116245003e08274d50002f8800a246a440008080013d0ba14c8010083712f00041480081d8064001252b7000076080068500957c80cc0315cc00480801f39147414806e08016070584b08240,
]

theorem S0 : RSFrame.seg 52065192000000 52065192997504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410104114514155155555144545555514515554515144145141550004055105544505555044155155554415545514114515054555115051510514514545155544504155555515555155504515155504155555445114115551445514114404505554555555514014555015145544545451555555155545155514514554541554115155554555155115155550551455515155541445555505554515555555514545515545155555555545545555515515545155554555555554155555555155555545555555555555555555555555555545555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065191991808 0x0 D0 7670 = true := by decide +kernel

theorem F : RSFrame.finOK 52065192000000 52065193000000 52065192997504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104410410104114514155155555144545555514515554515144145141550004055105544505555044155155554415545514114515054555115051510514514545155544504155555515555155504515155504155555445114115551445514114404505554555555514014555015145544545451555555155545155514514554541554115155554555155115155550551455515155541445555505554515555555514545515545155555555545545555515515545155554555555554155555555155555545555555555555555555555555555545555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065192 * 1000000 ≤ n → n < 52065193 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065192000000 52065191991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065192 <= b) (hhi : b < 52065193) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065192 52065193 RSData.cov b hb hlo hhi
