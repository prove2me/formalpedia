-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065158
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:33.511073+00:00
-- url     : https://prove2.me/submissions/bc98495f-a6e9-4486-bb93-abe1b4d10a59

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065158. Every even n in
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
  0x800241012a20835c032758001c08002f50050d0806e060b3c0028080178d0027b4801a1a797000460800851006b04801205c9a00056081cd410004e4804608163250001c8801e0fcb9401c808150e30030e480800801e89000a4c803ac26e3800080ac61a300000880060810aa5000ca48028080137b0b1714801e03e88000504122e00054080051b4b1328803c0874ecf0000408024897b68007e07376c00040536dc00360800d4f419a18801a080096b004f948102080018d0a2eb083e808019b50b8500801208017ff0132cc8050071584040e2ed0200060080279500b120802208180a90009fc802a0bd58800201b50680042083660b0006bc805e0810051003b588044576ac0001c085aabb0001388032080159b001684804c0802e070ab15c804203df6800142f54e00022080048b01fb84805404f9bc0024236b7400082e23d400160800161080033d00ed91163c,
  0x2c7540446080d6a5004168800a0802ce30331d4800635a9a8002c019ab0001c0806e8100109880082f30c800be0806791009b64823408940c035a08014e3002b508014083f5d10001788042080300d014bb4801e0801efd00a2c88016278cc4000c0810efb0002c480200800ed51040bc800a050df0000808130270009208006080055700641c806a0800eb9003300800617dfcc000808009eb308d8c800c18770c005889921404a60e807000420882c550000d4800a708318000808039bb002c988034035c400024023b68006611a74400d8aade64005015d43c01b0080038f080060700422d003408408f50003b4806608013570040f880d808002690466688096080f0d9001914805c019c7c004808001fd066d6c803a0807e2f00501080144f68080078775b38006c08032f3000dc0803c080021d0e00388124169f80014a10cfec002608040a300c3a08280,
  0x802e390835088054080022d040b608014027d18001043fb18003008006553a7ce880f20800c310b54ec80221d361000240804c99000b58801208002f500e2bc80b60803b8906c6088100c66948026a04aae4002408000fb080013d024bad00620929a80088af6308005c0801afb001a90800c157be80480026ac8001208001a528406c80165e4658002428ef600032080038b013de4804e08080bd004fa0807c1c51c8002a09d2b4001a0801421003ca0804008d196f000060821208018c100395c8010085684500003c806213c178001608b3aaf00003c801e1061700036242274002c0708a4010e06daf000060c2674001e0d5e480004a806c0002a46a67c002604a9e0002e0804bf102958c800e08005e7002ae8805261614c0084080059fc1f3d480d20800641013e18805a3874740012080129716698080442e35580052,
  0x8020630036d8800c057f0000140201c800340b36d000120801cf90050f48030080368b00369c800c08019a9071b8c803001bf6c0002080002f2843b0803a080017b49d61c803e08000971ce980804c01a7780128080a1e300a508801c0800445007920800c08cee21000018805608072fd001dec808a15e5a8004003337800ba0800fd11f4bbc824010bc840342088062d00009080f00800d2d03cf30805602912c003a0803c3500d950808c044c08003408000ad157cb0800e265dfc0054080017b052064803a0801f7509fee8802c0802965001580802808af30000808013c301c060808208010694635b4806c080004f080008b0af8fd0002252f4001b69717740016080031d08003a1013ed90074080ed55001dc0806003a90000720f467c0114314efc00cc4e3f5c030c40528400520225600002081c4a7001bac8012024478007c0829e790001808024080011b0407b88018,
  0x8013073d016880301fcd08001e080622700046c801608003a100c9c0804a080004704f8d4809a0ac1b8006209826a7000014801207b050003c8944e8007202fe3403b4080118d0018ec84aa08228ef000158800a573234003c0800e17001584807e081d9dd0002d0804e03c5040006080006d667c088008bd8ca8003c08077ef006bc0803a08009050a977c8014261a4c003a0835abf0003f0806e081cf5d0000d4805208000a302373080120800aab0f7b6c809cb73c54001282de50003008001f300de30802c82a01800280648d8003809a3a801f60812c010003e48026080135710d3808034080009704a418800228789c002216abb000e00800823395db080460801b370f48548012080001d08000c115fea1004408114c10001588028080321d00fb28817c080069d017f9085dc0519b8005408008db01a0f0804c79ff38003608110f5004d0480020943a8002802fa180060,
  0x80134901770c802605e178007812b218001e5a3c64001608002cf00db30806219f514000c7e21bc001608002ab005ec880180800409657438803609f5dc01aa0801499001638819e436914005a0800ec33cf1c8801408001391fcb2080e2080026b8c4264806e08028310031c080160806ca10006548018030924000e1833f800540800a7f007ca0806c093788003a190f2c0038328f1c0030080b309003a9c801208004c13cc760802a0803775000734807608017cb13ea2080900800cb356ac0080b002c920050808000df156510820402209800b4080e4710049e0802408001370dbdf8802a2c889c003801d48c00887fc32c002608863330000f880f60c5f2400425cc81800040800c5f2e52408024080961f0010f880080804a7d0143688016020ab4002c08001a30133548018b4d9f400ba027f400016097e3c001e37ce180068,
  0x111a1400380800d7900231480ee059b9801b20809ebf0028fc80940800f0d02fd3c80ea27ff18024c0800dab649ef0808408ac9910000188032080194503066480240806e9f001cfc806c30c3c4018c13fedc005407e134003408027350112ec802a080d829001d58802602506c001209fedf900000880820803199016be4801437432c005e206970038001d1d000662645e4001608000290c9d6880a80800a631592588054080e4af001500802c0819c550023d8802846e0a8000c08000f102ae40800c08002c534b828806604ee4c00260801b2f03731080840acf1350000088100232968000e080067f00c4ac80780806a4b00d13c80061168900040b5c41000543df63801b00800f590271c8800c06add0005c080169300d2f880e27644cc002008001f372cc7c80100802f6f03db0c80660804c55000ac8800849b0b8007e08101ab00173c80be080917b0046208486,
  0x80a67300498c803e080166d00c4b88282080048b05f9e480a608179f50000a88218080141b2344b880240597e00046042aa4003208000c70ce810805e17ec5c0024080013308005d500b8ed0002080faab00086880280801c330d05788006037134002a01b8280080080980b0044f8801e18107c00421645880060802d98003003288800a008090530006a8802a0800bf518de5480120800115071820803646b06c001e080ad53000a9882be08148a300087c8204730a6400980801ad716fc0c803c080c0ef000b1480160800fd1009a208008062bf0002a080109d00298480060365b0008a082ddaf00005c808e72024000e00802867000d0082c2080001143056c806e080094d3ea760809a0819e0d0004a480120800481007158801a08000fb080014b096f5d0024bd99c4002e140730014c08141d90000b880640804c150003f08150038070007408009ef08f6f8807e03e864003001ed54004c,
  0x89cb0b00003c80500801efd000bcc809a08a61650000308032080033d0074b4801c0811cb90047dc8026bca728030629d7dc003c63eedc00460833715000918802607d1740060113c2c00042deea400501cea7c003a0802905000690800c0563b8003c080450501c080800c122d78000608ad64d00003c8018080165500177c80240800823001b6c802c04db2400760262e003aa0806e0301be2c8040080013d0101ac8008cbe0f40058080076d00335480a4028f9c01205a136c00ee08024a1002aa88030080011910d8688054087a617000060802a080631d00393c80068f3040000ca398a80032388fac001e08003a928a1088378080568d008638802237865400320801cb70acff0803a08002e70069fc80300800805002e2c800808000ad50219c8034103d1c005c25e31c0042080083300b2b88352712434002a080079f00e970804808000c50139e0807e,
  0xe3a0800a208065e3000fbc804c0800c95005bbc801e08008537181408074080089b05fd8880120dc0e400100217bc002a080302300384080c60cd1340036080335b0032588048252dc8000e029f9c0024346cfc006a080041b01f6808026080872b00028c801017d69c0050269da4000a0805f570006608024082c1c7000078808009ec4800d626abf40230080cc5900063480849e810c001c080022d006a1480560450a0007c02650805a004f4880012080065308006d9003b4d001e080109100b568800e20749c0006081e287000820802208000b30ab4ec8014080111501bcac8010080085d03159c802c0809f6d004f84801008095b900030c806e08005934b20808004080032900b4188018080035b05f1d880740809bb700076080c45bee88004408003710d11b080360cab4c00481ea04c00600800727050f8c80583d97c40002082214d00032085400568a0002e,
  0x805c09007574810c229d0400180804db3008f948006080e0d700700880080800f595ef3e880400801a2f000a08801e0800bdd05bbfc801a080008b080011b05d839000a0811d35003e0480022f297000b408068d700d0e8800a0803c97018ccc812e2b7ea8003a0800c410ae63c802a080062f0026d0804e0810ca90001a4803e08003ad00609880842fd250003c080385700e248800a0800d3f00afa4808a0859ec300003086f608005d5003eac80e0080188f045a34801e081068d0004788024080055723cce080220f312c00188eb24c00f672a800007a08006a10d4a44801219095800340801349045d8080320800b110475f4801c08001f30182c4800608024af0053888026aa807c00100d4cf4001e0801bef009b10812202564c002408001b7080025f07e0750012082c94b00008080840802fe700056880360806c5500032c80342eac340002080d3870089208010080000d4e6180802a08044bd005a3c86f806c5cc00a82000ec008a,
  0x80001d0bbc60800a08001390498548026182fc00006080d01f00829c80580800eb900642c801a126cd0001008002ef3d8990806013533000720800c2f02dedc80420800133067188804a091624006008300a10001548036084f680018155638001002c958006e0809007000374807e0515e001d4060808039c080919d001840835808009710111308014080fbb1000148801e08018df00889c802893e6c4007808038b702481c801409adcc00407fee4c004e3bff88002a08421c005a08008c32d94e080080801edd16c5b0803a08138ef00036c800c0b2b9c000e085b4110000388018812a5800e2080c623008664807803fe040038066cc400ae822cc8010c0800ae500a560802a8207f400420804807000438803c0c20100002080afab000b3c8210080114709d33c846813912c007e37cde0002808034f10661b0807208017e92254ec8068,
  0x448298004608002d7011e2c804807785c002a081f7ad000138804e455dcc0030082baf30003fc80325392d800282fb72800020804bad0005cc831269e0800034080320900c0a880860814a350001b480760800989053be080a82942d0004e0c7914012c58a40c00740d150c001ccd23e4002a0800a7b00be38806206b02c006c0803437013c04800c12187c001610e288000816c208000c08068ed00c2208004ce32c800022f786c0012026350006a7f1154001e036ea0038408000612a961883f8080e94b00129880dc0800b5d06d47080500803dcf0018b0801c08001cd08002a1012e290020b10878001208000bf0b5c9c8004078b1c00081f5f0400a007b87c00180801169004734800e08079a3003790803608f962b0000348066080682d0018088060080163900fed8800c08722870000808016d4becc0012053c700008,
  0x80101f124e7080060800907ccaf84814a326fb002fa3f44a400a008040430022ec800e080164f007100801808007ed007c70802401a198000408000a71927808092155c2c0240080778100d87c82ca08005cb008008801c08010a30020708014080602f022438800a026154006c0806f8f00594c803008052c302b3448024080443f01e9b4807208032cf00105080360804ad50026f48030081241300030c801e0800139080013d0222190026080b8eb00568480100692c4001802ba04003c1f5eac0054080685d0049ec810a086f78001e0e05fc00be21b8e001281b1970001209c55c01861baa6001e6080727f00285480a02cb4f40018146a0c002608001c102bef8801c35676000240800dab002478800616bd2c003cc7ba14006c0800c73003b94804818854401260824ee900006081640907ab3000028828e0800eef19fd9c80543086ec000c3725bc005a,
  0xcc464000a08001a300a980809c4dc6e800aa2832ac00ac24f0cc022a08003d1830f08809c1161b002fa0805083000784804e080005902eb8080340801a6b0025c8800c0f81000026064714000a08002ab226ce0807e83c364010808070ff016cd481e208567c70000b080180800115080011903496100240802225002f78807e08018a7008714805e228ae00026378844004c338d3c005ab4cd980048081772b002b98800c1178a0000808134510004108016080033700e1e481380d06d4001e0800125575388800802f368008a0804c67006d9c80644115f4001808005fb0135e4845c08009eb00387c80303b172c002c0800dcd0a3c0480060802b27015160802402211800240800f310036b0802a080c5470001dc800c082bbc70000f48082080035b010ce0806008000fb9dc1a080021ae09400120806ff1004bc880160813e910029ac801e7cdcd0001a0800b3f04eb3c8036,
  0x2f3dc01765ca23000d0b196900024230418001e0802e8507e4ec804acaa5e800465b51a400560800fa3304b40802e08073f30006fc800e08b5e8001605ab7c001808427bd00024c801a0806c7700084880720aaa1c00100800bb9017ebc802c610324015a1043e800180801c550017b880124aace40002080011b1e2590809a08009ef0d2d2c81320810c3300217882f608085f90122e48060225d24001e08002ab1a9dd08016080026906273c8170025afc036a0801b2306a5f08008080139100e7e08012076844000664dad0000a2aa41c00060808af1010590802c5e8ab8000a1e63cc00bc238b3401200823f0b000104803a03b6b800fe01d6a4001e0359c0002808000653e6130801e0812907000684807808085ff00687c81b64a9c2800620800dd50103fc801e02fb180060080023b029a8880b8143ce8004a,
  0x7c9d6c0010080ff07002754801817f45400260809f61001568803c08099c7000230803008001df18ec3080223e553c005a0800577003738802476c470015010000671ca190810808003b912276080f204246400040809575008f1c801e29f6b800180807a6900022880c8099bc8002e07c1ac026a0cc018000808004b1007148804e08004fd01f81c804601c230001a8f729c038859279400b028818400e4080103f0264148060024ed4002808006550341c480667ba1880044889040006408004bd006df880140800c9140cf1080540800d3d0f5548801608028d501d4b4813e0800167080023303db01002008000a3029b40800601b74c00820800011285ff0808408004fd07da488012082dbe100012c8014080215f001e8c83c008108df0007e480c6080dabd006af080283a0b0000380800d3f0013908046080044900fc2480a8cc59940048080002b2772cc81d408007eb08481c8030,
  0x37e78008c08a2b001aa0800cfb49a9fc82d6088a90006c080052f0063f8800a080082917ba0480900803b7b017eec80305034e4004e0816105001998801e01c0a4001a08086c5000268838a0801675003df48022080103f003120801803d0b00020082dde5000050804e0800d690023a480ac08006470025bc817c080028107bc14800a7c9e30003e0803401008a1c80a61d4cd8000e0800a3d0af87480168aac200042b9e7f4004e080002924c0008060305dc0004a10e02c008e080100323b7708224080037116dba8806a1c33bc001e08003553d2cd8801aa3c85c0034081fe1d0000e480504c592c003c0800d0f1bc46c8010151a64006e0800ef902eb8880642a65400002080203307e5cc801e0800e09013d8080460802273001c5c823c2875b4001e8d85c002e60800b51002dfc824e0460580046080db1d00225c800640074000140801ca502cb28802a,
  0x8005570042f0802c08006550d3468806416fb30000e0801c33000a4c804808010fd1a6a4c802e0880680002086566f0000348046454c9801326c7fbc00681da364008e2e96f8005a3d425c00b0080f2bd003b2480160801583002f888012080008b08000ef0215ad000803fff4001e08014d5008e18801e07246c00100870e4001227865800e41e02d000020dfbdc007e01af50007802cda00022082682b00041480740800acf209594800c08170400340801f91001d64820008004e101078c83c04cd87c01260804efb00120881ba0854e4500003c812e08021e5000968800c0824c0004c500898004e0712bc0048bc7fb400140802089040754801c0805d67001254803803b65400240800029a35e448036022288001c080012503f6c080240adb980024424e900030080098f01b450800c080503f001188800833d6880010,
  0x8108a7004b38800a0800859002a54807e12b9e8003e043c7c004e12e26000040809d1500067880267b0394001c08001072f8f14800c0804633011f34808402139c008008012df000d7c8114da4a7c016e0b3e9005f49e6458014408005fb003c80800ac3a944001e080051500765080600809e230057f0802c08019b100105880160527940006080059f002b20804a1f81cc002408071590002bc801c030954001e080037701c050800c080044f11dac880442b0fd0001eab41fc00547729e4001c1b1a34001808003d702679c805a0698d0003c15af0800f60256d4000e0873679000070800408005cf337038800621c8dc010a0815daf0002f882383e8ff800a408010c1001ff083e8080264b024b40818c02266800480223080048037008000608002571d9604803e02b7000004080358f00b688800e0800ce387676480a6,
  0x181c7c003a080003d82de3880306a042800a8080040778bfe88036031a1c005c0803bcb00a99480becfd5d8006e082a9970001b4809a0800f290db708800c08000b5050280803608002b3080031301b21d001804c1dc0072100001165ca0081d603f31c004608694b700013881f408002a5068fe0801c0804e17000708801205018400321b1ba0000a04cd6400240804bdd008ae4801801f3bc000c08001f302097c804e36c1e00050122ec0000c081bab1000118800a080612d00030c807a03ae20006aca0fec002c340c0c00a2d6bd100022080122b0a3e24801a0800d0f11ac6880580801b410010f8805608009233c3a4c80fa08066eb0177d884740800097d5f900803809c470001010491000320800f470145b4803016150401900800409696ad481c8100002514b97480060803707002fd0808c08eeed3000028800c0802273005d4080d008000d3023820800e08001fd0483bc801e,
  0x8bf500024081da6700031880a810f96800480838ec90000a8803008005ab0dc968818608006833fc06c83f85e8884005208206470000788018081302b001008801803517800740801c09004b80807848e05000b85f706001d6315d3c0010041e2c005408010fd006c3c8060080048b09150c803c08053ab00f90c8054080013708002a100ff9d008c058424003608015f7000e78801c08026dd0095108014080004908000c119ca090034080033d2d2880804808001bb0db0f080b4080d7cb000dc8800e0801a870a6d14802808002096e349c8146080408701aab08040087cc39000030803e080037700c634809a085824900006080503196c0004c0801d750c8898800e05f3cc0028019a4c00780b86740126080146b011880803208003e5008a2c849e1f8e20001609498c00aa08005f3008d20804c080e4eb001218802a0804c990288fc81701be3fc00a2086e449000050803a1816ec002001ac0c0018,
  0x80d8910001a4830208001b7080029501dab103101acf1000b40802065004578801ad0b704001c080385f016c5c801e0806859004aa0800e080051713c8ac802809283b700000c8014080219700154c802a26c888004601cbfc004208000bf04b348803208001a503ea9480a80800e5700ce3c80a00800a2101e2648174870fb4000e08017f3034f90801201c45c001e0800aa900df1080524a139c00560801625002e408078085c57f00005080666208fc004c08029a70005f480660807e0500186080300de540006e27805c060039cdfc006c335bfc000a08d840900004880560821c5300016c80520801a2d000d9880e630639400ae11b300002e0816c430025bc801208643f9000180807a06e5dc003c18b99c01924de850000608003f10044ec800a03c090003608000a708004090354250012046140002a08003c70073bc801e081e241000210803c08007c9002c288006059afc001e,
  0x5a21280004056af0000c080848b0059e8803842efc8000c04ffd0005805730000983080b000a00802851000d508038080bab500016080f408001f3174408838077c0c8004008a108005c2f240000120801a3500500c80be085057900012080600801cc9000de0846403e548002a2da664000a08005816debd0802408003e5008fe88018524b9800540800c8385bf30802008024fb00e290801c092958000c08000fb1098c0800203b2fc000c5b2ca40046080026b0111d8802408004fd0800727005af100140924681000028805408004b1049d00805e081e8590009e48038096970b00002c800608014a1003728800a080012567508480660800e950b89f880ec0800755036890809c081880b0001a881ae6eae9400f803bcd400166298e000501425400004080d18700436880060733ec001208002dd07ccf88038bdb78800520921c9d00003c805c078b6c0094,
  0x8864ad00005480500342ac006a080025904b96080da080032b10edb481ba02212800a20297cc009240da1000fa08017270064a480b6080008308001a501c391000a08002f907c2cc811003358c000a17d37800c67b8cac004e0841f8f0000c0802c08005e72269b880c0082f10d000068804e080d981004954807e25f8b0004c080821f005ec880860800db7114c74800c0826b3700080c80d21000053ba7430801208103a30012c480360800ef90013a0811408095b70006588004057e700006080012500faec804ac01690006620d58400a0b43a740032080008908004eb03e2a1001e08001eb0398bc810873a96c01c617aac8020613b1cc005e0800f0703a5008204080071fb826a8805a080001f080015d349eb5000205e6c00060111880009005606000e2080134f0050c48002081acef0006b8803408011d7031230801a0277ac001601e0f0006c0800095d16298804a0ecc740006,
  0x3000003595c00c01808003371f953080b608008e1002d4c8006054448001801dab8003008002570394e8800c01f8d001a40a5e51b0000088036092e12300001c81260800053072d10810c0233e8001e0283d4000e0800d8b0fd4c0806008005bf002a8080460802923002b5c803608010fd10e6a8802caa441000de0801d63000a64801e080007f09945880540800607161f30802820000077d5bc0806c09cd98001e0b99ac003e047a1000604f64b0037e05d514018c080039700ab04808a080144502c9a8807008012792aad2880026dae7c00486a3d24001c0826a190008c4805004160c01a202ef68001256bd040014176684000a0803d79032ec88036080074f1a5efc8060080bf3300402c80f608007090450c080d201e174014a48dd58001402c7a0001208015432722dc802a08091f100a138802e0800c73001b6c803208017f5010fb8816c0804b1f001170801e,
  0x800959013f5c8012062f28001209180c00aa0804d05000500801c08000c50188e8801859f838004809a188001e098bc6900002480a4081a0fb0009ac808e1df448000c085e0810000308084080bef900244880060816255002d3c804808003290f861c8074019784003604fcd8004621ccfc0050592f3401560843f510000808058080a6df0061508008261c4000a01d8080000c0801f9d012c188048aff8a80060080493d001ba88054080189b0054f0800e1ced7c0040679824003e0385280060096f28008a58885c001059c544004e08000df080012545adb9004e110bd400da0813139000ba882620cb76c00787340ac0048081b22d0000b4800c0804bf70062c4803e14756000540a9bfab0000088078041db80090080229d003248803a0c8a3c000806913400a63cfee8018e08003b900969482e0ad0274001e,
  0x206d3c002c0808ff90002a480460a2ed000360801f391611fc80ce0268d8001e1c2a9c0028196e24003249e8680186080015b0549748132155668015a99c99c00180209c4001a0324100034059f28007e02db64000c080019100acbc8068080015d327d24801e3cc2780292081ba3d00008481323b9d00019206b5bc00b410ea8c003ea416e8001008020a102f478806e08007e1003cd4800a0802209012948800c088d100008061f400042080606b00097c80047595c4004a08023830158e0801e08034a500050c802e0bb57800ce08002ef08005150061b50006080a56d001220802a081102d003bbc8006080c62300110080546e754800b20810d63000ce4806e0219f8036008007c93668788004066db000a4080fceb0004288030080a6c1000b688022080089b181584808c08035c301720c817a476548033c0802d650838608022,
  0x808c53000414804e5ae7f0000c0800269191a488060082df0b00007880300a5f48001aa2456400e40d89a4010c08010212b893c802020ae84003a520350007201c914005408020890302c4800c0814a13001a7c808c18fe0c002a0878ecb000020807814f090001c080006b073668801808002d7c38a78802421c3c00014080c2030005c880940800061178cb0804a0801675014fe480d810933c00ae57b530039605afdc026e508a280048080112d37abc88012080155f00f9e48026080404504404880040801c99000cc0801ec788c400307b0ccc00300807121009aec805008003710d6f4c80640802add0655a480620339b8000408024d70009908006081295b0001ec803233d4e0009a093f76900000c827e1dad30000a09a3bc00120bb128000e0809c0100219480420802173001cb88024082528500115080460bc5bc00f62cc4780072,
  0x80094f0075f08006080069d01b20480380800d0f03b72c80f47d91240062080756b00ad38804c7df9d000141050880016080526101359c80803c1034020408017330020cc8022115fb0001827fe40005c032198018616523c01c8080112d0f718483c46bf7fc00aa23f330001c0800dd503ad588008109208002a0880b270000348016080028d00b71880061402bc0012cd1ef80050064a1800160835a400127250e800240806053007f20801247c3ac004408064750002bc80ac08074a700186c8198080184d02fc4c803ea3eaf0020a068af40072040e2800c00800f4f0021e8800408002830338d0800608018370f9a7480120804451001f80810a55abc4001e0826fb7000df0855e0800905031d8480702dbff4002a080004f0b94c0805608002cf196154800c097616100001480520802b6d008f58801e0801ad708115c8024019d040024,
  0x882bb9000048801e080052f02b79480360855ccd0000308036047b7400127ba7a0000e1b4b14005e0800a811a8788800665109c00062cd990000c05305800200800c0700582880040801c0900d770807e087039d0001d4810a401000009a3dd364008a08004cd010668823c1222c0017a06676c001044b5fc000229fd880052181e3c002408054f7004b0c80200802a2500143c803c020ecc0040c6feac0012082726f0001208008089e8bb000050803acb0094006008382e5000414806c0800043080061f0700d504a60803a130005f880520801b3700a7dc80300800593c08a24805602c918002a0820e97000104800c0802cef000c4c802e0800c77002a00804a082ca130004dc808a081112b001bf880dc173d6000a208319c020a0802cad0041e880c6080854b00042c806e08001f704a3e080062f78740042a99370001e08001b10c788c80040835e01000084801e,
  0x1ace78001208018e50d72648024081cdcb00037480160800355960ff0807808002f5098d00803c109b1800800806a750063e8803601a0e400060800be9a3d2d0807c080006d02c56880d4081e00b0004f0807c08155dd002178832c0803be1000460803a08006f123261480560800373bd320080400800a3d18018080b60801b31071b4c801c0800cbb00168c80381ea18c0036b4b500002e080020b1ff13480268f4538004e72381400341c197c004408016f927c5cc8142080046300b5f8804e022d1c003001d46c001403b47c00d20800a6f009c80803608025930d1f0c80101ffc8c0038091be9b0000348054019dec0196115c50000608b78fb00003c802a68e230001406eb5800780aff08300000883842f239000de75c7b4003050a6dc009c0801723018404802208001e709859880120bcbec008a0800e870031e0828a080064d00aa44815008006a309f2bc800a,
  0x801ab1004d4080304e85e0000e0ae2d400120802d3b03c560801c08000b51b8a788044084504f0000e08052a53b4c001208005090800623002c29001a080033503227c803008075a700025c802e09bebc30000188066080118d03ea6c80260824f650005308064036af8003208003fd080051700a3c50028080aceb00bb7480a2080003b0d917081ec14f38802ba1317bc005a08006a30057d0801c08088eb0007c8820c0800a75c7c70082e60217a400084a17f400d0080094f0619a4800e52bd28002439e3600064085efeb000078800208015bb001da4801209e6b000220800425db5b74800e4efef0003c08007b5850b98802e0495cc000628ccb000540800503019c98804a1e0034000402a30c003ec7e290006a0800fa3003264802603487000460d128c000c06afa4002c08002bd162ab4805408003a90901848066080a577003b6083d6080092b03090c80a8ad75dc000e,
  0x1ea800032a90c340036083e9d5000110806608005f30ce464802208004cf00462080da0800065080026524325d008a02a0f80334080008b03f570810208001f30193748020080011901543c8072850708000a08025070171cc801208092ab0017d080420ae174005a028c98000c080003d0783c080da310a14006608002ef07f940818422c63800c2b535d401c20809b8d001210804808000bf0d20e0800aace60c00620afc48002403808000a0080035b00f9c0828a082ca530000ac805e080013300c090805608005b309711480d8080013d0547ac8082080074b006e10800608013c3001c5c8098080438d001ebc81480800dbd00684c803e08008510b5558802e081c30f000954801807d2d4000cd0b3b40024080524301665c80360800119019770800e080e83d006b5c81ec03127c01bc048a5402ac02242400e8080109314f1548104080658d0047a4801c08001bb00ae3c809601c4700018,
  0x81406f00045c8006080102b004128806208016bd0041e4811e1a629800080800f2500341880700800c0b0dd35880540ff600002c167918008208007eb0090e4807e080b069008388811cd525d00178082662d000180809c082d8090000d880da080f74300016c818c1699f4009c080e1bf001d8c815c0809a4b004e148006027e8000a07113c000326eddfc006402ae4c002a0800115057e4080020800761024ebc807e08024df03004080100800cbb0298e080a80806929008910803c0992c850000188012080060d00515480320818300028063600017040d0e0035e03fad400020805b1f011ae08046079aac002001d7d400060808e75000b18807c080052717f19080c80802141015700837e0807cd5000b8480600802f0b00246480220561000018080058100d050801a08030c009a080c3a7002e388024080019108a12080380829299000490805e0801a3f004e6c805a080033d0048c08060,
  0x8005e7027bf880602cfb78000a0803b89031efc80de097d580012068d6c002a453d80005608053870211e4807209660c7000010808a02ab8400f008794fb000064810e0370a000900262c00366080075500ea8c80cc0e06fc002e081cc25001500801e08809ed0000248008080018d08001cd069275004e0806ebd003778824c0800d85012c80804008003357a9700804408003fd02028880160802485002d24802a4d6b98006c85b360002a3f60cc0042b0650800300800bb9ab66a880360ff624002a08000b505a9a880060823f9300012c80f2697748003a0bf87401700800ef900955c81bc07f34c002e08007510ff2108020080164f04ea70803c0801c09000a2880220809e1700018c8026080dd9b000148800c09d3453000010804c08334b5000168806608015911cfc2c80240807277010044807ed0a4d800a8049f3800bc080144513bdc080ac0800acfc8fdd88056080ac45001444804c,
  0x8001750147848066081f9d900019880320801ff3130f0c806c01df8c0012080191b0752d8805a08003470085ac821c30523c00669493d000480800acf0e37e0800a01b30c00120800d8100bf58800808006c50ca6e8807087dd2800783b7348001e01acf400322f8a98001c0800bcb0f267080500847c45000050803a135cb400480260ac00ae08002e7553590808a08011052d4044805613a410000609596c0324715b040028338634002408001f30664748006204798001e08188ef001cd480020812973001d98824a0800e09001b54800208642e30000a080cc045b68005e083bf1d0000cc800e08056ff000290813c080222501b3488416080059f007f3480100dbf9c00180810b13001104803001a3640026080024b0073f08012d1303c0088104a24003c080071f615f84801808051c102bddc81860beba8000c0800dd5078870800e128e6c0096,
  0x80006b080011909a52500664889b800de080db550009e480603e6d5400a478ea64003c08010c90042d480120800e3b001ac8804808176d70000e880ae1782dc00040800b57067e2480440807db70003d480ca047f88004408543eb0001908094080023900a6f8809808021fb025288852c08010bb009cc0802655aa74000c080009d027994806009bb08d0000148120d159c400220800ad90057d8804e0808b5d0017ac80ae08016b507c260803272cbb4006008c011300001480de080023b02b6c0801c080029508ef0880e42742c0000c08023a70fead8801809fc4800240801d6308c190800e96d22c0088084e75b00030c801218a320018c09f648003c080017501e990809e19106c000a0801e1702370080020800301080067f005775003a08002770447a8801a40c2dc006a0800647003780804e8fa66c004e0888c5d00007880ae031b84053c01fa84001236f610000c446ed800b2,
  0xb5fb0007e08002bd0e6c94804a0800a3105a100803c0c1018007608375ef0002348012977778002631ee14006a6c8b9800540818ba1000bd0801e2f6f4c00181371b4003c04c0ec016e02dc9002f43256380008132098000c7d44a0000604278400cc081c93d00100c8004080050900bb5c800e64f2e8006c430e40000a798ccc000e69dcd000b2299ed402b205aa680012080010f132f54805a08004cf02eef08086a9c3b400d808001cf00b39c800a0286e000d2080155f004ac4800e3dd4e000600800b6f047c208016080125f0b7984804402946400520803401000498802a080023900786c802c01bc340024a4fc7400ba0380e0006c0804db101c718841208007bb0b48ac804e0b4228000208000d3080082101b6d5001c019af4005a080013901888880d402017000b20867bbb000024800c,
  0x8073930135f080a2760c7400e6080065502650085405ddd80002e080955700089480121692000062080c7070082dc801c1295c4001e0802ce900262880320815d85000ed480400af86c001408002570be63c800c0801e2b001b6480a68b41d8002c08024d705ae00801008007db6bbf20805a043d6400aa081686d0001188118080010f037938802008000a308001a30ceae9004608180a300096c8060080085300ed9c80b408000670800175067d4d0060081e4d9000084821608017e9000c7880ba0805a4d0016d48266083559f0004e8800c0629300108404ea0018008011ab00aa6080249b4298002205967c003e080109310538880700b88480006081314d0009cc801a08008efc84668811e0a8d2c001408000b308000e92c250500520800e4b0d92f080500800fe943ff90802ad50404002403c8840004051eac006c08005657249ec809e083fe7d0002a8807cc0d62004b8027cb000120808a4f00689c805e,
  0x802ce1016bc485aa0803be100eb088026080cca70003648028048414008c32c48c004696a698002408005ab04c1a080541c2f4800740800db71c6bd0809c0a0aa8003c02b2e000640802a55001a5880fe08022090286e4802a0800ae506bdc8806c5ee9500052080038f264e04801215958800c20805eaf0002b480101e1d7c0014026ef4023203abd800780802cdb0028c8835c0886677000050808e392ff40002194450005e028af4001e08003fd6fb178817603e45c002e2c0910002c080279d011188800c4c3c000006080264b064a148018360f34009c09cdbb100001480ae1fbef0003a082ad1f000114810a08015430012f8801008017ff00199880140800425003ce080120824a2d0000a4803008458830001cc80902fc1340076aa3fd0000c044b6800ba080032901ea8c80a441a4ac003c080460900032c8006080011902e0b88034,
  0x502ac008854c324001405164400d2192ad00246080035900f274803a05901003fc080a1c5000438800e0801fff0536e4803009a67c00d211de1800d8b6d29800420800949015794802408000592276bc8058119064000c0843e0100003c8096080050306de48800201cc24005a1249d000300802ba30034d0800c0421e800100800c6d5318e8807e0af434001e0800335080038b009ae1006e087229b00007c8004336984001e080023302f3408038080061106e99080787ea2a00028080d78300081080060804be50060548012d11f60002408009fd0b3478805a2ea2a4003601a86800362b70340008080017b03ce2480844b6d5400285e5d8c002a0797d000260616dc00163825a801086f2718000c080083f221190811c0b712800960800e3b02125c80a0080391d00084c805a0801f910319f8803c045de00032,
  0x1000017132e1080541297c8005a0801df90a644c8066080125f016c68802608002510800269007a0d0070080ef9300086480120543d80014080ac390001d0801202d76c008a0800a631c89b8804c06eca0005013d980006008809930001408036085ab69000034803c6b3ac40028080a32b000bac80083d120400060800e6b287e3080100800bb70fc6f08006080121f00416480b60804955000458808208009eb9c2d24801a0802ecd00fb2087ae2eca040032080120d00206080420804855028a14803027646400400801a2f003bac80383944a4001608002bd019aa08030080122b038e8080200801a51145640809004eda000181ba7300006084b54000a3315f00042b424cc00028b41e800660b36a4004c085f4d700003c801408000df072934810c084bf9d00008480182a04ec0012080128f004dd080084ef8c000240802a2f02fd38803c02ca80002e08003470ad304802c,
  0x4b37b0001e082e151000b4c80180819303000b948008568a9c0016080015b00bc5880120a19dc002a090de37000030807a0800bf50037ac801030eea4005415216c0018080380500723c800c083e140078080026504b384803e04978001660257c400fe0ba0e8010e86ef9c05ee2ecdc0006c082a8e7000b68808208324fd00012c800c08006bb4a4a7480500276f4002a080738d000bc8802289c2ec000c08000ef1cb114803e0805111000400800c080025902ada880224dbe0c003e03ebe8004008cc50f000018800e08032990027dc80100cd2fc00062c33a000540803a6d000468807208018d9004914802408006df0c1f14804215d12800fc0859635000030801208214cf0001a4801808002a5052c2c803c51567c001808000ad01806c80321b88d000160800c07062124804e080d9a500172880b4080023900a0808366dba79403800804c6100031c8112,
  0x801c3d05f3ac817408505b70000e480020805639031b7080543929f8002ab49d940030080139d06b09c8004213a74004e08001b7406f5080203d6ed0001e080a6ab000b7480d00801aab002c4c8002121ff000422221f4018cae819400880802ce3002094803208000e9080026501112100580800c6100ebb080d805ad80010a097dec03dc08108cd0000e480ea2bb36000ec4faae800723209cc0012c0b2000004080099b12d2d880120801d63002fc4801e080052f03a968800808019ed003368801244162c00520806f9d0021c080480803acd000cf08050290470039008052c901d0f0802e0a98e4000c0e429400020800649552e78800a0611c400900812fa300018c80cc0802b97000984804404354405b22c15c00034080007108000df0352c90014165a30000c06a8b8001c1d9520002c049028001c0b83500044024928001c,
  0x8029bf00b9a0805c310198003a04043401fe0b94d8005a04bbf40260080281303c3bc80184eaacc005a084e9370003e0802e03b334000e0272d800460801795010ddc80200802ae308eff4804c146bbc026a080a5970050108264c9c9a8008008002cf10d0f8804609431d700000c806e08001150211c0800a0876b4d000024805c080002b0800481165d3d000a03eb20002c08007f7008dc8804608004453c4d64805401989c03120801871084510803008001510800709010e91007a24ebfc00240800a390058348076063eb8000e13b1fc0042080694f01c2f8800c082b9cf000190802a43c1fc004c08005275b6b3c802c18fa1c004e080296f00d25080300932fb500001080160800409019d34800862aa0400422049700028081802b0017a083b608012b300877c804cbcbb3c002601e6100018081695b0002e0801e2b93fc00480d2e8c007c02855401b0,
  0xafe3c027e08007cd1c5bb0805e28625400240800065080015d079af5004a2c79b8000a35e34400380819b3d000154819222ced000de5af7dc011e0809a25000528805008001c1009b7880c0c26bd8002414ad10002e08000594821e480120800ddb120870807808007ed00696080121d44440036081ac0b0009308102080ca930038ac8044082536300067c803039a3cc004c09c6f9f00000c80d2b02ed8010a3155ec023408027170fc4e4816208029d70017f8800a5efcec00608a74ac006e0816103000218802427dd50001e063a9c0022080010f017af0801eae53ac001826d6fc009602c1a8031808004a300fe88804e1c178401105af15400580af584003c08030550071dc808c772d2c00180809ce300361c8012b121c8000a75bebc0020081007300047c804208009d9007a0080100803455000f60801a0bc3cc0046,
  0x61dc800188183f8007c2af1800018cdd190001e1d93ac005a9a1ca000020800c111987f4802408074a70162ec800a08000b501590080660802b69000d74804848d1340024220254001e080042d004920803e08003fd0800409011745002a0801a17002ff080f619a744008e6d3b78003808002c54a5b688034100002fafd25080660801b2302730c80560802c810018f8828e082c20d0007f48316b14290003e080300d040dec809a0800337258c00802008084000765b70f400240800c91056e44817a01a4a801860cc17400021f3fe8004208009a3003cdc801808011a50508b4807808010c102209480ba0255d00022a73034001e08206270002108092d046d4000a08001190223f8803008020c506e298827608001c90091d4805c082ad7900008c800c03977c002404309c001808df6a90000348052081fc1f000a80801e0a7c040050082195f000314801c,
  0x41c4e000ae01e14c00186f9364005e08027b3003b288008452248001e085a0670000dc802808083d700038480020805abb029d688030088adff0000c8801e0b5874002808d2d3300003c802a02d55800ec0800cf100736080ca07173c001208013f90068b880140c56800004080560b014d18800208a8e830000bc8024080061f8999b480780bbabc00de48d880006403edd800240801139215f1082b208006650027e4805408008ad501ef4853a4218f0000c088465500010880080819a3b000f2880b256d7740042459720004a0937a1100001c8060080108502d47c80460807bef000c00803c08035c3000558801a0355ac00300800b030051dc802a0a1ea0000c01a098000a13416c002a0aaca000300801f75000e40803851641000182738e00012082cc0b00085c8036034070013008002830ee770817c324f0800cc080bb1f001d2086fc,
  0x80038f004e7880080801d950008a8806008b4fdd0000b8802a7d00b400347698cc000808000e908002410231a5001205f73800282b6c08003805aa48001008058ff00985880a4064ca000b2113de400085688bc003408001bb0e4114809859efb4072404362c010a080214f002d388004080121d01af70805a080109d03606c800c08027b9065e74817608ba64f00009880482247c800040800443491d60808cb84038001c08004ff09e2b0802608053fb005f8c803a0805dd30009308002080649300193c800a0800aed0128b880ccc9ba60000617828400200823b0f00009480a203673000dcaa8578004e080035f006b4c800203f628002e0466a4005408006a10035c48024080005309324c802c080581500cefc8082045ed000d8080141b1b9ea0800e1e18940022080e94b00018080840800a212504b882960801fd3026e3c84ea67ccf8008a08005f38a912c8002,
  0x211ae801bc080011508006a101b541037212741c015ec00020001808fd003000010805aacfa2400100bc39400088d56740012b64158002208202c100009c807e080009db23ab8802a0801c0900165c81220a6ce3700001080123c51a4001e09353000b4b68d4800580801241008298800608002cf00c7448044b5a044000603075800060800a8500203c80360805e7301ca80802a082af4d0003d480a0b199b4033e080009745ea708016bc211c03b43d980c002609fc10006401bfd8000c08032b7001ef0801808002ab5af480800e0807195000a9480be642c4800140807d3f00a4c0804601bfcc003c53f4fc001808269bf0002dc80240313d400aa080460300047080049d5b280014080031d00df40801e0800101080019901276d004605b038007e0800dfd006fe4800e0800fbb01562080060805a950005bc800a0813a8f0000c08050080023b58a0e0804c,
  0x6cc310002408083ed00032880041f1e200002080084100a21c801808011ab01715c809c08001390800443027ca5003cae1d5c001802bc94001c08005290036548056c20d68005a0ef8540070080024103492c802a0aa7c00024142098000e070924006c080634100215c80ac08006d3028284802a3bf3280054080a423004d10806884e1a000be173b14000201b5e000a801b07000660807d750022cc81c0080280d00a374823008004cd03177483643adbbc003e08001a5037a60801e0840927000454806008005e765ba3c802a08001eb009470801c0800e59004f9880ea5b7d84004e08003cb00511880120801e0100710480060801d63001a58801808002a50169f8811a08001a30092048014080ec210004c4801604fbc0006c08000bf01b2888084080073704386080020800dab7393b48006080014b08001b10728310084031e8800120804b59000f1480180802e1f0006dc8132547bd002ec,
  0xd069c002a2d5c60006426f7a8009e11059400ae08015f709224080061f843400646a629c000c08397e100033c8002081ddeb00049080066c6de4003c08001c11842dc80760415e000b47d6028000e0801981052aec801008007db11f33480cc08112eb00039c80567abaf800880685f8014428e72003240803bb900046883680806db1001708801e3d1354001265f2b80010c2c118002c08053ff003fd080b20e35bc00c63603000032080be2100020c800c08003f52832dc801801b5240030086f76f00014c80480802c9f010894801cbb1574001208022b708c4d880aa01c3f4003c080b8bd0088cc810e0498e0007c08dc08100001880240804c070100e080bc080b56f002368824408024290568e080f00800b474a3400836ca765c8001408000d34eef00800611ed74005801cc2c00363ae018006c08039bf0591008008,
  0x811767000c9c802c0800f7f17ff2c80060830c670002b0801c08020650dc7e8800208090af001e44801c0818f550001bc80501900cc00480224440030260edc00160800a1300de0080240800d8b03b088802a0615b4000204972000a8080015108003010362b1002a080fa430005cc80060d8130002a85376c000a0df428014a0804645031ecc802406476400540823af100006c801406ffec00060819edf000ef0800c08001df08d298801ccbe8c0001808068030014d080127dcbd400180800a9f01c0a4804a080071f1062f8800421996000a808009f52a4950845e08b024900009483fc080f38b00067480040811629002e8c80420800053152370800e0801d53046bec801c08000df4e93b480c005fc4c002a080083f014b98800e0bdc1400544d36bc004608cef8002a0800713004404803c08019cf061a34805a4c7bc8000608c4bf500003c80303ca7640036397d400026,
  0x26811c0102080c5a10007208032080021d010db4801008d8b7700006c8132132798008a0ac145500000c80aa08020770d2130804c08008ad3c6d688072529a64001a2b4420000608002e703d41480b2080351703dcb08020080033503a570806608659f90000348058080033d080067f005c9500e6080079d01259882c408018f5028ca0803408121b7001c9880a8080370103a848800c0800683418110803608008e900591c80181c7a6c00060d726800720800407004d6480780808e9100f9b481645a4a3c0012081dea5000548842a08385cd00009c800208023ad0059b080540800185052748802e022e84000e05b390000a080247f00732c804a080492b00036880280800e5d0023888024099810003c08011a5017e98801e020b2c015008a36cf0000b4809e08097d90008e080040b8458001208029c3000ec480800803037005cd480040801087016104805c02753c00e403cd6c015c08049df0137a485145bf89c01bc,
  0x802e7f00264085be465b34003c0800133080013d06a3bd00680e021c00400804603011b8c80020808b070016d88090a02b0800a207d97400908531fc003634649800f00564880022080944b0003b48030cca77c003c0801a11007ecc801e08007eb4ff650800208000f1124de48006128740008408009c7006838806c129560000c01df38000c0800a7f048c70804e41a8fc00160572b801ec174ff0006808005271384c080068a7184002408002570206d48016080ac5b00054080ba32883c000e0802c5905f170811808000890dce0080384a755001440ab098012008001b11b5fa88052080758900ac8c803e61de5800606abe68001e08001674947c481b09983bc01b6bb1b60008208004190bbddc80c6317d3000060dc91400300804e910029348008187784003408004e10c8184804819ea2c0012080760f0002b8808a,
  0x1b98b400720801fb50409d0801c08008a5001d8880b60299fc00c6080106908c1e080580811539000ab080a208002a103186c80020801567032e1880340800029080002b1050010056080026b0800595007595002208000c1080730802603238c00600634040018080133702a104801e080048b01f82880660241340018082027f0000bc80220801e2b003ac88026100005307d564800c0e58dc001e92eb38002e07974c03fe0339a000c620ec9c0016080019908003b303a72900121001ac002c0806b2d00115c800686dfe001c609d0d400da100ea000de080202d0088348012415a00002a08000b31265cc801001be4c00c2080540d00081881060815a6900096c8114048f6c003e08006493ff20880660801e010284cc800402b074000c0f3f84004e088cadd0000308066080051b03b22c803c0816e0500030c802003a3ac00100997d6700000c802008015111e97548012019e5800c4,
  0x9316dc026a0800fb502d32083900b68400006725794005a0ad3000004880c0800120801f390061bc8002080033b00c65080060406c400460d84f80072294ad4008a080305502b5c0802a9396cc003006cd2c003c02259c00481e20c4002a686a90001804320000140800f5b000f3881680800047080021d0a0239005e08d78c0006082c64d0006c08020c06200007608023c5000bdc8002d949f0005e0800aa90c7f4480740871a7300008c806609abc9d00002081d808006a1018db083b00a1a70004c06af080030165d38001e08054fd001adc80b008197bf000214816e08008690108a08004391cf80066080015b5f27c4802c080281f021f04801008000b303c654800c4811dc00e60805a2f0003b080a80833e6b0000a080ee080098fdbe31c800c080006b080011b096295005089a1fc00a294fe680148275178000c08036b900ab608056,
  0x800ef967178480687726040070034ac404500517a400380800c0b00311c8042080534500ded0801e0801f9104a09c801224ff50000c0807ead005cf8802a134ec4001c08001df010194819258f6980012080065506fdec801208025f9004e0080385a0650008a8f91f4003c9b2c640012087820007603a3bc00320845c91000430806a080008316374c8050d9cd8400604365d400ac0800427979c74803c0800061080008908685d00ec0dda6401ea08017e104206082400810763000120810402cb180012033de4002a02b8a00042080008308000f111f47d01da0305f802c408014710051a080126a16fc00460801933240bd0800e14fc0c000a080031d0081c0808a0803c29000c84801e080796900f7b080240859bed0000a8802a080003b03e724803e084f9fd0001a88028080006d0668b880560801549003514802e08011c5176580801e080006133a0bc8152080013308003a100d8210276,
  0x801e6d06fcfc80802f1a7c002e08005ad0569b8802c081a903000860800c2c3f08008a08091f100f68c802408087bb01162c805808001cd01b564805008110c900179c8034080019915cb0480ce0801459004498805201bdec016a057e60034e080636d000bcc801693ba180002019a0c00220808fe10007b080a209879c0030080e4710009fc8006093ea00030080003b04800080f8244eb0005e08006f7005004831e01f5d8006215c6ec00540801f4b0036d4801808010f303d8f4802a080035f034508800a328c14002642b4980070068ad8007208005db03b154804208007cd028c8080bc039a4800162b938c00260caed0000a080107b00a20c802a08061550008e8801e03ef1c0032d102180046080013301890c8032080612d000758804e08141ad00289481c6084dc03000330816808008e104a160801a02507c00340800f53051324802c086b9690001ac807c,
  0x8021d70760cc80102cecec004208000ad080062f02bf9900320803cbf00049c808a080762d000340805408262390005188010080028d3e2b488078629178003c01edb000240c7848006e0820171000194861208009eb050f0880160800043047694832c021b6c001c088177500003c8036ae3720001a0210d40022257f5800361c095c0002023de8003c7cb140003a08079a30003b4802045649c000408008f500c45c80501aa37c007e0800e950941d8803c08007c90034d08016080049d401fc48080023cbc004008006230304a4806208000b508000bf01b381004c20db58000c08003cb0e6eb0805a080103f002724805c029c9c000a3618900024080236301c4b8800208040eb0007e480a2080276b004b4080640b0268024e2e1f74021a2dc4680126080011b0830dc80e60800425410030803a08072250009b48230082b03300029c80880524c4000275f1e8000a,
  0x323720007609da34012208f94c30000108238080002b08000670aaa01004a1aaab4005408ff24009a08004432e1cd080060800cbb04ca64804a167990002801a46000f234630c001809198fd00004c80520807c370006188030080683f008448814c0caa300208080024b00906080020226f4001e0801f0f03256080065e034c0042080969d0006b080220800b1500420c803c7c017c00485c772c000c6fb15400420b2038030801d64802b80800d0300408880840aab60001c08000897654f8802631a9e4003403573c008c28d674007242e7e80018081861f001258801608025ab0008ac8002398b580070bff6b800180800b7b01f848803cc8e77000a209c5f400482062a40012081177d0007f8808a08002ab0085bc8048a5cc2400180804d9b01e26480361b973800540805a4d0003f08002081505f002df48108,
  0x8023091137c880540800f43001a6080a60809fc1004cd480ce0c7d0800b25b1de401283cc25c00360800517025ad8837c0800f470097e0812e515794001e049748003a2079fc00a203ec7002420802e970342ec80400490140014080413b0012c4804e0800ceb002e4880426e699c00661dd0080016085c47d000234802a02aee800e66188240004080025904686c80b40327fc000608081c700c570801a080026b83d844801208011393b2f5880340800f3100fe1080029b543c001e5e81f00028021ba000301000005d2f0008032d2d1ec02a63c22f0022608001ebaf9d64801408006b9002f14805208c5ccf000078802c08c08ef000020802e1cfdf401b809b2e790000148070084e9c7000084815c085abcf0001a4807279333800320801381002d1c80120800d2d02f1d080f00808927005f90801008005d512fdb0801808000f11e2820801a08004a302ce9c8006,
  0x14ec84001c0802a25001914800c083994000c08148550008f4805a1d0160006c08004fd14de88800c0803aeb0024308006083e057000294801819094400aa0c64a0000a19e414028808002bd0a8b94809e08001851a3b008004080013908001a5086a1900a802b51800740800c25001340800608094e700f4b4802208005270ee410801a58879c002e464a6000140363f8000408047ed0010b08038a256c000040823d0d0000a88030099d4eb00001881f2614d9c01a40800cfb0111fc8030080150b0051fc802009bf8c002a080032b00515880ee65868c01040a7d8c008a0802225000ec083ea7692c40034030f240006263208003208010c1003a0480dc0801efd006fb4801a01dca8000a1f2fcc000812e23c00c008002e70215a480e2080420504e0c080200d80800016080689f0008dc806c080008b064e84802a1b63780006a0800c004a,
  0x1deffc00220800db700ea18803c0a428001640800f67008e5881022732fc005a01c900000a08007c906aee4800c01cf5c00a407ab640004142c14000c0801ead10ed5c800c080259710d7e4801e2806f800a20804541001c2c80540801e4906662480420800347021948803c081bf29000090806806cee001060800c250086c4830e0869b530000b88048064a080028080246b02c47880140804f67005650804008022850b23b080201da01000580801d4b004bc0802c0805dd300663880ca080015d03bab4801e0803581052f98803008002e33b9f88805c678280024a080246700891c802c0800c9d7aed0c808a08027770006808016195bdc01220804255000a90801808058ff0077208052288b4c00680800ffb0165048018080429100e3b480400802b3100813c80241d7744004a0807baf006be082b82ecc1002ca01a2cc00b4080b33f000bd48010080321d078714801e0800d4f002b08800e,
  0x8e600b000014803c08b73ad000014801c18893400b60801a110249a0809a08000e301a7b482c42e17840192d42c800170080e09f0001a080460808d5b00261c800c080c20500042c802c70b6a400100800ae70104048006067818000ea98c1c001e66fca0007e1a929400b20a8240002a08000df01cdf48104080396b042e8c800c17d10400640d8984001408007370255dc80300802a8300439480a20e49880066080a15300e28482fe040fb000c806f4a000c03e7f2000460800c9111c8a48002080064d002890803a0887de700005480de0800f17012c6080140804fbb0008c880a8080127d28245880880806d390087d88048408738000203a98400280f7a7c00b0068c0c001006099c001208003fd235a10807e0802a9700494480b618602802e20f57d40240081c4470000c4805a080233300f6d080361f355c003408002abbb79348050,
  0x80afab0047ac806e0801ead170960803ab440bc01e802491404600800823008a84812008001d312102c80d2082fd4f0003d88090791538005c0213a0006c08010bb0678888006af4f4400d208001c101df7880540240b000663ba61c0028496374003c373cec00140802e5702615c800a08031210025e080ba080b2c700209480bc03aaec0078019904002e15bef8001e0a5c9c00180c180c00840807f8700030c8026080236b110fc88150083c491000188841a0802327004504800a080580f00a3808254459728006c0800167347200800a54618c00500820557000c7c805e0271b0007a02048c00220f7d8800020800c8337d1c4800a0803991000b40804e080305b002f048006029358006e080ed3d002cbc80366aa0b00016080d12f001464805a08003fb00de3080da0627a400520801eef026a4880360809743000204810e080b107000450810a,
  0x85e76900006c8074956e64005408001672a05b480180803e630132c4803c08039b301e5ec804808040bd01835c8064040d340036176fb8001e08009711922dc80360800f43312e70801e0829731000c24803e080030524e1988022080a1ed0055ec801a080028d5a6260807803c850003008004fd06029080469576b40026076598000c0fb6e0006c08002830b8a38801e083d6f70000dc80660801b8300a84080282a0a500080080d76b0009108094aea1b800ba08002650557ac849a08000bf389de0807e093e0c025241f9000058080006b04245080182b2ea0013208028f700b00480721ea87800146e9cb0000a026bd4000e08076df0081808028b38d70000c080009503289880020800b5d09229c809c13efc400d2080265900375880341300b0001e11583c004a0b020000180765d000400390f0001408008db234a1880100800139664a588006,
  0x80c665003ad4801808023f90b963480082d8f6c00423e5cb8003413c0e00018603c30004244f55c00300802add00e3c4819406742c000c08e1dfd00001c805806a8e4000621bf70005a080582d00072c8066c7c7700008135a4000180802c81010190814a08011ab011354800a08257bd0000a8809e7081cc055c04d07c001e5fe0f8006645fb04019e08006110478508036080391d04be7c802a05df90006203ccd400340260dc0074081c5790015a4805408a3c40060aee1ec000c0800b1b2661d4807632811000028df38c006608037d50021a080dc0e0f28005a489384008003eaa40028605f9400020801f750183a0801c04d26800d495fa80030a080009d080017535f0f502a6080016f95cd60801e0a5ec4007a080154101f8708076080009508000c12a99b5005c17bda40030080393d031eac801c,
  0x80096b0026f0806008dbb0001e08010af00d874801808951b500004c801008586b10001148054080e56d000534801a13538802ec066330000c38d46800121443b4000208d070006001c7f0002a0c832c02bc08011a1002604818e08005e70e4db88058082742d0000a881c40f7670000a05abf4001208000f108002bd0cd4b90014080247907795080341181b8001808003290051a8802c080b7130044e08028d6a85000c208004a900d21c813899535c006a080ca2500016881400803ba7013678801808003d1013868802402f710001c0803b230036788042080236b035a9c801e0803e8100094880066be5cc000c04757400b602c42803c002a9c803129583dc000c20620c00106e0db400900801b3700090c801a080a4cb008ed880220805261004284803008002090106bc8036080019103835880240802fd103f0c080020826d2f00020c800a0800599869c88804e,
  0x80009508000bfd4494900ae0981043000024800808016d30f9c7c813ebc224000ae080c0bb00034c8064080335b08a72c8500064ea40060036a1c000c0800409618dfc803408056ff000954801408000a7080013346987d003008243af0001f4804067392c01d01d977c00e80818041001554805a052530006c0d10b8001e445c5c001e0801085045360803c0b4e58003e0890c230000dc800a08006071da2b8815839800800600800a7f53cb18801e082d1f700024480183b67c4000a081b97f0000d880920800445152a5c808ad53010001e04e79c000a08000250c4620803808019510049f0800408059570058c8805a0808e6300243c855e080dd1500211880200801e07003578800a081515500165c8092081a7d1000500805a1853e4008208001bb008d1880e40d218001320802f5101b69c809c01a70c005c2ca5140012080219503234880280800269080064700f61901160800223025d5c800c0810b950001cc8012,
  0x8024bb002fe88012080156b15072c802608020e705d098801c080b80700b3d080840800e3502956884a40801cb50011a083e40229c80008085733b000038800a0802975001df4800201a290006aad3d9c0066060ab00012069b7c004401d504005a07b7700006026bdc001e16b058000408000a38b42e0800c080036d014b6880200805cbf001d7880700ad238002414f460004a234fa4004008002a10f27fc80380390ec0018080429d000a4c805408099cd0005e480b403100c06ca080011b0715988110080337f005ff880120836cc10000dc8012c69c20000408300230003188002082e8c100004c804008001eb0edccc802a1000029410a0080362eb5c4001e1e1b7800a40809a4b0001708052091b54006c2fe5e40164080012502333c800a0800dd31cba08802402d4b00014c01a98001e08012c1003b9c80282d41dc00662d8eb00024,
  0x7065a801fa080015d01a3d480f61a3308021c4b0550003c08019450c03c880c6083395300005c802e59c550003203634c002e4292d0000c0800d87001e48804e64d124001836609c00180802ccf00267c8056115910004c080fa7b0045d8801808040a3042b88804a26533c00880198b4002c1401340010081c30d0018cc802401b95401161d18f8051008185ef0000b8802e0ca7c4003c3ef724000c08d72c000808068e1005794805e080393d062b20806008001678767208036080247900f2ac8242080308500a4308060089543d00007080ac08002a1142e18800c080002f0a77008062080f517001874800c0800fd954c0d4804c082daf700009c8006042a800074041528003c080048108caa0803603f09400b803ca74000e03a298000a1a1dd4004e37ca58000e080033b080c9c80240d906c0054083cf4700005c800a,
  0x9efe98008a0800c83001e0c8104080a97f00088c80ac7953840342100001f7821f0800208008a500305c80464fe8400008167d1000060804601000494803602edc800420800e1d00df04803a03a44000b44462c80062535624000c1efa4c00e89953dc0090086cb0f000174808c398d6402da401340000c039cd800480803a4b000468800c0800ad914250080502e75600004082a347000108800e49a8fc001e0804dd700f20081020802b6d00067c85221ab85800600804021000e3880343bf9d0001208000c10132cc803608005ab06a800800e03aa740022080085f1fd9a08008d6a470007c03136800120800713008d6c8062080058f0029908064080011905b06880786d747800d20800a81061f44806208001bb047ad0800a0822f5d000d14803c0e54640002080146b009b0080300800cf763f6e080340818613001d8880360858f8700006c8162,
  0x8026c90583a082d0108b80001808163f7001f1080340805b2500109880802638a800280730080020024688008202901c00184aca6c000c08051c100d9bc802c05f14c001008000a3080022d04ead5001208011c500ced080420800ac1007bcc80b0180a9c0142b9866800269d399c00400f4d7c0134045adc04a896be2c00120800971014520800804ac90006409d0f80062080035f0283dc80e811cc7c00f203ce5000300412d0000a1d29140018c6d58400aa0803f0d0017688072192bbc00340376a4001208021d70345d8800c0801727004830800209557c002a08010a3018c5880040eac30009808000ad02ad0080c0080e01d00038080a8080908b00023080ae08069df003a2482023cae9000600cd2900054035c580056080a2430006c4802e08004c70131a0806e0959c1f00001480182c05ac0046,
  0x8064030129a4803a08064c70042188020756058001601e6fc00ceb556d00004206838005a08e5cc009c08030c70321cc80de13dc40008c01b9c80042081172f002af48006080058f02e508800a08004450bea9480380385cc006c08013912e2e0c8196080cbc300795081a04901b0009a69ab3c000608643130000f0800e3e43a400300587240060080cbe90009dc81000b3e8c010e0805b2b02c9b88014020510001e08101110016b4803a08059bd014ca0801a080bc4500041c80360800175080017b011841006a09336f1000024815608007c306e64080d4083fe9f0005a880c6080045d0058ac80180804577000814802e03fc00001808008ad0041d080240817eb5001ab880a80807051017208806608001b70484a4806e0801c2d004d308142081452100041480bc20ba5c023208002a50059d080840800017374328800805eb3800300801979005258800c0982bd3000020801671e674022a,
  0x23f3c00543be7a404b40451a400066e6fa0002c08193e1000158802408000a308000fb2fe301005457b3080016080008b0800115822e05003013131c0038080160f017d34801808003e5011e9c801e08033eb026d10800c0804cf100be788048b90ab8013608004a90091ec81f218850801c409cd443000010804e0805f99000b54807077c88c004408074b9004664808e08000fb080013d01113100bc0818be3000758802808019b1018c1881da28229400360efd78000e0801b550010248024080166902a4ac800a3103b0001e0820177000234802c08aeab100005c80de08001e7017420800a0815ce50002f480541e66240002082960000c08009591970d884c077764800de25cd940192080f653002da8802608001f7080033701b10d0016bd3e70002608029d706e4ec803c03686c0034080089b1ae41c81101a2c54003a080007f080009d264b11001aaefbfc000c06007c009002a2bc006c,
  0x8daed8009e2504a4000469489c000807f4e4002e080a7800020254cc001c51a59c000c3862ec007208035b70052e0803609846c034e36cd6800bc08004c100e7a081680800259c8071080281d1fc00020080028132260080120800ceb002834803437b69c007e080001d347cb88020080457d000f5880161258bc0024080017b7939d4800801a764005a0800bcb14c900801608001cd01467c81f80864bd3000054801832e98c00b00ebc3400b208000c50721b081c40802f6f00222881aa297944008208006df0020d0813e025be400240c6564002c038c54000a080d5670043208018094c39300003080a86680a001da0800b9b376d04819808001af0114e4806008015c5002c348068025d2400a2080013908002f50119d9003c0802f81006c1080060940117000014801c080a9b1004d0480320800713293c38805208009ef380acc80081c4fec000c,
  0x82beeb00015c801a360aa8002254ed0c0012244140000e3a003c009408001fd4084d4803c0800305080036d004d6501b00803fe900dd6480360800517077658800c05e920004ed93a7c009808000a301a57c807c080283100104480320801f970095c880940bb2f0006008001c95ac57080320d93ac0114080365901316c800a080017502d8d0801a03b18c010208009f7194ed880c07779c80216080050b0096a4813e08910f3000070802808020471437c0803008009a9001fe080300fdb00009208005170115cc826a080032b01eb4880d0080006102e518808608014450029bc802e076200000c3bac48000808033f10255f880b247544c001808020e3003f3c801e355938000c1f9fb0002423a1680108025f68001e025e3c008a08020c50b5ff881ca080080584f4f48012d8c6d0012c0801f0d0f3a2880543611f0000a08003e524d6bc80240817fdd0000fc8036,
  0x802e390008648018081250500183c8042080018d8c8b48803c5050b000562ee734007e01f928001c3e3a9000060800851001e2480060806e930056b88012080035f045f6c80320800233080050b007d9100046e13a8001e01d994001a0800119019ee8800a0802e370021cc803c9f35040036080026b0496e0801a08064f1004b5c804608021f10103e0806e10537c034837606400ca080103f016da0808013bf20000416a8680006080098f0053dc801808012470c88ec801e08008f5002ca0800204a74c003c080a33100506c80460877941000048805428fdd0002ad08fcc011c08014e3047c7480cc01d1f4023a9a0a48001008803800900d5af80038c15e18000a08013ed0024e4803608004e103bc28800e0802f83006a6c830008000d3013b1482160800d3f1039a0804c07de38003c0804045003570803c0800d1303c7f880020801237006f1c80d005bfa4000c,
  0x3d7820003c08594e5000228801e48b79c006e08001cf0ea0d0800601a6cc002e08002f5006798805ad5d914003e0818101001fe8802a0814a13000d7c8024255ecc01120801709004ff8809e08055790005ec811ad19068017a08007c9516d0c84627a6470008a188ee400e208005097956488014054190003408044290043f880360807cdb00decc8030080907300033c80b60235300040074910004808006855f226080189c34b0009e1982a400280802b6d0006e4800c01fdf40024bfe35c000e0802d89010fa881f00800a7501669880320809887001a2c804e8e13c800100dd268007e086574002c0ad0cc0010080d405000474800e01e44800040807825003510807803df20001e06b28c005c0800239008c8c8034080977f001f74806c663474003c0a5fb4002c06341c0468022a8c022e081690f001e50803a,
  0x8d49d4003002ca24002c4076ec02b008004cd0112a4834e0802e93006df8841a08000ad023b8c80360f40f800061439dc002a0da95800020800935618b0c802808c64970000848080080562f0087dc804608064090080e8802009f0c37000008801208ccbc001809be3c001248a0f00024036b380004083951d000420801408023330aecf8801e035d640028080062b003bdc8032080ff49001fa8801c080008308001750618f1000808002f929d1c0805408079670012b8801e0805e2d00a8c4804208e268007007681800ae0ad904003808046130020e480ea080119b0a026880cc08a04d50000408592080010d00f7ec80243031bc02c040b1dc0004081c50d000114802030a5d400181b9a34003608e6ac1000010806a08006790aef0c801a080151102807880ac38b830001e304254000c0800043047f648054024714000e08013df096b48800a0800dd30a5c848042,
  0x80074b00b978808a272fbc00729ef120003408036b90015a88116081543f00185c8012375118001201c9ac000408007db0c25448042095fad5000018803808020b9001868802e08199af0000b4806603dda00038080491f000d908036c5e29400c4080cdc1000aec810807824c002008001bb00b6fc80b8121dc405d608011fb0a6cb080120c176400500be2bc001608d1e000120809113002db48054194c4c00900462840050720a6400100802e85007b548038080678100161c805202196000020800aab028c64809a01a71800380801ad515c448805a083b97b00004c8064682c8c0012244188000608013f30fb66480a401da44001e03d208001e57314c000a7b90d8004e0e496c0026080033b011f908060414c7000180802965009ee08016061a94007a04cac0001c0930a8003c08009ad006630802a,
  0x90c69300005080047a650800065bcc8c003610000131b2d9080120801f490cc3fc800809594b100001480164ba29000600801931000cf0802a102624000c080043f05ca54803cb5b714000c0805cd702418c80b4089e44002c08000b503917c80280800d0f0049a4802a0806b5900de30802a082f91700027c802a080167515b9e8814043ae880312080667d018b1482ee1444e8001608004490086948006080020b10cf50802008001c9080026903b33100189a47e0006c084408f000218801c0801d53024bd0803c088244d00007880aa206f0c002802b4940084080bde300269480f0080010f05e6a4800c08041b700087c80240805eb700c7ec80aa622e380054080b2fd0007108012081177d000d24803c0806a930012dc807e9a5608002208005e73ef8a480242a7d4c0096080002908000654160a10056188164009408001331047fc815c042cfc019808526810001d480660801a7d009b2882708ad84800b0,
  0x86aa78007806df780064b2ecc000020805bb10080bc80e40800a995807a48096080045d0064d88124080374f00048080f60808d85011634821e034bc800fc058ba001320802e6f0010f480b2208218025a080069d0d341480ac4cbbdc000601b48000386396d0002e0a6fa400025426b0001e08a5da50000c480280801d39010b84800cbbc67400301625dc004e08000ef065e50800e03421c0024080348100067c801e5b06d0003408b638002009dcb8005846c99800060815cb50000cc803203c03800221d5a1c001e2dbcb80026080175d00d28c8012037bf801081c9858004208e48c00cc61f0b4040860df54035a14c158017401f8e0000449f78800182fbff8001216254c001e081e83f0000788014082820002a1194f400120b07e8003c,
  0x801433001270803608004c7014f4480b2080327b006120814c080244d00086884921a47dc0126080015108002cf010bc90010080550d002478800853ac380034029dc0007e080298302ad14800e08d6409000068804070c728011430a5000042080e10100021c8026087220f0000b080040800a63002bc8803e4d8dcc001cd1fc340020080341300046c805808016bd0052d480ba0e2530000605a354003c08003b300bc4c80380800599179cec803c08013f306304c80520801b41005100801408080ab002218807e03da6c06046aa7cc029a0803fdd004aa08012080085d00267c80120ba1f8002602043400a208002dd08003f10052590018080d5650001488030080144d007c58801c08000bf0800647030c010008189cd000182336c000340800101080069d01f18900240716100096020e2c000802c5ac002a0808c6f00ed80801808132f100247080240800c6d011288801c080b3e10091b0801a06e3240012,
  0x87e8090000b480e6495e0800ea524bcc00c606b33800a008003730a474881d40800067295ef08072080480b00c1ec801868aa14002a08001bb6766c8802008011150168b880ac0802861058a10801a08039a701eb54801e48a4e0017403fda80028080be270080888032080011b017474800a0800f592127f08006052494005aa6a3d0000608007f707a244805008000f1216ba4804c08025070039e4802089200c001004cc4401440800f6b48ea0c82ea08003fb0386b082c2081e5170008048026081002b00026080960418e4001c84786c00080d35dc001e0800eb12cf530806408003a101b5b880e60c6efc00f40e675400480f85ec00e6066de800040802af102b230800208010e704cb44801c049e54000e0858e8007e7b589c00221bfb88000206cb8c004008002330216848038094164100001c8010083e1470000b4808a08018d7085cb08110,
  0x8051c100459480720802a55000ad080280818343000360831a5ca11c00060802737006ca080100803085078d808006a540740080080006508002571b0c3500843fc44c0028080392502d83480300eb4ac001e080009703948080020892b9700008c801801b2e4006a03883800e608011a705d4e481360be8c0001443e608001c0800259065820801a080072713bc74816c080a5dd0010ec82f40801b2509b3c48024080ea110003fc8008057fd400280807a650001d4806e77ee380006b83e94003c080035b006fc480720808207000b0082f2080036d007b54814c1e862c00240924140012122b28000a0eaf5400d807692c001208013450054f0807408adc0b000038802e3dbb4c000e0855d000102a4c5000440800241080050b006329000a9b3844000c08020ff00105c80440bacf2100000480340830e2300066c802607f4c0007e082df0b00009480cc085a5590000348364,
  0x8082bd005b54800408b29c004201e258009e08b3953000094802a08017950ab8d8801808001cf08003f10132e900223f228c0032077cb00006080783d00077c804c08000950aad84803608379130000c08042080103d02072480260800abd258dd0801e0b8ef400fc1f5a5403ea080038f47fc38800c03be10000a28482c007430ab4c000a08003ad07c740804e08008e901f26c800c08021e9088cd4801e08006cd0968708054080025f007578800e01bd7c00541a4efc015408008690192cc83502b8c5c003a03d278002a08002ef7545cc800e058b0800120800df300316c8006080170903c008800604cf34002e03fde0000c08023dd0027188044483c80012408016a9003528809c08005270039008104031708017e0804087006dec802003e234001c05f6040030092bdf100000c802c08023090262f48238083d9c004e0806511000540801425d2e80042,
  0x8019ed02af0081102f3ce00036080dd39000ff4800a0632a0005c064528000c0ef39000240469e800363924a4001208010f103ed28800c0803ec9043060804e08000c508001b10693350040086a90100005480680803f0d01040c805e2639e800243aadf00006080022d038544805012e3fc0054080ed4100012480522fdac8002008003550063f8804c080b01b0008a080142224a8004808000710955d8801202b5bc0072086888d000220806a08003e501eb3480020874d43000028800a08010bb0021fc80da080084184518080600aed4000180878b0003608014cb005f5c801e73b758007e080510d02546c800c02572400a80849d7b0001b480b80801517057384845e08002a17f758880220694bc0068890b9c01a808111790015fc804802106c00800c07f4005a080349d008d1080d8081e00000c0800c95002f088048431578006a08018350011348020,
  0x809e4700f4c880140800f29008740804643968c00380800f7f0411d4804c086a3bb000174800e0800b23001fd080400f0930003c0802c590814f8808c0846dab000100800a9f6a74001a0803bb90007b88010071ec8006008450e300007880862f84a4011e336b70005a080022d08003c7007bfd02dc021fb4023008051250131ec8088080bd67000e348038516adc003008032cf00070c824a248a30000c019ed80086094b3400180838c7b00007c803c0801acf0183dc800608009551ab13880d82998e8005208002d70432848008046154008e0802ba3002e088056082b9400ca08129c7001338801808085f900ed78801e546c240024080336b003264808c08007cf0128cc800c7001ec000a080022d0db6c080300d07a0003207006c01903eb23c021008000e50494dc80060800dff005d9084aa151af40038080059f002e3c800a080af9f000be8801abf1ae40052,
  0x9e5088016c105f00000e0e6ef403348895fc008008001510e4afc802a3ee808003a02385c00b4080a1290044ac800e08016f900bbf08064024e58001a19a71c00164aeff800923b92cc0234106b14012a080198107b3188050045e480022027e4c00300801bd104c68c800808007d300efec803a08003df013da08020080a135000be08040034c20010208031c700e63482120885e800100800bb90063a8800208006cd201a3480ac168fe40048080078b002c94803c089eb4b00009c802c1cf5bc000c820b7c009402a3540072080d9570043c880f60803a030304a481c808030a906a9ec80262ca4f000d80800bb760d70080480803daf029090810c07c1e8007ad7a58c0036045e0800040800481081570806ec9d634000c0800c070820dc8012a29538014ada1bec020408011c3001d84805a08016db0e664880d0,
  0x1592880074080b5df00479080220802821004af480560c5f80000408007cd128088800808004b100779882b008001f3008d1880bc0804bf7002650800413e6a8001e08021b3004e54804422e8cc004609cf180014080005908000718bf01100044150080018081da19000468800c080018d049d40802008001fd08003a1009081004e080238f0017fc818608001b7080020900db8900c0b0e5e8004e080008308002230386e5000a081c24f0007f880a403b2a000460800a850015b48050080b17900559c80a608002930d1cb880720a7fb4700000c832a0800d8714ec5081342ca818003a082053900012c80084eaf940042d97440009a3904d4008408086b300981c800808013ed01a06c8022659df00006b5fd04005a359730007208004bd078d8c834a01e1e800580824e750004f880082df668001206d15c00100800b6f001e248018c41e14009cd5fb6400380827af9000334803a080016703e1188128,
  0x1d6cc000608000a3038258801008013df0056b8800c0806695000240800801cf70000a08009ad2dc864803c2014bc004811e08c001a2800600022080fcfb001d7c80420801f01012d088056143864001e08eb417000010802e221ba4004e080565d000b2880b40802beb0016b0805a08008210041c48060030e04003608041f3007a10803620f82c00aa08002870193d080b20800833001af4805c0800d8b08dcbc81c00808d37001374807208012df0f129082a8380d2000540496e800100d61e8019a0809815001ec4806047534c009480166c00660802e3300843081b650609400b601d03800047352700008019ac00024125108000408036f700057080ce0810d810008cc800c6e977c00460a3c50001e080c55f00065480140800449018e0c800a080c005005f28800e0800593005764801e081b7750001a082c40200c8033a3ca8b40006,
  0x235fe0005a0801b2f00228c80b42c177400260341f8004c08000670356a0800e0803c89005aec808444819c0006084850001605ba340042080009508000c1c4a101406008044f900114080600800449043080802008020a1000c40802a080663b000674806c01d914005a08001bb01c360800c0bc07800d20609940004094a46300000c82d6080211300153086300803fe901d1908072080534b033c6c803018000112957348002080dde7000188801294e56c000c40c8940016081b7ed001620804a08006b93be67c804208002e7005ff880a002e0c80042038d2400320800139198f20800c0807c07002ae8801608005cb009c6c803808072cb000334800c054824001008007f70239048002080019102ee508066400c64000a0f04500014079718005817cf280020084967b00003881b608ff5c008a10000714f68c880fcb3ac40001808016d901049086b40835a3b0001b88012,
  0xa77fe0007c08009850107288012089361f00003c806e080062b005348801e0d1aec00180809ff5004b94807208010fd1bbd288268255e58004211ed4c0068080321d002a7c812031ea1c00f033dc0c035a082f5eb000820803a486564000c113e74005008038e100143c803a540480003c12f8880074083fcd9000220801c080094902ec38803c080405d0003f0800603ec1c00660800047044a4880b6080050901d9748082081cc750000a8801a0835adf00005c80ac0dff5c000e812a80005e08009558ac3548194080033508003fd00c07d00f60804061038dd08016ba057c002c0815607002354800a08005930031f8806c0804e3d000840802008100b500040080220ae714003602b3b002248ae558001608150404e0080025901110c801e080001d080003d1fd6a1004808000df057270800c18b05800500811bc9000388803c28c5e000880800c6d036ab08008566e000010,
  0x8018eb004f8c82120263f80022080154108f61c803c12c084006e043ea0005208000e508000ef0218f500d412b444000608305c300009880720800c072236b4801e02b148004c08575a1000090803c13d8f8005417229000300aacd00044c3a378001e6a6c6400160a28a0002c08016250067288012080517100137c806015388c00720e5840000c0804bb30008f880100821049000438800215e024006c080006703488c805208343bb0004088060091bd8002408000e5478f80808635534c009a0800d03002ac082c408023bf01e168815608027b30c34a4840e03ec10009e0bbffc002a046fa00022080136700153c800e113600006a0800e2f001704806c08039af01bb4c805a08032f90059a0807a02b20400360801d1b1118c08042644e04004e0802acd0017e0800a0ea57c003e080207d0be3f080060801517019ba48004080032909e364800e,
  0x801ff30cb75c8052968be0000808011470343908084246bd8001008003e5064a2880140801aab0105408030080aa17000c20806a080045d0abbc480360802659027d208020c205600012080f42100448c800c08011a500706c802a0802f7d028570809c2b94c80022080079dd309bc807a7184e000d008076b5001ec0813e080078d002c4c814c11a32c0012080156707f37884e00b8f2800160800175020d3c801e71cfa0001e080363500396c80540864e40030080465d02838c800808001a5074edc814e0800853234d508038c0a580001c082cc35000108802cc37390002a50bdcc001c053e5c003808950400520800427005eb08080d2bc9000280808fb700450080024ef854003a08140f30004c8802c081eeef0001f080ca7b3a7400ae0800419009e40802a43ca4c0050861104003c085282500026c800a080004fa09ec0803208009f55d69ac819012bed40450,
  0x805957002468804e080f0e3001fb4802e080358d04bf60806c0813589000978804e08000df080015d0d2565004405032c00720800b8d04ac808010080b23f000720803208042190025f4800608000b508002a5014151005a04dbf4004c08066e3002db480025c34200082081a1d30000cc801453caec00e8080d01500291c83d408005d50189bc843805d73400580800397ca8624802603cb90000402f4d8006217c75c008808000b313b3cc805408047a5034cd4806e081d5ff0002f0802e08f9340018020bbc00080800e75004d44800a080022d3b44808062081254b003d94804608000e30307b0800c0800ef905e3f88044080370104bc108010242c10002408009e3003228800ea75124006a157ea800b608035ef001b0483a00804d9b038874801480348c062ec87f78001e08023830099cc801e08058a30003f0800c01aa4800140873f61000130801e080b08d00773c80540800761013e8c804c084e7670000e48008,
  0x8130cf0002bc800c075884002409034170000348070039e04000c082317f000084801a0ae610008e08006a1140eec805008008c30226b4810c6582e4002a08b88970000788018035508003097e6a8000208127630001ac809401ae2c01460801edd00f2e08016080065304976480020800be901d110801e080009d0f692c801608018ad02863880624bc5d4008e053bc8035029dd78035208001bb08005d500933d00982e2544009c08016d902059480dc0806ee90008ac802a203f70009208017ff000be4800c08001eb4184e480040802e6f05c13c8018080051162a0cc80d2080015b023f58801a144a5400e2080060d005820800c080116903cbe8807a0c593f500000480120800fd3001570805808000bf301ec0801e1b0d8c000c6a4f34002a08004c708d5288044083c2fb0000b08012046294021408018130029c4834e0800eb703f0d880f00800089066168821808002830b4478803008025730055488030,
  0x8008f900878480560872ccb0001b880acabe8b00032225bd4007e080004f507eb0804c080127309adb880360805f0900bc64800608026810d9560800e01a1c40070080050908005950050dd002a08eb9000240803f41001698801408cfd09000020814408001610b8d78820e0800dd3004b9c8060082301b00006c8042028668000c04596000020a7aa40058080040f00615c81400800dd5001e2c80fa0800065080006707b6a903c80836c2b0000c880640800209462120805008003551fd2408022083055300015c800602a5d0003c06b32800900cb178002408001511718d0806e08072d9004b1480361738b8000405ae4000ce100002fbac76c8054098dac00340800c0700ab548062080015b052ed081daa1e19c00600791ec00240803c110066d48046024078005608069c500035c802808e96f300003c80189bdd14006008303670003fc806c54246c034a08001e73a7230830a06ea6c0020,
  0x80715d005c84807e08035d50333808016080290300792c803e08080e7001cd8805aade00c001e080031d1bfa4880240a02a0003425ba98000c08002572140e0801a0800a8b00908c807c3ad424001e08004d575f618806e42853400161abd70001408014a1005b28805a080038b0077cc818a04cbc001bc4597380470230648008808e650300001882a6080c4f10020ac80140832f9300018480481e013c003008046b1005d8c801008000c70644f4801406428c000408007db1d6994803c080438b01830c800c08031030020dc801499f85c003a2d96480008080618700435880044ee460006243fed4003025db7c000a027d0800149a0600002a0801ad516558c8088062de4007a080610f000488804e080349d00106c80b41227d4007c08001af11f604800283e2e806a80807c37012bf8805401c0d0001c2234b8001e080413f003cb48054,
  0x81b5e1001f5880764225ec007a078778004008005ad03b508803206c7e4005e0f091800420806845000804800658b918004a080b31d00037c8004080006b08000e317f88d00ba080421f004e78801e1231d4005c0800175016f1c804eb7ac88032e08009ad01eb648168080631d002bec80f2195cc8006a0a97040030092bf7100000c80544f26cc000c0eaabc005025f45c001208002dd10426081847201c801f20801159001c148042080074b119490804a0800be9096b14802a08018a70110a8805a0802755002b84803a3a66e0002c08016e1009bf880280a0338000808017f3000f28803c0813d8d0007d080180c4dc0004e02ac9400960a4ed804840441f0003228ec1c0052cbd4c8001208010250095f480b608032150618c880120809c0100f9dc800a08006c5052860809c080068500b7a880a4081f69700056080e82222700120080014b08004250346b1004a,
  0x270a40256083cc13000078802c08dfb00058083efc90000c0803808009f5010ab0802e02e2540008087465100016c802a0d2a1000c4080031d0aa6b88068416638005a0809215010474806a2aea90020602a9ec04121a4f0000120803a5b003834801a197d88002e0800251036eac8030b5f674002c08016d30010e480060292280064019d40006808637150000b0808408024b5003b7880300800da303e75880100621a8003808006f1080079f0035d900a808015490056788174027040001208047ed042c2c80160e2350007205fae400662ca9c0001208045f502a0fc810833a7f40024080026b1114748074247dfc003a01f008017085e1e801a22ba6f400e001c754011808298cd00024c804809f539d00000c803202c1e0001c08007ed001db8804205a09c007a087230007c081fce70005e8801a09b5640036,
  0x8bff20000658169400cc0804dcf00039c800604d19000ce07b8d40112080363b03ed90818c083953b0000a880060805297000384800e98f1d0003c08000d3090c38802e0800097080023903465d0014080c857000f8c800a08000f11deb6080500801c8b00ab40800408006652fd828802c08007bb073120800a39ba6c004a3866a8033a8833d400922122600012067ed4000c0803bb900068c803608003770364588034199fb000180801183093de0811608003fd029c2c813608773e300010881e009b3bbf000018817408260c90007e0801a04e1c4004e0860c8b000130803408003d701c9f880028abe4c00ee08002690f8a4880500809c1100c5f8801239cbe4000c08003550889b4800a7d908800540803d1b049590802408000c5063a38831408000c54672008130086a32500012080c00800fd3152820801a08000bf0131b4800c68a4b4005208026150136b08038067fc000120acaec0054,
  0x173b5c001a5f40e0001008465b50000c080128a3b6400621f1be800d20800745008e6c80360802e010059788004080004708000614fa34100182112f0000c0802bfd008f28800e084122d0001c4802204e0a8003e07cbec002e060cc0004408104bf001da8812408003adaf1a9080da08038e3009fbc8208080158318a98c82ac1e7d3400963f7818000c0c82b00032042724003c08005db49fc04800608010af0016a8803408004a300a440802008a68000d608066310008c482120800815004cf0807e0821e9300029c805e0801d7508f44880380802e3705dbf88018080bb610018c880160851269000384801e0800337011850803e081c5d100010c802e08008591ced68802a08005bf0e435480182ebb04000e0803d91011188801008301ed0005e880ec080016145538080580800151182c10800e08003a100c12480d00800029080018d17a445010e33f4c801100801eef0f21f8831e0ce3ec016c01fb3c0012,
  0x34cb84002656953000122ccaf40018643c04005a0816d290002788018758558002a8fb934000a0800c9d6a12b0801e040ca4004a01fc400120112d0001140805f33018338813c01bba000a8080d5b5001b9081d408005f30163c8804a0803b2d0011cc81b43fe5440032080052702d938807c4a9970008c0800059080007f09491900a82c3318017208017f5001efc80029322c00004044e38003c969fc0004a4290a400100800301cbc9648014095464004260a120013001e18001b8080007f080017f01f73100b4bfd36801f608007515a468c804e0800239010260800c101b9800180801613001308813e082750f0000e4809c0805ced0011dc80680807e4100092c802403353c002a1bb228001e0800aa901ad4c801808038d50027d4804208027370006b8801c14e8f0023c0800edb25988880cc080886700db80840c080006b08000a713ec79002a,
  0x3a1f44048a08000171c7e3882fa080040707a52c80965c0fb80008b6f558003c75d37000de08138c7003a1c802e04c6680020589cd800340549f00050da0b30004c0803209002bc8800c08031f704b1e08072469c44000e080006b032c20808402d5c8001850b208005a02dac4006017c7bc00302261ec00541f3634002a02a158003a0208a4009c2fd6e401141573bc00560805713001748846c08015290d6e00806e05df94006008015970207bc80240804dc9000ebc80306b48cc008e0f49e0001803003000382bbe0000727941340016080017f080040901e69101b00493b00092080556f00271480c008030b90064dc804e0dd830004c67c098002408011a13a51b080bc08058030002988028080158f00112881a482146000c0080004959aba0800e241eac001008002a500909c8054,
  0x2fb10003a08c70c003c080060d01697480080802d4302a4cc8084085e740016185d600024080002f08001073d88590062080f2bf0032cc80280db66c001e02623800429fad7c005408002a10092ac802a0800125080023b0237a9001e08000b508000c102646d006290c278003665ec640010597f2400cc1c989c00120802b6f015540806224284c0052080013357901880800800a7b04b27880720807879000434826814466c02780be4ec011208bb24300003083380817207001f6080820801615004c74804201cb78003c08593950002a0804208006a3499ecc801808001a5080028106e70d00243f73d4001e074568003c0800949028d7080440800773010918800c08011a70ae1f0800c080037302e7f8802a01c16c00180807cf70020a480ba08013d91e70c0800a080095500527480720808461015b88802008b6f6f00002880d6080092f942da480440403b4000c087d7d100005c803a023bc800ce,
  0x800e57032760800e23b454002e08002f99aabf8801808004c102b9c8803288ec64000408000bf08000df3e4715002608028d50a6400802a088544005808003ad129ef48048080887b00027c805a0801e95015c18803214bc6c00300727cc00121205500048080006708000e306a7c100281edc5000b40a6ba800b40800065080015b19c62104aa37bfb4037e08005e707467080b60815c1900143c80301ac08c0004136f2c00060802c6903ef10801a2d584c001e080019908006a100bc8100120800edb220804806608080d7000470807e08016cf0fd4bc800a08007730115808032423ac4000c0ddbc4002a1538b0006a02e55400200800ffb00a55c8042080128f0039c8803c0808c390001a080040800ae7028278804408000ad1d8f3080222916e40212080138702b8888162080c93d0001fc80e879386c00360862c8021808003a990f26881740820d0024c0803b450557f8801c08003c71418408038,
  0xcd25a400040c68c4009c080044308cb8c8002080004708000c7044a71001604f62c00020800c61007cc080360a152400481ebb94021408007370b622c80020801bd9041468806a0801c4b00945c80020740c0000c080ff0d000458826841e99802a036b86802940801421032f10800c500da80036077afc003c0800283080033500771d00140bb595100000480780805a17003694801e080120d0013a08034080018d01f7e8803c080296f0099c080025a4f7c002a1992580040076578004808022f70b2368800e0846e5f0000c4803627bf30001004fa70006cd01418002608001913175f48078a3ca8c00180800683002c2c807e71633000220839a1f00020480080800ae502e0fc801e08006c52f926082280804ccd00e1708646a26a5c00a808e4709000054803c57bcc4007a08f9f8006c081cbe30001f0802a0800943015acc8004080006d1ca9dc804408001250800581011c850016,
  0x8042070005d880580800139315df8802a080ef270001bc804e080033d42f3d8802c0801733002b10813c02c808004a3ab70c003608019cf08ec288010037a58015c5e3a4000446c4288012c0b2a2000aebaf334011201b060020c6cbe88000608019ed050d7c804ccc38940024080163300a3d4820c2bb8ec003008001eb028814808801d124006e6935a80072080dc93002f548006080042d04f89880b4080280d000da08010080083f088200801e718a640018080f1c001a0800dff65a3e080580801d6901e630803814894000cc08000a7a5c3b880280800aed5d8a7880120823cfb0004ec8048314e5c01f2080044f4e2640849e0946fc500000c816801c68c0008482524001208004a3035780802a2936b4005808148f30000fc800c080085109539480d408002690800665006db501de08017c9294f0080080802a130012b08004a6e918000c5edeb0000e,
  0x21c740012080421f032c30803008044c90221b080285b1640000e081b740058080004f02fae480027342d0000a096e70100000c801a080a3a90037488016b694b4007a022af8001208005c918635c807608124bd00013880240800ed50058b08060ca3410002c123d580136db014400da01df4801540802395000b10820023ac500378052fa0001c1132f800982609d8001604ece4009c08001cf0e05ec8008080266500092c80340801df500d14c80320ddc98003008003d100825880100a6a88007ed370ac0026080033b009d108004081205f00046880d4ba7e40000a085a1c002408007c9072e3480260f30580004080042700c690806c8e825800da080071f0020b480fa0803c7104b9f0807208009f7001ddc80120805bc901948882e408004e10314c081c00800e8f01884080a210bc9c0014080028301df74804e02f6080018,
  0x82a8b300005480f0081bd9300018c81e608002dd1f5db08014080eedf003f988030080e203004028800408000a70779a08002080191b073ebc803c09d87c001892bc34031002f16c011a64c560001401f0d8002401b850001808000fb01d180801e0818f350005848024080138700c88c812a0298c8014408089fb007e6080320cba8c00c6082261f000b9081807d3d100006d5d9dc016608002ef03a6088056025b94002876a064000e0800aa929e0c08016217e9c004e0804b8502d408801a8f459c000a080534b000930801a08033eb000adc804e022be0007008000650f9d8080080807a69005c5080ca0a13c400e60808be1000550866a094b1bd000024812008000e508002a5024415002608000f1080013d01fc310088084eb2f000060801a0803f7902df8c802a18000132acba8804c09e8800084080006d08002411c7b6900202ca8d8000c08110930000e080287612b00044058c48005a,
  0x802e85013368806e088a9d1000034801608005e73a42e080540c8b980006b8638c001e08002a57b7770804208000475f8f5c800c0806ae1005bbc80240801e0700081c801a0808fab002f688028059c58007e080003531f0ec802c16d54c004602aa38001a080c1cd00062c808e1d21b80008080420501e4d88030112fe801080c9f88001202a634001608001b1011ad8806e080026b01260481c20800653095b888076080010d211f7481b808006f15803f480f4a469dc012c08635a7000024807e080089b11a2108248a6bac0005e080a987000174802c080f17b00102480240847e400041dcdfc001a080010f01526880220808e6900125480385623e4007806cd940064080910300033c80200800e2717258c816608026d505af90806006b310001a0924de3000014803a08000a708001f3018be901b08cd5e80008080c76300063880b80800059029328806e94e02c00e80802ce90118ec80f0,
  0x38f7c00120800139060840801808000ad0dd550801429a7b8004653d2dc000608005ad6fbbb080240805aef000318800601bc24006218aa1800240800c0700f7908076080127d003654801a044f9000821c37c400742cd94c007e07e06800ea08449dd0002cc836c080a75700c8b480720650f800120cea3400fa08004cf005f4080f808004452cda30800c0806d6100162880462dc75c00244b20f4005a085950007e08082f9010f14829a053e800032080c49900071c8058080058f008ff48060080303b017f1c802c08000ad033c44801633f1f800540801619082380806208024a106bb7c802ed4eda0000e01bdac003a080184d018150807a0800c7301d2b4809c0800b1b005e3c8010080570b00e88c80062305c800180672a8000ec8b424002a24b3780022080610900467480b00802ce3012f34817a0cd6c0033608086b7000b2c83d6,
  0x6743b400ac08009f5004ee480240800955002a0c803e7e9320001c08011d7009318801e0a1db40002081b9530001188054080003509530080583d2870002a09ab79900000c80300823d7100081c802a03a7580072d15f5c00200800ffb006284801c0a5a34700000c804202a3d80008096dd800300803a6d000b18800408058550012f0804208036e900210c800808005bf099f7c805a080033520c618809c022270014429373802320800f5b0c060c8026080c5770003b8801008086390021a880a4080c4f1002ab081740867bb9000208805a1ad074000c0801e3d002b1c801202a508015603c8e4007608000a71cf3e0800c08009e3009af8800608028970012e480388a764c006a64b108001e080281b00f294816a1563b8014208028ed02fd2480800993640010080016701ae2c801a080090500365080761a2bcc00060801d2104e88883d408013af1a40b080ca0c777c003c,
  0x8413870000a8801408022730b4790800615cb9c001e0801843001298801c080037708005c90081f100420a9ee40096080433902b740800808035a102c530812c080624b00155880de0525ac006408000d308c1fc8092080acf9000550810c025098003c057ea0001a081b0b9001f94809a080090509ef888032080058108095483a20d2f100118149820000e08000bf082e048046091f38001e0807f3100048c80a20805723002a48801e08007c331a88c804203df6800781aa9780014133c60001c0484080072117ef4003806befc0040821a8400260378e80040d044d80092077b3c017a0801993004090801801b8c0004608073850031d48024080019110e1748036d40400005603d4cc00be080006108000711ac2990018021618003c04383000200803ea10268d0800a0863daf0000548014b47fdc051acf3780010408003cb6b88e8801e,
  0x80085100555c80380810d0f00436c80de456638001c08001a30d269081940801837049bf88028229ed8001e1279bc0062c0971800760809cc100272480720af0080068080025f00974884b608001a5019814807e08356d1000230801e08008bf00544c800a08000c13b24a0818e03850c004c080044f004314800e7b62b0002e255204004a08001fd03cb60800a08027d10006e480023165c8008e080279d05efbc800c080048b2daaac80385536240012080093502804080221f314c0012080002b08000e5d1d46900502c0b280016224d6c00421445e800900770e800441f1c600106b61c540296080cab5008a58821a080013903cfcc80aa0a112000280803f79045f3080060824bf500072c80aa08000df0982308010080049d240c9080120c197400b61765c0001c0805c7500727880b00801fe7001238801e890984002201bac8003c08518f5000330800c,
  0x9e27800040818b35000720803c029e080018023e08004a080150b06f9c4808e15ee9800361e08f4008408008f500198c808a082899900048080065e6c140026081acad0001a88006033944003c6abc94000c0b6594000a8bd50800900800565010b1880061563b4000e0800fa30cddb080400809a250003f0800c0800ab500fac8801e131dfc00180939e5500000c80060816a330005a0806e08080ad000c9480308e8e6c00400804dc900059483de033438005608011d100172c8052080062f010ba880120803aa901173c85600495940022080009508000fb1da5d10018080d32b0006008014081193900074880a00800b2d98f3888026030a34002a08b26a5000038800c10000c713f3a0800406ebc8000e08001a304c31c80780803581005c14802a0807bd3017678800a01d4240078080109303a2e48060080206304dbd48036036a68002c01c450002a082eaa10000dc8004,
  0x500f9000ac172668034a0804de10006ec82040801505003ed4805e083b5c10002a0807a2ef214001002a3b4000e1dda70003ab2e804000c08008db003a4480320800089048d4080be08572170000fc8026044a88006a167e74000e0250d800160800683008844800e08009550092c0802e913a7c00180aca9c700000c807808003fd005544800e0824feb00047881ba4999440176022b88040808002b35ed55880ee08003cb3adafc809008069490002648024080109d2338bc805c5bd3bc00c608001eb00f110807c1011d800b604b6d40006080084101d9c080360260bc003aa8d62000420800053080009750e79500743c304c000a270ea0001204029c0006080737f0014108024b4da5800620818ed700038c801c08e700100003c80a4080298f00febc8018080c2bd000af4873e3bc828017408012c12143d0803a084504f0004a480b40800d550182948026,
  0x8011f50057c880160838c330006cc807a0806c290002c8808408001910800269027341007e0a1464008a085462f000110808808001a50eb7a08402080147501c8548026090530000c08006230cf41880700202f80002083040900050c80420651d000a20801093036884800a08309ef000198803c0814e43001080801e0802069000aec80660800c91002208800e08003f506a1b4805e047ca0003003174000aa03567400b212f858022a0213ec008243d85000620805d1700143c8012081b4870018f880420801d75129934817208001192a79e080ec080021d1badc8815620e12400340800c8300420c80260938a8001001bb28000e518ce40064b00de4003805173c0004080062303c3cc802a0820080032080c7bd001424802208004c103537080180800493004500800808f6b0016008000c5080078b019cb101708e4b3000127bf6dc004c02361c006c0930ff900000c8056,
  0x3b04580318080035f004df88016020994003808002c5080035501e9dd002208000c50b90b88002025cf4002e0801c99037b1880440805f3b01f7e0857a0805cbf027ccc806e08001397c6190803608000a308002bd05cf9d000a080041b080043f014491001e021774003608004630119e880380805683000e78806a080ae6b000564802cc30b8400222892d8004808000c7152fe88012d8b5d40050080d42700190c804202a01000066343540034080044fb52cfc82be8cd90000300800a310034e0803e080065506e26480121f0000004206ce14000c655d74005a08000e305861080ee080016f016824818c10fa940330080062b016ecc8008165aac00360ad9200010115140002a0801051015edc800e3b3b10007806a3a000f08b23800010080013d73cda083840800fbb00a848804e08005091af37c801408055b1000d6c8054da3ffc0006080452b00d4208022080e91700720c801a,
  0x8017c9011a8c809a085816300022880201519b802ec0802b1300201081b26a1f3c00fa08044c9000558801e0804eaf005b14804808008f5002514802c0806a7b014314800c08002f50126c4800a0808cb10053e88026020ad400161fa8b000b608033d300127c803c0806a910032ec80d808006ad004a1482f408001fd7bbb34805848eab400060c2aa8007e22e5f400861dc3f001f0080bcff003bd080600800e576838508014026cc8003c01991000a008007cf0ec6d080080801b25015c40800a51b73c007208009250023e8801403ef60012408008bf0865688158082ec80048080f5210002a88070c5611800600946843000018807816f398005a1e858c0092080096b0b67d0801296086c00a01dfdb4009e383150003a21288c003e0808d0b000aa0805a08002cf008ffc80049eac6c0006080009d036948806608003d70bcd8480482f2ecc01b2,
  0x869de700004c804e0b16d000460828b400020eba60007608023c500255c806e0ebb88004e08a23c00160260d0000801e140005e08000710800097020b8d000e026a880096080269b00671c800c08049d301c87c80542be2d40024020f6c0090536054004e0aadacf000008806608000ad080079d01ca2d0202080120d2dcd988002122ce4002a0a14a4d000010804e0800083080067903ac3d018015079c0276080074504bf68801c080037700d710800c080c59f0014e8811408115cf0000f0802028de70006608005ab04a06c8004ab810c000266c2180052080047f268cec80bc080004f1c9cc48034080b28b000204801208013f31b8910812201cafc0004780fe40068080bfcf006454801008010870087cc802407e75c00020b792801140837dbd000520811e08000ad02468482c62a5098003610000c00343308c400543ffa14001a0802285091a788036,
  0x80e53f000bbc80e402f42c000a080027700a2a8801220ba7c007a0801f4b00073081260833aa30002ec801c080011900d68c800c0803029037ecc80141d772400a608000c1016bc08008080702700059081b41f3b1800061001940036154d10007e0801b2518270c801e080def50074b8800e0800c6100e174806a03dba8003c08061b500087080140464d80022084230500006c81a40809cbf003e6480729bfbf8028e08072190008dc820a0803fd30003a88030586ba8002024167800120801273006f94801e080051751f4a8800a080012508004bd01671d00ba6e3ee0004a407fb4002a0834b970003f8803c080006d6cbf00805e05f55c000e080006b08001a5223629002a080af27001e44803a122b2000240804d8103fac8818c080013302b80080ba080ee63001554815648e8200038089f2510000b080660198ac006607b248000c0800a3900a04080063e914400522a44100002,
  0x9a3a002520802ae303b05480f008002e300e6d481500804d650064048022080139d01117880240800bcf049a10807208054190055bc804e08017330013b08012d441140050080014b00d6b4805408006a1028b8c807e2e7a080028021b580098866c08000430000038c3f00c00608007130058d4806c0801e0b10242c80248018dc00120331b0001e0800a9361217480a20801b2f00099080240800fb30288488050083b09900057880220cad9401aa2b7eb001940e07280042c52ed400520802077003ea0803004dd0000bc0c96b800280e734801e6080018d08002330164c500740303a40022020ac00038080219702c330809a080eb3f0017c4801a0800f07008818803008052a500195880e8c98f88007a08003370ad95c81180804a03000594803e081053d00062881ea3675fc0332080085f04a5a080066e78cc0048080349d0044d480300843a3b0000448046c39258004a,
  0x982f8000821fb38008e284b44002608006650037f0806c07eed8007808239e90003b8805a0ccf1d7000004800a3ad940000c0801d1b0109c8802c0228b0002408000a3236d8880220801a890072fc802408ac3c001e080001708004191a964100302ae8200006a569fc00081d4a4c00461284a80006153ad40054540c3c001208004e12594a082f00800a211c9700833698ff7400e40803c5300201480163ebce000b40a828800540801ec1007b9080ce20a60400045a32c4000c5b7bec0030717edc00240806857001404809c02376c000c0806a870197348014080a3c7003254806a08019790253e0804820643000120ad2ec005408004cd00561c801208000470b1c60809e080033d1716f4803c5b6c04003608005a7002d40800a0804ed70031a480603b3e140014267c340052024ea000500800d5500e60083f0,
  0x1000059b29f80806c0539880014027b8000461cb624005063224c009a080023b0d82a0808c01afd801ba34c40400ea5ca9c000cc674dd80038023fa800463650ac0042a5bb6800601460b804680ddad800e6081f37300007480888b148400269d86500030019ff000181bb4e0001c0800a6f0017588062080042d025c9c80280801ac90233ac803e03f058000a0800119011cdc80384d994400060e8b3800d29614a40114ccadbc00ca080312d0011888030080094300b298802c080e6ad007070803c08003df11cde880220fcf84008408038ff001e3c805054464c004808003010067248048bd8c1400180805a8500034c80160800829022fb08026080085900313480100914fdd00002480a8253af4023008319d500018484920872161000170813295258c00ac08330e30004ec80125ed1900054,
  0x800841009b8c80760800c410b99d0800c0269580018082d0a700010880689d6468020e02e8b401ac08001eb02853480c00ad3ec002402efcc003005840c004c080187d010aac8018126294000c080043f08523c804e0dfaa0002cd71238017e08003a101308c80ea0800347080051b004369025a0801fa5065b1c807c080215906efac802c080328d00109480040a3314000808175a30001f480b4080025f8145ac80160bfe0800ce2b57cc000c08059b1018e84802a129c80003496ee0800f0b78b98009671a90c013a0800d3d002ae8811808089110018a88048080524502f14880a8081281100022880360839785000234801a0d109800e8080004908284880020801693000a04803c084a7070000d482640892bf7000034801c080074f02db1c81980805567000b7c802c56158401440808243004364801808040bd00055c806c01ee9c003a0807dd50043b0802cb02718001c,
  0x73988005e08a13e10000848026080305b004730800c020548000a0853ce30000fc8018080d50b00042c800e038ca8004e0232e4003008026530d1ddc80641de8b400021ef9b0004863f400002808005b32648708002080005914498c804208232c70001b88120082605d0003688084080004f080014b0b4461000408006c500f3a8802608000c70800115061715003a5738e80030080f25f000e2880d8bf03e8019aa826bc019e21cab8016e08083dd00937c812020450c022e080030154a7e0810c080a3ff001cc88074080bb6d000220803a01cd1c00240803cc703f14480542bf9d4003c0800be1028314815e1f4e2800100800ae512b5c8802a080161b0f3cb4806808030b9002d04804208000c502e7c0805e03af14004202e68000300801ff3000ae080320809a5700400c807c080078b08fd6c800c552a5c004e08001f33a2ed08012080886100120c804a142b6800ee0800d2b894c548080,
  0x8000ad08000c15afd5d00b6080081500708880167ae31400780809e230010ec808c12c70c007c08043ed010e9c80cc22f29c010a0d6ea0000c0811ec9003cc8803a04fe9c00b4d601c404ca08002e3022ef8802816fd58009c392d300026080023908002810141ad004608003b90843188048047658007a52d86400160800af10160c88024080b0fb00b7c08014d72328002a1609dc004281a3c0004208001a392fccc81a20802fe700e56880120800f53001be4800206dd90003a6654cc0032080d45f0030e880220800fa71af19c800608006230029b880028caf3400e42ef57c0012080325d00216880160800175080025f00e0c500140800a67d7a24480a0080268301e4ec80d208000f10115808108080582d003c30800603cb7c002a080024103df50867808054f70121e0818008004bd11dae080600811200014080247d007b08801e8fd6a400100a3cd4015e02bae00024,
  0x802aeb02f02080340800b8d0079688002973fdc000c0c757c009a7efa0800ec416b9002ee07bcbc049203a0d00076080014b7d658c80440807621002c7480160833d450005d0801e38e9bc00500801ddb003a6c80246ae7cc00dc08000a308000b506d885000208096fb0027b0801c08003f5003c18800c080005303624080264282dc00100efd8400380800c91018de4803a0802d07003090800208000ad04ae84800a080174123ad988032280000563f35c80520823ced0003308002080fe03000314804c0804e5f0008ac81ce0b9b3800f601f59c00200371a400e808015290780fc8002082930f000058802e080036d0cf15c80500839cc1000424807c04efe400261228a803ac08000ad07f200801e067a7c00800800d690039948052399d20009c080589700d21880b608073210007e4804e0800151080015b00ed21003616355c00843a8214004008001192be504804a027878003a,
  0x811d2500045c806e08093e50016d883e8090532b000018800c08117ef000d208050080008308d04080721f784c001e08007bb04c2e080120805261000f04803a15e9880044080015d010d00831298923c014a25b14800900828a3900017880240800925003760809aa2e19c00200806be100cfbc80340969d89000024800608021730b3b988068207b48000617c89c000c084de790002bc801c080becf00231c800c088701f00003c801208002ab0dfbf080240c229800060800067d6419c8002080059301f358806a310764014633990804fc0800089a00e60803631ea14003c0801105018b048068090b0c002e038c100044450cf8000a18474c01e00800a1f002cf480140801b050093a48006080074f00734080162659bc003c1a1d140072158778003c5f5a400126bd06cc003c080083f035b8c803e0804ee902da00801e0d1f7400040811ff90003cc800e,
  0x801949008178824e080167502db14802a0800bfb0036b8802808007d3009978801208002bd0adb8c80420800b9b0186c0804a092b84001e0800407417a1080d00805125000690806c080001f222f48802c2ffea000163b69ac00380daee4004008007ed06515480fe05897801da0819513000524813e05a118001c08010734060e0800611b04400320800cf10ad95080040803b890054a8801408003590140808006088b0bd00002c801002c66400360800a61015f788024080468b00096080200800511452960803a0f3e1c007208000d305f718815e129d94009c04147402820800b5d0026f0834008e19c5000030805a4a97cc002408002ab77a024802a08064150192c080300800f3106fea0801e080524b00b964801205cb80002a56b314002608009c723ca20800612bc84010876d3a400280805bc9000b1c80240f6bc4003808039dd02f51c80660f8db0004603d80c0060,
  0x82b5670001e48006022598013c08331000260801ab1000cd48024100001dbe0d2c801008007730800869002095004e1eedc0016e080a715000d448008155e0400420fd8b000160800bfb3259ec801408000e508001a501ce450046144c900032080130702c5248018022fb400cc078d6c01f60800b1b8baf88813a080682d023b64804e01b658010008d7e0700004880540800d552ab2e082060800a135bd4ac80a8859fdc00340800d210035348008080119b16ba7c80040a39ec0084087808500009c810e023220008c35b5080006067e940040080031d1827e4801208001610800445028f3900200802c0f0103a88060019a7801de080356f0008dc828e080352d018000800285ceac00240802fa500283c80664aa668000608002f500a7848034083da2900003c80d20a6770005c03c8a8002401fb10001e3b2abc002e08012af009e88803808000f108003cb012c290102bb6474014e,
  0x1ce0440066086d50d0000b081200601d000b808000bf067fe080320800f2901e29c80c6080036d13d65080640800fbb2bc968807e5813c40018080121f253164805a27bb9800020c45f490000048046af6098014a04764c030608016c3001758830e0bd40c003c3b635c004e081a7470020788064080094d03456081080803d7300b7908044080831b000848806c0356900052037a6400080805afb0006ec8054082174002e89d018012608001cd0d4c9480560488c000600801c19007b8080240801b2500093880ca0800665015b348020317f9c00120801bbf0022c0803a080050900aadc8044080042d003e2480b80979ec002a0800871012a80808a77553c017408002e700bd0c83fc08005e70249e48026080293f001e40801c0806f2f0036d8806808245dd00047880060800be9005b7c801808bc731000044801c0800305812bd4805a082a84d000090801a08005d100c2848078039764012c,
  0x870bb80176170a2c01540c22ec0140080050b00c95c80ba2d0e6000be0802dc50006548002080006708000951b7be1000a08582c70000e480621757c8003002c288007c081813d001110803014cfd0002a08000a701a8148218080a039001c24837c120c3c006201c870002e14b5b4008059b22c0024019ed4000c0803f6700ea4c80960c9748003401ecc000060800eb90045fc80f058db8c001e080242900262880320800611002c148010080010f2c83d480e00801e4d05dbe4805e08009d902e458804e080120d23328c803e0c6d00000c329ac800400801993007458807e080dd5f0006b4828e07acd0019208011ef01ae8c80540805227000414837408a4d3b00002c811209c8b800f808037f300237880820801ead02ed4c80320800e7102daa08022089aead00002480b0080013701976c8022080011b080033700f889000e2e9414001801a65c001c080015b343794808c,
  0x2d5d4001c0679d4000c0800d0f0015b48042080732b001068800e083c6fb000214803c17efc4000a080089b003f00803c0796680060080052728fde8806618483c00120824ec9000078802c056780002ecfebbc00120803e3300f6008042080259f04235481320800251006c48803c0801391002ee080180803bcb03b250801a08003d7011fe4847e0800097204cc080900801357004fe083320802d4d00178c80060815893000bf080182c1f8000165a93fc00503c4564005808018d706ed3c802008114a700145c8130021c8400e60801f97001678800c0cc380006495edb80012080085f01fa9480360a2228000c545e50003c58d808009c0800aab35322080260802e1f01826c800c083738d000244802a032ee8007602871c0036039db000380489e0004611d47400f00802f09015aa4805a06054000e0040300001208027a70012ec803a,
  0x80033d333740802a153824006a18eda80042081c4b30007d480300801db7002ed4803c024f2400b4301adc005a081642f0016208140080264b0310a080c60ade9400c008005fb018124806a080109d031d40804a01c9f4055003c234002608012290878c0802ac70d74001028734c0002031588003a01fa6400c0080051100e40c80960801b3704012880206e7de80046080244108f9dc800608006cd0026d080323a80640046084ba00002080103d001144800c968dac00460801597023f88800c0808d23006f608056080016f009ac480640800139080028703f2dd000c080115f00f90c809207b970019c0552a8003e08017e90028848276080ea850005308120aca5d001da1e5f9c025209ea26b000008800c08001b1aa2120803a08001eb06687c800c0802ba50a565480260a2c16500000881360802011009a2c803c0804f91003744801a0848d3f0000708030083a51d0001f0802a,
  0x19cd44003c080624b001abc808a08015d700b488830c08080db0141d08288081a6bf001220803a22fcec005408040f7014c7c800c081171d0047948054058a04027808006c50d7f1480d034faf4004208485f90001b080140800de500998880c694388c0024229ccc009604b9b80022628f8c001202efe0000808036cd002d10800c180000b08000592a5009001c2c76c00036080067f0024fc804e080008308001c103cd990036080202900eb5c802c083aa8100004480100a5f59500000c803c05c34c007e04fce0006c08021850162a8805a1800013c22d1c833008004ff18323480080801391002f8c80060807f43004348803c081505f002960806601b1fc006c812e7c007e0590c00058270c30034a080d7bd00685c80ae08004814396a08018080001f5377f08064080428500b35880480819dd7001548800e10d38c000c05ea2400049d89b4004a2ae4f8008208044c9018ffc8002,
  0x8003df0135c0802a08014a1091bfc80542fed9400ec026a04001c0da67c01fa0923c0047409b51800dc08016f908ef2080c26151c4010614f8b0001222c31400448b0a2400220800df34bf7e080500802a2f000700809603cbec001e1256c800100801cf31b3618801843eee800d8080a175000258802c08005c90041c080301c69a0003c0803637066478801219b9dc0016080006b082548804808a978004203456c004e56eff801740801f0d0016808062098cbc025010f0a40144080534701ba1480c607939802b237d94c00a8080019900972c80480809f4300057c80029593c0001e082c41900040480d2581b60000408005770056288038bc90c80022080065301b09c801a82ced0004e75e0b40006a22e78001e45d2ac004c08047e100066c802c065d1c000c6f449c0018,
  0x65910001e148254007e0251e80018080145910ada88090080298f04ea088084886440013e0d2504003c08002ab00e88c80360671a000240811f6f003618803c0804e67000ae0804a2f2c640094080134f135c5480020800dc903112080580800977c936f080120d077c002008000830d159c800408018430009b4804e8ed9280006080092f001b9c80420806719000888801a051f2c00480806ca100104c81e608002bd2fba38814a080157d00164c834095e05c003008000290800043189295001a0800239007d20827c9bbb080124025320010440086800100800061026ad880024d71b4000a98dd20002a0804db10006fc800208005514c26588064104040008a0803a4b006804803008a4b7b00003c804e08142370001508066083048700012c8068080044f08fb7c8006080281f003e08800408000e313b600804a080985100ad14802e29bfb00074052f58001e021d540016,
  0x80004708002cf0e673100545a90780008080116f1c40c8800c080337f08392080b211a7140074035b6400160825f6d000618803e086b0f90001fc80840781b4007267fa000340080023908958080e6080009503157482ac08103cd00016c804c67893c00260d0f580118080048104b3a8812690ff5400260801e6d000eb080ae348a9400dc106d94003c1ac9dc001844d204002c080551b001bd4801e04a9e0003a084f12700003c802a0802861003e28802a740bec000ea09798013c8420700030080040f00a590827e035b2400ea080002b0800043172481002e08020fb002904800e0805615013048803a38f28c00ba08048790043208164076298006008119cb000848820a4ec40c018c99eb240048080b813004dbc805204d9e8000c0272a000240800337034ff8800e10c3e4000a119b68006c15ea300026057c4c009a,
  0x80359b00f7f0802408003d7008698802408008a52a6e80800a0805eaf0038f480b42c6e74005408026c903369c80624abd68042457d170049408003fd00e24880064c46cc0028081326500012c804a080016103bbb8805408000e5250c908022080c15b0002dc800603e340000eb937bc000603d598001014d348000e0802263002e34802ab211c8005a08007270060f4804609f3a8004e06357c0050021634003403a494003002ef5c000611908800120800301080045d0071dd00024e2cb0005410a318006a052074004a080041b096800807c0245e800ec0801ebb00d5b0800602a2a402fe7da52801860800463004ac4831e08432d7000120806810e250006ada41bc009004484400062959b0000c058368002605137c002a0bbeb8000c641ec00012d3d86c00d009f9cc0066,
  0x8006b90b9f78805e094e54025e030c000134081039100041880cc08004cf017000808808004a957d8f08032080035f013b1c80b8083a6610000cc802408001c117939480140847d4f0002748264a1fa2c002208009ad19e2a080180800101080026b0ac051008492c3b8002008168890018088016040b54001404b5fc00581d0ba400420800b290044a080240800ffb49282881c80804e95000e88802c1000013cbc710801e0df774004e0a9c88000a0809c9d0002c4809e0800a9300d6d88046080006b023334805074edfc0028080c2b300387c81b00802a9d00b754862c0b2abc002e08028ed0cbf58800209356c0022037950000808005bf002f608006a12234003c085494f00022c800a704358006e01a174007885e11c006a0905d3700001880d80802897096168802a57be8c0002487960001c080002b0af1e8806c51ddd000020801aff1d695480300ad2b4004e,
  0x80005909ed0080260aa5ac001e1220980060080808f0010e8800608053b90030c4803601b040002e08005814d085c80080801c3d0263fc80307871fc000a08006d9002760810808005bf2fdb108078263fa000ce0800ce300d03480520805ed9006ba080b603155c007c08000e3033b7c810a03cf9800cc18f170011e08005ad003ec4820c2e0a84005427e5dc0114080052f02c2ac80460800cc708b9e0818079caa0003c8a5478008c0812cf1001d9080160800265080046900dd35009646a83800420a017c009e0800a81037318802a0800095175afc800a081eb5d0000f0800808068e10004408040b4c9c00002080008902280480c603407001609a27b0024c08002f9027888811008013f30023d8801208005b300827c801008006f1b202cc80020372d0002803af2000a208079c90004d48120087b80f00003c801401f0cc00c00817e430002d4810e08053f50003288030,
  0x1df4dc002e028cf8005a08e314009608023b1061f08800e0801ae30871c48028080001d51dd04807e07a3a001680800209080050300c99100e012d75002ce080001157efac80620552d0002a0511f4003c2e240400301885e4013802af340064080221b000ef481160800d6933c3e08072080a80b000cac80fa2dc16800260679540016080150b000d508068551e400046081825100252c805a2478000078080016f2d6030803c01e798004207ebac0008080110b014eb4800a08029e901b5108006042a44005c080018d0d50ac801208005cf0137d880248815c00064403128007e0a8e1c0002080025706e01880420801c99045dac802808007d3008fdc824608055510027d886ea080076100209480080800d8503c6ec8010081e2ef0004a480180838e1b0001bc800c7c0704000e112490002e050dfc008084aa0c004208002510066b08028,
  0x8046030003e88040032fb8001e8cc4240008080071f0a4fe480160369f0006c623058006eb0870c020a08003cb0272c885a008042cb0008f880ee05e8fc003c206ba400503594d400460801df902cfe880140800ae50e552080520307a4000612d3b00018080080f00f0c080540802f0b04231880843d0770006203c7ac006a0806faf00c3188036026e2c001408010a3023dec801e7ccc7800cc6b2130000a080041b01ce3c80200802c93000b24808a08017b907a978806a2e6a7c006820221c00460aef4802300800359049268813608061b500597c82420802a5f04e188813e15839c0034080048b010644807a03b210010208000590447dc80342f237400500802e250070b4802a0693b0002e377e2c000c1c530c00fc080445300045c8012080914f00b0a0801208003f1342a7480860808da7012830801c2f0ad8007a,
  0x8015c10012f08252085c9c500009c816e0804bad02301080320800071080032905d9a500240827ac30002bc803a0802f830076508140a41850021408029030009d8800c0821f65000b7080627ad334000c020e3c00a08114dc00c020ebb4004a080016f080079f00c2c10018080a3490002508028080017b023940807e080399b000804805a080794b004770807a0495ac00825907180018080018501d77880080515980084b6d6b0005844b320002008080ad0013a0841a0800cf10f0f3481aa08009a30379d88022032c040042080003d080052f04be11001e0ffce4002c0b4fd4023807ae140006079200000208767bf000064806624d930013e0d0b4c007808003590800469004575005a6ac3900058b08da00006080365301500c8018033f3c000c080164f013efc801e0803b53039990800c084b67300004880500a5c88000c01c300008801d1f000020b8d4db0000048012,
  0x41c04400300559640024104da400ea08042f1015628803c0823a650001c0805a116014009001e1c400d8087780f00009481eabbbc1800aa08026cb0597c48126083965300059880a00809d2700841881aa566874015e080048b00b45880164a22fc003c0816c910004ec8014382804000a6b4d38006e080097101999c801c0808f6900135c802a206d90002a0801c4b02d96c800608072e300e67080360808cad0003e4805008003fb00437c82e208000ad08000b306f681001e08004a901511c80ae08042890490d880b80679c800f2796b34001201c5b0007c0821277000768804e0800125080042701296d00980808d230001b481ce2374f0009c08006ad004df881ce0802a6d000734800a08071ef005bf88012080cd51000bf4804e3fe3b8001e0804b650005c4801801a03400140807685015b9c801c3bfb8c0048080500303858c801408001a5044bf48028021f540014263bf4008e,
  0x801cf9003290800c080018d2ebb6880a808819a30000f88088080f87b00079880200801e89005398800c080c8f900196080700800119080024b020281003c03fa68013e08553cd00005481c4080062b061b748168318d6c033c080151f008974802803f4ec002a0802f6f029238809e79d22400960823575000070801c080002508001c9cbd5b900aa1781e40004dad6b40074080e81b0017d480d60800d3f4ced68800e1f795400040898851000024800208ac66d000020802e08157a900047480a80cefdc00480801ef70038f4803608008ef3b9988804a08087a90135dc800c04372400225f9a48001a9dad8c00c608003fb1e6728817813dc28005408035bd013b3084d003485001e4051dc8002408016550fdd40802a08486290002dc801436779c001c08000c10c6ad48012185b0800980800bb7002a5880be01c6ec002a19f3080092431ecc00361439c8000a08000b30236dc8008,
  0x92dc40059a23b24c0064d3b5c4001e080a693000cd8803608051e3034b3c802a08640a90000788018143fb8003c10a160006218f1e400760960f00050058d9000161c55dc00060813cbb000918803c08003d70179a08006080694f011acc801208002b3080039700cc31005c08034010052e88004082496b0005708024080065b6e2fc880440800a9f0747a080100800e594acdc08020081052f000a008016080006706bd0c80380800f4304073c80180800c070c577c80780800293080064d007a9d000a2cfeb0001e0803bcb001a34803e0806d3f0007e88042897164002808226c00e4031cd402cc0869a40310080759d001704824824157c003423d5f400803c11b4001608000f1080012523a90100300800dfd7a32e0803c0809b6f00ac38803c055b3000066e25fc000206572000540800f7f0068c88018086432d000058802404e38000221480440038034c34004e,
  0x8001d308d16880de0267cc001401de54013208003c700532081a4080131932255880286667c8005a0800fa10237e480da0322a000fc0818c5b0015b8800408001f3084f60805002a2c0001c08032f30004c88060080762d001698802049e698001886c728000408031b1003870801a0c2ef401202c0a5c0192a2200802ac080181321bb60802808009250148b0802a182694004e0800b6f0371a0801808006b90b5fb080c03a21500014a0b6e8021c0493d0003a08000b567a72480960805ffb003d50801201ac3400027b03f8002e081a0050001ec80ae08002d708002f9018e110008048080001608008f5005994802a08000351ae8008044b44f28003a194ed40122,
]

theorem S0 : RSFrame.seg 52065158000000 52065158997592 0x410400000110500114000114100000414410014410104104000000110414114104514044544045504045550510505514415114145141004410554501104501055100141015114511555115501555505545101454554514144551041554004441544555515455154015554154145155544114515155141500455514115115555545544115551515115154555154555555555555145515454514555455515544554545545505555114555145501555555155545515545555555545555544555155154555555555555155555555554555555555555555555555555555155554555555555555555555515555555545555555555555545555515555555555555555555554555555155555555555555555555515555545555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555551555554555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065157991808 0x0 D0 7536 = true := by decide +kernel

theorem F : RSFrame.finOK 52065158000000 52065159000000 52065158997592 0x410400000110500114000114100000414410014410104104000000110414114104514044544045504045550510505514415114145141004410554501104501055100141015114511555115501555505545101454554514144551041554004441544555515455154015554154145155544114515155141500455514115115555545544115551515115154555154555555555555145515454514555455515544554545545505555114555145501555555155545515545555555545555544555155154555555555555155555555554555555555555555555555555555155554555555555555555555515555555545555555555555545555515555555555555555555554555555155555555555555555555515555545555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555551555554555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065158 * 1000000 ≤ n → n < 52065159 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065158000000 52065157991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065158 <= b) (hhi : b < 52065159) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065158 52065159 RSData.cov b hb hlo hhi
