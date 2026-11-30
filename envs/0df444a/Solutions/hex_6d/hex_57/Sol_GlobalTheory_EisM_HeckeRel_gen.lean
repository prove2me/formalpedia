-- Prove2me | solution 1 for GlobalTheory.EisM.HeckeRel.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:11.135572+00:00
-- url     : https://prove2.me/submissions/c7a4b227-3677-410c-86a3-260ac4ad5d68

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations
import Theorems.hex_e0.hex_92.Thm_GlobalTheory_EisM_HeckeRel_gcd_pow_mul
import Theorems.hex_6d.hex_53.Thm_GlobalTheory_EisM_HeckeRel_sum_divisors_mul_coprime
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.HeckeRel
namespace GlobalTheory.EisM.HeckeRel
theorem _root_.solution (f g : ℕ → ℂ) (hf : ∀ a b : ℕ, f (a * b) = f a * f b)
    (hg : ∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n)
    (hpp : ∀ p a b : ℕ, p.Prime → g (p ^ a) * g (p ^ b) =
      ∑ i ∈ Finset.range (min a b + 1), f (p ^ i) * g (p ^ (a + b - 2 * i))) :
    ∀ m n : ℕ, 0 < m → 0 < n → g m * g n = ∑ δ ∈ (Nat.gcd m n).divisors, f δ * g (m * n / δ ^ 2) := by
  suffices H : ∀ s m n, m * n = s → 0 < m → 0 < n →
      g m * g n = ∑ δ ∈ (Nat.gcd m n).divisors, f δ * g (m * n / δ ^ 2) from
    fun m n hm hn => H _ m n rfl hm hn
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro m n hs hm hn
  by_cases h1 : m * n = 1
  · have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_left h1
    subst hm1 hn1
    have := hpp 2 0 0 Nat.prime_two
    simpa using this
  have hp : (m * n).minFac.Prime := Nat.minFac_prime h1
  have hpd : (m * n).minFac ∣ m * n := Nat.minFac_dvd _
  generalize (m * n).minFac = p at hp hpd
  obtain ⟨a, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  obtain ⟨b, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hn'0 : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hpmn : ¬ p ∣ m' * n' := fun hd => (hp.dvd_mul.1 hd).elim hm' hn'
  have hab : a + b ≠ 0 := by
    intro hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    simp only [pow_zero, one_mul] at hpd
    exact hpmn hpd
  have hmn : p ^ a * m' * (p ^ b * n') = p ^ (a + b) * (m' * n') := by ring
  have hlt : m' * n' < s := by
    rw [← hs, hmn]
    have h2 : 2 ≤ p ^ (a + b) := le_trans hp.two_le (Nat.le_self_pow hab p)
    have h3 : 0 < m' * n' := Nat.mul_pos hm'0 hn'0
    nlinarith
  have IH := ih _ hlt m' n' rfl hm'0 hn'0
  have cop : ∀ e x, ¬ p ∣ x → (p ^ e).Coprime x := fun e x hx =>
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hx)
  have hGp : ¬ p ∣ Nat.gcd m' n' := fun hd => hm' (hd.trans (Nat.gcd_dvd_left _ _))
  rw [hg _ _ (cop a m' hm'), hg _ _ (cop b n' hn'), gcd_pow_mul hp hm' hn',
    sum_divisors_mul_coprime (cop _ _ hGp), Nat.sum_divisors_prime_pow hp]
  have e1 : g (p ^ a) * g m' * (g (p ^ b) * g n') = (g (p ^ a) * g (p ^ b)) * (g m' * g n') := by ring
  rw [e1, hpp p a b hp, IH, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun y hy => ?_
  have hi' : i ≤ min a b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hyG : y ∣ Nat.gcd m' n' := Nat.dvd_of_mem_divisors hy
  obtain ⟨u, hu⟩ := hyG.trans (Nat.gcd_dvd_left m' n')
  obtain ⟨v, hv⟩ := hyG.trans (Nat.gcd_dvd_right m' n')
  have hy0 : 0 < y := Nat.pos_of_mem_divisors hy
  have hq1 : m' * n' / y ^ 2 = u * v := by
    rw [hu, hv, show y * u * (y * v) = y ^ 2 * (u * v) by ring, Nat.mul_div_cancel_left _ (by positivity)]
  have hq2 : p ^ a * m' * (p ^ b * n') / (p ^ i * y) ^ 2 = p ^ (a + b - 2 * i) * (u * v) := by
    have hexp : p ^ (a + b) = p ^ (2 * i) * p ^ (a + b - 2 * i) := by
      rw [← pow_add]; congr 1; omega
    rw [hmn, hexp, hu, hv, show p ^ (2 * i) * p ^ (a + b - 2 * i) * (y * u * (y * v)) =
      (p ^ i * y) ^ 2 * (p ^ (a + b - 2 * i) * (u * v)) by ring,
      Nat.mul_div_cancel_left _ (by have := hp.pos; positivity)]
  have huv : ¬ p ∣ u * v := fun hd => hpmn (hd.trans ⟨y * y, by rw [hu, hv]; ring⟩)
  rw [hq1, hq2, hf, hg _ _ (cop _ _ huv)]
  ring
end GlobalTheory.EisM.HeckeRel
