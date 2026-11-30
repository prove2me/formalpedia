-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_bergman_eq_sum_920a499c1a87
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:24:13.759786+00:00
-- url     : https://prove2.me/submissions/2c1e02d4-c308-4b5b-9fb8-149c59720c0b

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
import Definitions.hex_46.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_7c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M SectionPairing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable (V : Submodule ℂ (Fin A.n → X → ℂ))
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (W : Weight L) (dV : SmoothVolume A) (n : ℕ)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanIntegrable
theorem _root_.solution (hV : V ≤ L.sections n) [FiniteDimensional ℂ V] :
    ∃ (m : ℕ) (u : Fin m → Fin A.n → X → ℂ), (∀ i, u i ∈ V) ∧
      ∀ x, bergman W dV V n x = ∑ i, ptNormSq W n (u i) x := by
  let cd : InnerProductSpace.Core ℂ (SectionInnerProductSpace V) := core V W dV n hV
  let : NormedAddCommGroup (SectionInnerProductSpace V) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (SectionInnerProductSpace V) := InnerProductSpace.ofCore cd.toCore
  have hinner : ∀ v w : SectionInnerProductSpace V,
      ⟪v, w⟫_ℂ = ∫ x, pairing W n (val V v) (val V w) x ∂dV.μ := fun _ _ ↦ rfl
  have hnorm : ∀ v : SectionInnerProductSpace V, sectionL2NormSq W dV n (val V v) = ‖v‖ ^ 2 := fun v ↦ by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v]
    show _ = RCLike.re (∫ x, pairing W n (val V v) (val V v) x ∂dV.μ)
    rw [integral_pairing_self, RCLike.re_to_complex, Complex.ofReal_re]
  let b := stdOrthonormalBasis ℂ (SectionInnerProductSpace V)
  refine ⟨_, fun i ↦ val V (b i), fun i ↦ val_mem V (b i), fun x ↦ ?_⟩
  let ev : SectionInnerProductSpace V →ₗ[ℂ] ℂ :=
    (LinearMap.proj (R := ℂ) x).comp ((LinearMap.proj (R := ℂ) (chartIdx A x)).comp (val V))
  set w := Real.exp (-(n : ℝ) * W.φ (chartIdx A x) x) with hw
  have hw0 : 0 ≤ w := (Real.exp_pos _).le
  have hpt : ∀ v : SectionInnerProductSpace V, ptNormSq W n (val V v) x = ‖ev v‖ ^ 2 * w := fun _ ↦ rfl
  let r : SectionInnerProductSpace V := ∑ i, conj (ev (b i)) • b i
  have hr : ∀ v, ev v = ⟪r, v⟫_ℂ := fun v ↦ by
    calc ev v = ev (∑ i, ⟪b i, v⟫_ℂ • b i) := by rw [b.sum_repr']
      _ = ∑ i, ev (b i) * ⟪b i, v⟫_ℂ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      _ = ⟪r, v⟫_ℂ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, Complex.conj_conj]
  have hrn : ‖r‖ ^ 2 = ∑ i, ‖ev (b i)‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_conj_symm, ← hr, Complex.norm_conj]
  have hsum : ∑ i, ptNormSq W n (val V (b i)) x = ‖r‖ ^ 2 * w := by
    rw [hrn, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ hpt _
  have hle : ∀ s : V, ptNormSq W n (s : Fin A.n → X → ℂ) x / sectionL2NormSq W dV n s ≤ ‖r‖ ^ 2 * w := by
    intro s
    let v : SectionInnerProductSpace V := s
    change ptNormSq W n (val V v) x / sectionL2NormSq W dV n (val V v) ≤ ‖r‖ ^ 2 * w
    rw [hpt, hnorm]
    have hcs : ‖ev v‖ ≤ ‖r‖ * ‖v‖ := by rw [hr]; exact norm_inner_le_norm r v
    rcases eq_or_ne ‖v‖ 0 with h0 | h0
    · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      positivity
    · rw [div_le_iff₀ (by positivity)]
      have h2 : ‖ev v‖ ^ 2 ≤ (‖r‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      nlinarith [mul_le_mul_of_nonneg_right h2 hw0]
  have hattain : ptNormSq W n (val V r) x / sectionL2NormSq W dV n (val V r) = ‖r‖ ^ 2 * w := by
    have hn : ‖⟪r, r⟫_ℂ‖ = ‖r‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [hpt, hnorm, hr, hn]
    rcases eq_or_ne ‖r‖ 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [hsum]
  refine le_antisymm (ciSup_le hle) ?_
  exact le_ciSup_of_le ⟨_, forall_mem_range.2 hle⟩ (show V from r) hattain.ge
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanIntegrable
