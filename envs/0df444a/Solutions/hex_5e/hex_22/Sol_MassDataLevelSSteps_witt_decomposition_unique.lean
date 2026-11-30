-- Prove2me | solution 1 for MassDataLevelSSteps.witt_decomposition_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:55:26.62835+00:00
-- url     : https://prove2.me/submissions/53ad60d9-1d3a-42cf-854e-367463cc3561

import Mathlib
import Definitions.hex_e8.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LocLevi
import Definitions.hex_2a.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatAdapted
import Definitions.hex_64.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_CMInst
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Theorems.hex_b0.hex_6e.Thm_MassDataLevelSSteps_hermForm_sub_right
import Theorems.hex_11.hex_a5.Thm_MassDataLevelSSteps_hermForm_sum_right_alt
import Theorems.hex_a0.hex_10.Thm_MassDataLevelSSteps_hermForm_rational_vectors
import Theorems.hex_b0.hex_a5.Thm_MassDataLevelSSteps_mem_tensor_span_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {R σ J}
namespace MassDataLevelSSteps
theorem _root_.solution {r : ℕ} (P : Frame E n r) (hee : ∀ a b, hE σ J (P.e a) (P.e b) = 0)
    (hef : ∀ a b, hE σ J (P.e a) (P.f b) = if a = b then 1 else 0)
    (hfe : ∀ a b, hE σ J (P.f a) (P.e b) = if a = b then 1 else 0)
    {x a w b c : Fin n → R ⊗[F] E} (hx : x ∈ spanR (F := F) R P.e Set.univ)
    (ha : a ∈ spanR (F := F) R P.e Set.univ) (hc : c ∈ spanR (F := F) R P.f Set.univ)
    (hw : WbR R σ J P w) (hb : WbR R σ J P b) (h : x + w = a + b + c) : w = b := by
  classical
  have hax : a - x ∈ spanR (F := F) R P.e Set.univ := Submodule.sub_mem _ ha hx
  obtain ⟨g, hg⟩ := mem_tensor_span_iff (R := R) P.e (a - x) hax
  obtain ⟨d, hd⟩ := mem_tensor_span_iff (R := R) P.f c hc
  have hw' : w = a + b + c - x := by
    rw [← h]
    abel
  have hwb : w - b = (a - x) + c := by
    rw [hw']
    abel
  have hd0 : ∀ k, d k = 0 := by
    intro k
    have h1 : hR R σ J (ratV (F := F) R (P.e k)) (w - b) = 0 := by
      rw [hermForm_sub_right, (hw k).1, (hb k).1, sub_self]
    have h2 : hR R σ J (ratV (F := F) R (P.e k)) (a - x) = 0 := by
      rw [hg, hermForm_sum_right_alt]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hermForm_rational_vectors, hee, map_zero, mul_zero]
    have h3 : hR R σ J (ratV (F := F) R (P.e k)) c = d k := by
      rw [hd, hermForm_sum_right_alt, Finset.sum_eq_single k]
      · rw [hermForm_rational_vectors, hef, if_pos rfl, map_one, mul_one]
      · intro i _ hik
        rw [hermForm_rational_vectors, hef, if_neg (Ne.symm hik), map_zero, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hwb, hermForm_add_right_bis, h2, h3, zero_add] at h1
    exact h1
  have hc0 : c = 0 := by
    rw [hd]
    exact Finset.sum_eq_zero fun i _ => by rw [hd0 i, zero_smul]
  have hg0 : ∀ k, g k = 0 := by
    intro k
    have h1 : hR R σ J (ratV (F := F) R (P.f k)) (w - b) = 0 := by
      rw [hermForm_sub_right, (hw k).2, (hb k).2, sub_self]
    have h3 : hR R σ J (ratV (F := F) R (P.f k)) (a - x) = g k := by
      rw [hg, hermForm_sum_right_alt, Finset.sum_eq_single k]
      · rw [hermForm_rational_vectors, hfe, if_pos rfl, map_one, mul_one]
      · intro i _ hik
        rw [hermForm_rational_vectors, hfe, if_neg (Ne.symm hik), map_zero, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hwb, hc0, add_zero, h3] at h1
    exact h1
  have hax0 : a - x = 0 := by
    rw [hg]
    exact Finset.sum_eq_zero fun i _ => by rw [hg0 i, zero_smul]
  have hwb0 : w - b = 0 := by
    rw [hwb, hax0, hc0, add_zero]
  exact sub_eq_zero.mp hwb0
end MassDataLevelSSteps
