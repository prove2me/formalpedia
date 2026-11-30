-- Prove2me | solution 1 for GlobalTheory.SlopeExt.rk_mul_mu_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:46:03.73751+00:00
-- url     : https://prove2.me/submissions/11fd3550-9944-4c2d-984d-3aee420d1f93

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Theorems.hex_33.hex_e8.Thm_Formalism_ExtensionFiltration_HermitianIdempotentFrameLemmas_nPl_ne_zero
import Theorems.hex_b6.hex_fc.Thm_Formalism_ExtensionFiltration_HermitianIdempotentFrameLemmas_rk_mul_mu
import Theorems.hex_6d.hex_37.Thm_Formalism_HN_HeightGram_norm_det_gramPl
import Theorems.hex_1e.hex_17.Thm_Formalism_HN_htGram
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeExt
namespace GlobalTheory.SlopeExt
theorem _root_.solution {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (X : InfinitePlace K → Matrix ι ι ℂ) (hX : ∀ v, IsUnit (X v).det) {j : ℕ} (e : Fin j → V)
    (he : LinearIndependent K e) (L : Submodule (𝓞 K) V) (hL : L.FG)
    (hle : Submodule.span (𝓞 K) (Set.range e) ≤ L) (hj : Formalism.HN.rkK L = j) :
    (Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex L.toAddSubgroup ≠ 0 ∧
      (∀ v, 0 < (Formalism.HN.gramPl b X v e).det.re) ∧
      (Formalism.HN.nPl K : ℝ) * ((j : ℝ) * Formalism.HN.muDef b X L) =
        Real.log ((Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) -
          ∑ v, Real.log (Formalism.HN.gramPl b X v e).det.re := by
  obtain ⟨h1, h2⟩ := Formalism.HN.htGram K V ι b X hX j e he
  have h3 := h2 L hL hle hj
  have p1 := (Formalism.HN.plLat K V ι b X hX L hL).2.2
  have p2 := (Formalism.HN.plLat K V ι b X hX _ (Submodule.fg_span (Set.finite_range e))).2.2
  have hi : ((Submodule.span (𝓞 K) (Set.range e)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≠ 0 := fun h => by
    rw [h, mul_zero] at h3
    exact p2.ne h3
  have hne : ∀ v ∈ Finset.univ, (Formalism.HN.gramPl b X v e).det.re ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (h1 ▸ p2.ne')
  refine ⟨by exact_mod_cast hi, fun v => lt_of_le_of_ne ?_ (hne v (Finset.mem_univ v)).symm, ?_⟩
  · rw [← Formalism.HN.HeightGram.norm_det_gramPl]; exact norm_nonneg _
  · have h4 := congrArg Real.log (h3.trans h1)
    rw [Real.log_mul p1.ne' hi, Real.log_prod hne] at h4
    have h5 := Formalism.ExtensionFiltration.HermitianIdempotentFrameLemmas.rk_mul_mu b X hX L hL
    rw [hj] at h5
    rw [h5, mul_div_cancel₀ _ Formalism.ExtensionFiltration.HermitianIdempotentFrameLemmas.nPl_ne_zero]
    linarith
end GlobalTheory.SlopeExt
