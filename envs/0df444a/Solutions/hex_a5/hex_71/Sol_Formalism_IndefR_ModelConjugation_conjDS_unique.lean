-- Prove2me | solution 1 for Formalism.IndefR.ModelConjugation.conjDS_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T17:02:56.458126+00:00
-- url     : https://prove2.me/submissions/3c245ecf-c7a3-4938-834d-bda925676d8b

import Mathlib
import Definitions.hex_2b.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DiscreteSeriesHolds
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_LowestKType
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Theorems.hex_28.hex_a3.Thm_P2M_PI_ZuckTensorWork_revM_mem_UJset__7a93c3174ea3
import Theorems.hex_b1.hex_c2.Thm_PI_ZuckTensorWork_discrete_series_holds
import Theorems.hex_2b.hex_fe.Thm_PI_ZuckTensorWork_harish_chandra_holds
import Theorems.hex_45.hex_e0.Thm_PI_ZuckTensorWork_revM_revM
import Theorems.hex_72.hex_d0.Thm_PI_ZuckTensorWork_spectral_gap_holds
import Theorems.hex_6e.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_G2_discrete_series_props_large_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
open PI.ZuckTensorWork
variable {n : ℕ}
namespace Formalism.IndefR.ModelConjugation
theorem _root_.solution (ε : Fin n → Bool) (lam : Fin n → ℝ) (hlam : Formalism.QuantumDeterminants.IsHCParam lam) (h : ℝ)
    (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hbig : 2 * (n : ℝ) < h)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : Formalism.MainNotions.S.IsDS ε lam σ)
    (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')) (hσ' : Formalism.MainNotions.S.IsDS (revE ε) (revP lam) σ') :
    ∃ U : H ≃ₗᵢ⋆[ℂ] H', ∀ m ∈ Formalism.MainNotions.S.UJset ε, ∀ x, U (σ m x) = σ' (revM m) (U x) := by
  have hC : Formalism.MainNotions.S.IsDS (revE ε) (revP lam) (sigC σ) := discrete_series_holds n ε H σ lam hσ
  have hlam' : Formalism.QuantumDeterminants.IsHCParam (revP lam) := harish_chandra_holds n lam hlam
  have hgap' : Formalism.QuantumDeterminants.GapAtLeast (revE ε) (revP lam) h := spectral_gap_holds n ε lam h hgap
  obtain ⟨-, -, -, -, hU⟩ := ReciprocityTheory.ChartRestriction.DS.G2.discrete_series_props_large_gap n (revE ε) (revP lam) hlam' h hgap' hbig
    (Cj H) (sigC σ) hC
  obtain ⟨U', hU'⟩ := hU H' σ' hσ'
  refine ⟨(toCj H).trans U', fun m hm x => ?_⟩
  have hm' : revM m ∈ Formalism.MainNotions.S.UJset (revE ε) := revM_mem_UJset' hm
  have e1 : Cj.mk (σ m x) = sigC σ (revM m) (Cj.mk x) := by
    show Cj.mk (σ m x) = cjOp (σ (revM (revM m))) (Cj.mk x)
    rw [revM_revM]
    rfl
  show U' (Cj.mk (σ m x)) = σ' (revM m) (U' (Cj.mk x))
  rw [e1, hU' _ hm']
end Formalism.IndefR.ModelConjugation
