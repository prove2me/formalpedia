-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.DegI.lowK_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:45:28.437056+00:00
-- url     : https://prove2.me/submissions/2c52d6f2-27a0-4641-b82f-36d5c65fc370

import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_48.hex_86.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyDegreeRatioOfL2Uniqueness
import Definitions.hex_9e.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MemLpFrobCoef
import Theorems.hex_75.hex_1b.Thm_Formalism_MainNotions_BridgeDS3_lowest_K_type_mult_one_gapped


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.DegI
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BridgeLemma Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOneG]
namespace Formalism.MainNotions.S.Pv.DegI
theorem _root_.solution (hlam : IsHCParam lam) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDS ε lam σ) {h : ℝ}
    (hgap : GapAtLeast ε lam h) (hth : Formalism.MainNotions.GapDS.thrDS ε < h) : FiniteDimensional ℂ (lowKSub ε lam σ) := by
  obtain ⟨S, hS⟩ := hσ.2.2.2.2.2.1
  have hset : {S' | IsKTypeOf ε σ (Formalism.QuantumDeterminants.lowK ε lam) S'} = {S} := by
    ext S'
    constructor
    · intro h'
      exact BridgeDS3.lowest_K_type_mult_one_gapped n ε lam H σ hlam hσ h hgap hth S' S h' hS
    · intro h'
      rw [Set.mem_singleton_iff] at h'
      rw [h']
      exact hS
  have e : lowKSub ε lam σ = S := by
    unfold lowKSub
    rw [hset, sSup_singleton]
  rw [e]
  exact hS.1
end Formalism.MainNotions.S.Pv.DegI
