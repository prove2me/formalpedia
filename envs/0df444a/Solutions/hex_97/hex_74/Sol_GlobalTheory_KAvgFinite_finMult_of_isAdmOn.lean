-- Prove2me | solution 1 for GlobalTheory.KAvgFinite.finMult_of_isAdmOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:36:10.495077+00:00
-- url     : https://prove2.me/submissions/2918b8b4-0507-45d5-9b26-745ba20ec4ef

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_e1.hex_c1.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientExistence
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixConclIffOfIsDS
import Definitions.hex_fa.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFinite
import Definitions.hex_ae.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteApproximateIdentity
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_df.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKProjectorFiniteDim
import Theorems.hex_46.hex_68.Thm_GlobalTheory_KAvgFinite_onMatrices_kg
import Theorems.hex_94.hex_19.Thm_GlobalTheory_HCUnitary_maxCpt_UJset
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_82.hex_3f.Thm_GlobalTheory_SchurProjCompare_isURepOn_iff
import Theorems.hex_62.hex_f7.Thm_GlobalTheory_SchurProjCompare_onMatrices_umat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KAvgFinite
open GlobalTheory.SchurProjCompare (onMatrices onMatrices_umat isURepOn_iff)
variable {n : ℕ} {ε : Fin n → Bool} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
namespace GlobalTheory.KAvgFinite
theorem _root_.solution {π : UJ ε →* (U →L[ℂ] U)} (h : GlobalTheory.LinRed.IsAdmOn (UJset ε) (onMatrices ⇑π)) :
    FinMult (fun k : KG ε => π (k : UJ ε)) := by
  intro S hS hst hirr
  have hK : ∀ S' : Submodule ℂ U, GlobalTheory.LinRed.IsKStable (UJset ε) (onMatrices ⇑π) S' ↔
      ∀ k : KG ε, ∀ w ∈ S', π k w ∈ S' := by
    intro S'
    unfold GlobalTheory.LinRed.IsKStable
    rw [GlobalTheory.HCUnitary.maxCpt_UJset, ← range_toMK]
    constructor
    · intro h k w hw
      rw [← onMatrices_kg]
      exact h _ ⟨k, rfl⟩ w hw
    · rintro h _ ⟨k, rfl⟩ w hw
      rw [onMatrices_kg]
      exact h k w hw
  haveI := h.2.2.2 S hS ((hK S).2 hst) (fun S' hle h' => hirr S' hle ((hK S').1 h'))
  refine Submodule.finiteDimensional_of_le (S₂ := sSup {S' | ∃ T : U →ₗ[ℂ] U, S' = S.map T ∧
    ∀ k ∈ GlobalTheory.LinRed.maxCpt (UJset ε), ∀ w ∈ S, T (onMatrices (⇑π) k w) = onMatrices (⇑π) k (T w)})
    (sSup_le_sSup ?_)
  rintro _ ⟨T, rfl, hT⟩
  refine ⟨T, rfl, ?_⟩
  rw [GlobalTheory.HCUnitary.maxCpt_UJset, ← range_toMK]
  rintro _ ⟨k, rfl⟩ w hw
  rw [onMatrices_kg]
  exact hT k w hw
end GlobalTheory.KAvgFinite
