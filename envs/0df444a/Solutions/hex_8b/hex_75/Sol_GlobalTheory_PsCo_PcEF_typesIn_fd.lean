-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.typesIn_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:43.614799+00:00
-- url     : https://prove2.me/submissions/8c572e83-3114-4448-b04d-4f0a021e53ca

import Mathlib
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDimStableIsSumOfKTypes
import Definitions.hex_a4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyAveragesFiniteWeightStableSubspace
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleSubTop
import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrepAveragesFinDimSmoothOfKTypesAndPolyAverages
import Theorems.hex_ca.hex_6b.Thm_GlobalTheory_PsCo_TrAdm_isAdmissibleSub_top
import Theorems.hex_1a.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_mir_UJset_eq
import Theorems.hex_29.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_mir_isURepOn_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ReciprocityTheory.ChartRestriction.DS
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEG
variable {n : ℕ}
namespace GlobalTheory.PsCo.PcEF
theorem _root_.solution (ε : Fin n → Bool) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : GlobalTheory.PsCo.Pc1.Mat n → (H →L[ℂ] H)) (hσ : IsURepOn (UJset ε) σ)
    (hirr : Formalism.MainNotions.S.IsIrredOn (Formalism.MainNotions.S.UJset ε) σ) {A : Set (Fin n → ℝ)} (hA : A.Finite) :
    FiniteDimensional ℂ (typesIn ε σ A) := by
  have hσ' : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ := by
    rw [mir_isURepOn_iff, mir_UJset_eq]; exact hσ
  have hadm := GlobalTheory.PsCo.TrAdm.isAdmissibleSub_top n ε H σ hσ' hirr
  haveI : Finite A := hA.to_subtype
  have : ∀ μ : A,
      FiniteDimensional ℂ (sSup {S : Submodule ℂ H | S ≤ ⊤ ∧ Formalism.MainNotions.S.IsKTypeOf ε σ μ S} : Submodule ℂ H) :=
    fun μ => hadm μ
  exact Submodule.finiteDimensional_iSup _
end GlobalTheory.PsCo.PcEF
