-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.sub_iff_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:30:13.255252+00:00
-- url     : https://prove2.me/submissions/4353f106-2698-47bf-af84-a5c5c2a5d268

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_e1.hex_03.Thm_Formalism_L2_SG_Pf_LocModel_cok_one_subsingleton
import Theorems.hex_3b.hex_8a.Thm_Formalism_L2_SG_Pf_LocModel_iso_of_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory
open Classical
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocModel
theorem _root_.solution (M : Loc.Model F E) {m : ℕ} (Z : M.Mat (m + 1)) :
    Subsingleton (M.Cok Z) ↔ Quotient.mk (M.isoSetoid m) Z = trivCls M m := by
  constructor
  · intro h
    exact Quotient.sound (iso_of_sub M Z (oneMat M m) h (cok_one_subsingleton M m))
  · intro h
    have h2 : Quotient.mk (M.isoSetoid m) (oneMat M m) = Quotient.mk (M.isoSetoid m) Z := h.symm
    obtain ⟨φ⟩ := Quotient.exact h2
    haveI := cok_one_subsingleton M m
    exact φ.1.symm.injective.subsingleton
end Formalism.L2.SG.Pf.LocModel
