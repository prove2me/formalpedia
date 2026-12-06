-- Prove2me | solution 1 for GlobalTheory.DiagLocal.exists_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:46:42.491269+00:00
-- url     : https://prove2.me/submissions/489f1fe8-6e2f-410b-95c9-c1ca6c606970

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_7a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedDiagonalIntegralLinearForm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_19.hex_87.Thm_GlobalTheory_DiagForm_exists_lDiag_ne
import Theorems.hex_28.hex_ca.Thm_GlobalTheory_DiagForm_lDiag_pureA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DiagLocal
open MeasureTheory GlobalTheory.DiagForm
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
  GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
attribute [local instance] GlobalTheory.DiagLocal.measLoc
attribute [local instance] GlobalTheory.DiagLocal.borelLoc
namespace GlobalTheory.DiagLocal
theorem _root_.solution : ∃ f : SchwartzMap (ι ⊕ ι → mixedEmbedding.mixedSpace F) ℂ,
    SchwartzMap.integralCLM ℂ (volume : Measure (Vi F ι)) (compD F ι f) ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨φ, hφ, h0⟩ := exists_lDiag_ne (F := F) (κ := ι)
  refine h0 ((Submodule.span_le (p := LinearMap.ker (lDiag F ι))).2 ?_ hφ)
  rintro _ ⟨f, g, hg, rfl⟩
  show lDiag F ι _ = 0
  rw [lDiag_pureA f hg, h, mul_zero]
end GlobalTheory.DiagLocal
