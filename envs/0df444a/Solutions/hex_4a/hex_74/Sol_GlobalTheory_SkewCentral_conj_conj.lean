-- Prove2me | solution 1 for GlobalTheory.SkewCentral.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:07:16.161484+00:00
-- url     : https://prove2.me/submissions/3abbace3-7d40-4329-acab-58f186f3d215

import Mathlib
import Definitions.hex_2a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLocalComponentUnitaryMatrix
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_c0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalAboveOfDvdNormHost
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewLatticeMoverWithDeterminant
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_5b.hex_14.Thm_Formalism_HC_D7_conj_mul_self
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_cf.hex_20.Thm_GlobalTheory_NormSum_VacInt_conj_mul_self
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open scoped nonZeroDivisors
open GlobalTheory.NormSum
noncomputable section
open GlobalTheory GlobalTheory.SkewCentral
namespace GlobalTheory.SkewCentral
theorem _root_.solution (D : D7) (x : D.host.E) : D.host.conj (D.host.conj x) = x := by
  rw [← AlgEquiv.mul_apply, VacInt.conj_mul_self]; rfl
end GlobalTheory.SkewCentral
