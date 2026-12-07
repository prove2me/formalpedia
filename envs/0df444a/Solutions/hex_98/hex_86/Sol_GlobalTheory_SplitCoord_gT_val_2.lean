-- Prove2me | solution 2 for GlobalTheory.SplitCoord.gT_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:42:14.133423+00:00
-- url     : https://prove2.me/submissions/2fd7188a-73fc-4fb9-b011-ff9f80780d30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitary
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.EmbChart
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.SplitCoord
theorem solution {R : Type} [CommRing R] {m : ℕ} (g : GL (Fin m) R) :
    (gT g : Matrix (Fin m) (Fin m) R) = (g : Matrix (Fin m) (Fin m) R)ᵀ := by 
  rfl
