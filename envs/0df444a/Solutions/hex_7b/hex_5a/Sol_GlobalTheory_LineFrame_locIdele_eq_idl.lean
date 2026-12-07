-- Prove2me | solution 1 for GlobalTheory.LineFrame.locIdele_eq_idl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:28:09.800487+00:00
-- url     : https://prove2.me/submissions/b7a538d0-9355-4fa9-ae37-c415743ca7ae

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_ca.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExists
import Definitions.hex_aa.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterNormOneUnit
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
import Theorems.hex_d4.hex_b0.Thm_GlobalTheory_LineFrame_complMap_locY
import Theorems.hex_c6.hex_5d.Thm_GlobalTheory_ChrLocal_eq_locIdele_splitPrime
import Theorems.hex_51.hex_d1.Thm_GlobalTheory_JacGeom_at_idl
import Theorems.hex_1f.hex_8c.Thm_GlobalTheory_JacGeom_piW_comp_idl
import Theorems.hex_1f.hex_16.Thm_GlobalTheory_JacGeom_piW_idl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
noncomputable section
open GlobalTheory GlobalTheory.LineFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LineFrame
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) {v : Pl F} (t : E →ₐ[F] Fv F v)
    (x : ((splitPrime t).adicCompletion E)ˣ) : locIdele F (splitPrime t) x = GlobalTheory.JacGeom.idl h t (locY t x, 1) := by
  have e := GlobalTheory.ChrLocal.eq_locIdele_splitPrime h t (GlobalTheory.JacGeom.idl h t (locY t x, 1)) (GlobalTheory.JacGeom.at_idl h t _ _)
    (by rw [GlobalTheory.JacGeom.piW_comp_idl]; rfl)
  have hp : Units.map (piW t).toMonoidHom (GlobalTheory.JacGeom.idl h t (locY t x, 1)) = locY t x :=
    Units.ext (GlobalTheory.JacGeom.piW_idl h t _ _)
  rw [e, hp, complMap_locY]
end GlobalTheory.LineFrame
