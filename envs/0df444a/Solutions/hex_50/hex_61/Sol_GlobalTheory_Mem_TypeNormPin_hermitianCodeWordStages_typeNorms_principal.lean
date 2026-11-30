-- Prove2me | solution 1 for GlobalTheory.Mem.TypeNormPin.hermitianCodeWordStages_typeNorms_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:01:59.166783+00:00
-- url     : https://prove2.me/submissions/afb4326f-1ea4-4fb0-81d0-a8f97bbd71b8

import Mathlib
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_5d.hex_39.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParPinsOfRec
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_a3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianCodeWordStagesTypeNormsPrincipal
import Theorems.hex_01.hex_67.Thm_GlobalTheory_Mem_TypeNormPin_exists_hom
import Theorems.hex_60.hex_af.Thm_GlobalTheory_Mem_TypeNormPin_kPsiIn_of_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypeNormPin
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.L2.Pj
namespace GlobalTheory.Mem.TypeNormPin
theorem _root_.solution : ∀ X : Stages, OKPsi X.toD7 := by
  intro X Q hQ j hj
  obtain ⟨φ, hφ⟩ := exists_hom X Q hQ.2.2.1
  obtain ⟨hp, hq, -⟩ := hQ.2.2.2 j hj
  obtain ⟨-, h1, h2, -⟩ := hQ.1
  exact @kPsiIn_of_hom X.B (instCMHost X.toD7) Q.H Q.l Q.c (Q.Dw j) j hj.1 hj.2 hp hq h1 h2 φ hφ
end GlobalTheory.Mem.TypeNormPin
