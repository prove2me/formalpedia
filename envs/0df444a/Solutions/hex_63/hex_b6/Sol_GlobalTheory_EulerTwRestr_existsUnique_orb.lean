-- Prove2me | solution 1 for GlobalTheory.EulerTwRestr.existsUnique_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:19:42.598577+00:00
-- url     : https://prove2.me/submissions/5a95c6a5-0485-4be1-8d3f-676e96af6702

import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Theorems.hex_0f.hex_0d.Thm_GlobalTheory_EulerTwRestr_mem_orb_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTwRestr
open GlobalTheory.EulerTw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.EulerTwRestr
theorem _root_.solution {S : Set (Pl E)} (hS : IsSection S) (w : Pl E) : ∃! u, u ∈ S ∧ w ∈ orb E u := by
  obtain ⟨u, ⟨huS, hu⟩, huniq⟩ := hS w
  exact ⟨u, ⟨huS, (mem_orb_iff u w).2 hu.symm⟩,
    fun u' h => huniq u' ⟨h.1, ((mem_orb_iff u' w).1 h.2).symm⟩⟩
end GlobalTheory.EulerTwRestr
