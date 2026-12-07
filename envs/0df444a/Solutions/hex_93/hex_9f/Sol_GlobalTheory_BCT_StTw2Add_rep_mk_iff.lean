-- Prove2me | solution 1 for GlobalTheory.BCT.StTw2Add.rep_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:42.295578+00:00
-- url     : https://prove2.me/submissions/35a759bf-582f-4418-8e3f-0142c4ad76be

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Theorems.hex_36.hex_18.Thm_GlobalTheory_BCT_StTw2Add_twCl_eq_iff
import Theorems.hex_6d.hex_ed.Thm_GlobalTheory_BCT_StTw2Add_mk_rep
import Theorems.hex_4d.hex_7a.Thm_Formalism_L2_DIV_mk_rep
import Theorems.hex_85.hex_92.Thm_GlobalTheory_BCT_ClsFin_mk_rep
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StTw2Add
variable {G : Type} [Group G]
namespace GlobalTheory.BCT.StTw2Add
theorem _root_.solution (θ : G →* G) (P : G → Prop) (hP : ∀ x g, P (g⁻¹ * x * θ g) ↔ P x) (x : G) :
    P (TwCl.rep (θ := θ) (Quot.mk _ x)) ↔ P x := by
  obtain ⟨g, hg⟩ := (twCl_eq_iff θ _ _).1 (mk_rep θ (Quot.mk _ x : TwCl θ))
  have h := hP (TwCl.rep (θ := θ) (Quot.mk _ x)) g
  rw [← hg] at h
  exact h.symm
end GlobalTheory.BCT.StTw2Add
