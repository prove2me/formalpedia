-- Prove2me | solution 1 for UpperTheory.V.TR.SS.zeroCompl_of_fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:31:58.673179+00:00
-- url     : https://prove2.me/submissions/fa0a5a44-3f63-4848-ae19-f00d95cd51ba

import Mathlib
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
import Definitions.hex_05.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_Reduce
import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_4b.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_ZeroComplOfFb
import Theorems.hex_e7.hex_10.Thm_UpperTheory_V_TR_SS_zeroCompl_of
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_4e.hex_a4.Thm_UpperTheory_V_Fb_finEmb_eq
import Theorems.hex_9d.hex_dc.Thm_UpperTheory_V_Fb_infEmb_grpEq
import Theorems.hex_0c.hex_17.Thm_UpperTheory_V_Fb_lieEq_oneL
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.SS
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}
namespace UpperTheory.V.TR.SS
theorem _root_.solution (hto : ∀ φ : Sm F a, IsCuspForm φ → φ.1 ∈ cuspForms F a)
    (hof : ∀ f ∈ cuspForms F a, ∃ h : f ∈ Sm F a, IsCuspForm ⟨f, h⟩)
    (hlie : ∀ (X : Lie F a) (φ : Sm F a) (h : φ.1 ∈ archSmooth F a),
        (lie F a X φ).1 = (uAction (UniversalEnvelopingAlgebra.ι ℝ (Fb.lieEq F a X)) ⟨φ.1, h⟩).1)
    (hcpt : Fb.CptIff) : ZeroCompl F a := by
  refine zeroCompl_of hto hof ⟨Fb.lieEq F a, (Fb.lieEq F a).surjective, Fb.lieEq_oneL, hlie⟩
    ⟨fun k => ⟨Fb.grpEq F a (Unitary.toUnits k), (hcpt F a _).2 k.2⟩, fun k => ?_, fun k => (Fb.infEmb_grpEq _).symm⟩
    fun k => by rw [Fb.finEmb_eq]
  obtain ⟨y, hy⟩ := (Fb.grpEq F a).surjective k.1
  refine ⟨⟨y.val, (hcpt F a y).1 (hy ▸ k.2)⟩, Subtype.ext (Eq.trans (congrArg (Fb.grpEq F a) (show _ = y from Units.ext rfl)) hy)⟩
end UpperTheory.V.TR.SS
