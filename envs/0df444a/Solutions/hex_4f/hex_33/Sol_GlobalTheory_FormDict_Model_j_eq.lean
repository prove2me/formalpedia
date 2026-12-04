-- Prove2me | solution 1 for GlobalTheory.FormDict.Model.j_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:28:27.097415+00:00
-- url     : https://prove2.me/submissions/961fd758-3c40-42bd-b206-1f700db1ba02

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitaryFinitePointsToGLFiniteAdelesIsUnitary
import Theorems.hex_b5.hex_03.Thm_GlobalTheory_FormDict_Model_kappa_eq
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.ClassTransport
open scoped TensorProduct
open GlobalTheory GlobalTheory.FormDict GlobalTheory.FormDict.Model
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation "F₀" => maximalRealSubfield L
variable {L n}
namespace GlobalTheory.FormDict.Model
theorem _root_.solution (F G : FinIso L n) : F.j = G.j := by
  refine MonoidHom.ext fun x => Subtype.ext (ga_ext ?_ ?_)
  · exact (MonoidHom.mem_ker.1 (F.fin x)).trans (MonoidHom.mem_ker.1 (G.fin x)).symm
  · refine Units.ext (Matrix.ext fun s t => FiniteAdeleRing.ext _ fun w => ?_)
    have a := F.loc x w s t
    rw [kappa_eq F G] at a
    exact a.trans (G.loc x w s t).symm
end GlobalTheory.FormDict.Model
