-- Prove2me | solution 1 for P2M_GlobalTheory_IntTerm_RecTerm_frame_fl__mem_de8f6d20f00a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:25:57.350907+00:00
-- url     : https://prove2.me/submissions/07d17487-0b28-4c7f-b49c-6fe9ab848a2c

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_9f.hex_f6.Thm_P2M_GlobalTheory_IntTerm_RecTerm_coMat_fl__d24fc474cd62
import Theorems.hex_5d.hex_06.Thm_GlobalTheory_IntTerm_Transp_adm
import Theorems.hex_54.hex_20.Thm_GlobalTheory_SgGlob_Iota_one_mem_dInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG ZhatOM IsInCell ptMat)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS)
open GlobalTheory GlobalTheory.IntTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
open GlobalTheory.IntTerm.RecTerm
variable (t : RecTerm D u u')
namespace GlobalTheory.IntTerm.RecTerm
theorem _root_.solution (a : Fin (D.R.rS + 1)) : Formalism.MainNotions.S.Lat.frame t.fl' a ∈ t.abelian₂ :=
  t.adm.1.2.1 (Submodule.subset_span ⟨a, 1, Iota.one_mem_dInv _, by
    rw [one_smul, ← t.coMat_fl']; rfl⟩)
end GlobalTheory.IntTerm.RecTerm
