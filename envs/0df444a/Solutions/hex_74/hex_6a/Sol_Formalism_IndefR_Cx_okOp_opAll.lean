-- Prove2me | solution 1 for Formalism.IndefR.Cx.okOp_opAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:46:02.227325+00:00
-- url     : https://prove2.me/submissions/3509ede9-a40a-4056-87a1-22971755c910

import Mathlib
import Definitions.hex_ef.hex_89.Def_Formalism_LocalToGlobal_IndefiniteReal_EquivFunOM
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_DIV_InertDat3_splitOver_opAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx.GroupActionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}
namespace Formalism.IndefR.Cx
theorem _root_.solution {B : BlockDat K G Pl0} {D : InertDat3 B I0 Ty} {s : ℕ} (h : B.Ok s) (hD : D.Ok3) (hH : B.OkH)
    (hH3 : D.InertRationalAdjoint) : OkOp B D.opAll where
  rat i a b := by
    rcases i with p | k
    · exact hH.rat p a b
    · exact hH3.rat k a b
  adj i := by
    rcases i with p | k
    · obtain ⟨p', hp'⟩ := hH.adj p
      exact ⟨Sum.inl p', hp'⟩
    · obtain ⟨k', hk'⟩ := hH3.adj k
      exact ⟨Sum.inr k', hk'⟩
  comm := hD.comm
  split := InertDat3.splitOver_opAll D h hD
  opG i g := by
    rcases i with p | k
    · exact h.opG p g
    · exact hD.opG k g
end Formalism.IndefR.Cx
