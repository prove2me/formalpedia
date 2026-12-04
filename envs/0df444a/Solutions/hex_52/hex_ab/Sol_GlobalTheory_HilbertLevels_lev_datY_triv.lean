-- Prove2me | solution 1 for GlobalTheory.HilbertLevels.lev_datY_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:29:40.239361+00:00
-- url     : https://prove2.me/submissions/70cdb6e2-2dd6-40f1-9fa8-d7426f876097

import Mathlib
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_74.hex_0c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeSeed
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HilbertLevels
open Formalism.IndefR.Lev
open scoped ComplexOrder
variable {D : D7}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) D.host.E} {β : GL (Fin n) (Lev.EAf D)}
namespace GlobalTheory.HilbertLevels
theorem _root_.solution (r t j : ℕ) (hr : r ≤ n) (Pg Q : Finset (Pl D.host.E)) (P : LevelP Pg r ℂ)
    (χ : ℕ → ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ) (x)
    (hx : x ∈ lev D.sp.cm J β (datY n r t j hr Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B)) :
    x ∈ lev D.sp.cm J β (datY n r t j hr Pg Q P χ ξ Frm.B) ∧
      levFn β (datY n r t j hr Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B) x = levFn β (datY n r t j hr Pg Q P χ ξ Frm.B) x := by
  have h1 : rTup β (datY n r t j hr Pg Q (LevelP.triv Pg r ℂ) χ ξ Frm.B) x = 1 := by
    exact Subgroup.mem_bot.1 (show _ ∈ (⊥ : Subgroup (G0 Pg r)) from hx.2)
  have h1' : rTup β (datY n r t j hr Pg Q P χ ξ Frm.B) x = 1 := h1
  refine ⟨⟨hx.1, ?_⟩, ?_⟩
  · rw [h1']; exact Subgroup.one_mem _
  · unfold levFn
    rw [h1, h1', blockDiagonalExtendByOnePrimeField_one, blockDiagonalExtendByOnePrimeField_one]
    rfl
end GlobalTheory.HilbertLevels
