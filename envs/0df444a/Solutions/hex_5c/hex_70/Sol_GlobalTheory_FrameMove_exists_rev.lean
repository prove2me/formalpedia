-- Prove2me | solution 1 for GlobalTheory.FrameMove.exists_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:07:41.620064+00:00
-- url     : https://prove2.me/submissions/b4fb3455-fbf4-4fee-b10b-1d6ae220cf7f

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSConjGen
import Definitions.hex_a4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OToSAlgebraMap
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralAdelicElementExists
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameMove
open Formalism.UG (bc cT)
namespace GlobalTheory.FrameMove
theorem _root_.solution (R : Type) [CommRing R] (n : ℕ) :
    ∃ W : GL (Fin n) R, ∀ (M : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      ((W⁻¹).val * M * W.val) i j = M i.rev j.rev := by
  have h : ∀ M : Matrix (Fin n) (Fin n) R,
      (Fin.revPerm (n := n)).toPEquiv.toMatrix * M * (Fin.revPerm (n := n)).toPEquiv.toMatrix
        = M.submatrix Fin.rev Fin.rev := by
    intro M
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  have h1 : ((Fin.revPerm (n := n)).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R) *
      (Fin.revPerm (n := n)).toPEquiv.toMatrix = 1 := by
    have := h 1
    rw [Matrix.mul_one] at this
    rw [this]
    exact Matrix.submatrix_one_equiv (Fin.revPerm (n := n))
  exact ⟨⟨_, _, h1, h1⟩, fun M i j => congrFun (congrFun (h M) i) j⟩
end GlobalTheory.FrameMove
