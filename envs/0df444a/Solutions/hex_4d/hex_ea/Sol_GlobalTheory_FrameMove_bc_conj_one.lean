-- Prove2me | solution 1 for GlobalTheory.FrameMove.bc_conj_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:18:22.719631+00:00
-- url     : https://prove2.me/submissions/1a867676-d7c9-4b73-a9d8-62afe100f550

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSConjGen
import Definitions.hex_a4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OToSAlgebraMap
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralAdelicElementExists
import Theorems.hex_80.hex_67.Thm_GlobalTheory_FrameMove_bc_glue_one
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
theorem _root_.solution {R k : Type} [CommRing R] [CommRing k] {n : ℕ} {ε : R} {G W y : GL (Fin n) R}
    (hW : ∀ (M : Matrix (Fin n) (Fin n) R) (i j : Fin n), ((W⁻¹).val * M * W.val) i j = M i.rev j.rev)
    (hy : y.val = (1 - ε) • (1 : Matrix (Fin n) (Fin n) R) + ε • (G⁻¹ * W).val) (φ : R →+* k) (h : φ ε = 1)
    (g : GL (Fin n) R) (i j : Fin n) :
    (bc φ (y⁻¹ * g * y)).val i j = φ ((G * g * G⁻¹).val i.rev j.rev) := by
  have e2 : bc φ (y⁻¹ * g * y) = bc φ (W⁻¹ * (G * g * G⁻¹) * W) := by
    have : W⁻¹ * (G * g * G⁻¹) * W = (G⁻¹ * W)⁻¹ * g * (G⁻¹ * W) := by group
    rw [this, map_mul, map_mul, map_inv, bc_glue_one hy φ h, map_mul _ (_ * g), map_mul _ _ g, map_inv]
  rw [e2, ← hW (G * g * G⁻¹).val i j]
  rfl
end GlobalTheory.FrameMove
