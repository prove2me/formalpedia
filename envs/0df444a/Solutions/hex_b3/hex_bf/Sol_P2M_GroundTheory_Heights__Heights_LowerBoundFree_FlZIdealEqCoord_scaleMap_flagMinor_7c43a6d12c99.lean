-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_scaleMap_flagMinor_7c43a6d12c99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:10:00.221133+00:00
-- url     : https://prove2.me/submissions/c4f4f10e-b233-42d6-8293-9d57fdfcfa69

import Mathlib
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
import Definitions.hex_7e.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZIdealEqCoord
import Theorems.hex_58.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZIdealEqCoord_prod_rowFac_868b68484615

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlZIdealEqCoord
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlZIdealEqCoord
theorem _root_.solution (τ : Ψ) (i : Fin (N - 1)) (S : PluckerBlocks N N i) :
    scaleMap Ψ N (flagMinor (IndefiniteRowSideFullHecke.LowerBoundFree.Nine.genT Ψ N τ) i S) =
      algebraMap (ConeRing Ψ N) (ConeFrac Ψ N)
        (C (yFl Ψ N ⟨(τ, i), ⟨S.1.orderEmbOfFin S.2, (S.1.orderEmbOfFin S.2).strictMono⟩⟩) * X (τ, i)) := by
  set M : Matrix (Fin ((i : ℕ) + 1)) (Fin ((i : ℕ) + 1)) (MvPolynomial (Ψ × Fin N × Fin N) ℚ) :=
    Matrix.of fun a b => X (τ, Fin.castLE (step_le i) a, S.1.orderEmbOfFin S.2 b) with hMdef
  have hM : (((IndefiniteRowSideFullHecke.LowerBoundFree.Nine.genT Ψ N τ).submatrix (Fin.castLE (step_le i))
      (S.1.orderEmbOfFin S.2)).map (scaleMap Ψ N)) =
      Matrix.of fun (a b : Fin ((i : ℕ) + 1)) => rowFac Ψ N τ (a : ℕ) * (M.map (gEnt Ψ N)) a b := by
    ext a b
    simp [scaleMap, IndefiniteRowSideFullHecke.LowerBoundFree.Nine.genT, hMdef]
  have hy : yFl Ψ N ⟨(τ, i), ⟨S.1.orderEmbOfFin S.2, (S.1.orderEmbOfFin S.2).strictMono⟩⟩ =
      algebraMap (MvPolynomial (Ψ × Fin N × Fin N) ℚ) (ΩFl Ψ N) M.det := rfl
  rw [flagMinor, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [show Fin.castLE _ = Fin.castLE (step_le i) from rfl, hM, Matrix.det_mul_column, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    prod_rowFac, hy, tVar, dif_pos i.2, map_mul, mul_comm]
  rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlZIdealEqCoord
