-- Prove2me | solution 1 for GlobalTheory.AdjDatumMove.red_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:13:17.9587+00:00
-- url     : https://prove2.me/submissions/7f303bb0-2722-44f2-aede-18bc4e4fe7b4

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {κ : Type} [CommRing κ] {n r : ℕ}
open Classical
namespace GlobalTheory.AdjDatumMove
theorem _root_.solution {A : Type} [CommRing A] (R : Subring A) {a b : ℕ} (y : Matrix (Fin a) (Fin a) R)
    (z : Matrix (Fin b) (Fin b) R) {N N' : Matrix (Fin a) (Fin b) A} (hN : ∀ i j, N i j ∈ R)
    (e : N' = y.map R.subtype * N * z.map R.subtype) :
    (∀ i j, N' i j ∈ R) ∧ ∀ {κ : Type} [CommRing κ] (φ : R →+* κ),
      (Matrix.of fun i j => if h : N' i j ∈ R then φ ⟨N' i j, h⟩ else 0) =
        y.map φ * (Matrix.of fun i j => if h : N i j ∈ R then φ ⟨N i j, h⟩ else 0) * z.map φ := by
  set N₀ : Matrix (Fin a) (Fin b) R := Matrix.of fun i j => ⟨N i j, hN i j⟩ with hN₀
  have hN0 : N = N₀.map R.subtype := by ext i j; rfl
  have hN' : N' = (y * N₀ * z).map R.subtype := by rw [e, hN0, Matrix.map_mul, Matrix.map_mul]
  have mem : ∀ i j, N' i j ∈ R := fun i j => by rw [hN']; exact ((y * N₀ * z) i j).2
  refine ⟨mem, fun {κ} _ φ => ?_⟩
  have L1 : (Matrix.of fun i j => if h : N' i j ∈ R then φ ⟨N' i j, h⟩ else 0) = (y * N₀ * z).map φ := by
    ext i j
    rw [Matrix.of_apply, dif_pos (mem i j), Matrix.map_apply]
    congr 1
    exact Subtype.ext (by show N' i j = _; rw [hN']; rfl)
  have L2 : (Matrix.of fun i j => if h : N i j ∈ R then φ ⟨N i j, h⟩ else 0) = N₀.map φ := by
    ext i j
    rw [Matrix.of_apply, dif_pos (hN i j), Matrix.map_apply]
    rfl
  rw [L1, L2, Matrix.map_mul, Matrix.map_mul]
end GlobalTheory.AdjDatumMove
