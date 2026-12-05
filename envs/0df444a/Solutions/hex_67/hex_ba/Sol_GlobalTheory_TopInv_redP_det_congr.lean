-- Prove2me | solution 1 for GlobalTheory.TopInv.redP_det_congr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:45:26.111487+00:00
-- url     : https://prove2.me/submissions/d6bde103-fb29-4b99-bb28-6c833a12b59f

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
theorem solution {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n E)
    (hA : ∀ i j, IntAt P (A i j)) (hB : ∀ i j, IntAt P (B i j)) (h : ∀ i j, redP P (A i j) = redP P (B i j)) :
    redP P A.det = redP P B.det := by
  have key : ∀ (C : Matrix n n E) (hC : ∀ i j, IntAt P (C i j)),
      redP P C.det = Matrix.det (Matrix.of fun i j => redP P (C i j)) := by
    intro C hC
    let C' : Matrix n n (intS P) := Matrix.of fun i j => ⟨C i j, hC i j⟩
    have h1 : C.det = ((C'.det : intS P) : E) := by
      have := (intS P).subtype.map_det C'
      exact this.symm
    rw [h1]
    exact (redH P).map_det C'
  rw [key A hA, key B hB]
  simp only [h]
