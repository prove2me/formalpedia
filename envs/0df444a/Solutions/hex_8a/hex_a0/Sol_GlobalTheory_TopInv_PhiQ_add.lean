-- Prove2me | solution 1 for GlobalTheory.TopInv.PhiQ_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:37:22.133341+00:00
-- url     : https://prove2.me/submissions/14b6c1ff-743f-417d-ba98-6ced89a25e8e

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_2f.hex_c3.Thm_GlobalTheory_TopInv_entB_add
import Theorems.hex_3e.hex_63.Thm_GlobalTheory_TopInv_entB_col
import Theorems.hex_b1.hex_cb.Thm_GlobalTheory_TopInv_entB_int
import Theorems.hex_6b.hex_f2.Thm_GlobalTheory_TopInv_entB_row
import Theorems.hex_27.hex_7d.Thm_GlobalTheory_TopInv_intAt_add_iff
import Theorems.hex_d6.hex_5d.Thm_GlobalTheory_TopInv_intAt_of_div
import Theorems.hex_09.hex_bb.Thm_GlobalTheory_TopInv_ite_ctx
import Theorems.hex_67.hex_07.Thm_GlobalTheory_TopInv_unitV_det_add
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
variable {q : ℕ}
variable [StarRing E]
theorem solution (hq : (q : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    (k₀ r c' n' n : ℕ) (hc : c' = 0) (x z : HomE E (n' + c') (n + 0))
    (hz : ∀ s l, IntAt P (z (Pi.single s 1) l / q)) :
    PhiQ q ξ k₀ r c' n' 0 n (x + z) = PhiQ q ξ k₀ r c' n' 0 n x := by
  subst hc
  have hZ := entB_int k₀ 0 0 z hz
  have h0 := fun p p' => entB_row (q := q) k₀ 0 0 x (p := p) p'
  have h1 := fun p p' => entB_col (q := q) k₀ 0 0 x p (p' := p')
  unfold PhiQ
  rw [entB_add]
  generalize entB q k₀ 0 n' 0 n 0 0 x = M at *
  generalize entB q k₀ 0 n' 0 n 0 0 z = Z at *
  have a1 := fun a p p' => intAt_add_iff (a := a) (hZ p p')
  have a2 := fun a p p' => intAt_add_iff (a := a) (intAt_of_div hq0 (hZ p p'))
  refine ite_ctx (by simp only [add_div, a1, a2]) fun h => ?_
  beta_reduce
  · have hM : ∀ p p', IntAt P (M p p') := fun p p' => by
      by_cases hp : p < n + 0
      · by_cases hp' : p' < n' + 0
        · exact h.1 p p' hp hp'
        · rw [h1 p p' hp']; exact zero_mem (intS P)
      · rw [h0 p p' hp]; exact zero_mem (intS P)
    rw [unitV_det_add hq hq0 _ M Z hZ (fun s : Fin r => s.1) fun s s' => hM _ _]
