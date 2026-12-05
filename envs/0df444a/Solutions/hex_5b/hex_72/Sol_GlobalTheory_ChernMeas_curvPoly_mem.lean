-- Prove2me | solution 1 for GlobalTheory.ChernMeas.curvPoly_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:32:43.942663+00:00
-- url     : https://prove2.me/submissions/60957b54-ef85-440f-9236-b0cf375fbc68

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_4d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableChernPolyTopDensity
import Theorems.hex_d4.hex_45.Thm_GlobalTheory_ChernMeas_C_mem
import Theorems.hex_14.hex_0d.Thm_GlobalTheory_ChernMeas_const_mem
import Theorems.hex_28.hex_6f.Thm_GlobalTheory_ChernMeas_measurable_curv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ChernMeas
theorem solution {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G : V n → Matrix r r ℂ) (i j : r) :
    (fun v => curvPoly G v i j) ∈ measPoly (V n) (Fin n × Fin n) := by
  have e : (fun v => curvPoly G v i j) = ∑ a, ∑ b, (fun v => (C (curv G v (coordVec a) (coordVec b) i j) :
      MvPolynomial (Fin n × Fin n) ℂ)) * fun _ => X (a, b) := by
    funext v
    simp [curvPoly, Finset.sum_apply]
  rw [e]
  exact Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ =>
    Subalgebra.mul_mem _ (C_mem (measurable_curv G _ _ i j)) (const_mem _)
