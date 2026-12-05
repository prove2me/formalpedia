-- Prove2me | solution 1 for GlobalTheory.IsoCompl.T_zero_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:44.230466+00:00
-- url     : https://prove2.me/submissions/0b90bdd0-055d-4765-a10c-46d3d561c8b9

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_0f.hex_0e.Thm_GlobalTheory_IsoCompl_hO_emb
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_IsoCompl_trace_nondeg
import Theorems.hex_06.hex_09.Thm_GlobalTheory_IsoCompl_trace_single_mul
import Theorems.hex_6c.hex_ba.Thm_GlobalTheory_MixModel_symplO_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
open GlobalTheory.MixModel
variable {D : D7} (V W : HSp D) {a b : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
  (Q : Matrix (Fin b) (Fin V.rank) D.host.E)
theorem solution (x : WO V W) (h : ∀ y : Mx D a b, symplO V W x (GlobalTheory.IsoMean.emb V W P Q y) = 0) :
    (Pᴴ * W.gram).map (incA D) * x * (V.gram⁻¹ * Qᴴ).map (incA D) = 0 := by
  refine Matrix.ext fun r s => trace_nondeg _ fun e => ?_
  have h1 := h (Matrix.single r s (incA D (star (D.host.xi0⁻¹ * e))))
  have h2 : adj (Matrix.single r s (incA D (star (D.host.xi0⁻¹ * e))) : Mx D a b) =
      Matrix.single s r (incA D (D.host.xi0⁻¹ * e)) := by
    ext i j
    simp only [adj, Matrix.transpose_apply, Matrix.map_apply, Matrix.single_apply]
    by_cases h1 : r = j <;> by_cases h2 : s = i <;>
      simp only [h1, h2, and_true, true_and, and_false, false_and, if_true, if_false, map_zero,
        GlobalTheory.DualPairCheck.cA_incA, star_star]
  rw [symplO_eq, hO_emb, h2, trace_single_mul, ← mul_assoc, ← map_mul,
    mul_inv_cancel_left₀ (GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D)] at h1
  exact h1
