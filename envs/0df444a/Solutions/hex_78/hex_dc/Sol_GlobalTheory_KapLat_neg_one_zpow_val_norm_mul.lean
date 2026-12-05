-- Prove2me | solution 1 for GlobalTheory.KapLat.neg_one_zpow_val_norm_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:12.048646+00:00
-- url     : https://prove2.me/submissions/4f1a6337-d551-4066-9b70-3b2c30cd9a54

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedQuadraticNormsTraceUniformizerFacts
import Definitions.hex_95.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixTraceFormBasisChange
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKernelSignEqEtaGramDet
import Theorems.hex_b3.hex_02.Thm_GlobalTheory_UnitLemma_UnramNorm_val_c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapLat
open GlobalTheory.UnitLemma
theorem solution (K : UQ) (d g : K.E) (hd : d ≠ 0) :
    (-1 : ℂ) ^ val K.O (d * g * K.c d) = ((K.eta g : ℚ) : ℂ) := by
  unfold UQ.eta
  by_cases hg : g = 0
  · subst hg; simp
  have hval : ∀ a b : K.E, a ≠ 0 → b ≠ 0 → val K.O (a * b) = val K.O a + val K.O b := by
    intro a b ha hb
    unfold val
    rw [Valuation.map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
    ring
  have hcd : K.c d ≠ 0 := by simpa using hd
  rw [hval _ _ (mul_ne_zero hd hg) hcd, hval _ _ hd hg, UnramNorm.val_c]
  have h2 : (-1 : ℂ) ^ (val K.O d + val K.O g + val K.O d) = (-1 : ℂ) ^ val K.O g := by
    rw [show val K.O d + val K.O g + val K.O d = 2 * val K.O d + val K.O g by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul]
    norm_num
  rw [h2]
  push_cast
  rfl
