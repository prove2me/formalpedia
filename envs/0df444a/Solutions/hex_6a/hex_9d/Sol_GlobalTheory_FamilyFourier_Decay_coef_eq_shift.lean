-- Prove2me | solution 1 for GlobalTheory.FamilyFourier.Decay.coef_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:29.465188+00:00
-- url     : https://prove2.me/submissions/598dd5c4-36a5-42ac-8037-07047cc2c055

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_04.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormLeTsumOfCubeFourierCoeffLe
import Definitions.hex_43.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientExponentialDecayLocal
import Theorems.hex_a1.hex_a4.Thm_GlobalTheory_FamilyFourier_ch_add
import Theorems.hex_d1.hex_89.Thm_GlobalTheory_FamilyFourier_ch_single
import Theorems.hex_73.hex_e5.Thm_GlobalTheory_Koecher_setIntegral_unitCube_tube


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FamilyFourier GlobalTheory.FamilyFourier.Decay
namespace GlobalTheory.FamilyFourier.Decay
theorem _root_.solution {E : Type} {g : ℕ} (h : Pt E g → ℂ) (b : E)
    (hd : Differentiable ℂ (fun z => h (b, z)))
    (hp : ∀ z, ∀ i : Fin g, h (b, z + Pi.single i 1) = h (b, z)) (n : Fin g → ℤ)
    (w : Fin g → ℂ) :
    coef h n b = ∫ x in Set.Icc (0 : Fin g → ℝ) 1,
      h (b, (fun i => (x i : ℂ)) + w) * ch (-n) ((fun i => (x i : ℂ)) + w) := by
  classical
  have key := Koecher.setIntegral_unitCube_tube
    (f := fun z => h (b, z) * ch (-n) z) (U := Set.univ) isOpen_univ isPreconnected_univ
    (fun _ _ _ => Set.mem_univ _) ((hd.mul (by unfold ch; fun_prop)).differentiableOn)
    (fun z _ i => by simp only [ch_add, ch_single, mul_one, hp]) (Set.mem_univ 0)
    (Set.mem_univ w)
  rw [← key, coef]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [add_zero, ch]
  congr 2
  simp [Finset.sum_neg_distrib]
end GlobalTheory.FamilyFourier.Decay
