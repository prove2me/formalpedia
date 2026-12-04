-- Prove2me | solution 1 for GlobalTheory.LevGChar.i_redMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:36.681174+00:00
-- url     : https://prove2.me/submissions/a88117d6-2280-4cc9-98ea-18214a03ca87

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevGChar
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.LevGChar
theorem _root_.solution {R : Type} [CommRing R] {r : ℕ} (h : r ≤ n) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)))
    (red : ↥(v.adicCompletionIntegers (maximalRealSubfield L)) →+* R) (hred : ∀ z : ↥(v.adicCompletionIntegers (maximalRealSubfield L)), Valued.v (z : v.adicCompletion (maximalRealSubfield L)) < 1 → red z = 0) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    NX.InParah v r x → NX.InParah v r y →
      NX.redMat v red (NX.topR h (x * y)) = NX.redMat v red (NX.topR h x) * NX.redMat v red (NX.topR h y) := by
  intro hx hy
  have hl : ∀ (z : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) (hz : ∀ a b, z a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)),
      NX.redMat v red (NX.topR h z) = ((intM z hz).map red).submatrix (Fin.castLE h) (Fin.castLE h) := by
    intro z hz
    refine Matrix.ext fun a b => ?_
    show red (NX.intLift v (z (Fin.castLE h a) (Fin.castLE h b))) = red ⟨z (Fin.castLE h a) (Fin.castLE h b), _⟩
    rw [NX.intLift, dif_pos (hz _ _)]
  rw [hl _ (int_mul hx.1 hy.1), hl _ hx.1, hl _ hy.1, intM_mul hx.1 hy.1, Matrix.map_mul]
  refine Matrix.ext fun a b => ?_
  set A := (intM x hx.1).map red with hA
  set B := (intM y hy.1).map red with hB
  have hB0 : ∀ c : Fin n, r ≤ (c : ℕ) → B c (Fin.castLE h b) = 0 := fun c hc => by
    rw [hB, Matrix.map_apply]
    exact hred _ (hy.2 c (Fin.castLE h b) hc b.2)
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  calc ∑ c : Fin r, A.submatrix (Fin.castLE h) (Fin.castLE h) a c * B.submatrix (Fin.castLE h) (Fin.castLE h) c b
        = ∑ c ∈ Finset.univ.map ⟨Fin.castLE h, Fin.castLE_injective h⟩, A (Fin.castLE h a) c * B c (Fin.castLE h b) :=
          (Finset.sum_map Finset.univ ⟨Fin.castLE h, Fin.castLE_injective h⟩
            (fun c => A (Fin.castLE h a) c * B c (Fin.castLE h b))).symm
    _ = ∑ c : Fin n, A (Fin.castLE h a) c * B c (Fin.castLE h b) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
          have hrc : r ≤ (c : ℕ) := by
            by_contra hlt
            exact hc (Finset.mem_map.2 ⟨⟨c, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hB0 c hrc, mul_zero]
end GlobalTheory.LevGChar
