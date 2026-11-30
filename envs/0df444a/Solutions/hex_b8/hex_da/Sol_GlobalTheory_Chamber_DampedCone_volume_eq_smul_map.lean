-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.volume_eq_smul_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:43.690156+00:00
-- url     : https://prove2.me/submissions/3a51ade4-2aed-4179-8618-203d360de99c

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) :
    (volume : Measure V) = ENNReal.ofReal (√(Matrix.gram ℝ b).det) •
      Measure.map b.equivFunL.symm (volume : Measure (ι → ℝ)) := by
  let o : OrthonormalBasis ι ℝ V := (stdOrthonormalBasis ℝ V).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm
  have h1 : Measure.map b.equivFunL.symm (volume : Measure (ι → ℝ)) = b.addHaar := by
    have h : (volume : Measure (ι → ℝ)) = (Pi.basisFun ℝ ι).addHaar := by
      rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]
    rw [h, Module.Basis.map_addHaar]
    congr 1
    ext i
    show b.equivFun.symm (Pi.basisFun ℝ ι i) = b i
    simp [Pi.single_apply]
  have h2 : (Matrix.gram ℝ b).det = (o.toBasis.det b) ^ 2 := by
    have : Matrix.gram ℝ b = (o.toBasis.toMatrix b).transpose * o.toBasis.toMatrix b := by
      ext i j
      simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      rw [← o.sum_inner_mul_inner]
      exact sum_congr rfl fun x _ => by rw [real_inner_comm]
    rw [this, Matrix.det_mul, Matrix.det_transpose, Module.Basis.det_apply, sq]
  rw [h1, h2, Real.sqrt_sq_eq_abs, ← Measure.addHaar_parallelepiped, o.addHaar_eq_volume, Module.Basis.addHaar_def,
    ← Module.Basis.coe_parallelepiped]
  exact Measure.addHaarMeasure_unique _ _
end GlobalTheory.Chamber.DampedCone
