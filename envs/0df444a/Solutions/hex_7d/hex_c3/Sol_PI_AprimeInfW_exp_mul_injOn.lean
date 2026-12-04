-- Prove2me | solution 1 for PI.AprimeInfW.exp_mul_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:42:03.061485+00:00
-- url     : https://prove2.me/submissions/f61fdcac-5b49-455c-8178-15cd68639f93

import Mathlib
import Definitions.hex_2d.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpParts
import Definitions.hex_d2.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqOneOfToHAFin
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
import Theorems.hex_96.hex_b8.Thm_PI_AprimeInfW_injOn_nhds_of_strict
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct Matrix NNReal
set_option backward.isDefEq.respectTransparency false
namespace PI.AprimeInfW
theorem _root_.solution {ι V : Type} [Fintype ι] [Fintype V] {n : ℕ}
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] (V → Matrix (Fin n) (Fin n) ℂ)) (P : V → Matrix (Fin n) (Fin n) ℂ)
    (hker : ∀ x, (∀ v, L x v * P v = 0) → x = 0) :
    ∃ r : ℝ, 0 < r ∧ InjOn (fun x => fun v => NormedSpace.exp (L x v) * P v) (ball 0 r) := by
  open scoped Matrix.Norms.Operator in
  let Lc : EuclideanSpace ℝ ι →L[ℝ] (V → Matrix (Fin n) (Fin n) ℂ) := L.toContinuousLinearMap
  let R : V → (Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) :=
    fun v => (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip (P v)
  let f' : EuclideanSpace ℝ ι →L[ℝ] (V → Matrix (Fin n) (Fin n) ℂ) :=
    ContinuousLinearMap.pi fun v => (R v).comp ((ContinuousLinearMap.proj v).comp Lc)
  have hf' : ∀ x v, f' x v = L x v * P v := fun x v => rfl
  have hd : HasStrictFDerivAt (fun x => fun v => NormedSpace.exp (L x v) * P v) f' 0 := by
    rw [hasStrictFDerivAt_pi]
    intro v
    have h0 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ ι => L x v)
        ((ContinuousLinearMap.proj v).comp Lc) 0 :=
      ((ContinuousLinearMap.proj v).comp Lc).hasStrictFDerivAt
    have he : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (L 0 v) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    have h2 := (R v).hasStrictFDerivAt.comp 0 (he.comp 0 h0)
    convert h2 using 1
    · funext x
      rfl
    · exact ContinuousLinearMap.ext fun x => rfl
  have hinj : Function.Injective f' := by
    intro x y hxy
    have : x - y = 0 := hker (x - y) fun v => by
      have := congrFun (congrArg (fun g => g) (show f' (x - y) = 0 by rw [map_sub, hxy, sub_self])) v
      rwa [hf'] at this
    exact sub_eq_zero.1 this
  obtain ⟨s, hs, hsi⟩ := injOn_nhds_of_strict hd hinj
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
  exact ⟨r, hr, hsi.mono hrs⟩
end PI.AprimeInfW
