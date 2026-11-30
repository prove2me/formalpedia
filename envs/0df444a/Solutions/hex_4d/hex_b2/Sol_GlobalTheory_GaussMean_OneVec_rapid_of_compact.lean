-- Prove2me | solution 1 for GlobalTheory.GaussMean.OneVec.rapid_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:24:58.249986+00:00
-- url     : https://prove2.me/submissions/57a908f5-86d5-4496-8809-9b83e2295e36

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
namespace GlobalTheory.GaussMean.OneVec
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {d M n : ℕ} (b : Module.Basis (Fin d) F E) {Φ : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ}
    (hc : Continuous Φ) (hs : HasCompactSupport Φ) : RapidDecay b Φ := by
  intro N
  have : IsModuleTopology (Ainf F) (Ainf F ⊗[F] E) := ⟨rfl⟩
  have hsize : Continuous (sizeTup b : (Fin n → Fin M → Ainf F ⊗[F] E) → ℝ) := by
    unfold sizeTup sizeInf
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun v _ => ?_
    have hk : Continuous fun y : Ainf F ⊗[F] E => (Algebra.TensorProduct.basis (Ainf F) b).repr y k :=
      (IsModuleTopology.continuous_of_linearMap (R := Ainf F)
        ((Algebra.TensorProduct.basis (Ainf F) b).coord k)).congr fun y => Module.Basis.coord_apply _ _ _
    exact (((continuous_apply v).comp hk).comp ((continuous_apply i).comp (continuous_apply a))).norm
  have hg : Continuous fun X => ‖Φ X‖ * (1 + sizeTup b X) ^ N :=
    hc.norm.mul ((continuous_const.add hsize).pow N)
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hs.norm.mul_right
  exact ⟨C, fun X => (Real.le_norm_self _).trans (hC X)⟩
end GlobalTheory.GaussMean.OneVec
