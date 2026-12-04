-- Prove2me | solution 1 for GlobalTheory.QhtUnip.HeightBound.htInf_le_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:28:15.84365+00:00
-- url     : https://prove2.me/submissions/610cb264-7c0c-40f7-90a5-4e61ac95cb2d

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Theorems.hex_d6.hex_e3.Thm_GlobalTheory_QhtUnip_HeightBound_opNorm_le_of_entries
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.HeightBound
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
namespace GlobalTheory.QhtUnip.HeightBound
theorem _root_.solution {S : Finset (Pl F)} {c : ℝ≥0} (g : GL (Fin n) (AE F E))
    (hg : ∀ i j, (g : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c)
    (hg' : ∀ i j, ((g⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c)
    (w : InfinitePlace F) :
    htInf F w (Formalism.UG.bc (compInf F E w) g) ≤
      max 1 (Real.toNNReal (Real.sqrt (∑ _i : Fin n, ∑ _j : Fin n, (c : ℝ) ^ 2))) := by
  have key : ∀ y : GL (Fin n) (AE F E), (∀ i j, (y : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c) →
      normInf F w ((Formalism.UG.bc (compInf F E w) y : GL (Fin n) (w.Completion ⊗[F] E)) :
        Matrix (Fin n) (Fin n) (w.Completion ⊗[F] E)) ≤
        Real.toNNReal (Real.sqrt (∑ _i : Fin n, ∑ _j : Fin n, (c : ℝ) ^ 2)) := by
    intro y hy
    refine (normInf_le_iff F w).2 fun τ => ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    refine opNorm_le_of_entries _ fun i j => ?_
    have := (hy i j).2 w τ
    exact_mod_cast this
  refine max_le_max le_rfl (max_le (key g hg) ?_)
  rw [← map_inv]
  exact key g⁻¹ hg'
end GlobalTheory.QhtUnip.HeightBound
