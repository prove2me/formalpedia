-- Prove2me | solution 1 for GlobalTheory.QhtUnip.HeightBound.htFin_eq_one_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:28.842919+00:00
-- url     : https://prove2.me/submissions/e462e521-151b-4ab9-8f4b-6b1908c5d1cb

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Theorems.hex_b8.hex_93.Thm_GlobalTheory_QhtUnip_HeightBound_absFin_le_one_bd
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff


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
    (hg' : ∀ i j, ((g⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c) {v : Pl F}
    (hv : v ∉ S) : htFin F v (Formalism.UG.bc (compFin F E v) g) = 1 := by
  refine htOf_eq_one.2 ⟨(normFin_le_iff F v).2 fun i j => absFin_le_one_bd (hg i j) hv,
    (normFin_le_iff F v).2 fun i j => ?_⟩
  rw [← map_inv]
  exact absFin_le_one_bd (hg' i j) hv
end GlobalTheory.QhtUnip.HeightBound
