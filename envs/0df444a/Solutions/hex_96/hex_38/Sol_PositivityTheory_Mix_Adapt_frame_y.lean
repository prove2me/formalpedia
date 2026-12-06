-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.frame_y
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:42:34.166685+00:00
-- url     : https://prove2.me/submissions/21e983ab-97c7-4f76-8882-eedaa4790d57

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
import Theorems.hex_cf.hex_8d.Thm_PositivityTheory_Mix_Adapt_dec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n n₁ d : ℕ} {H : Plane E n n₁}
omit [NumberField E]
theorem solution (z : Fin d → AE F E) : incM F (frame H) * what₂ (0 : Matrix (Fin n₁) (Fin d) (AE F E)) 0 z = Matrix.vecMulVec (incV F H.y) z := by
  have hz {R : Type} (m : Matrix (Fin n₁) (Fin d) R) (a b : Fin d → R) : what₂ m a b (.inr 0) = a := rfl
  have ho {R : Type} (m : Matrix (Fin n₁) (Fin d) R) (a b : Fin d → R) : what₂ m a b (.inr 1) = b := rfl
  have hsub {R : Type} (m : Matrix (Fin n₁) (Fin d) R) (a b : Fin d → R) : (what₂ m a b).submatrix .inl id = m := rfl
  rw [dec]; ext i l; simp [hz, ho, hsub, Matrix.vecMulVec_apply]
