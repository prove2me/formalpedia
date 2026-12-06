-- Prove2me | solution 2 for GlobalTheory.T.adapted_plane_left_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:44:31.09924+00:00
-- url     : https://prove2.me/submissions/57d44c53-bd84-464c-9809-473857d4dea9

import Mathlib
import Definitions.hex_73.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverse
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLeftInverseStatement
import Theorems.hex_29.hex_57.Thm_GlobalTheory_PlaneLeftInv_exists_leftInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ r' s' i₀ i₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁), W.IsSkew σ B r' s' → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ L : Matrix (Fin d₁) (Fin d) E, L * H'.ι = 1 := by
  first | exact @GlobalTheory.PlaneLeftInv.exists_leftInv | exact GlobalTheory.PlaneLeftInv.exists_leftInv | (intros; apply GlobalTheory.PlaneLeftInv.exists_leftInv <;> assumption)
end _root_.GlobalTheory.T
