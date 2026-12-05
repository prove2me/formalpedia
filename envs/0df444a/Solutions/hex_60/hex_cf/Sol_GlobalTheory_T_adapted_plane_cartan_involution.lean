-- Prove2me | solution 1 for GlobalTheory.T.adapted_plane_cartan_involution
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:27:49.148791+00:00
-- url     : https://prove2.me/submissions/907202a6-96f0-46d3-9a80-28175e11ce92

import Mathlib
import Definitions.hex_12.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneCartanInvolution
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_3b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneCartanInvolutionStatement
import Theorems.hex_08.hex_5c.Thm_GlobalTheory_CartanRestrict_isCartan_of_isAdapted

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
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ r' s' i₀ i₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁), B.IsGood σ → W.IsSkew σ B r' s' → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ w : InfinitePlace F,
    (∃ L : Matrix (Fin d₁) (Fin d) ℂ, L * H'.ι.map (B.emb w).1 = 1) → IsCartan (Complex.I • W₁.J.map (B.emb w).1) (W₁.θ w) := by
  first | exact @GlobalTheory.CartanRestrict.isCartan_of_isAdapted | exact GlobalTheory.CartanRestrict.isCartan_of_isAdapted | (intros; apply GlobalTheory.CartanRestrict.isCartan_of_isAdapted <;> assumption)
