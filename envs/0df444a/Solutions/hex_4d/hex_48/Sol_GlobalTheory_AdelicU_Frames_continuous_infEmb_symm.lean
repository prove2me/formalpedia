-- Prove2me | solution 1 for GlobalTheory.AdelicU.Frames.continuous_infEmb_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:34.648454+00:00
-- url     : https://prove2.me/submissions/16a5b2ed-cb9d-4044-9bfb-67ac468fd5d5

import Mathlib
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.Frames
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {σ : E →ₐ[F] E}
namespace GlobalTheory.AdelicU.Frames
theorem _root_.solution (h : IsCMExt F E σ) {w : InfinitePlace F} (τ : EmbOver E w) :
    Continuous (RingEquiv.ofBijective _ (infEmb_bijective h τ)).symm := by
  have := h.1
  have : IsModuleTopology w.Completion (w.Completion ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (w.Completion ⊗[F] E) := IsModuleTopology.isTopologicalRing w.Completion _
  have hr : w.IsReal := IsTotallyReal.isReal w
  let r := InfinitePlace.Completion.isometryEquivRealOfIsReal hr
  have he : ∀ t : ℝ, InfinitePlace.Completion.extensionEmbedding w (r.symm t) = t := fun t =>
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hr _).symm.trans (congrArg _ (r.apply_symm_apply t))
  set e := RingEquiv.ofBijective _ (infEmb_bijective h τ)
  have hs : ∀ (t : ℝ) (y : w.Completion ⊗[F] E), e (r.symm t • y) = t * e y := fun t y => by
    rw [Algebra.smul_def, map_mul]
    congr 1
    exact (infEmb_tmul τ _ 1).trans (by rw [map_one, mul_one]; exact he t)
  have : (e.symm : ℂ → _) = fun z => r.symm z.re • (1 : w.Completion ⊗[F] E) + r.symm z.im • e.symm Complex.I := by
    funext z
    apply e.injective
    rw [map_add, hs, hs, map_one, mul_one, e.apply_symm_apply, e.apply_symm_apply, Complex.re_add_im]
  rw [this]
  have h1 : Continuous fun z : ℂ => r.symm z.re := r.symm.continuous.comp Complex.continuous_re
  have h2 : Continuous fun z : ℂ => r.symm z.im := r.symm.continuous.comp Complex.continuous_im
  exact Continuous.fun_add (Continuous.fun_smul h1 continuous_const) (Continuous.fun_smul h2 continuous_const)
end GlobalTheory.AdelicU.Frames
