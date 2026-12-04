-- Prove2me | solution 1 for PositivityTheory.RL.piInf_cA
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:25:18.80286+00:00
-- url     : https://prove2.me/submissions/688db1f9-47e0-4a64-bfb0-7b7d96106483

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) {w : InfinitePlace F} (τ : EmbOver E w) (z : AE F E) :
    piInf τ (cA σ z) = star (piInf τ z) := by
  have hv : w.IsReal := h.1.isReal w
  have ht : ∀ (a : AF F) (y : E), piInf τ (a ⊗ₜ[F] y) = InfinitePlace.Completion.extensionEmbedding w (a.1 w) * τ.1 y := by
    intro a y
    simp [piInf, compInf, infEmb]
    left
    rfl
  have hc : ∀ z : AE F E, piInf τ (cA σ z) = star (piInf τ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      rw [cA, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ht, ht, star_mul', h.2.2.2 τ.1 y]
      congr 1
      rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv]
      exact (Complex.conj_ofReal _).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, star_add]
  exact hc z
