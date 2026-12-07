-- Prove2me | solution 1 for GlobalTheory.T.darboux_coordinates_diagonal_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:26.527064+00:00
-- url     : https://prove2.me/submissions/40136e26-d06d-4001-80cf-647019ab942e

import Mathlib
import Definitions.hex_5f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDiagonalVanishing
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_54.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesDiagonalVanishingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ed.hex_1a.Thm_GlobalTheory_DblEvalLeft_siegel_law_and_mem_degPSOf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (J : Matrix (Fin n) (Fin n) E) (X₂ : Spc F E (n + n)), X₂.J = dblGram finSumFinEquiv J →
    ∀ (W : Spc F E d) (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X₂.J) (incM F W.J)) (Fin (n + n) × Fin d)),
    (∀ u, (∀ j, uᵀ j ∈ diagSub (AE F E) finSumFinEquiv) → (co.e u).1 = 0) →
    ∀ (χ₁ χ : Chr F E) (om₂ : Rep σ X₂ W), IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F X₂.J) (incM F W.J) co χ₁ χ om₂ →
    (∀ p : siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype, ∀ φ ∈ schA F (Fin (n + n) × Fin d),
      om₂ ((p : UA σ X₂.J), 1) φ 0 = (χ (aOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype p) : ℂ) *
        GlobalTheory.Doubling.npow (absE F E (aOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype p)) ((d : ℂ) / 2) * φ 0) ∧
    ∀ K : Subgroup (UA σ X₂.J), ∀ Φ ∈ schA F (Fin (n + n) × Fin d),
      FiniteDimensional ℂ (Submodule.span ℂ {Ψ | ∃ k ∈ K, Ψ = om₂ (k, 1) Φ}) →
      (fun g => om₂ (g, 1) Φ 0) ∈ degPSOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K χ (((d : ℂ) - (n : ℂ)) / 2) := by
  first | exact @GlobalTheory.DblEvalLeft.siegel_law_and_mem_degPSOf | exact GlobalTheory.DblEvalLeft.siegel_law_and_mem_degPSOf | (intros; apply GlobalTheory.DblEvalLeft.siegel_law_and_mem_degPSOf <;> assumption)
end _root_.GlobalTheory.T
