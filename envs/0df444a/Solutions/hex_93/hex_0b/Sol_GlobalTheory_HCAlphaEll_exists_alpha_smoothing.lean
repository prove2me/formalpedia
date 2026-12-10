-- Prove2me | solution 1 for GlobalTheory.HCAlphaEll.exists_alpha_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:14:26.761227+00:00
-- url     : https://prove2.me/submissions/c1801cb9-1fc4-44a2-9f6d-9f52a6cd3af0

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_ff.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieAction
import Definitions.hex_20.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartLeftInvariantLaplacianOpPowEqIterateStatement
import Definitions.hex_7c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticReproducingTestFunctionLaplacianStatement
import Definitions.hex_8f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebraStatement
import Definitions.hex_24.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKTypeStatement
import Definitions.hex_58.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInvariantLaplacianEqCasimirDecompositionStatement
import Definitions.hex_78.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyAnnihilatesCommutingLinearCombinationStatement
import Definitions.hex_3b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunction
import Theorems.hex_b8.hex_d7.Thm_GlobalTheory_HCAlphaEll_reproduce_of_lap
import Theorems.hex_f0.hex_75.Thm_GlobalTheory_HCAlphaEll_commute_casKOp
import Theorems.hex_41.hex_f9.Thm_GlobalTheory_HCAlphaEll_commute_cas
import Theorems.hex_84.hex_f0.Thm_GlobalTheory_HCAlphaEll_commute_lie_of_mem
import Theorems.hex_67.hex_1e.Thm_GlobalTheory_HCAlphaEll_foldr_replicate
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e9.hex_5b.Thm_GlobalTheory_T_casimir_glFactor_embedding_mem_capelliAlgebra
import Theorems.hex_25.hex_21.Thm_GlobalTheory_T_exists_poly_annihilates_commuting_linear_combination
import Theorems.hex_3e.hex_ac.Thm_GlobalTheory_T_exists_poly_maximalCompactCasimir_kills_KType
import Theorems.hex_f2.hex_98.Thm_GlobalTheory_T_leftInvariantLaplacian_eq_casimir_decomposition
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.HCAlphaEll
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.HCAlphaEll
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ),
    FiniteDimensional ℂ W → ∀ (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) (ν : Measure (Lie E a)),
    ν.IsAddHaarMeasure → ∃ α : Lie E a → ℂ, IsTest (invSet E a) α ∧
      ∀ φ ∈ formsGL E a L W {χ} N, smoothing ν α φ.1 = φ.1 := by
  intro E _ _ _ a L _ W hW χ N ν hν
  obtain ⟨q, hq0, hq⟩ := GlobalTheory.T.exists_poly_maximalCompactCasimir_kills_KType E a W hW
  let A : Option (E →+* ℂ) → Module.End ℂ (Sm E a) := fun o => o.elim (casKOp E a) fun τ => Formalism.REAL.Cas (Eop τ)
  let c : Option (E →+* ℂ) → ℂ := fun o => o.elim 2 fun _ => 4
  let P : Option (E →+* ℂ) → Polynomial ℂ := fun o =>
    o.elim q fun τ => (Polynomial.X - Polynomial.C (χ (Formalism.REAL.Cas (Eop (a := a) τ)))) ^ N
  have hZ : ∀ τ : E →+* ℂ, ∀ X, Commute (Formalism.REAL.Cas (Eop (a := a) τ)) (lie E a X) := fun τ =>
    commute_lie_of_mem (GlobalTheory.T.casimir_glFactor_embedding_mem_capelliAlgebra E a τ)
  have hc : ∀ i j, Commute (A i) (A j) := by
    rintro (_ | τ) (_ | τ')
    · exact Commute.refl _
    · exact (commute_casKOp (hZ τ')).symm
    · exact commute_casKOp (hZ τ)
    · exact commute_cas (hZ τ) τ'
  have hP : ∀ i, P i ≠ 0 := by
    rintro (_ | τ)
    · exact hq0
    · exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  obtain ⟨p, hp0, hp⟩ := GlobalTheory.T.exists_poly_annihilates_commuting_linear_combination A hc c P hP
  obtain ⟨α, hα, hsm⟩ := reproduce_of_lap E a ν hν p hp0
  refine ⟨α, hα, fun φ hφ => hsm φ ?_⟩
  have e : ∑ i, c i • A i = lapOp E a := by
    rw [GlobalTheory.T.leftInvariantLaplacian_eq_casimir_decomposition E a, Fintype.sum_option]; rfl
  rw [← e]
  refine hp φ ?_
  rintro (_ | τ)
  · exact hq φ hφ.2.2.1
  · obtain ⟨χ', hχ', hN⟩ := hφ.2.2.2
    rw [Set.mem_singleton_iff] at hχ'
    subst hχ'
    have h := hN (List.replicate N (Formalism.REAL.Cas (Eop τ))) (List.length_replicate ..)
      (fun z hz => (List.eq_of_mem_replicate hz) ▸ GlobalTheory.T.casimir_glFactor_embedding_mem_capelliAlgebra E a τ)
    rw [foldr_replicate] at h
    exact h
end GlobalTheory.HCAlphaEll
