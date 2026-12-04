-- Prove2me | solution 1 for GlobalTheory.LevelHecke.map_mem_ratSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:14:36.861558+00:00
-- url     : https://prove2.me/submissions/cb2c6845-a9bf-49d6-954d-4485a6e10e92

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorPreservesRationality
import Theorems.hex_dc.hex_ca.Thm_GlobalTheory_LevelHecke_ratSpan_smul
import Theorems.hex_51.hex_dd.Thm_GlobalTheory_LevelHecke_map_embLL_smul
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_6d.hex_88.Thm_Formalism_L2_Col_nablaSq_eq_delSq
import Theorems.hex_53.hex_40.Thm_Formalism_L2_Col_prod_mem_prod_sub
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix
open scoped TensorProduct Pointwise
variable {D : D7} {n : ℕ}
namespace GlobalTheory.LevelHecke
theorem _root_.solution (lam : D.what₂.Tau → DomWeight n)
    {F : MvPolynomial (D.what₂.Tau × Fin n × Fin n) D.what₂.LL} (hF : F ∈ Formalism.L2.DIV.VV D.what₂.LL lam) :
    MvPolynomial.map D.what₂.embLL F ∈ RatSpan D lam := by
  classical
  haveI : CharZero D.what₂.LL := D.what₂.embLL.charZero
  let S : D.what₂.Tau → Set (MvPolynomial (D.what₂.Tau × Fin n × Fin n) D.what₂.LL) := fun τ =>
    Set.range fun w : List (Fin n × Fin n × ℕ) =>
      MvPolynomial.rename (Prod.mk τ) (Formalism.GradedWeylDivisibility.applyWord D.what₂.LL w (Formalism.GradedWeylDivisibility.hw D.what₂.LL le_rfl (lam τ).natW))
  have hle : Formalism.L2.DIV.VV D.what₂.LL lam ≤ Submodule.span D.what₂.LL (∏ τ, S τ) := by
    unfold Formalism.L2.DIV.VV Formalism.GradedWeylDivisibility.tensorLat
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have h1 : ∀ τ, MvPolynomial.rename (Prod.mk τ) (f τ) ∈ Submodule.span D.what₂.LL (S τ) := by
      intro τ
      have hf' : f τ ∈ delSq D.what₂.LL n (lam τ) := by
        rw [← Formalism.L2.Col.nablaSq_eq_delSq]; exact hf τ
      have h := Submodule.mem_map_of_mem (f := (MvPolynomial.rename (R := D.what₂.LL)
        (Prod.mk τ : Fin n × Fin n → D.what₂.Tau × Fin n × Fin n)).toLinearMap) hf'
      unfold delSq Formalism.GradedWeylDivisibility.weyl at h
      rw [Submodule.map_span, ← Set.range_comp] at h
      exact h
    rw [← Submodule.prod_span]
    exact Formalism.L2.Col.prod_mem_prod_sub _ _ _ fun τ _ => h1 τ
  have hF' := hle hF
  clear hF
  induction hF' using Submodule.span_induction with
  | mem x hx =>
    rw [Set.mem_finsetProd] at hx
    obtain ⟨g, hg, rfl⟩ := hx
    have hg' : ∀ τ, ∃ w : List (Fin n × Fin n × ℕ),
        MvPolynomial.rename (Prod.mk τ) (Formalism.GradedWeylDivisibility.applyWord D.what₂.LL w (Formalism.GradedWeylDivisibility.hw D.what₂.LL le_rfl (lam τ).natW)) = g τ :=
      fun τ => hg (Finset.mem_univ τ)
    choose w hw using hg'
    refine AddSubgroup.subset_closure ⟨1, fun τ => Formalism.GradedWeylDivisibility.applyWord ℤ (w τ) (Formalism.GradedWeylDivisibility.hw ℤ le_rfl (lam τ).natW),
      fun τ => Submodule.subset_span ⟨w τ, rfl⟩, ?_⟩
    rw [map_one, one_smul, map_prod, ten]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [← hw τ, MvPolynomial.map_rename, ← Formalism.GradedWeylDivisibility.lclosedeq_applyWord_map, Formalism.GradedWeylDivisibility.lclosedeq_hw_map,
      ← Formalism.GradedWeylDivisibility.lclosedeq_applyWord_map, Formalism.GradedWeylDivisibility.lclosedeq_hw_map]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_embLL_smul]; exact ratSpan_smul lam c hx
end GlobalTheory.LevelHecke
