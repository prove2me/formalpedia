-- Prove2me | solution 1 for GlobalTheory.LevelHecke.exists_ratSpan_fnOf_atInf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:24:55.621499+00:00
-- url     : https://prove2.me/submissions/f63a60a6-f3fd-4805-9a2b-06747692424e

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorPreservesRationality
import Theorems.hex_36.hex_66.Thm_Formalism_L2_Col_fnOf_mul
import Theorems.hex_1d.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_embT_eq
import Theorems.hex_af.hex_0e.Thm_GlobalTheory_LevelHecke_ratSpan_blockAct
import Theorems.hex_dc.hex_ca.Thm_GlobalTheory_LevelHecke_ratSpan_smul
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
theorem solution (lam : D.what₂.Tau → DomWeight n) (G : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ)
    (s : D.what₂.Tau → ℤ) (γ : Matrix (Fin n) (Fin n) D.host.E)
    {P : MvPolynomial (D.what₂.Tau × Fin n × Fin n) ℂ} (hP : P ∈ RatSpan D lam) :
    ∃ Q ∈ RatSpan D lam, fnOf G s (atInf (embT D) γ) P = fnOf G s 1 Q := by
  let g : D.what₂.Tau → Matrix (Fin n) (Fin n) D.what₂.LL := fun τ =>
    γ.map fun a => D.embE (D.host.sigmaOf (D.eTau τ : D.R.GG) a)
  have hg : atInf (embT D) γ = fun τ => (g τ).map D.what₂.embLL := by
    funext τ
    ext a b
    exact bwA_embT_eq D τ (γ a b)
  refine ⟨D.what₂.embLL (∏ τ, (g τ).det ^ s τ) • Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (g τ).map D.what₂.embLL) P,
    ratSpan_smul lam _ (ratSpan_blockAct lam g hP), ?_⟩
  have h := Formalism.L2.Col.fnOf_mul G s (fun τ => (g τ).map D.what₂.embLL) 1 P
  simp only [Pi.one_apply, Matrix.mul_one] at h
  rw [hg, h, map_prod]
  simp only [map_zpow₀, RingHom.map_det, RingHom.mapMatrix_apply]
