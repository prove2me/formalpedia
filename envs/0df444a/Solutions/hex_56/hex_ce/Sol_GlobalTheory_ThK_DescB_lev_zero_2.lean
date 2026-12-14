-- Prove2me | solution 2 for GlobalTheory.ThK.DescB.lev_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:53:13.536693+00:00
-- url     : https://prove2.me/submissions/47f91b57-837c-417f-95fe-fefd5814edff

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ}
theorem solution (B : Base F E) (X : Chars F E) (a a' : ℕ) {d d₁ : ℕ} {W : Spc F E d} (H : Plane E d d₁)
    (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j)) (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1)))
    (S : Submodule ℂ (UA σ W.J → ℂ)) :
    Lev B X a a' H sp pl S 0 = alphaSpan (sp 0) H X.α X.β ((a' : ℝ) / 2) ((a : ℝ) / 2) (finK σ W B.emb) S := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
