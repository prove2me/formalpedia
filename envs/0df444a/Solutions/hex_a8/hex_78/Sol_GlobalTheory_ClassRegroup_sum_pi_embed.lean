-- Prove2me | solution 1 for GlobalTheory.ClassRegroup.sum_pi_embed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:14:35.356402+00:00
-- url     : https://prove2.me/submissions/b41216cc-c0e3-4109-8e0d-8fe4b29de16c

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
namespace GlobalTheory.ClassRegroup
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {A C : ι → Type} [∀ u, Fintype (A u)] [∀ u, Fintype (C u)]
    [∀ u, DecidableEq (C u)] (j : ∀ u, A u → C u) (hj : ∀ u, Function.Injective (j u)) (w : ∀ u, C u → ℂ)
    (hw : ∀ u c, (∀ a, j u a ≠ c) → w u c = 0) (F : (∀ u, C u) → ℂ) :
    ∑ γ, (∏ u, w u (γ u)) * F γ = ∑ α : (∀ u, A u), (∏ u, w u (j u (α u))) * F (fun u => j u (α u)) := by
  classical
  have hinj : Function.Injective (fun α : (∀ u, A u) => fun u => j u (α u)) := fun α α' e =>
    funext fun u => hj u (congr_fun e u)
  rw [← Finset.sum_image (s := Finset.univ) (g := fun α : (∀ u, A u) => fun u => j u (α u))
    (f := fun γ => (∏ u, w u (γ u)) * F γ) (fun α _ α' _ e => hinj e)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun γ _ hγ => ?_).symm
  by_cases h : ∀ u, ∃ a, j u a = γ u
  · choose a ha using h
    exact absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ _, funext ha⟩) hγ
  · push_neg at h
    obtain ⟨u, hu⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ u) (hw u _ hu), zero_mul]
end GlobalTheory.ClassRegroup
