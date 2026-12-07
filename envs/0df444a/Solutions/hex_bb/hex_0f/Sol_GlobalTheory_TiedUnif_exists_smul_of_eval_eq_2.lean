-- Prove2me | solution 2 for GlobalTheory.TiedUnif.exists_smul_of_eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:27:32.923625+00:00
-- url     : https://prove2.me/submissions/821aae77-7f33-478b-b0f0-415fcb8975fd

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_7c.hex_bb.Thm_GlobalTheory_TiedUnif_eq_smul_of_eval_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
namespace GlobalTheory.TiedUnif
theorem _root_.solution (H : HMod (MMap M)) (d : ℂ) (h : ∀ x y : H.H, inner ℂ x y = d * ipM M μ 𝓕 (H.e x) (H.e y))
    {v v' : M.Vec} (hv : IsUnitV v) (hv' : IsUnitV v') {C : Type} {x y : C → H.H} (hxy : ∀ f, H.e (x f) v = H.e (y f) v') :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ f, x f = s • y f := by
  by_cases hs : (∏ τ, ⟪(v τ : M.H τ), (v' τ : M.H τ)⟫_ℂ) = 0
  · refine ⟨1, one_ne_zero, fun f => ?_⟩
    obtain ⟨h1, h2⟩ := eq_smul_of_eval_eq H d h hv hv' (hxy f)
    rw [hs, zero_smul] at h1
    rw [h1, norm_zero] at h2
    rw [h1, norm_eq_zero.1 h2.symm, smul_zero]
  · exact ⟨_, hs, fun f => (eq_smul_of_eval_eq H d h hv hv' (hxy f)).1⟩
end GlobalTheory.TiedUnif
