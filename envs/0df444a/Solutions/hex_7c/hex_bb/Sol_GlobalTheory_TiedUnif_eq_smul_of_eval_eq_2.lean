-- Prove2me | solution 2 for GlobalTheory.TiedUnif.eq_smul_of_eval_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:16.307488+00:00
-- url     : https://prove2.me/submissions/e5e15138-174a-4ba5-ad1c-ecd15ac1ac6b

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_7a.hex_7a.Thm_GlobalTheory_TiedUnif_exists_schur
import Theorems.hex_37.hex_eb.Thm_GlobalTheory_TiedUnif_prod_inner_self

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
    {v v' : M.Vec} (hv : IsUnitV v) (hv' : IsUnitV v') {x y : H.H} (hxy : H.e x v = H.e y v') :
    x = (∏ τ, ⟪(v τ : M.H τ), (v' τ : M.H τ)⟫_ℂ) • y ∧ ‖x‖ = ‖y‖ := by
  set s : ℂ := ∏ τ, ⟪(v τ : M.H τ), (v' τ : M.H τ)⟫_ℂ with hs
  obtain ⟨c₁, h₁, e₁⟩ := exists_schur H d h x x
  obtain ⟨c₂, h₂, e₂⟩ := exists_schur H d h y y
  obtain ⟨c₃, h₃, e₃⟩ := exists_schur H d h x y
  have i₁ := (h₁ v v).2
  have i₂ := (h₂ v' v').2
  have i₃ := (h₃ v v').2
  rw [prod_inner_self hv, mul_one] at i₁
  rw [prod_inner_self hv', mul_one, ← hxy, i₁] at i₂
  rw [← hxy, i₁, ← hs] at i₃
  have n₁ : inner ℂ x x = inner ℂ y y := by rw [e₁, e₂, i₂]
  have n₂ : inner ℂ x (s • y) = inner ℂ x x := by rw [inner_smul_right, e₃, e₁, i₃]; ring
  have hn : ‖x‖ = ‖y‖ := by
    have := congrArg RCLike.re n₁
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have hs1 : ‖s‖ ≤ 1 := by
    rw [hs, norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun τ _ => ?_
    have := norm_inner_le_norm (𝕜 := ℂ) (v τ : M.H τ) (v' τ : M.H τ)
    rwa [hv τ, hv' τ, mul_one] at this
  refine ⟨?_, hn⟩
  have h4 := norm_sub_sq (𝕜 := ℂ) x (s • y)
  rw [n₂, inner_self_eq_norm_sq, norm_smul, ← hn] at h4
  have h5 : ‖s‖ * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hs1
  have h6 : (‖s‖ * ‖x‖) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
  have h7 : ‖x - s • y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h7))
end GlobalTheory.TiedUnif
