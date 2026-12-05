-- Prove2me | solution 1 for GlobalTheory.TiedUnif.exists_schur
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:12:39.300498+00:00
-- url     : https://prove2.me/submissions/a3cbec34-f185-4500-9672-dbadc5a0e348

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
import Theorems.hex_9e.hex_ac.Thm_GlobalTheory_TiedUnif_isMultiplicityInner_of_ne_zero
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
theorem solution (H : HMod (MMap M)) (d : ℂ) (h : ∀ x y : H.H, inner ℂ x y = d * ipM M μ 𝓕 (H.e x) (H.e y)) (x y : H.H) :
    ∃ c, IsMultIP M μ 𝓕 (H.e x) (H.e y) c ∧ inner ℂ x y = d * c := by
  have key : ∀ x y : H.H, inner ℂ x y ≠ (0 : ℂ) → ∃ c, IsMultIP M μ 𝓕 (H.e x) (H.e y) c ∧ inner ℂ x y = d * c :=
    fun x y hxy => ⟨_, isMultiplicityInner_of_ne_zero fun h0 => hxy (by rw [h, h0, mul_zero]), h x y⟩
  by_cases hxy : inner ℂ x y = (0 : ℂ)
  swap
  · exact key x y hxy
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, fun v v' => ?_, by simp⟩
    simp
  have hxx : inner ℂ x x ≠ (0 : ℂ) := inner_self_ne_zero.2 hx
  obtain ⟨c₁, h₁, e₁⟩ := key x x hxx
  obtain ⟨c₂, h₂, e₂⟩ := key x (x + y) (by rwa [inner_add_right, hxy, add_zero])
  refine ⟨c₂ - c₁, fun v v' => ?_, by rw [mul_sub, ← e₁, ← e₂, inner_add_right]; ring⟩
  have hf : (fun g => star (H.e x v g) * H.e y v' g) =
      fun g => star (H.e x v g) * H.e (x + y) v' g - star (H.e x v g) * H.e x v' g := by
    funext g
    simp only [map_add, MultilinearMap.add_apply, Pi.add_apply]
    ring
  rw [hf]
  refine ⟨(h₂ v v').1.sub (h₁ v v').1, ?_⟩
  rw [integral_sub (h₂ v v').1 (h₁ v v').1, (h₂ v v').2, (h₁ v v').2, sub_mul]
