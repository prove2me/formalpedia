-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.schur_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:22.402348+00:00
-- url     : https://prove2.me/submissions/6600a624-5493-4eff-8888-70905ade0793

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_1e.hex_f1.Thm_GroundTheory_Automorphic_SchurOrthogonality_isInvInvariant_of_isMulRightInvariant
import Theorems.hex_11.hex_5d.Thm_GroundTheory_Automorphic_SchurOrthogonality_rep_apply_inv_apply
import Theorems.hex_c0.hex_f6.Thm_GroundTheory_Automorphic_SchurOrthogonality_rep_inv_apply_apply
import Theorems.hex_ea.hex_6f.Thm_GroundTheory_Automorphic_SchurOrthogonality_sameCentralCharacter_self
import Theorems.hex_d3.hex_bc.Thm_GroundTheory_Automorphic_SchurOrthogonality_integrable_coeffProd
import Theorems.hex_92.hex_1d.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_dual_apply_eq_one
import Theorems.hex_0d.hex_db.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_pairing_eq
import Theorems.hex_ce.hex_1c.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_add_left
import Theorems.hex_af.hex_4f.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_smul_left
import Theorems.hex_8b.hex_97.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_swap
import Theorems.hex_a4.hex_6a.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_apply
import Theorems.hex_4d.hex_e6.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_pos_of_apply_pos
import Theorems.hex_fb.hex_0f.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_self
import Theorems.hex_6c.hex_7d.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_herm_self_pos
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπ : IsAdmissible π) [π.IsIrreducible]
    (hπ2 : IsSquareIntegrable Z ν π) :
    ∃ d : ℝ, 0 < d ∧ ∀ (v : V) (φ : smoothVectors (Representation.dual π)) (w : V)
      (ψ : smoothVectors (Representation.dual π)),
      ∫ q : G ⧸ Z, (φ : Module.Dual ℂ V) (π q.out v) * (ψ : Module.Dual ℂ V) (π q.out⁻¹ w) ∂ν =
        (d : ℂ)⁻¹ * ((φ : Module.Dual ℂ V) w * (ψ : Module.Dual ℂ V) v) := by
  have := isInvInvariant_of_isMulRightInvariant Z ν
  obtain ⟨k, hk⟩ := exists_pairing_eq hπ hπ2
  obtain ⟨u, ψ₀, h₀⟩ := exists_dual_apply_eq_one hπ.1
  have hψ₀ : (ψ₀ : Module.Dual ℂ V) ≠ 0 := fun h => by
    rw [h] at h₀
    simp at h₀
  have hu : u ≠ 0 := fun h => by
    rw [h, map_zero] at h₀
    exact zero_ne_one h₀
  set s := ∫ q : G ⧸ Z, ‖(ψ₀ : Module.Dual ℂ V) (π q.out u)‖ ^ 2 ∂ν with hs_def
  have hs : 0 < s := integral_herm_self_pos hπ2 hπ.1 ψ₀ hψ₀ hu
  have hself : herm Z ν π ψ₀ u u = (s : ℂ) := herm_self _ u
  let Lₗ : Module.Dual ℂ V :=
    { toFun := fun x => herm Z ν π ψ₀ x u
      map_add' := fun x y => herm_add_left hπ2 hπ.1 ψ₀ x y u
      map_smul' := fun c x => herm_smul_left _ c x u }
  have hLs : Lₗ ∈ smoothVectors (Representation.dual π) := by
    refine Subgroup.isOpen_mono (H₁ := stabilizerOf π u) (fun h hh => ?_) (hπ.1 u)
    rw [mem_stabilizerOf] at hh ⊢
    have hh' : π h⁻¹ u = u := by
      conv_lhs => rw [← hh]
      exact rep_inv_apply_apply π h u
    ext x
    rw [dual_apply_apply]
    change herm Z ν π ψ₀ (π h⁻¹ x) u = herm Z ν π ψ₀ x u
    conv_lhs => rw [← hh']
    exact herm_apply hπ2 _ h⁻¹ x u
  let L : smoothVectors (Representation.dual π) := ⟨Lₗ, hLs⟩
  have hL : ∀ x, (L : Module.Dual ℂ V) x = herm Z ν π ψ₀ x u := fun _ => rfl
  have hpt : ∀ g : G, coeffProd π π u L u L g = ((‖herm Z ν π ψ₀ (π g u) u‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    simp only [coeffProd, hL]
    have hinv : herm Z ν π ψ₀ (π g⁻¹ u) u = conj (herm Z ν π ψ₀ (π g u) u) := by
      rw [← herm_apply hπ2 _ g (π g⁻¹ u) u, rep_apply_inv_apply, herm_swap]
    rw [hinv, Complex.mul_conj']
    push_cast
    rfl
  set r := ∫ q : G ⧸ Z, ‖herm Z ν π ψ₀ (π q.out u) u‖ ^ 2 ∂ν with hr_def
  have hint := integrable_coeffProd hπ2 hπ2 (sameCentralCharacter_self hπ2) hπ.1 hπ.1 u L u L
  have hP : pairing Z ν π π u L u L = (r : ℂ) := by
    unfold pairing
    simp only [hpt]
    exact integral_complex_ofReal
  have hr : 0 < r := by
    refine integral_pos_of_apply_pos (F := fun g => ‖herm Z ν π ψ₀ (π g u) u‖ ^ 2) ?_ ?_
      (fun g => by positivity) ?_ (g₀ := 1) ?_
    · intro g z hz
      obtain ⟨c, hc1, hc⟩ := hπ2.1 z hz
      simp only [map_mul, Module.End.mul_apply, hc, map_smul]
      rw [herm_smul_left, norm_mul, hc1, one_mul]
    · exact ((continuous_dual_orbit (hπ.1 u) (L : Module.Dual ℂ V)).norm).pow 2
    · have := hint.re
      simpa only [hpt, RCLike.re_to_complex, Complex.ofReal_re] using this
    · simp only [map_one, Module.End.one_apply]
      rw [hself, Complex.norm_real, Real.norm_eq_abs]
      exact pow_pos (abs_pos.2 hs.ne') 2
  have hkval : k * ((s : ℂ) * s) = r := by
    rw [← hP, hk, hL, hself]
  have hss : (s : ℂ) * s ≠ 0 := by exact_mod_cast (mul_pos hs hs).ne'
  have hk' : k = (r : ℂ) / ((s : ℂ) * s) := by rw [eq_div_iff hss, hkval]
  refine ⟨s * s / r, by positivity, fun v φ w ψ => ?_⟩
  change pairing Z ν π π v φ w ψ = _
  rw [hk, hk']
  push_cast
  rw [inv_div]
end GroundTheory.Automorphic.SchurOrthogonality
