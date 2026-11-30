-- Prove2me | solution 1 for GlobalTheory.AffineCover.exists_affine_le_coheight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:58.389442+00:00
-- url     : https://prove2.me/submissions/90b3e309-b4ba-4127-834e-792414a07ed4

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}
namespace GlobalTheory.AffineCover
theorem _root_.solution {X : Scheme.{0}} [NoetherianSpace X]
    (h : ∀ F : Set X, F.Finite → ∃ D : X.Opens, IsAffineOpen D ∧ ∀ y ∈ F, y ∈ D) (n : ℕ) :
    ∃ D : Fin n → X.Opens, (∀ i, IsAffineOpen (D i)) ∧
      ∀ x : X, x ∉ ⨆ i, D i → (n : ℕ∞) ≤ Order.coheight x := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun x _ => by simp⟩
  | succ n ih =>
    obtain ⟨D, hD, hn⟩ := ih
    obtain ⟨S, hS, hc, hi, e⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible (⨆ i, D i).isOpen.isClosed_compl
    have := hS.to_subtype
    choose ξ hξ using fun C : S => QuasiSober.sober (hi C.1 C.2) (hc C.1 C.2)
    obtain ⟨D', hD', hF⟩ := h (Set.range ξ) (Set.finite_range _)
    refine ⟨Fin.cons D' D, Fin.cases hD' hD, fun x hx => ?_⟩
    have h₁ : x ∉ D' := fun h' => hx (Opens.mem_iSup.2 ⟨0, h'⟩)
    have h₂ : x ∈ ⋃₀ S := by
      rw [← e]
      intro h'
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 h'
      exact hx (Opens.mem_iSup.2 ⟨i.succ, hi⟩)
    obtain ⟨C, hC, hxC⟩ := h₂
    have h₃ : ξ ⟨C, hC⟩ ∉ ⨆ i, D i :=
      (e.ge (⟨C, hC, (hξ ⟨C, hC⟩).mem⟩ : ξ ⟨C, hC⟩ ∈ ⋃₀ S) :)
    have hlt : x < ξ ⟨C, hC⟩ :=
      ⟨(hξ ⟨C, hC⟩).specializes hxC, fun h' => h₁ (Specializes.mem_open h' D'.isOpen (hF _ ⟨_, rfl⟩))⟩
    exact_mod_cast (add_le_add_left (hn _ h₃) 1).trans (Order.coheight_add_one_le hlt)
end GlobalTheory.AffineCover
