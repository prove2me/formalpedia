-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists.eq_span_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:20.296831+00:00
-- url     : https://prove2.me/submissions/1391d4e2-83c8-4125-acfe-9f4a5a86df7e

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_81.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeExtendScalars
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
variable {Ω Vs : Type} [Field Ω] [AddCommGroup Vs] [Module Ω Vs] {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
theorem _root_.solution {ℓ : Fin g → Vs} {b : Module.Basis (Fin g) Ω Vs}
    {B : Module.Basis (Fin g ⊕ Fin g) Ω (Vs × Module.Dual Ω Vs)} (hb : ⇑b = ℓ)
    (hl : ∀ i, (B (Sum.inl i)).1 = ℓ i) (hr : ∀ i, B (Sum.inr i) = (0, b.coord i))
    (R : Subring Ω) (HL : Submodule R (Vs × Module.Dual Ω Vs)) (hB : ∀ j, B j ∈ HL)
    (hfst : HL.map ((LinearMap.fst Ω Vs (Module.Dual Ω Vs)).restrictScalars R) = Submodule.span R (Set.range ℓ))
    (hd : ∀ f : Module.Dual Ω Vs, ((0 : Vs), f) ∈ HL ↔ ∀ e ∈ Submodule.span R (Set.range ℓ), f e ∈ R) :
    HL = Submodule.span R (Set.range B) := by
  refine le_antisymm (fun h hh => ?_) (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hB j))
  have h1 : h.1 ∈ Submodule.span R (Set.range ℓ) := by
    rw [← hfst]; exact ⟨h, hh, rfl⟩
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h1
  set s : Vs × Module.Dual Ω Vs := ∑ i, x i • B (Sum.inl i) with hs
  have hsm : s ∈ Submodule.span R (Set.range B) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hsH : s ∈ HL := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hB _)
  have hs1 : s.1 = h.1 := by
    rw [← hx, hs, Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Prod.smul_fst, hl]
  obtain ⟨f, hf⟩ : ∃ f, h - s = ((0 : Vs), f) := ⟨(h - s).2, Prod.ext (by simp [hs1]) rfl⟩
  have hfH : ((0 : Vs), f) ∈ HL := hf ▸ sub_mem hh hsH
  have hfR : ∀ j, f (ℓ j) ∈ R := fun j => (hd f).1 hfH _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfs : ((0 : Vs), f) = ∑ j, (⟨f (ℓ j), hfR j⟩ : R) • B (Sum.inr j) := by
    have := b.sum_dual_apply_smul_coord f
    apply Prod.ext
    · simp [Prod.fst_sum, hr]
    · simp only [Prod.snd_sum, Prod.smul_snd, hr]
      conv_lhs => rw [← this]
      simp only [hb]
      rfl
  have : h = s + ((0 : Vs), f) := by rw [← hf]; abel
  rw [this, hfs]
  exact add_mem hsm (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalExists
