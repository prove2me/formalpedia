-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.at_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:38.80175+00:00
-- url     : https://prove2.me/submissions/ae84158c-cf15-4a52-ba08-07247f5b7dce

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_d6.hex_c8.Thm_GlobalTheory_ZH_MinorBundle_dual_dual_OO
import Theorems.hex_c9.hex_cc.Thm_GlobalTheory_ZH_MinorBundle_span_val_image
import Theorems.hex_96.hex_d9.Thm_GlobalTheory_ZH_DualLattice_span_eq_span_minor
import Theorems.hex_5b.hex_70.Thm_GlobalTheory_ZH_RatModel_Cen_norm_val_le_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_ZH_RatModel_norm_val_le_one
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {M : RatModel o Ω} {U₀ : M.Z.Opens}
  {R' : Subalgebra o Ω} {hR : S.R ≤ R'} {n a : ℕ} {GG : Fin n → S.J → R'}
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution (hR' : R' ≤ M.ringOn U₀) {z : M.Z} {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ M.Z}
    {y₀ : S.R →+* PadicAlgCl p} (τ : S.Test p y₀) (hc : M.Cen U₀ z y) (hat : S.At M y y₀)
    (hgen : ∀ (y' : R' →+* PadicAlgCl p) (τ : S.Test p (y'.comp (Subalgebra.inclusion hR).toRingHom)),
      (∀ b : o, ‖y' (algebraMap o R' b)‖ ≤ 1) → ∀ w : S.J → PadicAlgCl p,
        w ∈ Submodule.span (OO p) (Set.range fun k j => y' (GG k j)) ↔ ∀ v ∈ τ.E, ‖w ⬝ᵥ v‖ ≤ τ.δ ^ a)
    {k : S.J → Fin n}
    (hk : M.Div (fun k : S.J → Fin n => Matrix.det (Matrix.of fun i j => (GG (k i) j : Ω))) k z)
    {t : PadicAlgCl p} (ht : ‖t‖ = τ.δ ^ a) {L : Matrix S.J S.J (PadicAlgCl p)} (hL : L.det ≠ 0)
    (hE : τ.E = Submodule.span (OO p) (Set.range L)) :
    ((Matrix.of fun i j => (GG (k i) j : Ω)).map (M.val (gPt p ≫ y))).det ≠ 0 ∧
      Submodule.span (OO p) (Set.range (t • ((Matrix.of fun i j => (GG (k i) j : Ω)).map (M.val (gPt p ≫ y)))⁻¹ᵀ :
        Matrix S.J S.J (PadicAlgCl p))) = τ.E := by
  have hξ := RatModel.range_eq_singleton (gPt p ≫ y) (IsLocalRing.closedPoint _)
  set ξ := (gPt p ≫ y) (IsLocalRing.closedPoint _)
  have hξU : ξ ∈ U₀ := hc.2 ⟨_, rfl⟩
  have hle : R' ≤ M.O ξ := hR'.trans (RatModel.ringOn_le_O hξU)
  let y' : R' →+* PadicAlgCl p := (RatModel.valHom _ ξ hξ).comp (Subalgebra.inclusion hle).toRingHom
  obtain rfl : y₀ = y'.comp (Subalgebra.inclusion hR).toRingHom := RingHom.ext fun x => hat x
  have h1 := hgen y' τ fun b => RatModel.norm_val_le_one hc.1 ((M.O z).algebraMap_mem b)
  have h2 : Submodule.span (OO p) (Set.range fun k j => y' (GG k j)) =
      Submodule.span (OO p) (Set.range ((Matrix.of fun i j => (GG (k i) j : Ω)).map (M.val (gPt p ≫ y)))) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨m, rfl⟩
      rw [← span_val_image (B := Matrix.of fun i j => (GG (k i) j : Ω)) hc.1 hξ fun i j => hle (GG (k i) j).2]
      refine Submodule.subset_span ⟨fun j => (GG m j : Ω), ?_, rfl⟩
      have e := span_eq_span_minor (M.O z) (fun m j => (GG m j : Ω)) k hk.1 hk.2 one_ne_zero one_ne_zero
        (by simp) (by simp)
      simp only [div_one, inv_one, one_smul] at e
      exact e.le (Submodule.subset_span ⟨m, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨k i, rfl⟩
  have ht0 : t ≠ 0 := norm_pos_iff.1 (ht ▸ pow_pos τ.δ_pos a)
  rw [h2, hE, ← ht] at h1
  rw [hE]
  exact dual_dual_OO ht0 hL h1
end GlobalTheory.ZH.MinorBundle
