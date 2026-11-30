-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesBasis.fl_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:42.823726+00:00
-- url     : https://prove2.me/submissions/5140930d-0e58-4cfd-a83c-d41096331ce8

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Theorems.hex_fb.hex_b0.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_coe
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesBasis
open scoped Classical
variable {Λ : Type} [CommRing Λ] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} Λ} (Φ : Flt F)
  {T₁ T₂ : C} {ι : Type} (e : (ι →₀ F.obj T₁) ≃ₗ[Λ] F.obj T₂)
  (he : ∀ r z, e z ∈ (Φ.S r).S T₂ ↔ ∀ a, z a ∈ (Φ.S r).S T₁)
namespace GlobalTheory.CompanionTheory.ReesBasis
theorem _root_.solution {d : ℕ} {a₀ : ι} {t : T₁ ⟶ T₂} (ht : ∀ m, e (Finsupp.single a₀ m) = (F.map t).hom m)
    (K : ι → Option (Fin d)) (hK : ∀ a, K a = none → a = a₀) (hK₀ : K a₀ = none) (x : Φ.Pr T₂) :
    Φ.prMap t (co Φ e he a₀ x) + ∑ k, fl Φ e he (fun a => K a = some k) x = x := by
  funext r
  refine Subtype.ext ?_
  have h1 : ((∑ k, fl Φ e he (fun a => K a = some k) x) r).1 =
      ∑ k, (fl Φ e he (fun a => K a = some k) x r).1 :=
    map_sum (ev Φ T₂ r) (fun k => fl Φ e he (fun a => K a = some k) x) Finset.univ
  simp only [fl_coe] at h1
  refine (show ((Φ.prMap t (co Φ e he a₀ x)) r).1 + ((∑ k, fl Φ e he (fun a => K a = some k) x) r).1 = (x r).1 from ?_)
  rw [h1, show ((Φ.prMap t (co Φ e he a₀ x)) r).1 = (F.map t).hom (e.symm (x r).1 a₀) from rfl, ← ht, ← map_sum, ← map_add]
  apply e.symm.injective
  rw [e.symm_apply_apply]
  ext a
  rw [Finsupp.add_apply, Finsupp.finset_sum_apply]
  cases hKa : K a with
  | none =>
    obtain rfl := hK a hKa
    simp [Finsupp.filter_apply, hKa]
  | some k₀ =>
    have hne : a₀ ≠ a := by rintro rfl; simp [hK₀] at hKa
    simp [Finsupp.filter_apply, hKa, Finsupp.single_apply, hne]
end GlobalTheory.CompanionTheory.ReesBasis
