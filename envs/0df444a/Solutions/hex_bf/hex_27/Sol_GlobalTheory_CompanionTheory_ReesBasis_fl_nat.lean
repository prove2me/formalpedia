-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesBasis.fl_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:49.048838+00:00
-- url     : https://prove2.me/submissions/e525dab0-bcaf-41fd-beb2-1bc6f61c05f3

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_CompanionTheory_ReesBasis_diag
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
theorem _root_.solution {φ₂ : T₂ ⟶ T₂} {φ₁ : T₁ ⟶ T₁} {c : ι → Λ}
    (hd : ∀ a m, (F.map φ₂).hom (e (Finsupp.single a m)) = e (Finsupp.single a (c a • (F.map φ₁).hom m)))
    (p : ι → Prop) (x : Φ.Pr T₂) :
    fl Φ e he p (Φ.prMap φ₂ x) = Φ.prMap φ₂ (fl Φ e he p x) := by
  funext r
  refine Subtype.ext (show e (Finsupp.filter p (e.symm ((F.map φ₂).hom (x r).1))) =
    (F.map φ₂).hom (e (Finsupp.filter p (e.symm (x r).1))) from ?_)
  apply e.symm.injective
  rw [e.symm_apply_apply]
  ext a
  rw [diag e hd, e.symm_apply_apply]
  by_cases ha : p a
  · rw [Finsupp.filter_apply_pos _ _ ha, Finsupp.filter_apply_pos _ _ ha, diag e hd]
  · rw [Finsupp.filter_apply_neg _ _ ha, Finsupp.filter_apply_neg _ _ ha]; simp
end GlobalTheory.CompanionTheory.ReesBasis
