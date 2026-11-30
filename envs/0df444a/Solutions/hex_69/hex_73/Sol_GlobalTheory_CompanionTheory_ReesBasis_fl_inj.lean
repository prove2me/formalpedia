-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesBasis.fl_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:45.520362+00:00
-- url     : https://prove2.me/submissions/a0374e6b-4de0-4f7b-b25c-7e51b33af764

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_CompanionTheory_ReesBasis_diag
import Theorems.hex_30.hex_99.Thm_GlobalTheory_CompanionTheory_ReesBasis_fl_fix
import Theorems.hex_a9.hex_dd.Thm_CrystallineSemistableComparison_B_Flt_X_smul_succ
import Theorems.hex_5a.hex_6e.Thm_CrystallineSemistableComparison_B_Flt_X_smul_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {φ₂ : T₂ ⟶ T₂} {φ₁ : T₁ ⟶ T₁} {c : ι → Λ} {p : ι → Prop}
    (hd : ∀ a m, (F.map φ₂).hom (e (Finsupp.single a m)) = e (Finsupp.single a (c a • (F.map φ₁).hom m)))
    (hi : ∀ a, p a → ∀ x, c a • (F.map φ₁).hom x = x → Φ.μ • x = 0)
    (x : Φ.Pr T₂) (hx : fl Φ e he p x = x) (hg : Φ.prMap φ₂ x = x) : (X : ℤ[X]) • x = 0 := by
  funext r
  cases r with
  | zero => rw [Flt.X_smul_zero]; rfl
  | succ n =>
    refine Subtype.ext ?_
    rw [Flt.X_smul_succ]
    refine (show Φ.μ • (x n).1 = 0 from ?_)
    apply e.symm.injective
    ext a
    rw [map_smul, Finsupp.smul_apply, map_zero, Finsupp.zero_apply]
    by_cases ha : p a
    · refine hi a ha _ ?_
      rw [← diag e hd]
      exact congrArg (fun w => e.symm w a) (congrArg (fun y : Φ.Pr T₂ => (y n).1) hg)
    · rw [fl_fix Φ e he hx n a ha, smul_zero]
end GlobalTheory.CompanionTheory.ReesBasis
