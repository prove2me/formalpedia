-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.con_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:40:29.772645+00:00
-- url     : https://prove2.me/submissions/0628013f-37f4-4545-8250-b1105f653c89

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Theorems.hex_59.hex_19.Thm_GlobalTheory_CompanionTheory_HopfC_piLeft_pure
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}
variable (F)
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution {I : Type} [Finite I] (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (M : Type)
    [AddCommGroup M] [Module R M] (Ξ : (∀ i, V i) →ₗ[R] R) (f : ∀ i, V i) (m : M) :
    con V M Ξ (fun i ↦ f i ⊗ₜ m) = Ξ f • m := by
  letI := Fintype.ofFinite I
  letI := Classical.decEq I
  have h : (TensorProduct.piLeft R M V).symm (fun i ↦ f i ⊗ₜ m) = f ⊗ₜ m := by
    rw [LinearEquiv.symm_apply_eq, piLeft_pure]
  simp only [con, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h]
  simp
end GlobalTheory.CompanionTheory.HopfC
