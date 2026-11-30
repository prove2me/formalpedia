-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfectSecondCohomology.eq_ker_and_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:00:41.824006+00:00
-- url     : https://prove2.me/submissions/736d01a7-67bb-44a3-8139-9d33f0f9a915

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_a7.hex_f6.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_lTensor_liftQ_injective
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_split_injective_of_forall_lTensor_residueField_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R : Type} [CommRing R] {A₁ A₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
namespace GlobalTheory.CompanionTheory.PerfectSecondCohomology
theorem _root_.solution [Module.Finite R A₁] [Module.Finite R A₂] [Module.Projective R A₂] (b : A₁ →ₗ[R] A₂)
    (S : Submodule R A₁) (hSb : S ≤ LinearMap.ker b)
    (h : ∀ (m : Ideal R) [m.IsMaximal] (x : m.ResidueField ⊗[R] A₁), b.lTensor m.ResidueField x = 0 →
      x ∈ LinearMap.range (S.subtype.lTensor m.ResidueField)) :
    S = LinearMap.ker b ∧ ∃ r : A₂ →ₗ[R] A₁ ⧸ S, r ∘ₗ S.liftQ b hSb = LinearMap.id := by
  obtain ⟨r, hr⟩ := GlobalTheory.split_injective_of_forall_lTensor_residueField_injective (S.liftQ b hSb)
    fun m _ ↦ lTensor_liftQ_injective _ b S hSb (h m)
  refine ⟨le_antisymm hSb fun x hx ↦ ?_, r, hr⟩
  have : Submodule.Quotient.mk (p := S) x = 0 := by
    have h1 := LinearMap.congr_fun hr (Submodule.Quotient.mk x)
    simp only [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.mem_ker.1 hx, map_zero,
      LinearMap.id_apply] at h1
    exact h1.symm
  exact (Submodule.Quotient.mk_eq_zero S).1 this
end GlobalTheory.CompanionTheory.PerfectSecondCohomology
