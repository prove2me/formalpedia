-- Prove2me | solution 1 for GlobalTheory.SplitGenus.exists_scaled_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:48:17.689483+00:00
-- url     : https://prove2.me/submissions/18e91458-fe89-431d-b32b-2eb446497adf

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignatureStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignatureStatement
import Definitions.hex_17.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryConjSplitLatticeOfLocalStatement
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicOfIndefinite
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitary
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrSelfDual
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_43.hex_e5.Thm_GlobalTheory_NatSmulIntegral_exists_nat_smul_mem
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_SelfDualIsom_exists_nat_smul_mem
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitGenus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : Host E}
namespace GlobalTheory.SplitGenus
theorem _root_.solution {M M₀ : Type} [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
    [AddCommGroup M₀] [Module (𝓞 E) M₀] (φ : M →ₗ[𝓞 E] (Fin r → E)) (φ₀ : M₀ →ₗ[𝓞 E] (Fin r → E))
    (hinj : Function.Injective φ₀) (hspan : Submodule.span E (Set.range φ₀) = ⊤) :
    ∃ (N : ℕ) (g : M →ₗ[𝓞 E] M₀), 0 < N ∧ ∀ x, φ₀ (g x) = (N : E) • φ x := by
  obtain ⟨N, hN, hmem⟩ := GlobalTheory.SelfDualIsom.exists_nat_smul_mem φ φ₀ hspan
  refine ⟨N, (LinearEquiv.ofInjective φ₀ hinj).symm.toLinearMap ∘ₗ ((N : 𝓞 E) • φ).codRestrict _ hmem, hN,
    fun x => ?_⟩
  have h1 := LinearEquiv.ofInjective_symm_apply φ₀ (h := hinj) (((N : 𝓞 E) • φ).codRestrict _ hmem x)
  refine h1.trans ?_
  show (N : 𝓞 E) • φ x = _
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
end GlobalTheory.SplitGenus
