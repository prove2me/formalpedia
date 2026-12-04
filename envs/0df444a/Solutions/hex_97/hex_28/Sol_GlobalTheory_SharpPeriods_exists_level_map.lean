-- Prove2me | solution 1 for GlobalTheory.SharpPeriods.exists_level_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:54.889037+00:00
-- url     : https://prove2.me/submissions/eaa4e290-f555-44f6-bd7e-23d562dded50

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_19.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjointStatement
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransportThetaLevelUniformisationCoordinates
import Definitions.hex_df.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLatticeUniformisationOfPrimTheta
import Definitions.hex_a2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerIntegerMatrixPrimitiveAdjointStatement
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BijectiveTensorOmegaStd
import Definitions.hex_a3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_E8SharpClassPrimitiveIsoClosed
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivPiRangeOfMatrixUnits
import Definitions.hex_9e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAV
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannFormBijectiveOfWeilNondeg
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPeriodsEighthPowerEvenUnimodularBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SharpPeriods
namespace GlobalTheory.SharpPeriods
theorem _root_.solution {P P' I : Type} [Group P] [CommGroup P'] [Fintype I] {n k : ℕ} (u₀ : Fin n)
    (π : Fin n → (P →* P')) (hinj : ∀ x x', (∀ u, π u x = π u x') → x = x')
    (hsurj : ∀ y : Fin n → P', ∃ x, ∀ u, π u x = y u)
    (φ : (Fin n → (I → ℤ)) → P) (hφ : ∀ x y, φ (x + y) = φ x * φ y) (htor : ∀ p, p ^ k = 1 → ∃ x, φ x = p)
    (hψ : ∀ x u, π u (φ x) = π u₀ (φ (Pi.single u₀ (x u))))
    (lev : (I → ℤ) → P') (hadd : ∀ x y, lev (x + y) = lev x * lev y) (hlt : ∀ x, lev x ^ k = 1) :
    ∃ m : (I → ℤ) →+ (I → ℤ), ∀ (x : Fin n → (I → ℤ)) u, π u (φ fun v => m (x v)) = lev (x u) := by
  classical
  let ψ : (I → ℤ) →+ Additive P' := AddMonoidHom.mk' (fun y => Additive.ofMul (π u₀ (φ (Pi.single u₀ y))))
    fun x y => by rw [Pi.single_add, hφ, map_mul, ofMul_mul]
  let lv : (I → ℤ) →+ Additive P' := AddMonoidHom.mk' (fun y => Additive.ofMul (lev y))
    fun x y => by rw [hadd, ofMul_mul]
  have hex : ∀ y, ∃ z, ψ z = lv y := by
    intro y
    obtain ⟨p, hp⟩ := hsurj fun _ => lev y
    obtain ⟨z, rfl⟩ := htor p (hinj _ _ fun u => by rw [map_pow, hp, hlt, map_one])
    refine ⟨z u₀, ?_⟩
    change Additive.ofMul _ = Additive.ofMul _
    rw [← hψ, hp]
  choose z hz using hex
  let m : (I → ℤ) →ₗ[ℤ] (I → ℤ) := (Pi.basisFun ℤ I).constr ℤ fun s => z (Pi.basisFun ℤ I s)
  have hm : ψ.toIntLinearMap ∘ₗ m = lv.toIntLinearMap := (Pi.basisFun ℤ I).ext fun s => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]
    exact hz _
  refine ⟨m.toAddMonoidHom, fun x u => ?_⟩
  rw [hψ]
  exact Additive.ofMul.injective (LinearMap.congr_fun hm (x u))
end GlobalTheory.SharpPeriods
