-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.tateMap_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:12:30.441567+00:00
-- url     : https://prove2.me/submissions/847b48e6-4379-4112-920a-5906598a080a

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_9c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersPropertiesStatement
import Definitions.hex_76.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedLatticeTowerExistsStatement
import Definitions.hex_00.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupFromTowerStatement
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerCompatibilityStatement
import Definitions.hex_ea.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerDualStatement
import Definitions.hex_31.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerFreeStatement
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_67.hex_f7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisRest
import Definitions.hex_30.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedDivisibleGroupExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
theorem _root_.solution {G : PDivGroup p O} (lam : G ⟶ G.dual) (ε : (mu p O).Tate)
    (hε : Function.Bijective fun a : ℤ_[p] => (a • ε : (mu p O).Tate))
    (hp2 : Function.Bijective (pairing G O).flip)
    (Bp : G.Tate →ₗ[ℤ_[p]] G.Tate →ₗ[ℤ_[p]] ℤ_[p]) (hB : Function.Bijective Bp)
    (h : ∀ x y, pairing G O y (tateMap G G.dual O lam x) = Bp x y • ε) :
    Function.Bijective (tateMap G G.dual O lam) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine hB.1 ((LinearMap.ext fun y => ?_).trans (map_zero Bp).symm)
    refine hε.1 ?_
    change Bp x y • ε = (0 : ℤ_[p]) • ε
    rw [← h, hx, map_zero, zero_smul]
  · intro χ
    let u : ℤ_[p] ≃ₗ[ℤ_[p]] (mu p O).Tate :=
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ_[p] _ ε) hε
    obtain ⟨x, hx⟩ := hB.2 (u.symm.toLinearMap ∘ₗ (pairing G O).flip χ)
    refine ⟨x, hp2.1 (LinearMap.ext fun y => ?_)⟩
    change pairing G O y (tateMap G G.dual O lam x) = pairing G O y χ
    rw [h, hx]
    exact u.apply_symm_apply (pairing G O y χ)
end GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
