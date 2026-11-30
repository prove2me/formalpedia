-- Prove2me | solution 1 for GlobalTheory.DescendedPrincipal.exists_theta_mul_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:58:40.64681+00:00
-- url     : https://prove2.me/submissions/ef987f9b-8152-48e9-b1ab-020c5b35957d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_fb.hex_42.Thm_GlobalTheory_DescendedPrincipal_exists_gen_mul_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DescendedPrincipal
open CommutatorPairing
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.DescendedPrincipal
theorem _root_.solution {N N' : LB A.left} (hN : N.IsLB) (hN' : N'.IsLB) {k : ℤ} {T : Over S} (x : T ⟶ A)
    (θ' : ThetaGrp A N' k T) (η' : ThetaGrp A (LB.div N N') k T) (h : θ'.pt = x) (h' : η'.pt = x) :
    ∃ θ : ThetaGrp A N k T, θ.pt = x ∧ ∀ (Z : Over S) (τ : Z ⟶ T) (a : Z ⟶ A) (z : Z.left) (J J'), Good N z J →
      Good N' z J' → thetaVal θ τ a z J = thetaVal θ' τ a z J' * thetaVal η' τ a z (fun χ => (J χ, J' χ)) := by
  obtain ⟨x', u', hu'⟩ := θ'
  obtain ⟨x'', q, hq⟩ := η'
  obtain rfl : x' = x := h
  obtain rfl : x'' = x' := h'
  obtain ⟨u, hu, hv⟩ := exists_gen_mul_div (K := Fin 2) (φ := ![(snd T A).left, (translPt A x'').left])
    (ε := ![k, -k]) hN hN' u' hu' q hq
  exact ⟨⟨x'', u, hu⟩, rfl, fun Z τ a z J J' hJ hJ' => hv _ _ z J J' hJ hJ'⟩
end GlobalTheory.DescendedPrincipal
