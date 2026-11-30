-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.base_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:43:27.284136+00:00
-- url     : https://prove2.me/submissions/389c18c5-cb8e-4f14-92e7-7ce4c15d74aa

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
import Theorems.hex_25.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_base_of_restrict
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b7.hex_39.Thm_GlobalTheory_T_lattice_base_change_larger_ring_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {O O' Ω Ω' : Type} [CommRing O] [CommRing O'] [Field Ω] [Field Ω'] [Algebra O O'] [Algebra O Ω]
  [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω']
  {F : Type} [Field F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
theorem _root_.solution (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra O Ω) (R' : Subalgebra O' Ω')
    (hR : ∀ a ∈ R, algebraMap Ω Ω' a ∈ R') {p : ℕ} (hp2 : 2 ≤ p) (hpΩ : (p : Ω) ≠ 0) (w : O) {u : O}
    (hu : IsUnit u) (hwu : w ^ (p - 1) = u * (p : O)) (hb : D.Base R p (algebraMap O Ω w)) :
    (D.bc (R'.restrictScalars O)).Base R' p (algebraMap O' Ω' (algebraMap O O' w)) := by
  classical
  have hchar : CharData R p (algebraMap O Ω w)
      (fun (_ : Sg) (a : F) => if a = 0 then (0 : Ω) else 1) := by
    refine ⟨hpΩ, Subalgebra.algebraMap_mem _ w, ?_, zero_ne_one, fun τ => ⟨by simp, by simp, fun a => ?_⟩⟩
    · obtain ⟨v, rfl⟩ := hu
      refine ⟨algebraMap O Ω ((↑v⁻¹ : O) * w ^ (p - 2)), Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [← map_natCast (algebraMap O Ω), ← map_mul]
      congr 1
      have h1 : w ^ (p - 2) * w = w ^ (p - 1) := by
        rw [← pow_succ]; congr 1; omega
      rw [mul_assoc, h1, hwu, ← mul_assoc, Units.inv_mul, one_mul]
    · show (if a = 0 then (0 : Ω) else 1) ∈ R
      split_ifs
      · exact zero_mem _
      · exact one_mem _
  have hb' := (GlobalTheory.T.lattice_base_change_larger_ring_holds D R p (algebraMap O Ω w) _ hchar hb Ω' (R'.restrictScalars O) hR).2
  have hw : algebraMap Ω Ω' (algebraMap O Ω w) = algebraMap O' Ω' (algebraMap O O' w) := by
    rw [← IsScalarTower.algebraMap_apply O Ω Ω', ← IsScalarTower.algebraMap_apply O O' Ω']
  rw [hw] at hb'
  exact base_of_restrict _ _ _ _ hb'
end GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
