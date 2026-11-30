-- Prove2me | solution 1 for GlobalTheory.K4.TopUnits.finite_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:28:16.33441+00:00
-- url     : https://prove2.me/submissions/4f1e9560-332f-4cbc-8715-3135ef92cec1

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_3d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZeroStatement
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvariantPrincipalCongruenceStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTowerStatement
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Polynomial
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TopUnits
open GlobalTheory.KZ GlobalTheory.Sieg
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.K4.TopUnits
theorem _root_.solution (X : Tower Ω ε) {M : ℕ} (hM : M ≠ 0) {f : X.K} (hf : f ∈ topL X M) :
    (Set.range fun γ : SL(2, ℤ) => X.sl (ofSL γ) f).Finite := by
  haveI : NeZero M := ⟨hM⟩
  haveI : (CongruenceSubgroup.Gamma M).FiniteIndex := by
    show (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M))).ker.FiniteIndex
    exact Subgroup.finiteIndex_ker _
  refine (Set.finite_range fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma M => X.sl (ofSL q.out⁻¹) f).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma M) γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  show X.sl (ofSL _) f = X.sl (ofSL γ) f
  rw [hδ, mul_inv_rev, inv_inv, map_mul, X.sl_mul, (mem_lev_iff X _ f).1 hf _ (inv_mem δ.2)]
end GlobalTheory.K4.TopUnits
