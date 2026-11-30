-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.unitAt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:33.534423+00:00
-- url     : https://prove2.me/submissions/bedfe3e6-c807-4995-96a2-375da3ed1634

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Theorems.hex_4d.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_unitAt_one
import Theorems.hex_61.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_unitAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
theorem _root_.solution {p : Cpt ξ} {a : Ω} (ha : unitAt ξ p a) (k : ℕ) : unitAt ξ p (a ^ k) := by
  induction k with
  | zero => simpa using unitAt_one ξ p
  | succ k ih => rw [pow_succ]; exact unitAt_mul ih ha
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
