-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.Char0.unitAt_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:12:29.508237+00:00
-- url     : https://prove2.me/submissions/61fe3a7d-6251-4710-bcde-3d3bc65d9118

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Theorems.hex_4d.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_unitAt_one
import Theorems.hex_61.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_unitAt_mul
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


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
variable [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
namespace Char0
theorem _root_.solution {p : Cpt ξ} (hp : Char0 ξ p) {m : ℕ} (hm : m ≠ 0) : unitAt ξ p (m : Ω) := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => simpa using unitAt_one ξ p
  | prime r hr =>
    have := hp r hr
    simpa [InFibre] using this
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact unitAt_mul (ha (left_ne_zero_of_mul hm)) (hb (right_ne_zero_of_mul hm))
end Char0
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
