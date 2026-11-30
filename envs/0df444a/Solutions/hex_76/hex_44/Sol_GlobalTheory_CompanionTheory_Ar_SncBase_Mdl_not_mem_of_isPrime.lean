-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.not_mem_of_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:14:14.500468+00:00
-- url     : https://prove2.me/submissions/46113937-da88-4961-af30-591c6ec674aa

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Theorems.hex_58.hex_1b.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_inv_mem_invAdj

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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
theorem _root_.solution {A : Subalgebra ℚ Ω} {g : Ω} (hg : g ∈ A) (h0 : g ≠ 0) {q : Ideal (invAdj A g)}
    (hq : q.IsPrime) : (⟨g, le_invAdj A g hg⟩ : invAdj A g) ∉ q := by
  intro h
  apply hq.ne_top
  rw [Ideal.eq_top_iff_one]
  have : (⟨g⁻¹, inv_mem_invAdj A g⟩ : invAdj A g) * ⟨g, le_invAdj A g hg⟩ = 1 :=
    Subtype.ext (by simp [h0])
  rw [← this]
  exact q.mul_mem_left _ h
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
