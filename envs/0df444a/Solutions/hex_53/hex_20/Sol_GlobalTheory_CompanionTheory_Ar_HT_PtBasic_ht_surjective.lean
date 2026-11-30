-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.PtBasic.ht_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:41.130131+00:00
-- url     : https://prove2.me/submissions/d4bf93fa-ca1e-46b6-84b8-026395db8577

import Mathlib
import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT
open Module NumberField
open GlobalTheory.CompanionTheory.Ar.HT.PtBasic
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)
namespace GlobalTheory.CompanionTheory.Ar.HT.PtBasic
theorem _root_.solution : Function.Surjective P.ht := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← P.om_lat.span_eq_top, Submodule.span_le]
  intro y hy
  obtain ⟨x, -, hx⟩ := P.κ_mem y hy
  show y ∈ LinearMap.range P.ht
  rw [LinearMap.mem_range]
  refine ⟨(algebraMap O C κ)⁻¹ • x, ?_⟩
  rw [map_smul, hx, ← algebraMap_smul C κ y, smul_smul, inv_mul_cancel₀ P.κ_ne, one_smul]
end GlobalTheory.CompanionTheory.Ar.HT.PtBasic
