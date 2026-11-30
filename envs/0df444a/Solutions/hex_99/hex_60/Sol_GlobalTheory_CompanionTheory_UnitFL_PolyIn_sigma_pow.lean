-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.PolyIn.sigma_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:04.940261+00:00
-- url     : https://prove2.me/submissions/8f71f9bd-25f7-4ae1-ac70-45bc2e78c648

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_CompanionTheory_UnitFL_PolyIn_sigma
import Theorems.hex_e8.hex_5d.Thm_P2M_PositivityTheory_Rg_Tf_Loc_pow_succ_apply__4aa5921c9ecc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
namespace PolyIn
theorem _root_.solution {n : ℕ} (σ : E ≃ₐ[k] E) {Γ : Matrix (Fin n) (Fin n) E} (hΓ : Γ.map σ = Γ)
    {a : GL (Fin n) E} (ha : PolyIn Γ a) (i : ℕ) : PolyIn Γ (((sigmaGL σ) ^ i) a) := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [pow_succ_apply']
    exact ih.sigma σ hΓ
end PolyIn
end GlobalTheory.CompanionTheory.UnitFL
