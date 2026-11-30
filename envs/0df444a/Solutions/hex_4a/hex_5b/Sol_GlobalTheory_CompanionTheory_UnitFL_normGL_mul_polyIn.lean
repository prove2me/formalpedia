-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.normGL_mul_polyIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:41:26.609281+00:00
-- url     : https://prove2.me/submissions/9c1f97be-f5d3-47e5-b877-517f2a5eb69e

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_e9.hex_45.Thm_P2M_GlobalTheory_CompanionTheory_UnitFL_twNorm_mul__cbc69770f0f6
import Theorems.hex_1c.hex_b8.Thm_GlobalTheory_CompanionTheory_UnitFL_PolyIn_comm
import Theorems.hex_99.hex_60.Thm_GlobalTheory_CompanionTheory_UnitFL_PolyIn_sigma_pow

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
theorem _root_.solution {n : ℕ} (σ : E ≃ₐ[k] E) {Γ : Matrix (Fin n) (Fin n) E} (hΓ : Γ.map σ = Γ)
    {a b : GL (Fin n) E} (ha : PolyIn Γ a) (hb : PolyIn Γ b) :
    normGL σ (a * b) = normGL σ a * normGL σ b :=
  twNorm_mul' _ a b (fun i j => (ha.sigma_pow σ hΓ i).comm (hb.sigma_pow σ hΓ j)) _
end GlobalTheory.CompanionTheory.UnitFL
