-- Prove2me | solution 1 for GlobalTheory.T.hodgeCpt_isVectorBundle_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:15.822349+00:00
-- url     : https://prove2.me/submissions/2b403a95-6ab0-4cf0-8b62-e07106803e62

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptIsVectorBundleRank
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e9.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptIsVectorBundleRankStatement
import Theorems.hex_0e.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_LL_isVB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (𝔐 : HodgeCpt Y S x₀), ∀ s, (LL 𝔐 s).IsVB (rk (CMType H) D.p D.q s) (VV 𝔐 s) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FMX.LL_isVB | exact GlobalTheory.CompanionTheory.Ar.PB.FMX.LL_isVB | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FMX.LL_isVB <;> assumption)
end _root_.GlobalTheory.T
