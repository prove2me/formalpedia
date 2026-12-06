-- Prove2me | solution 2 for P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_norm_lamB__2d85b9e6e796
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:49.161008+00:00
-- url     : https://prove2.me/submissions/42fb81bb-18c1-4b81-9de2-233c4980855d

import Definitions.hex_0e.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProdOfFnMap
import Definitions.hex_13.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalBuiltPlaces
import Theorems.hex_38.hex_ad.Thm_P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_g_cast__95c116f4a634
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_8c.hex_bb.Thm_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_norm_lamB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LiftDegreeLemmas
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField Formalism.FourierDecayAlt.P.PBL
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.LiftDegreeLemmas
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hg : 0 < S.G.g) (b s : ℕ) :
    ‖lamB S b s‖ = (2 * Real.pi / S.G.g) ^ (-(S6.nuBlock S.G.r b s)) := by
  have hg' : (0 : ℝ) < (S.g : ℝ) := by rw [g_cast']; exact hg
  rw [norm_lamB S hg' b s, g_cast', zpow_neg, ← inv_zpow, inv_div]
end Formalism.FourierDecayAlt.P.LiftDegreeLemmas
