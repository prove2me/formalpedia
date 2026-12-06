-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_norm_lamB__2d85b9e6e796
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:27:03.846899+00:00
-- url     : https://prove2.me/submissions/2fffb64d-ba3e-43fc-b090-53e5d9219b35

import Definitions.hex_0e.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProdOfFnMap
import Definitions.hex_13.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalBuiltPlaces
import Theorems.hex_8c.hex_bb.Thm_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_norm_lamB
import Theorems.hex_38.hex_ad.Thm_P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_g_cast__95c116f4a634
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution (S : C.HidaSetting E Wp Wq) (hg : 0 < S.G.g) (b s : ℕ) :
    ‖lamB S b s‖ = (2 * Real.pi / S.G.g) ^ (-(S6.nuBlock S.G.r b s)) := by
  have hg' : (0 : ℝ) < (S.g : ℝ) := by rw [g_cast']; exact hg
  rw [norm_lamB S hg' b s, g_cast', zpow_neg, ← inv_zpow, inv_div]
