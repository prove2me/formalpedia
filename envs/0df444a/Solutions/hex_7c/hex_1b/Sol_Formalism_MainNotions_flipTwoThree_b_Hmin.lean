-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_Hmin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:14:41.550057+00:00
-- url     : https://prove2.me/submissions/3ca506b2-0b84-4ff2-bc77-e66408dffe16

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_ad.hex_fb.Thm_Formalism_MainNotions_flipTwoThree_b_host_v_pos
import Theorems.hex_00.hex_8a.Thm_Formalism_MainNotions_flipTwoThree_b_one_le_f
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_da.hex_c6.Thm_Formalism_LogVandermondeBounds_flipTwoThree_amgm_period_lattice_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) (hD : DiffNorm D) (i : ℕ) (s : D.what₂.LL →+* ℂ) (T : Torus D i s)
    (y : Gx D i → ℂ) (hy : y ∈ T.La) (h0 : y ≠ 0) : (D.R.f : ℝ) / D.host.v ≤ Hq D i s y := by
  obtain ⟨β, hβ, htr, hH⟩ := T.Hmin y hy h0
  rw [hH]
  let e : D.what₂.Tau ≃ Fin D.R.f := Fintype.equivFinOfCardEq D.what₂.card_Tau
  have h1 := Formalism.LogVandermondeBounds.flipTwoThree.amgm_period_lattice_bound D.R.f D.host.v (fun k => ‖D.host.emb (plc D (e.symm k)) β‖)
    (b_one_le_f D) (b_host_v_pos D)
    (fun k => norm_pos_iff.2 ((map_ne_zero _).2 hβ))
    (by
      rw [Equiv.prod_comp e.symm (fun τ => ‖D.host.emb (plc D τ) β‖)]
      exact hD β hβ htr)
  rwa [Equiv.sum_comp e.symm (fun τ => ‖D.host.emb (plc D τ) β‖)] at h1
end Formalism.MainNotions.flipTwoThree
