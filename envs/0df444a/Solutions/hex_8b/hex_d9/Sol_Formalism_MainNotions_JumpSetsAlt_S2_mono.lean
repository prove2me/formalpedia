-- Prove2me | solution 1 for Formalism.MainNotions.JumpSetsAlt.S2.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:21:09.472166+00:00
-- url     : https://prove2.me/submissions/a6dda8b6-9e18-4ccc-b8a1-6e8d6d618f9e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain
attribute [instance] Prov.instO Prov.domO Prov.dvrO Prov.czO Prov.algZ Prov.topO Prov.instGf Prov.instHk Prov.algHk
  Prov.modHk Prov.towHk
variable {D : D7}
namespace Formalism.MainNotions.JumpSetsAlt
namespace S2
theorem _root_.solution {L : SizeData₂ D} {A0 A0' : ℝ} (hA : A0 ≤ A0') {h : ℕ} {eta S h0 lStar : ℝ}
    {lam : D.what₂.Tau → DomWeight D.R.nV} {sh : D.what₂.Tau → ShapeData}
    (H : S2 D L A0 h eta S h0 lStar lam sh) : S2 D L A0' h eta S h0 lStar lam sh := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := H
  have hx0 : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have hx : L.sc.x ^ A0 ≤ L.sc.x ^ A0' := Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le hA
  refine ⟨h1, h2, h3, h4, h5, h6, h7.trans hx, h8.trans hx, h9.trans hx, h10, h11, h12,
    fun τ hτ => ?_, h14, h15, h16, h17, h18, h19⟩
  obtain ⟨lo, hlo⟩ := h13 τ hτ
  refine ⟨lo, fun i => ⟨(hlo i).1, ?_⟩⟩
  have hp : 0 < L.sc.x ^ A0 := Real.rpow_pos_of_pos hx0 _
  have hb : 0 ≤ L.sc.b' := by
    by_contra hn
    push_neg at hn
    have := mul_neg_of_neg_of_pos hn hp
    linarith [(hlo i).1, (hlo i).2]
  have := mul_le_mul_of_nonneg_left hx hb
  linarith [(hlo i).2]
end S2
end Formalism.MainNotions.JumpSetsAlt
