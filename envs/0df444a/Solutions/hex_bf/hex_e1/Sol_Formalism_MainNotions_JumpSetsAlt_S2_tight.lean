-- Prove2me | solution 1 for Formalism.MainNotions.JumpSetsAlt.S2.tight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:35:02.305697+00:00
-- url     : https://prove2.me/submissions/b65bf433-1b9f-4ccf-a1f2-89bfb1868f5f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Theorems.hex_d0.hex_57.Thm_Formalism_MainNotions_JumpSetsAlt_Uv_antitone
import Theorems.hex_9a.hex_87.Thm_Formalism_MainNotions_JumpSetsAlt_HasShape_tight
import Theorems.hex_60.hex_c6.Thm_Formalism_MainNotions_JumpSetsAlt_kCl_pos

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
theorem _root_.solution {L : SizeData₂ D} {A0 : ℝ} {h : ℕ} {eta S h0 lStar : ℝ}
    {lam : D.what₂.Tau → DomWeight D.R.nV} {sh : D.what₂.Tau → ShapeData}
    (H : S2 D L A0 h eta S h0 lStar lam sh) :
    S2 D L A0 h eta S h0 lStar lam (fun τ => tightSh (kCl D) (Uv (lam τ)) (sh τ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := H
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun τ => (HasShape.tight (Uv_antitone (lam τ)) (kCl_pos D) (h11 τ)).1, fun τ hτ => ?_,
    h13, h14, h15, h16, h17, h18, h19⟩
  obtain ⟨_, hm, hp⟩ := HasShape.tight (Uv_antitone (lam τ)) (kCl_pos D) (h11 τ)
  obtain ⟨a, b, c⟩ := h12 τ hτ
  refine ⟨?_, b, c⟩
  have e : ((tightSh (kCl D) (Uv (lam τ)) (sh τ)).xp - (tightSh (kCl D) (Uv (lam τ)) (sh τ)).xm : ℤ) ≤
      (sh τ).xp - (sh τ).xm := by linarith
  have e' : (((tightSh (kCl D) (Uv (lam τ)) (sh τ)).xp - (tightSh (kCl D) (Uv (lam τ)) (sh τ)).xm : ℤ) : ℝ) ≤
      (((sh τ).xp - (sh τ).xm : ℤ) : ℝ) := by exact_mod_cast e
  exact e'.trans a
end S2
end Formalism.MainNotions.JumpSetsAlt
