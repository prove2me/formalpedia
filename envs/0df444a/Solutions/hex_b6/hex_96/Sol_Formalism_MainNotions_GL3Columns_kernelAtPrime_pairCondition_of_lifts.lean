-- Prove2me | solution 1 for Formalism.MainNotions.GL3Columns.kernelAtPrime_pairCondition_of_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:32.785691+00:00
-- url     : https://prove2.me/submissions/9234f559-390c-48c8-8909-b7801812f78c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_34.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_KerTiesI
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Theorems.hex_b6.hex_a1.Thm_Formalism_MainNotions_GL3Columns_AdLift_kjSum_of
import Theorems.hex_d4.hex_4f.Thm_Formalism_MainNotions_GL3Columns_kjForm_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.StandardLatticesGL3
open Formalism.MainNotions.G
namespace Formalism.MainNotions.GL3Columns
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} {Q : DtAd D} {Gt : GatTies D} {c : LatCmp D} {Tw : TwForms D}
    {u : D.what₂.Word} {w : D.what₂.places.Pl} [Fact (D.what₂.places.resChar w).Prime]
    {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} {Ch : Chain Lv}
    (Kp : LocalToGlobal₂ D Gt c Tw u w h Ch) {O : LiftObj D (D.chTw u (D.what₂.muAt w))} (A : ∀ j, AdLift D cc δ e Q O j)
    (hA : ∀ j < D.R.m, (A j).kjPair) : kjAtP Kp A := by
  intro j hj c0 hc0 hd ht x y hxy
  refine ⟨(Kp.cmp_K j hj x y hxy).symm, fun Qc hQ a' L' y' => ?_⟩
  exact kjForm_of Tw (A j) ((A j).kjSum_of (hA j hj)) c0 hc0 hd ht x y hxy Qc hQ _ y'
end Formalism.MainNotions.GL3Columns
