-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bg_IM_of_Ulow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:03.786405+00:00
-- url     : https://prove2.me/submissions/8c40eff0-a1a3-44e7-a02b-b9edf9bcf32b

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_f0.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_vGe_iff
import Theorems.hex_c2.hex_61.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_vGe_mono
import Theorems.hex_94.hex_f8.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_vGe_smul
import Theorems.hex_b9.hex_af.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_yProd_smul
import Theorems.hex_48.hex_f6.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_VV_sub
import Theorems.hex_7f.hex_e0.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_gain_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_69.hex_29.Thm_Formalism_MainNotions_G_LatticeSystems_kp_p_ne_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (Y : LatInst D) (K : Consts) (low : D.what₂.Word → D.what₂.places.Pl → ℝ)
    (hU : AuxBlock8.UnitBoundLowTerm D L X Y K low) :
    ∀ hT : GatTies D, LatTied hT X Y → ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
      (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
      let p := D.what₂.places.resChar w
      ∀ F ∈ CornerGLContinuity.IMP X Y K u w hg,
        Y.vKge u w hg F ((∑ j ∈ SizeData₂.lifts D, gainP X K (aL L) (bL L) p j) + low u w) := by
  classical
  intro hT hTied u w hg p
  let G := D.gat u w hg
  have hsub := bg_VV_sub X K (aL L) (bL L) p

  have hne : (reps X p).Nonempty := by
    unfold reps
    exact (Finset.univ_nonempty (α := HH D)).image _
  obtain ⟨t1, _⟩ := hne
  have hfr : IsFractionRing G.O G.Kf := (G.P.setting (Y.vOf u w hg t1)).frac_O
  have hp0 : (p : G.O) ≠ 0 := by
    intro h0
    exact LatticeSystems.kp_p_ne_zero G (Y.vOf u w hg t1) (by rw [h0, map_zero])
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible G.O
  have kz : (Y.Ch u w hg).chainK D.R.m (0 : G.Fn) = 0 := map_zero ((Y.Ch u w hg).chainK D.R.m)
  have ka : ∀ A B : G.Fn, (Y.Ch u w hg).chainK D.R.m (A + B) =
      (Y.Ch u w hg).chainK D.R.m A + (Y.Ch u w hg).chainK D.R.m B :=
    fun A B => map_add ((Y.Ch u w hg).chainK D.R.m) A B
  have ks : ∀ (c : G.O) (A : G.Fn), (Y.Ch u w hg).chainK D.R.m (c • A) = c • (Y.Ch u w hg).chainK D.R.m A :=
    fun c A => LinearMap.map_smul_of_tower ((Y.Ch u w hg).chainK D.R.m) c A
  intro F hF1
  unfold CornerGLContinuity.IMP at hF1
  unfold LatInst.vKge
  rw [bg_vGe_iff G hϖ]
  induction hF1 using Submodule.span_induction with
  | mem F' h' =>
    obtain ⟨VV', hV', F0, hF0, rfl⟩ := h'
    rw [← bg_vGe_iff G hϖ, bg_yProd_smul, ks]
    have h1 := hU hT hTied u w hg _ VV' hsub hV' F0 hF0
    have h2 := bg_vGe_smul G hp0 _ _ _ (∑ t0 ∈ VV X K (aL L) (bL L) p \ VV', ⌈Sv X K (aL L) (bL L) p t0⌉.toNat) h1
    refine bg_vGe_mono G _ _ ?_ h2
    have := bg_gain_le X K (aL L) (bL L) p VV' hV'
    linarith
  | zero => rw [kz]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [ka]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [ks]; exact Submodule.smul_mem _ c ha
end Formalism.MainNotions.G.TopChoiceBounds
