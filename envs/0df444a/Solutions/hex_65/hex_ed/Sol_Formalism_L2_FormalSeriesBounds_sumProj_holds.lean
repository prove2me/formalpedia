-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.sumProj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:29.208655+00:00
-- url     : https://prove2.me/submissions/24e2df6d-3c19-460d-aade-136951d8774b

import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Definitions.hex_dc.hex_7c.Def_Formalism_LocalToGlobal_CharacterGerms_ValueEquationOfProjectors
import Theorems.hex_f8.hex_16.Thm_Formalism_L2_FormalSeriesBounds_VP_exAt_list
import Theorems.hex_d0.hex_bc.Thm_Formalism_L2_FormalSeriesBounds_VP_sumL_subst
import Theorems.hex_47.hex_76.Thm_Formalism_L2_FormalSeriesBounds_cc_zePart
import Theorems.hex_20.hex_56.Thm_Formalism_L2_FormalSeriesBounds_toAllS_expPt
import Theorems.hex_c3.hex_42.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pull1Pt
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) : SumProjSt Y p := by
  intro _ π hπ i
  have hgood : ∀ a ∈ projList π, VP.GoodPt V a := by
    intro a ha
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨hπ.cc s.1 s.2, hπ.int s.1 s.2⟩
  have hA := VP.cc_pull1Pt Y p
  have h1 : pull1 Y p (VP.sumL Y (projList π) i) =
      VP.sumL Y (((Finset.univ : Finset (Orb × Fin 2)).toList.map (zePart Y p)).map (VP.exAt Y)) i := by
    unfold pull1
    rw [VP.sumL_subst Y hA _ hgood]
    unfold projList
    rw [List.map_map, List.map_map]
    congr 2
    funext s j
    exact (hπ.pull s.1 s.2 j).trans (toAllS_expPt Y p s.1 s.2 j)
  rw [h1, ← VP.exAt_list Y _ (by
    intro a ha
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    exact cc_zePart Y p s)]
  unfold pull1
  rw [show MvPowerSeries.subst (fun q : Fin 1 × Fin dd => expAll Y p q.2) (pt C dd (0 : Fin 1) i) = expAll Y p i from
    VP.subst_X hA _]
  unfold expAll VP.exAt
  congr 1
  funext m
  rw [List.map_map, Finset.sum_map_toList, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_sigma]
  rfl
end Formalism.L2.FormalSeriesBounds
