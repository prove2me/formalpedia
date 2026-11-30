-- Prove2me | solution 1 for LateralTheory.E.t_E6Cut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:35:08.188223+00:00
-- url     : https://prove2.me/submissions/2e2eceea-b92d-401b-be29-af1cf2d55992

import Definitions.hex_7d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterESix
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Theorems.hex_4d.hex_62.Thm_LateralTheory_E_t_E6Cut_exists_compl
import Theorems.hex_2b.hex_42.Thm_LateralTheory_E_t_E6Cut_map_varIdeal
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E6Cut
namespace LateralTheory.E.t_E6Cut
theorem _root_.solution (hLoc : LeafLoc) (hExc : LeafExcRing) (hRoof : LeafRoof) (hChart : LeafChart) (hAff : LeafAff) :
    LateralTheory.E.EtaleChapterESix := by
  intro a1 a2 a3 _ a5 a7 _ a9 a10 _ _ _ b3 _ _ _ _ _ _ c4 _ d1 _ _ _ _ _ _ q _ X Z S p ι _ d e _ _ hq U hU n i
  refine hLoc a1 a2 a9 _ (tw q i) (2 * d) U (fun x hx W hW => ?_) n
  have hmem : ∀ y : X, y ∈ U ↔ y ∉ Set.range ι := fun y => by
    change y ∈ (U : Set X) ↔ _
    rw [hU]; rfl
  obtain ⟨B, C, _, _, j, hj, φ, hφ, hxj, hjW, hz⟩ := hChart p ι d e x (by by_contra h; exact hx ((hmem x).2 h)) W hW
  refine ⟨_, j, hj, hxj, hjW, ?_⟩
  obtain ⟨D, W', _, _, ψ, α, β, hα, hβ, hc, qα, qβ⟩ := hRoof d φ hφ
  have hqB : IsUnit (q : B) := by
    simpa using hq.map ((j ≫ p).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom
  have hqD : IsUnit (q : D) := by simpa using hqB.map ψ
  obtain ⟨U', hU'⟩ := exists_compl ((varIdeal φ).map α)
  obtain ⟨U₀, hU₀⟩ := exists_compl (varIdeal (RingHom.id (MvPolynomial (Fin d) D)))
  have he : (varIdeal (RingHom.id (MvPolynomial (Fin d) D))).map β = (varIdeal φ).map α := by
    rw [map_varIdeal, map_varIdeal]
    simp only [hc, RingHom.id_apply]
  have h1 := (hExc a1 _ (tw q i) (2 * d) β _ hβ qβ U₀ U' hU₀ (he ▸ hU')).1
    (hAff a1 a3 a5 a7 a9 a10 b3 c4 d1 q i d D hqD U₀ hU₀)
  refine (hExc a1 _ (tw q i) (2 * d) α _ hα qα _ U' (fun y => ?_) hU').2 h1
  exact (hmem (j y)).trans (not_congr (hz y))
end LateralTheory.E.t_E6Cut
