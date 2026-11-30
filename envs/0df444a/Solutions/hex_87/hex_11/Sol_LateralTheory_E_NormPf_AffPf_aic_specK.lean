-- Prove2me | solution 1 for LateralTheory.E.NormPf.AffPf.aic_specK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:11:21.525314+00:00
-- url     : https://prove2.me/submissions/7ccf2f88-97b8-4bd7-a34d-8e191b523aed

import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
import Definitions.hex_91.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AicSubsingleton
import Theorems.hex_5b.hex_6e.Thm_LateralTheory_E_NormPf_AffPf_aic_field
import Theorems.hex_eb.hex_af.Thm_LateralTheory_E_NormPf_AffPf_aic_subsingleton
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_92.hex_1c.Thm_LateralTheory_E_NormPf_OpenPf_aic_of_equiv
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
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AffPf
namespace LateralTheory.E.NormPf.AffPf
theorem _root_.solution (K : Type) [Field K] [IsAlgClosed K] (V : (Spec (CommRingCat.of K)).Opens) :
    GlobalTheory.EtC.AIC Γ(Spec (CommRingCat.of K), V) := by
  by_cases hV : (V : Set (Spec (CommRingCat.of K))).Nonempty
  · have h : V = ⊤ := by
      obtain ⟨y, hy⟩ := hV
      ext x
      simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      have : x = y := Subsingleton.elim (α := PrimeSpectrum K) x y
      rwa [this]
    subst h
    exact OpenPf.aic_of_equiv (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv (aic_field K)
  · have h : V = ⊥ := by
      ext x
      simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hV ⟨x, hx⟩
    subst h
    exact aic_subsingleton _
end LateralTheory.E.NormPf.AffPf
