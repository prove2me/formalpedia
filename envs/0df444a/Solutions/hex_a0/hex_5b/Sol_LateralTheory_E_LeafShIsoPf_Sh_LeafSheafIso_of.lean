-- Prove2me | solution 1 for LateralTheory.E.LeafShIsoPf.Sh.LeafSheafIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:13.854211+00:00
-- url     : https://prove2.me/submissions/48665464-4b26-4e7f-84b6-1320c52e7908

import Definitions.hex_48.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism
import Definitions.hex_53.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafSheafIsoOf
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
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafShIsoPf LateralTheory.E.LeafShIsoPf.Sh
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf
namespace LateralTheory.E.LeafShIsoPf.Sh
theorem _root_.solution (hR : LeafSecRep) : LeafSheafIso := by
  intro B q F G g hinj hsurj
  obtain ⟨e, hg, hres, hsub⟩ := hR B q
  have h0 : ∀ (F : SShv B q) U, e F U 0 = 0 := fun F U => by simpa using hsub F U 0 0
  have : EssentiallySmall.{1} B.Etale := inferInstance
  have hSC : (EtTop B).HasSheafCompose (forget (ModuleCat.{1} (ULift.{1} (ZMod q)))) :=
    hasSheafComposeEssentiallySmallSite (J := EtTop B) (A := ModuleCat.{1} (ULift.{1} (ZMod q))) (F := forget _)
  refine (Sheaf.isLocallyBijective_iff_isIso g).1 ⟨⟨fun {X} x y hxy => ?_⟩, ⟨fun {U} s => ?_⟩⟩
  · let t := (e F X.unop).symm x - (e F X.unop).symm y
    have ht : t ≫ g = 0 := by
      apply (e G X.unop).injective
      rw [hg, hsub, h0, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simpa [sub_eq_zero] using hxy
    obtain ⟨S, hS, hP⟩ := hinj X.unop t ht
    refine (EtTop B).superset_covering ?_ hS
    intro U' a ha
    have := congrArg (e F U') (hP U' a ha)
    rw [hres, h0, hsub, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_sub, sub_eq_zero] at this
    exact this
  · obtain ⟨S, hS, hP⟩ := hsurj U ((e G U).symm s)
    refine (EtTop B).superset_covering ?_ hS
    intro U' a ha
    obtain ⟨t, ht⟩ := hP U' a ha
    refine ⟨e F U' t, ?_⟩
    rw [← hg, ← ht, hres, Equiv.apply_symm_apply]
end LateralTheory.E.LeafShIsoPf.Sh
