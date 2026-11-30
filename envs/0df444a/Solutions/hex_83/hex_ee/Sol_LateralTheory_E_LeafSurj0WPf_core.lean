-- Prove2me | solution 1 for LateralTheory.E.LeafSurj0WPf.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:37:40.509591+00:00
-- url     : https://prove2.me/submissions/f5235367-772c-4065-a17e-b6ed1dbba4d6

import Definitions.hex_9f.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_CovOfPoints
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_PointDetect0Of
import Definitions.hex_a8.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
import Definitions.hex_d2.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPtPf
import Definitions.hex_3b.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocSurjPf
import Definitions.hex_e4.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocInjPf
import Definitions.hex_2d.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwAdjPf
import Definitions.hex_e3.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwGenPf
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Definitions.hex_97.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_ResZeroOfRange
import Theorems.hex_06.hex_4b.Thm_LateralTheory_E_LeafSurj0WPf_fgt_zero
import Theorems.hex_47.hex_29.Thm_LateralTheory_E_LeafSurj0WPf_pull_fgt
import Theorems.hex_e2.hex_25.Thm_LateralTheory_E_LeafSurj0WPf_secKill
import Theorems.hex_0f.hex_1f.Thm_LateralTheory_E_LeafSurj0WPf_isOpen_zeroLocus
import Theorems.hex_38.hex_ee.Thm_LateralTheory_E_LeafSurj0WPf_res_zero_of_range
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_47.hex_b3.Thm_LateralTheory_E_LeafGhostCut_relNat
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafSurj0WPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.E8.TwSec
namespace LateralTheory.E.LeafSurj0WPf
theorem _root_.solution (h9 : A9) (q : ℕ) [NeZero q] (i : ℤ) {B W Y : Scheme.{0}} (ι : W ⟶ B) (P : Y ⟶ B) [IsProper P]
    (U : B.Etale) (y : Hrel (ZMod q) (sch.map (prU P ι U)) (tw q i) 0) (x : U.left) (hx : U.hom x ∈ Set.range ι) :
    ∃ (U' : B.Etale) (a : U' ⟶ U), x ∈ Set.range a.left ∧
      ∀ (U'' : B.Etale) (b : U'' ⟶ U'), rY q i P ι (b ≫ a) 0 y = 0 := by
  obtain ⟨e, he, -⟩ := (h9 (ZMod q) (tw q i)).2
  obtain ⟨s, hs⟩ := (e (YU P U)).surjective (fgt (ZMod q) (sch.map (prU P ι U)) (tw q i) 0 y)
  have hZ : Sec.res (prU P ι U) s = 0 := by
    apply (e _).injective
    rw [← he, hs, map_zero]
    exact pull_fgt _ _ _ _ _
  have hcl : IsClosed ((toBY P U) '' (zeroLocus s)ᶜ) :=
    (toBY P U).isClosedMap _ (isOpen_zeroLocus s).isClosed_compl
  let O : U.left.Opens := ⟨_, hcl.isOpen_compl⟩
  have hxO : x ∈ O := by
    rintro ⟨t, ht, htx⟩
    obtain ⟨w0, hw0⟩ := hx
    obtain ⟨p, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd P U.hom ≫ U.hom) (g := ι) t w0
      (by rw [hw0, ← htx]; rfl)
    apply ht
    rw [← hp1]
    exact secKill q (prU P ι U) i s hZ p
  have hU : Etale U.hom := U.prop
  let U' : B.Etale := MorphismProperty.Over.mk ⊤ (O.ι ≫ U.hom) (inferInstanceAs (Etale (O.ι ≫ U.hom)))
  let a : U' ⟶ U := MorphismProperty.Over.homMk O.ι rfl
  refine ⟨U', a, ⟨⟨x, hxO⟩, rfl⟩, fun U'' b => ?_⟩
  apply fgt_zero
  refine (relNat _ _ _ _ _ _ _ _ _).trans ?_
  rw [← hs, he, res_zero_of_range s _ ?_, map_zero]
  intro t
  by_contra hn
  have h1 : resY P (b ≫ a) ≫ toBY P U = (toBY P U'' ≫ b.left) ≫ O.ι := by
    simp only [resY, toBY, pullback.lift_snd]
    rfl
  have h2 : toBY P U (resY P (b ≫ a) t) ∈ O := by
    rw [← Scheme.Hom.comp_apply, h1]
    exact ((toBY P U'' ≫ b.left) t).2
  exact h2 ⟨_, hn, rfl⟩
end LateralTheory.E.LeafSurj0WPf
