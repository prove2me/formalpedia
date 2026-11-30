-- Prove2me | solution 1 for LateralTheory.E.LeafCov1Pf.LeafCov1_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:58:45.53584+00:00
-- url     : https://prove2.me/submissions/f12cc087-26be-40dd-a54e-ab13c2a9bb70

import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
import Definitions.hex_23.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafCov1Of
import Theorems.hex_8a.hex_04.Thm_LateralTheory_E_LeafCov1Pf_exists_lift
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov1Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafCov1Pf
theorem _root_.solution (_hE : LeafExc) : LeafCov1 := by
  intro B W _ _ α I hα hQ U hU T y
  have : Etale (Spec.map (CommRingCat.ofHom α)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 hα
  let A : Bool → Scheme.{0} := fun b => Bool.rec (pullback y (Spec.map (CommRingCat.ofHom α)))
    ((y ⁻¹ᵁ U : T.Opens) : Scheme.{0}) b
  let m : (b : Bool) → A b ⟶ T := fun b => Bool.rec (motive := fun b => A b ⟶ T)
    (pullback.fst y (Spec.map (CommRingCat.ofHom α))) (y ⁻¹ᵁ U).ι b
  have hcov : ∀ t, ∃ (b : Bool) (z : A b), (m b).base z = t := by
    intro t
    by_cases ht : y t ∈ U
    · exact ⟨true, ⟨t, ht⟩, rfl⟩
    · rw [hU] at ht
      push Not at ht
      obtain ⟨q, hq, hqp⟩ := exists_lift α I hQ _ ht
      let w : Spec (CommRingCat.of W) := (⟨q, hq⟩ : PrimeSpectrum W)
      have hw : Spec.map (CommRingCat.ofHom α) w = y t := PrimeSpectrum.ext hqp
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback t w hw.symm
      exact ⟨false, z, hz⟩
  have hprop : ∀ b, Etale (m b) := by
    intro b; cases b <;> dsimp [m] <;> infer_instance
  let 𝒰 : T.Cover (Scheme.precoverage @Etale) := Scheme.Cover.mkOfCovers Bool A m hcov hprop
  refine ⟨Sieve.ofArrows 𝒰.X 𝒰.f, Scheme.Cover.mem_grothendieckTopology 𝒰, ?_⟩
  intro V k hk
  obtain ⟨b, h, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hk
  change Bool at b
  cases b
  · right
    refine ⟨h ≫ pullback.snd _ _, ?_⟩
    show (h ≫ pullback.snd y _) ≫ _ = h ≫ pullback.fst y (Spec.map (CommRingCat.ofHom α)) ≫ y
    exact (Category.assoc _ _ _).trans (congrArg (h ≫ ·) pullback.condition).symm
  · left
    refine ⟨h ≫ (y ∣_ U), ?_⟩
    show (h ≫ (y ∣_ U)) ≫ U.ι = h ≫ (y ⁻¹ᵁ U).ι ≫ y
    exact (Category.assoc _ _ _).trans (congrArg (h ≫ ·) (morphismRestrict_ι y U))
end LateralTheory.E.LeafCov1Pf
