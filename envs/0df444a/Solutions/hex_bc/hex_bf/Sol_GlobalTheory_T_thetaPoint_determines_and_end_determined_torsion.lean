-- Prove2me | solution 1 for GlobalTheory.T.thetaPoint_determines_and_end_determined_torsion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:29:15.256587+00:00
-- url     : https://prove2.me/submissions/689aa0bd-e142-4246-a3d6-ae91719285d0

import Mathlib
import Definitions.hex_e3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesAndEndDeterminedTorsion
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesAndEndDeterminedTorsionStatement
import Theorems.hex_4a.hex_61.Thm_GlobalTheory_PowSec_exists_basis_sections
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_SectionRing_exists_sectionRing
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_SmoothDim_ringKrullDim_affineOpen
import Theorems.hex_f8.hex_0c.Thm_GlobalTheory_T_exists_iso_of_equal_coordinateCones
import Theorems.hex_24.hex_31.Thm_GlobalTheory_T_exists_level_thetaPt_of_polarisedIso
import Theorems.hex_a2.hex_0b.Thm_GlobalTheory_T_lbIso_pull_of_hom_preserving_coordinates
import Theorems.hex_0b.hex_8f.Thm_GlobalTheory_T_levelBasis_eq_of_same_thetaPt
import Theorems.hex_37.hex_0b.Thm_GlobalTheory_T_thetaPt_support_meets_every_coset
import Theorems.hex_10.hex_8b.Thm_GlobalTheory_ThetaDet_cone_subset
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_ThetaDet_exists_embedding
import Theorems.hex_be.hex_00.Thm_GlobalTheory_ThetaDet_levelPoint_single
import Theorems.hex_7a.hex_f4.Thm_GlobalTheory_ThetaDet_levelPoint_zero
import Theorems.hex_bd.hex_3c.Thm_GlobalTheory_ZH_ImmSep_eq_of_crd_eq
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_39.hex_c1.Thm_GlobalTheory_card_zeros_on_torsion_coset_le
import Theorems.hex_b0.hex_bb.Thm_GlobalTheory_endDeterminedOnTorsion
import Theorems.hex_12.hex_0c.Thm_GlobalTheory_exists_mulPull_sec
import Theorems.hex_02.hex_90.Thm_GlobalTheory_graded_bezout_bound
import Theorems.hex_c3.hex_86.Thm_GlobalTheory_isIntegral_adjoin_of_mul_pow_mem
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_2a.hex_ca.Thm_GlobalTheory_theta_coordinates
import Theorems.hex_14.hex_4f.Thm_GlobalTheory_veryAmple_lbPow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory
open ThetaDet
theorem thetaPt_determines : Out.Laws → ThetaPtDeterminesSt := by
  intro h g n k j N N' hn hodd hk hN hN' hb K _ _ hn0 P P' hg hg' ze lev lev' v hv hv'
  haveI := P.isAb
  haveI := P'.isAb
  haveI : IsProper P.A.hom := IsAbelianScheme.proper
  haveI : IsProper P'.A.hom := IsAbelianScheme.proper
  haveI : AlgebraicGeometry.IsIntegral P.A.left := polAV_isIntegral_of_isAlgClosed K P
  haveI : AlgebraicGeometry.IsIntegral P'.A.left := polAV_isIntegral_of_isAlgClosed K P'
  have hN'' : N' = n ^ j * n ^ k * n ^ k := by rw [hN', hN]; ring
  have hn3 : 3 ≤ n := by
    have h2 := hn.two_le
    have hne : n ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hodd
    omega
  have h4 : 4 ≤ N := by
    have h1 : 3 ≤ n ^ k := le_trans hn3 (Nat.le_self_pow (by omega) n)
    rw [hN]
    nlinarith
  have hK : ((N' : ℕ) : K) ≠ 0 := by
    rw [hN'']
    push_cast
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn0) (pow_ne_zero _ hn0)) (pow_ne_zero _ hn0)
  have hN'0 : N' ≠ 0 := by
    rintro h0
    rw [h0, Nat.cast_zero] at hK
    exact hK rfl
  haveI : NeZero (N' ^ 2) := ⟨pow_ne_zero 2 hN'0⟩
  have hoddN' : Odd N' := hv.1
  obtain ⟨s, θ, hs, hcrd, hθ, hass⟩ := ThetaDet.exists_embedding h hN hN'' h4 hK P hg lev hv
  obtain ⟨s', θ', hs', hcrd', hθ', hass'⟩ := ThetaDet.exists_embedding h hN hN'' h4 hK P' hg' lev' hv'
  have hcone1 : cone P'.A.hom _ s' ⊆ cone P.A.hom _ s := by
    refine ThetaDet.cone_subset h P P' hg hg' h4 hK hb hs hs' ?_
    intro x hx
    obtain ⟨c, rfl⟩ := ((theta_coordinates h g (n ^ k) (n ^ j * n ^ k) N N' hN hN'').2 K hoddN' hK P' hg' ze
      lev').2.1 x |>.1 hx
    exact ⟨_, hcrd' c, _, Over.w _, hcrd c⟩
  have hcone2 : cone P.A.hom _ s ⊆ cone P'.A.hom _ s' := by
    refine ThetaDet.cone_subset h P' P hg' hg h4 hK hb hs' hs ?_
    intro x hx
    obtain ⟨c, rfl⟩ := ((theta_coordinates h g (n ^ k) (n ^ j * n ^ k) N N' hN hN'').2 K hoddN' hK P hg ze
      lev).2.1 x |>.1 hx
    exact ⟨_, hcrd c, _, Over.w _, hcrd' c⟩
  obtain ⟨φ, hφ⟩ := T.exists_iso_of_equal_coordinateCones K P.A P'.A (lbPow P.L N) (lbPow P'.L N) _ s s' (isLB_lbPow P.isLB N)
    (isLB_lbPow P'.isLB N) hs hs' (Set.Subset.antisymm hcone2 hcone1)
  have heq : ∀ c, (levelPoint lev hg c ^ N') ≫ φ.hom = levelPoint lev' hg' c ^ N' := by
    intro c
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    exact ZH.ImmSep.eq_of_crd_eq K P'.A.left P'.A.hom (lbPow P'.L N) _ s' Set.univ (isLB_lbPow P'.isLB N) hs' K
      _ _ _ (by rw [Category.assoc, Over.w φ.hom, Over.w, Over.w]) (hφ K _ _ (hcrd c)) (hcrd' c)
  have hη : η ≫ φ.hom = η := by
    have h0 := heq 0
    rw [ThetaDet.levelPoint_zero, ThetaDet.levelPoint_zero, one_pow, one_pow] at h0
    have e1 : (1 : Out.baseOver (Sp K) ⟶ P.A) = η := Over.OverMorphism.ext rfl
    have e2 : (1 : Out.baseOver (Sp K) ⟶ P'.A) = η := Over.OverMorphism.ext rfl
    rw [e1, e2] at h0
    exact h0
  haveI hmon : IsMonHom φ.hom := h.rigidity (Sp K) P.A P'.A P.isAb P'.isAb φ.hom hη
  have hLBiso := T.lbIso_pull_of_hom_preserving_coordinates h K P P' N (n ^ k) _ s s' 0 θ θ' φ.hom
    (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))) hmon
    (by simpa only [Set.mem_univ, iSup_pos] using hs.1) (fun F _ y w hw => hφ F y w hw) hθ hass hass'
  have hpol : IsPolIso P P' φ := ⟨hmon, hLBiso⟩
  obtain ⟨lev'', hb'', hv''⟩ := T.exists_level_thetaPt_of_polarisedIso h g N' K P P' hg hg' φ hpol ze lev' v hv'
  have hnv := T.thetaPt_support_meets_every_coset h g n N' hn.two_le (by rw [hN'']; exact Dvd.dvd.mul_left (pow_dvd_pow n hk) _) K P hg ze
    lev v hv
  have hpowN : N' = n ^ (j + 2 * k) := by rw [hN'']; ring
  have hpw : ∀ i, levelBasis lev hg i ^ N' = levelBasis lev'' hg i ^ N' := by
    intro i
    apply (cancel_mono φ.hom).1
    rw [pow_comp, pow_comp, hb'' i, ← pow_comp, ← ThetaDet.levelPoint_single lev hg i, heq,
      ThetaDet.levelPoint_single]
  refine ⟨φ, hpol, fun i => ?_⟩
  rw [T.levelBasis_eq_of_same_thetaPt h g n (j + 2 * k) N' hodd hpowN K P hg ze lev lev'' v hv hv'' hpw hnv i, hb'' i]
end GlobalTheory
end
end
section
namespace GlobalTheory
theorem _root_.GlobalTheory.thetaPtDetermines_and_endDeterminedOnTorsion :
    _root_.GlobalTheory.ThetaPtDeterminesSt ∧ _root_.GlobalTheory.EndDeterminedOnTorsionSt := by
  have hL := _root_.GlobalTheory.allSixLaws
  refine ⟨_root_.GlobalTheory.thetaPt_determines hL.1,
    _root_.GlobalTheory.endDeterminedOnTorsion hL.1 ?_⟩
  exact _root_.GlobalTheory.card_zeros_on_torsion_coset_le hL.1.mulN
    (fun K _ X _ p L hL => _root_.GlobalTheory.SectionRing.exists_sectionRing K X p L hL)
    (_root_.GlobalTheory.PowSec.exists_basis_sections hL.1.globalSectionsRank)
    (_root_.GlobalTheory.veryAmple_lbPow hL.1.ample)
    (_root_.GlobalTheory.exists_mulPull_sec hL.1.mulPull)
    (fun K _ X p g hp U hU hne => _root_.GlobalTheory.SmoothDim.ringKrullDim_affineOpen K X p g hp U hU hne)
    _root_.GlobalTheory.polAV_isIntegral_of_isAlgClosed
    (fun K T _ _ _ _ 𝒜 _ m x hx hne d s hs hpow => _root_.GlobalTheory.isIntegral_adjoin_of_mul_pow_mem K T 𝒜 m x hx hne d s hs hpow)
    _root_.GlobalTheory.graded_bezout_bound
end GlobalTheory
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.ThetaPtDeterminesSt ∧ GlobalTheory.EndDeterminedOnTorsionSt := by
  first | exact @GlobalTheory.thetaPtDetermines_and_endDeterminedOnTorsion | exact GlobalTheory.thetaPtDetermines_and_endDeterminedOnTorsion | (intros; apply GlobalTheory.thetaPtDetermines_and_endDeterminedOnTorsion <;> assumption)
