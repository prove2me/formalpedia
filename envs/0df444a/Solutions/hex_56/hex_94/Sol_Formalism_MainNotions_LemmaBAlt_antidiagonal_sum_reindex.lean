-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.antidiagonal_sum_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:12:17.345029+00:00
-- url     : https://prove2.me/submissions/d7c74afc-351b-4f21-a6f3-c4a7f505893f

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {σ ι : Type*} [DecidableEq ι]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {N : Type*} [AddCommMonoid N] (s : Finset ι) (k : ℕ) (l : ι) (hl : l ∈ s)
    (F : (ι →₀ ℕ) → N) :
    ∑ g ∈ Finset.finsuppAntidiag s (k + 1), (g l) • F g =
      ∑ f ∈ Finset.finsuppAntidiag s k, (f l + 1) • F (f + Finsupp.single l 1) := by
  classical
  have hone : s.sum (Finsupp.single l 1 : ι →₀ ℕ) = 1 := by
    simp [Finsupp.single_apply, hl]
  rw [← Finset.sum_filter_of_ne (p := fun g : ι →₀ ℕ => g l ≠ 0)
    (fun g _ h h0 => h (by rw [h0, zero_smul]))]
  refine Finset.sum_nbij' (fun g => g - Finsupp.single l 1) (fun f => f + Finsupp.single l 1) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hg
    obtain ⟨⟨hsum, hsup⟩, hne⟩ := hg
    have hle : Finsupp.single l 1 ≤ g := by
      rw [Finsupp.single_le_iff]; omega
    have hg' : g = (g - Finsupp.single l 1) + Finsupp.single l 1 := (tsub_add_cancel_of_le hle).symm
    rw [Finset.mem_finsuppAntidiag]
    constructor
    · have : s.sum g = s.sum (g - Finsupp.single l 1 : ι →₀ ℕ) + s.sum (Finsupp.single l 1 : ι →₀ ℕ) := by
        conv_lhs => rw [hg', Finsupp.coe_add]
        exact Finset.sum_add_distrib
      omega
    · intro x hx
      apply hsup
      rw [Finsupp.mem_support_iff] at hx ⊢
      intro h0
      apply hx
      simp [h0]
  · intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : s.sum (f + Finsupp.single l 1 : ι →₀ ℕ) = s.sum f + s.sum (Finsupp.single l 1 : ι →₀ ℕ) := by
        rw [Finsupp.coe_add]
        exact Finset.sum_add_distrib
      omega
    · intro x hx
      by_cases hxl : x = l
      · rw [hxl]; exact hl
      · apply hf.2
        rw [Finsupp.mem_support_iff] at hx ⊢
        simpa [Finsupp.single_apply, Ne.symm hxl] using hx
    · simp
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hle : Finsupp.single l 1 ≤ g := by
      rw [Finsupp.single_le_iff]; have := hg.2; omega
    exact tsub_add_cancel_of_le hle
  · intro f _
    exact add_tsub_cancel_right _ _
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hle : Finsupp.single l 1 ≤ g := by
      rw [Finsupp.single_le_iff]; have := hg.2; omega
    have h1 : (g - Finsupp.single l 1 : ι →₀ ℕ) l + 1 = g l := by
      have := hg.2
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [h1, tsub_add_cancel_of_le hle]
end Formalism.MainNotions.LemmaBAlt
