-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_proof_b950eaf1fc6c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:47:27.123979+00:00
-- url     : https://prove2.me/submissions/1d00c0b2-22a6-4322-9a75-c2dc3420244b

import Mathlib
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldChartRingOverPnPtZero
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_dd.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisMore
import Definitions.hex_a2.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellResMemLocPart
import Theorems.hex_a4.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_face_subset_9aa176206bda
import Theorems.hex_ea.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_map_constD_99de44f0624e
import Theorems.hex_30.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_constD_congr_c9c09787e5ff
import Theorems.hex_bb.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cellMon_mono_08e22b756e32
import Theorems.hex_cd.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cellRes_mk_6940d92b46b7
import Theorems.hex_fd.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cechD_apply_8d9f87abb6ab
import Theorems.hex_90.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_subsingleton_of_bad_fc33443a72c3
import Theorems.hex_55.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechPointVanish_cechD_mem_locPart_749103357512
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell cellMon CechC cellRes faceSign cechD locPart cechCc cechZc cechBc cechHc
  mIdealOver mConeMapOver chartRingOver quotPart)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointVanish
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointVanish
theorem _root_.solution (h₁ : CechConstVanish.Statement) (h₂ : CechPointEval.Statement) : CechPointVanish.Statement := by
  intro F _ K _ _ ι _ _ Ω _ _ y hfield β
  classical
  obtain ⟨V, φ, hφ⟩ := h₂ F K ι Ω y hfield β
  let G : ∀ k, Finset (ι k) := fun k => Finset.univ.filter fun i => y ⟨k, i⟩ ≠ 0
  have hG : ∀ I : ∀ k, Finset (ι k), (∀ k, I k ⊆ G k) ↔ ∀ k, ∀ i ∈ I k, y ⟨k, i⟩ ≠ 0 := by
    intro I
    simp [G, Finset.subset_iff]
  have hbad : ∀ I : ∀ k, Finset (ι k), ¬ (∀ k, I k ⊆ G k) →
      Subsingleton (LocalizedModule (cellMon F I) (MRingOver F ι ⧸ mIdealOver F y)) := by
    intro I hI
    rw [hG] at hI
    push Not at hI
    obtain ⟨k, i, hi, hy⟩ := hI
    exact subsingleton_of_bad hi hy
  have hres : ∀ J I : ∀ k, Finset (ι k), (∀ k, J k ⊆ I k) → (∀ k, (J k).Nonempty) → (∀ k, I k ⊆ G k) →
      ∀ x, φ I (cellRes F _ J I x) = φ J x := by
    intro J I hJI hJ hI x
    have hIg := (hG I).mp hI
    have hJg := (hG J).mp fun k => (hJI k).trans (hI k)
    have hIn : ∀ k, (I k).Nonempty := fun k => (hJ k).mono (hJI k)
    induction x using LocalizedModule.induction_on with
    | h m t =>
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [cellRes_mk (cellMon_mono hJI), (hφ I hIn hIg).1, (hφ J hJ hJg).1]
  have hdiff : ∀ (n : ℕ) (x : CechC F ι (MRingOver F ι ⧸ mIdealOver F y) n) (I : Cell K ι (n + 1)),
      (∀ k, I.1 k ⊆ G k) → φ I.1 (cechD F ι _ n x I) = constD K ι Ω n (fun J => φ J.1 (x J)) I := by
    intro n x I hI
    rw [cechD_apply]
    simp only [constD, map_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hc
    · rw [map_zsmul, hres _ _ (face_subset I.1 k i) hc.1 hI]
    · simp
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨z, hz⟩ -
  obtain ⟨hzC, hzK⟩ := Submodule.mem_inf.mp hz
  have hzK' : cechD F ι _ 1 z = 0 := hzK
  have hzC' : ∀ J : Cell K ι 1, z J ∈ locPart ι (quotPart F (mIdealOver F y)) (cellMon F J.1) β :=
    fun J => Submodule.mem_pi.mp hzC J (Set.mem_univ _)

  let zh : Cell K ι 1 → V := fun J => if hJ : ∀ k, J.1 k ⊆ G k then
    ⟨φ J.1 (z J), by
      rw [← (hφ J.1 J.2.1 ((hG _).mp hJ)).2.2]
      exact Submodule.mem_map_of_mem (hzC' J)⟩ else 0
  have hzh : ∀ J : Cell K ι 1, (∀ k, J.1 k ⊆ G k) → ((zh J : V) : Ω) = φ J.1 (z J) := by
    intro J hJ
    simp only [zh, dif_pos hJ]
  have hcoc : ∀ I : Cell K ι 2, (∀ k, I.1 k ⊆ G k) → constD K ι V 1 zh I = 0 := by
    intro I hI
    apply Subtype.ext
    have e := map_constD V.subtype.toAddMonoidHom 1 zh I
    simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype] at e
    rw [e, constD_congr G 1 hzh I hI, ← hdiff 1 z I hI, hzK']
    simp
  obtain ⟨fh, hfh⟩ := h₁ K ι V G zh hcoc

  have hlift : ∀ c : Cell K ι 0, (∀ k, c.1 k ⊆ G k) →
      ∃ w ∈ locPart ι (quotPart F (mIdealOver F y)) (cellMon F c.1) β, φ c.1 w = fh c := by
    intro c hc
    have h : ((fh c : V) : Ω) ∈ (locPart ι (quotPart F (mIdealOver F y)) (cellMon F c.1) β).map (φ c.1) := by
      rw [(hφ c.1 c.2.1 ((hG _).mp hc)).2.2]
      exact (fh c).2
    exact Submodule.mem_map.mp h
  let f : CechC F ι (MRingOver F ι ⧸ mIdealOver F y) 0 := fun c =>
    if hc : ∀ k, c.1 k ⊆ G k then (hlift c hc).choose else 0
  have hfC : f ∈ cechCc ι (quotPart F (mIdealOver F y)) β 0 := by
    refine Submodule.mem_pi.mpr fun c _ => ?_
    by_cases hc : ∀ k, c.1 k ⊆ G k
    · simp only [f, dif_pos hc]
      exact (hlift c hc).choose_spec.1
    · simp only [f, dif_neg hc]
      exact Submodule.zero_mem _
  have hfφ : ∀ c : Cell K ι 0, (∀ k, c.1 k ⊆ G k) → φ c.1 (f c) = ((fh c : V) : Ω) := by
    intro c hc
    simp only [f, dif_pos hc]
    exact (hlift c hc).choose_spec.2
  have hfz : cechD F ι _ 0 f = z := by
    funext J
    by_cases hJ : ∀ k, J.1 k ⊆ G k
    · refine (hφ J.1 J.2.1 ((hG _).mp hJ)).2.1 (cechD_mem_locPart β 0 hfC J) (hzC' J) ?_
      have e := map_constD V.subtype.toAddMonoidHom 0 fh J
      simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype] at e
      rw [hdiff 0 f J hJ, constD_congr G 0 hfφ J hJ, ← e, hfh J hJ, hzh J hJ]
    · have := hbad J.1 hJ
      exact Subsingleton.elim _ _
  show z ∈ (cechCc ι (quotPart F (mIdealOver F y)) β 0).map ((cechD F ι _ 0).restrictScalars F)
  exact ⟨f, hfC, hfz⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechPointVanish
