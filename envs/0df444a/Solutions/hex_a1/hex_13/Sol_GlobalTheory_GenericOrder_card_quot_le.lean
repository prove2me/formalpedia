-- Prove2me | solution 1 for GlobalTheory.GenericOrder.card_quot_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:52:11.163382+00:00
-- url     : https://prove2.me/submissions/6c19c9e2-d897-4418-a2c7-f0bc6a5abca5

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Theorems.hex_2e.hex_e1.Thm_GlobalTheory_GenericOrder_card_le_of_span
import Theorems.hex_e9.hex_16.Thm_P2M_GlobalTheory_GenericOrder_mem_locP__295ad0aadec0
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
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.GenericOrder
namespace GlobalTheory.GenericOrder
theorem _root_.solution {R W : Type} [CommRing R] [IsDedekindDomain R] [AddCommGroup W] [Module R W]
    (hR : ¬ IsField R) (g : R) [Finite (R ⧸ Ideal.span {g})] {n : ℕ}
    (B U M : Submodule R W) (w : Fin n → W) (hw : ∀ b, g • w b ∈ U) (hwM : ∀ b, w b ∈ M)
    (hM : M ≤ U ⊔ Submodule.span R (Set.range w))
    (h : ∀ P : HeightOneSpectrum R,
      (g ∈ P.asIdeal → (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal B = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal M)) ∧
      (g ∉ P.asIdeal → (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal B = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal U))) :
    Nat.card (B ⧸ U.comap B.subtype) ≤ Nat.card (R ⧸ Ideal.span {g}) ^ n := by
  have key : ∀ J : Ideal R, (∀ P : HeightOneSpectrum R, ∃ s ∈ J, s ∉ P.asIdeal) → (1 : R) ∈ J := by
    intro J hJ
    by_contra h1
    have hne : J ≠ ⊤ := fun e => h1 (e ▸ Submodule.mem_top)
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨s, hs, hs'⟩ := hJ ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm hR⟩
    exact hs' (hJm hs)
  let I : Ideal R := ⨅ b, B.comap (LinearMap.toSpanSingleton R W (w b))
  have hI : ∀ s, s ∈ I ↔ ∀ b, s • w b ∈ B := by
    intro s; simp [I]
  have h1 : (1 : R) ∈ I ⊔ Ideal.span {g} := by
    apply key
    intro P
    haveI := P.isPrime
    by_cases hg : g ∈ P.asIdeal
    · have hb : ∀ b, ∃ s, s ∉ P.asIdeal ∧ s • w b ∈ B := by
        intro b
        rw [← mem_locP', (h P).1 hg, mem_locP']
        exact ⟨1, (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top, by simpa using hwM b⟩
      choose s hs hsB using hb
      refine ⟨∏ b, s b, Submodule.mem_sup_left ((hI _).2 fun b => ?_), ?_⟩
      · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b), mul_smul]
        exact B.smul_mem _ (hsB b)
      · intro hm
        obtain ⟨b, -, hb⟩ := (Ideal.IsPrime.prod_mem_iff).1 hm
        exact hs b hb
    · exact ⟨g, Submodule.mem_sup_right (Ideal.mem_span_singleton_self g), hg⟩
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.1 h1
  have hcB := (hI c).1 hc
  let q : Fin n → B ⧸ U.comap B.subtype := fun b => Submodule.Quotient.mk ⟨c • w b, hcB b⟩
  apply card_le_of_span g q
  · intro b
    simp only [q]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    show g • c • w b ∈ U
    rw [smul_comm]
    exact U.smul_mem _ (hw b)
  · let N : Submodule R W := U ⊔ Submodule.span R (Set.range fun b => c • w b)
    have hcM : ∀ y ∈ M, c • y ∈ N := by
      intro y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (hM hy)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hv
      rw [smul_add, Finset.smul_sum]
      refine N.add_mem (Submodule.mem_sup_left (U.smul_mem _ hu))
        (N.sum_mem fun b _ => Submodule.mem_sup_right ?_)
      rw [smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    have hBN : ∀ x ∈ B, x ∈ N := by
      intro x hx
      have : (1 : R) ∈ N.comap (LinearMap.toSpanSingleton R W x) := by
        apply key
        intro P
        haveI := P.isPrime
        have hxl : x ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal B :=
          (mem_locP' _ _ _).2 ⟨1, (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top, by simpa using hx⟩
        by_cases hg : g ∈ P.asIdeal
        · rw [(h P).1 hg, mem_locP'] at hxl
          obtain ⟨s, hs, hsx⟩ := hxl
          have hcP : c ∉ P.asIdeal := by
            intro hcP
            have hdP : d ∈ P.asIdeal := by
              refine (Ideal.span_le.2 ?_) hd
              simpa using hg
            exact (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top (hcd ▸ P.asIdeal.add_mem hcP hdP)
          refine ⟨c * s, ?_, fun hm => (P.isPrime.mem_or_mem hm).elim hcP hs⟩
          show (c * s) • x ∈ N
          rw [mul_smul]
          exact hcM _ hsx
        · rw [(h P).2 hg, mem_locP'] at hxl
          obtain ⟨s, hs, hsx⟩ := hxl
          exact ⟨s, (Submodule.mem_sup_left hsx : s • x ∈ N), hs⟩
      simpa using this
    rw [eq_top_iff]
    rintro y -
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hBN x hx)
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hv
    refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨a, ?_⟩
    have e : ∑ b, a b • q b = Submodule.Quotient.mk (∑ b, a b • (⟨c • w b, hcB b⟩ : B)) := by
      simp only [q]
      rw [← Submodule.mkQ_apply, map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
    rw [e, eq_comm, Submodule.Quotient.eq, Submodule.mem_comap]
    have : B.subtype (⟨x, hx⟩ - ∑ b, a b • (⟨c • w b, hcB b⟩ : B)) = u := by
      simp [← huv]
    rw [this]; exact hu
end GlobalTheory.GenericOrder
