-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.LeafPrdRing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:13.772319+00:00
-- url     : https://prove2.me/submissions/acdac94b-f3d4-49dd-aeb1-1bf5f72682c2

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
import Theorems.hex_06.hex_06.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_nbhd_psi
import Theorems.hex_27.hex_17.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_indNbhd_of_nbhd
import Theorems.hex_f2.hex_03.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_off_le
import Theorems.hex_56.hex_1f.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_opnMap_comp
import Theorems.hex_ad.hex_36.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_opnMap_congr
import Theorems.hex_1a.hex_8a.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_exc_left
import Theorems.hex_3a.hex_a2.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_spMap_comp
import Theorems.hex_45.hex_6c.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_pull_bij
import Theorems.hex_79.hex_1f.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_le_comp
import Theorems.hex_4c.hex_71.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_transfer
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_58.hex_4b.Thm_LateralTheory_CohomologicalPurity_TubeCut_exc_comp
import Theorems.hex_6e.hex_82.Thm_LateralTheory_CohomologicalPurity_TubeCut_hs_pull_comp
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hQ : LeafQuot) (hIE : LeafIndExc) (hT : LeafThom) (hPA : LeafPrdAff) (hAN : LeafActNat) :
    LeafPrdRing := by
  intro hyp H d q _ A _ I hq hI hch c hc h n i
  have hyp' := hyp
  obtain ⟨a1, -, -, a4, a6, -, -, -, b1, -, -, e1⟩ := hyp'
  obtain ⟨B, _, φ, ψ, hφ, hψ, hIB, hl⟩ := hch
  obtain ⟨th, hth⟩ := hT hyp d
  have hTh : IsThom d (thom d) := @pick_spec _ ⟨fun _ _ _ _ _ _ => 0⟩ _ ⟨th, hth⟩
  have hqB : IsUnit (q : B) := by simpa using hq.map φ
  have hqR : IsUnit (q : A ⧸ I) := by simpa using hq.map (Ideal.Quotient.mk I)
  have hqA' : IsUnit (q : H.obj A I) := by simpa using hq.map (H.η A I)
  have hqC : IsUnit (q : H.obj B (I.map φ)) := by simpa using hqB.map (H.η B (I.map φ))
  obtain ⟨m, hmdef⟩ : ∃ m, m = H.map (I := I) (J := I.map φ) φ Ideal.le_comap_map := ⟨_, rfl⟩
  have hmη : m.comp (H.η A I) = (H.η B (I.map φ)).comp φ := by rw [hmdef]; exact H.map_η _ _
  have hK' : (I.map φ).map (H.η B (I.map φ)) = (I.map (H.η A I)).map m := by
    rw [Ideal.map_map, Ideal.map_map, hmη]
  have hy : Ideal.span (Set.range fun j => H.η B (I.map φ) (ψ (MvPolynomial.X j))) =
      (I.map φ).map (H.η B (I.map φ)) := by
    have e := congrArg (Ideal.map (H.η B (I.map φ))) hIB
    rw [e, Ideal.map_span, ← Set.range_comp]; rfl
  have hm : off _ ((I.map φ).map (H.η B (I.map φ))) ≤ Spec.map (CommRingCat.ofHom m) ⁻¹ᵁ off _ (I.map (H.η A I)) :=
    prd_off_le _ _ _ (le_of_eq hK')
  have hB : off _ ((I.map φ).map (H.η B (I.map φ))) ≤
      Spec.map (CommRingCat.ofHom (H.η B (I.map φ))) ⁻¹ᵁ off B (I.map φ) := prd_off_le _ _ _ le_rfl
  have hφo : off B (I.map φ) ≤ Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ off A I := prd_off_le _ _ _ le_rfl
  have excA := hIE a1 a4 b1 q (H.η A I) I hI (H.ind A I) hq h
  have excB := hIE a1 a4 b1 q (H.η B (I.map φ)) (I.map φ) (hI.map φ) (H.ind B _) hqB hB
  have excφ := hIE a1 a4 b1 q φ I hI (prd_indNbhd_of_nbhd φ I hφ) hq hφo
  have hSpec : Spec.map (CommRingCat.ofHom m) ≫ Spec.map (CommRingCat.ofHom (H.η A I)) =
      Spec.map (CommRingCat.ofHom (H.η B (I.map φ))) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hmη]
  have hΦG : opnMap _ _ _ hm ≫ opnMap _ _ _ h = opnMap _ _ _ hB ≫ opnMap _ _ _ hφo := by
    rw [prd_opnMap_comp _ _ _ _ _ hm h (prd_le_comp hm h), prd_opnMap_comp _ _ _ _ _ hB hφo (prd_le_comp hB hφo)]
    exact prd_opnMap_congr hSpec _ _ _ _
  have excΦ : Exc q (opnMap _ _ _ hm) := by
    refine prd_exc_left q ?_ excA
    rw [hΦG]; exact exc_comp q excB excφ
  have hcl : Hs.pull q (opnMap _ _ _ hm) _ _ (Hs.pull q (opnMap _ _ _ h) _ _ c) =
      thom d q (H.obj B (I.map φ)) ((I.map φ).map (H.η B (I.map φ))) _ hy := by
    rw [← hs_pull_comp, hΦG, hs_pull_comp, hc B φ (fun j => ψ (MvPolynomial.X j)) hIB.symm hφo hφ.1]
    exact (hTh q).1 B (H.obj B (I.map φ)) (H.η B (I.map φ)) (I.map φ) _ (fun j => ψ (MvPolynomial.X j)) hIB.symm hy hB hqB
  have hpull : ∀ n i : ℤ, Function.Bijective (pull _ (spMap m) (tw q i) n) := by
    intro n i
    have := H.hens A I
    have := H.hens B (I.map φ)
    have eA := e1 q (H.obj A I) (I.map (H.η A I)) hqA' i n
    have eC := e1 q (H.obj B (I.map φ)) ((I.map φ).map (H.η B (I.map φ))) hqC i n
    have hle : I.map (H.η A I) ≤ ((I.map φ).map (H.η B (I.map φ))).comap m := by
      rw [hK']; exact Ideal.le_comap_map
    have hqm : Function.Bijective (Ideal.quotientMap _ m hle) := by
      have hqA := hQ A (H.obj A I) (H.η A I) I (H.ind A I)
      have hqB' := hQ B (H.obj B (I.map φ)) (H.η B (I.map φ)) (I.map φ) (H.ind _ _)
      have hcomp : ⇑(Ideal.quotientMap _ m hle) ∘ ⇑(Ideal.quotientMap (I.map (H.η A I)) (H.η A I) Ideal.le_comap_map) =
          ⇑(Ideal.quotientMap ((I.map φ).map (H.η B (I.map φ))) (H.η B (I.map φ)) Ideal.le_comap_map) ∘
          ⇑(Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map) := by
        funext x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        simp only [Function.comp, Ideal.quotientMap_mk]
        rw [show m (H.η A I a) = H.η B (I.map φ) (φ a) from RingHom.congr_fun hmη a]
      exact (Function.Bijective.of_comp_iff _ hqA).1 (by rw [hcomp]; exact hqB'.comp hφ.2)
    have hsq : spMap (Ideal.Quotient.mk ((I.map φ).map (H.η B (I.map φ)))) ≫ spMap m =
        spMap (Ideal.quotientMap _ m hle) ≫ spMap (Ideal.Quotient.mk (I.map (H.η A I))) := by
      rw [prd_spMap_comp, prd_spMap_comp, Ideal.quotientMap_comp_mk]
    have e : ⇑(pull _ (spMap (Ideal.Quotient.mk ((I.map φ).map (H.η B (I.map φ))))) (tw q i) n) ∘
        ⇑(pull _ (spMap m) (tw q i) n) = ⇑(pull _ (spMap (Ideal.quotientMap _ m hle)) (tw q i) n) ∘
        ⇑(pull _ (spMap (Ideal.Quotient.mk (I.map (H.η A I)))) (tw q i) n) := by
      funext x
      simp only [Function.comp]
      rw [← pull_comp, ← pull_comp, hsq]
    exact (Function.Bijective.of_comp_iff' eC _).1 (by rw [e]; exact (prd_pull_bij _ hqm q i n).comp eA)
  have hC := fun n i => hPA hyp d q (A ⧸ I) B (H.obj B (I.map φ)) ψ (H.η B (I.map φ)) hqR
    (prd_nbhd_psi I φ ψ hφ hψ hIB hl) (I.map φ) _ (H.ind B _) rfl (H.hens B _) hIB.symm hy n i
  exact prd_transfer hAN a6 (I.map (H.η A I)) _ m hm _ _ hcl excΦ hpull hC n i
end LateralTheory.CohomologicalPurity.TubeCut
