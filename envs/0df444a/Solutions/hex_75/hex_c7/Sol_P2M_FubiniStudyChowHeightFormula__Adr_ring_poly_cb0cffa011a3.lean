-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_ring_poly_cb0cffa011a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:30.125473+00:00
-- url     : https://prove2.me/submissions/fa9864b5-3b05-4198-a662-a479b96bfe53

import Mathlib
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Theorems.hex_70.hex_bb.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ExtDP_of_eq_17840e5d4891
import Theorems.hex_81.hex_2e.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_of_std_79380e42548e
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_2b.hex_5f.Thm_GlobalTheory_PDA_PDPoly_e_one_mem_ext
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_c4.hex_26.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lift_90a0816ea782
import Theorems.hex_97.hex_11.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_std_14058e27faad
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R B : Type} [CommRing R] [CommRing B] {I : Ideal R} {J : Ideal B}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (κ : DividedPowers I) (f : R →+* B) (δ : DividedPowers J) (h : ExtDP κ f δ) :
    ∃ (A : Type) (_ : CommRing A) (a : B →+* A) (JA : Ideal A) (θ : DividedPowers JA) (y : A),
      IsDPMorphism δ θ a ∧ ExtDP κ (a.comp f) θ ∧ y ∈ JA ∧
      (∀ (C : Type) [CommRing C] (L : Ideal C) (η : DividedPowers L) (g : B →+* C),
        IsDPMorphism δ η g → ∀ z ∈ L, ∃ G : A →+* C, IsDPMorphism θ η G ∧ G.comp a = g ∧ G y = z) ∧
      ∀ (C : Type) [CommRing C] (G G' : A →+* C), G.comp a = G'.comp a →
        (∀ m, G (θ.dpow m y) = G' (θ.dpow m y)) → G = G' := by
  obtain ⟨δ', h₁, h₂⟩ := h
  obtain ⟨η, hQ⟩ := exists_std B J δ (stdPoly B)
  obtain ⟨η', hQ'⟩ := exists_std B _ δ' (stdPoly B)
  have h1 : (stdPoly B).e 1 ∈ (stdPoly B).ext J := (stdPoly B).e_one_mem_ext J
  refine ⟨(stdPoly B).P, inferInstance, algebraMap B (stdPoly B).P, (stdPoly B).ext J, η, (stdPoly B).e 1,
    hQ.dp, ?_, h1, ?_, ?_⟩
  · refine ExtDP.of_eq η' ?_ ?_ ?_
    · simp only [PDPoly.ext, Ideal.map_sup, Ideal.map_map]
      exact sup_right_comm _ _ _
    · refine dp_of_std δ (stdPoly B) η hQ η' (RingHom.id _) ((stdPoly B).e 1) ((stdPoly B).e_one_mem_ext _) ?_ ?_
      · simpa using IsDPMorphism.comp η' hQ'.dp h₁
      · intro m
        rw [hQ'.var m]
        rfl
    · exact IsDPMorphism.comp η' hQ'.dp h₂
  · intro C _ L ηC g hg z hz
    obtain ⟨G, hG1, hG2⟩ := Fil.exists_lift (stdPoly B) C g (fun m => ηC.dpow m z) (ηC.dpow_zero hz)
      (fun m k => ηC.mul_dpow hz)
    have hGa : G.comp (algebraMap B (stdPoly B).P) = g := RingHom.ext hG1
    refine ⟨G, dp_of_std δ (stdPoly B) η hQ ηC G z hz (by rw [hGa]; exact hg) hG2, hGa, ?_⟩
    rw [hG2 1]
    exact ηC.dpow_one hz
  · intro C _ G G' hGG' hm
    ext p
    have hp : p ∈ Submodule.span B (Set.range (stdPoly B).e) := by
      rw [(stdPoly B).e.span_eq]
      trivial
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      have hm' := hm m
      rwa [hQ.var] at hm'
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul b x _ hx =>
      rw [Algebra.smul_def, map_mul, map_mul, hx]
      congr 1
      exact RingHom.congr_fun hGG' b
end FubiniStudyChowHeightFormula₂.Adr
