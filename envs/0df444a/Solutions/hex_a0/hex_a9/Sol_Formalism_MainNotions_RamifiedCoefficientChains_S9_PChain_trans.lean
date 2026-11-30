-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.PChain.trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:28:29.975887+00:00
-- url     : https://prove2.me/submissions/a4af42d5-7365-483b-9dd7-baaa41b0cd1e

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
namespace PChain
theorem _root_.solution {lenO : ℕ∞} {m : ℕ} {c : ℝ} {A B C : Submodule O FF} {ng nl ng' nl' : ℕ}
    (h₁ : PChain lenO m c A B ng nl) (h₂ : PChain lenO m c B C ng' nl') :
    PChain lenO m c A C (ng + ng') (nl + nl') := by
  obtain ⟨k₁, F₁, g₁, h0₁, hk₁, hs₁, hg₁, hl₁, hst₁⟩ := h₁
  obtain ⟨k₂, F₂, g₂, h0₂, hk₂, hs₂, hg₂, hl₂, hst₂⟩ := h₂
  let Fl : ℕ → Submodule O FF := fun i => if i ≤ k₁ then F₁ i else F₂ (i - k₁)
  let gen : Finset ℕ := g₁ ∪ g₂.map (addRightEmbedding k₁)
  have hFl₁ : ∀ i, i ≤ k₁ → Fl i = F₁ i := fun i hi => if_pos hi
  have hFl₂ : ∀ i, k₁ ≤ i → Fl i = F₂ (i - k₁) := by
    intro i hi
    by_cases h : i ≤ k₁
    · have hik : i = k₁ := le_antisymm h hi
      rw [hik]
      show (if k₁ ≤ k₁ then F₁ k₁ else F₂ (k₁ - k₁)) = F₂ (k₁ - k₁)
      rw [if_pos le_rfl, Nat.sub_self, hk₁, h0₂]
    · exact if_neg h
  have hdisj : Disjoint g₁ (g₂.map (addRightEmbedding k₁)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hb
    have hx := Finset.mem_range.1 (hs₁ ha)
    rw [addRightEmbedding_apply] at hx
    omega
  have hmem₁ : ∀ i, i < k₁ → (i ∈ gen ↔ i ∈ g₁) := by
    intro i hi
    simp only [gen, Finset.mem_union, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · rintro (h | ⟨x, -, rfl⟩)
      · exact h
      · exact absurd hi (by omega)
    · exact fun h => Or.inl h
  have hmem₂ : ∀ i, k₁ ≤ i → (i ∈ gen ↔ i - k₁ ∈ g₂) := by
    intro i hi
    simp only [gen, Finset.mem_union, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · rintro (h | ⟨x, hx, rfl⟩)
      · exact absurd (Finset.mem_range.1 (hs₁ h)) (by omega)
      · rwa [Nat.add_sub_cancel]
    · intro h
      exact Or.inr ⟨i - k₁, h, by omega⟩
  have c1 : g₁.card ≤ k₁ := by simpa using Finset.card_le_card hs₁
  have c2 : g₂.card ≤ k₂ := by simpa using Finset.card_le_card hs₂
  have hc : gen.card = g₁.card + g₂.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
  refine ⟨k₁ + k₂, Fl, gen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFl₁ 0 (Nat.zero_le _), h0₁]
  · rw [hFl₂ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hk₂]
  · intro i hi
    simp only [gen, Finset.mem_union, Finset.mem_map, addRightEmbedding_apply] at hi
    rw [Finset.mem_range]
    rcases hi with h | ⟨x, hx, rfl⟩
    · have := Finset.mem_range.1 (hs₁ h); omega
    · have := Finset.mem_range.1 (hs₂ hx); omega
  · rw [hc]; omega
  · rw [hc]; omega
  · intro i hi
    by_cases h : i < k₁
    · rw [hFl₁ i h.le, hFl₁ (i + 1) h]
      exact (hst₁ i h).congr (hmem₁ i h).symm
    · push Not at h
      rw [hFl₂ i h, hFl₂ (i + 1) (by omega), show i + 1 - k₁ = (i - k₁) + 1 by omega]
      exact (hst₂ (i - k₁) (by omega)).congr (hmem₂ i h).symm
end PChain
end Formalism.MainNotions.RamifiedCoefficientChains.S9
