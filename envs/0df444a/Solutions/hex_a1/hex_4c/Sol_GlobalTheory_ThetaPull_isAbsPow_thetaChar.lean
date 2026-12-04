-- Prove2me | solution 1 for GlobalTheory.ThetaPull.isAbsPow_thetaChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:49:56.107213+00:00
-- url     : https://prove2.me/submissions/94296a83-0653-4ff2-b2ae-1c263f566af8

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_c9.hex_8a.Thm_GlobalTheory_ThetaPull_thetaChar_apply
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_ThetaPull_conjAd_localIdele
import Theorems.hex_95.hex_c3.Thm_GlobalTheory_ThetaPull_conjAd_infDiag
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_Chr_HChar_val_eq
import Theorems.hex_c6.hex_15.Thm_GlobalTheory_Mem_Chr_conjPl_iff_comap
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_Mem_Chr_unif_spec
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace GlobalTheory.ThetaPull
theorem _root_.solution {χ : HChar E} {s : ℝ} (h : χ.IsAbsPow s) : (thetaChar χ).IsAbsPow (-s) := by
  have hs : ∀ v, ∃ v', conjSrc (IsCMField.complexConj E).toRingEquiv v' = v := fun v => ⟨_, conjSrc_conjSrc v⟩
  have hl : ∀ v x, (thetaChar χ).loc (conjSrc (IsCMField.complexConj E).toRingEquiv v) x =
      (χ.loc v (Units.map (conjLoc _ v).toMonoidHom x))⁻¹ := fun v x =>
    congrArg (fun y => (χ.1 y)⁻¹) (conjAd_localIdele v x)
  refine ⟨fun v => ?_, fun v => ?_, fun k => ?_⟩
  · obtain ⟨v, rfl⟩ := hs v
    intro x hx
    have hx' : IsUnitAt v (Units.map (conjLoc _ v).toMonoidHom x) := ((conjLoc_spec _ v).2.2 x.val).trans hx
    rw [hl, h.1 v _ hx', inv_one]
  · obtain ⟨v, rfl⟩ := hs v
    have e : Ideal.absNorm (conjSrc (IsCMField.complexConj E).toRingEquiv v).asIdeal = Ideal.absNorm v.asIdeal := by
      rw [(GlobalTheory.Mem.Chr.conjPl_iff_comap _ _ _).1 (conjPl_conjSrc (IsCMField.complexConj E).toRingEquiv v)]
      exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv _)
        (Ideal.map_comap_of_surjective _ (RingEquiv.surjective _) _).symm).toEquiv
    have hu : ∀ x, IsUnifAt (conjSrc (IsCMField.complexConj E).toRingEquiv v) x →
        IsUnifAt v (Units.map (conjLoc _ v).toMonoidHom x) := fun x hx => ((conjLoc_spec _ v).2.2 x.val).trans hx
    rw [HChar.val, HChar.locK, MonoidHom.comp_apply, hl, χ.val_eq (h.1 v) _ (hu _ (unif_spec _)), Units.val_inv_eq_inv_val, h.2.1, e,
      Complex.ofReal_neg, Complex.cpow_neg _ (-(s : ℂ))]
  · rw [HChar.inf, MonoidHom.comp_apply, thetaChar_apply, conjAd_infDiag, Units.val_inv_eq_inv_val]
    refine (congrArg Inv.inv (h.2.2 _)).trans ?_
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun φ _ => ?_
    have e : ‖φ (IsCMField.complexConj E (k : E))‖ = ‖φ (k : E)‖ := by
      rw [IsCMField.complexEmbedding_complexConj, Complex.norm_conj]
    rw [Complex.ofReal_neg, Complex.cpow_neg, ← e]
    rfl
end GlobalTheory.ThetaPull
