-- Prove2me | solution 1 for GlobalTheory.GLq.HCChar.hc_isChar_and_res_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:35:16.623211+00:00
-- url     : https://prove2.me/submissions/3c39d602-f603-4570-acce-8c8a1eb0cd00

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharIffCoord
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharTraceOfMul
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsListProdStatement
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepCompHomAndMul
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionCharacterRestrictionDecomp
import Theorems.hex_a2.hex_46.Thm_GlobalTheory_GLq_HCChar_sum_subgroup
import Theorems.hex_27.hex_4a.Thm_GlobalTheory_GLq_HCChar_card_ker_eq_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_84.hex_a0.Thm_GlobalTheory_GLm_IndChar_isChar_induced
import Theorems.hex_5e.hex_d5.Thm_GlobalTheory_GLm_ParBasic_par_basic
import Theorems.hex_e1.hex_0f.Thm_GlobalTheory_GLm_ParBasic_toG_val
import Theorems.hex_08.hex_af.Thm_GlobalTheory_GLm_isChar_comp_hom_and_mul
import Theorems.hex_f9.hex_5b.Thm_GlobalTheory_GLm_isChar_fibre_mean
import Theorems.hex_01.hex_58.Thm_GlobalTheory_T_exists_irr_pairs_char_prod_eq_sum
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
attribute [local simp] Formalism.L2.Host.restr_apply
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
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HCChar
namespace GlobalTheory.GLq.HCChar
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (a b n : ℕ), n = a + b →
    (∀ (α : Gn g a → ℂ) (β : Gn g b → ℂ), IsChar α → IsChar β → IsChar (hc a b α β n)) ∧
    ∀ χ : Gn g n → ℂ, IsChar χ → ∃ L : List ((Gn g a → ℂ) × (Gn g b → ℂ)),
      (∀ p ∈ L, IsIrr p.1 ∧ IsIrr p.2) ∧ ∀ x y, res a b χ x y = (L.map fun p => p.1 x * p.2 y).sum := by
  intro g _ a b n hn
  obtain ⟨⟨P, hP⟩, -, hunit, hmul, hcard, hPcard⟩ := GlobalTheory.GLm.ParBasic.par_basic g a b n hn
  obtain ⟨π, hπv⟩ : ∃ π : P →* Gn g a × Gn g b,
      ∀ p : P, π p = (toG (tl a ((p : Gn g n) : Mt g n)), toG (br a b ((p : Gn g n) : Mt g n))) :=
    ⟨blocks a b n P hP hunit hmul, fun _ => rfl⟩
  have hπ : ∀ (x : Gn g n) (hx : x ∈ P) (h₁ : Gn g a) (h₂ : Gn g b),
      π ⟨x, hx⟩ = (h₁, h₂) ↔ (tl a (x : Mt g n) = h₁ ∧ br a b (x : Mt g n) = h₂) := by
    intro x hx h₁ h₂
    have hu := hunit x ((hP x).1 hx)
    rw [hπv]
    rw [Prod.mk.injEq, Units.ext_iff, Units.ext_iff, toG_val hu.1, toG_val hu.2]
  have hsum : ∀ (f : Gn g n → ℂ) (h₁ : Gn g a) (h₂ : Gn g b),
      ∑ p : P, (if π p = (h₁, h₂) then f p else 0) =
        ∑ x : Gn g n, if InPar a (x : Mt g n) ∧ tl a (x : Mt g n) = h₁ ∧ br a b (x : Mt g n) = h₂ then f x else 0 := by
    intro f h₁ h₂
    rw [sum_subgroup]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ P
    · rw [dif_pos hx]
      have hx' := (hP x).1 hx
      by_cases h : tl a (x : Mt g n) = h₁ ∧ br a b (x : Mt g n) = h₂
      · rw [if_pos ((hπ x hx h₁ h₂).2 h), if_pos ⟨hx', h⟩]
      · rw [if_neg (fun e => h ((hπ x hx h₁ h₂).1 e)), if_neg (fun e => h e.2)]
    · rw [dif_neg hx, if_neg (fun e => hx ((hP x).2 e.1))]
  have hNP : (Nat.card P : ℂ) = ((Finset.univ.filter fun p : Gn g n => InPar a (p : Mt g n)).card : ℂ) := by
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext x; simp [hP]
  refine ⟨?_, ?_⟩
  · intro α β hα hβ
    have hφ : IsChar (fun p : P => α (π p).1 * β (π p).2) :=
      GlobalTheory.GLm.isChar_comp_hom_and_mul.2 P _ _
        (GlobalTheory.GLm.isChar_comp_hom_and_mul.1 P _ ((MonoidHom.fst _ _).comp π) α hα)
        (GlobalTheory.GLm.isChar_comp_hom_and_mul.1 P _ ((MonoidHom.snd _ _).comp π) β hβ)
    obtain ⟨V, hV⟩ := GlobalTheory.GLm.IndChar.isChar_induced (Gn g n) P _ hφ
    refine ⟨V, fun x => (hV x).trans ?_⟩
    unfold hc hcT
    dsimp only
    rw [hNP]
    refine congrArg (fun t : ℂ => (((Finset.univ.filter fun p : Gn g n => InPar a (p : Mt g n)).card : ℂ)⁻¹) * t) ?_
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y⁻¹ * x * y ∈ P
    · rw [dif_pos hy, if_pos ((hP _).1 hy), hπv]
    · rw [dif_neg hy, if_neg (fun e => hy ((hP _).2 e))]
  · intro χ hχ
    have hsurj : Function.Surjective π := by
      rintro ⟨h₁, h₂⟩
      have hpos : 0 < (Finset.univ.filter fun x : Gn g n =>
          InPar a (x : Mt g n) ∧ tl a (x : Mt g n) = (h₁ : Mt g a) ∧ br a b (x : Mt g n) = (h₂ : Mt g b)).card := by
        rw [hcard]; exact pow_pos (Fact.out : g.Prime).pos _
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hx
      have hxP := (hP x).2 hx.2.1
      refine ⟨⟨x, hxP⟩, ?_⟩
      exact (hπ x hxP h₁ h₂).2 hx.2.2
    have hχP : IsChar (fun p : P => χ p) := GlobalTheory.GLm.isChar_comp_hom_and_mul.1 P _ P.subtype χ hχ
    have hΨ := GlobalTheory.GLm.isChar_fibre_mean P (Gn g a × Gn g b) π _ hsurj hχP
    obtain ⟨L, hL, hLs⟩ := GlobalTheory.T.exists_irr_pairs_char_prod_eq_sum (Gn g a) (Gn g b) _ hΨ
    refine ⟨L, hL, fun x y => ?_⟩
    rw [← hLs x y]
    have hker : (Nat.card π.ker : ℂ) = (g : ℂ) ^ (a * b) := by
      rw [card_ker_eq_sum, Prod.one_eq_mk]
      refine Eq.trans ?_ ((hsum (fun _ => 1) 1 1).trans ?_)
      · apply Finset.sum_congr rfl; intro p _; split_ifs <;> rfl
      rw [Finset.sum_boole, hcard 1 1]
      push_cast; rfl
    unfold res
    rw [hker]
    refine congrArg (fun t : ℂ => ((g : ℂ) ^ (a * b))⁻¹ * t) ?_
    convert (hsum χ x y).symm using 2
    split_ifs <;> rfl
end GlobalTheory.GLq.HCChar
