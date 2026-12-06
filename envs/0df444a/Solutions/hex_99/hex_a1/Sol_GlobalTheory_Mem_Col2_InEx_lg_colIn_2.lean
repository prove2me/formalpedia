-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.InEx.lg_colIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:47:58.35852+00:00
-- url     : https://prove2.me/submissions/025cb006-2cb5-4635-86e0-2cabb6657fd3

import Mathlib
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_a2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisGe
import Definitions.hex_c2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTwistOfIsDelta
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmInverseHalfDifferentMulRelativeDifferent
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonField
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Definitions.hex_aa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntMulMemInvHalfDifferent
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_c2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnInputAssembled
import Theorems.hex_90.hex_92.Thm_GlobalTheory_Mem_Col2_InEx_exists_holds
import Theorems.hex_55.hex_27.Thm_GlobalTheory_Mem_Col2_InEx_exists_colIn
import Theorems.hex_38.hex_2f.Thm_GlobalTheory_Mem_Col2_InEx_mem_avoid_of_dvd
import Theorems.hex_ae.hex_54.Thm_GlobalTheory_Mem_Col2_InEx_isTwist_of_mem_set
import Theorems.hex_f4.hex_b2.Thm_GlobalTheory_Mem_Col2_InEx_of_over
import Theorems.hex_2f.hex_87.Thm_GlobalTheory_Mem_Col2_InEx_valuesIn_of
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_e6.hex_34.Thm_GlobalTheory_JetConj_JetRel_of_pow
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_b0.hex_87.Thm_GlobalTheory_Mem_Base_mem_LL0C
import Theorems.hex_8c.hex_7b.Thm_GlobalTheory_Mem_Base_mem_LLC
import Theorems.hex_d1.hex_68.Thm_GlobalTheory_Mem_DatHecke_exists_gen
import Theorems.hex_18.hex_d7.Thm_GlobalTheory_Mem_FrameVal_frame_values
import Theorems.hex_ee.hex_16.Thm_GlobalTheory_Mem_PerField_exists_fieldOK
import Theorems.hex_81.hex_09.Thm_GlobalTheory_Mem_Top_TwFin_tw_fin
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_b2.hex_dc.Thm_GlobalTheory_TamePow_exists_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain GlobalTheory.Mem.Col2
open Formalism.L2.Col (IsSel QE rowSG qOf XiUnitAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.InEx
namespace GlobalTheory.Mem.Col2.InEx
theorem _root_.solution (K : Ctx) : large₂ K fun B f T =>
    (∀ (X : PreX B.toPre), Oriented X f.P → ∀ sel, IsSel B.fields sel → ∀ J : AmbIn B.host, J.Ok →
      ∃ I : ColIn B X, I.Ok ∧ I.C = f ∧ I.S = avoid B.toPre ∧ Set.range I.xi = T.set f ∧ I.sel = sel ∧ I.J = J ∧
        ∀ a, (I.cst a).M = B.R.m ∧ (I.cst a).A = B.R.m ∧ (I.cst a).B = B.R.m ∧
          ∀ P, P.1 ∉ (B.primes X).vGs → (I.cst a).D P = 2 * B.R.m) ∧
    (∀ C W V S N G, ValLL0 (assemble B C W V S N G) (Fr.at ⟨B, C, W, V, S, N, G⟩ f)) ∧
    GlobalTheory.Mem.Per.FieldOK B.host B.embLL B.embE := by
  classical
  choose M hM _ _ m1 m2 m3 m4 m5 _ using fun (B : Pre) (f : Top.Fr B) =>
    FrameVal.frame_values B.R B.host _ f fun j τ => (B.hc τ).e_int j
  choose α hα gα using fun (B : Pre) (f : Top.Fr B) => @DatHecke.exists_gen (M B f) (hM B f)
  choose M' hM' _ hok using fun B : Pre => PerField.exists_fieldOK B.R B.host ⊥ inferInstance
  choose β hβ gβ using fun B : Pre => @DatHecke.exists_gen (M' B) (hM' B)
  choose r hr using fun q : ℕ => IsAlgClosed.exists_pow_nat_eq (q : ℂ) (n := 2) two_pos
  choose Z hZ gZ using fun (B : Pre) (Ξ : Set (HChar B.host.E)) => exists_holds (2 * B.R.m) Ξ
  refine ⟨fun B f _ => {α B f}, fun _ _ _ _ => ∅, fun _ _ _ _ _ => ∅,
    fun B _ _ _ Ξ => insert (β B) (Z B Ξ ∪ Finset.univ.image fun k => r (B.host.g k)), fun B f _ z hz => ?_,
    fun B f _ _ Ξ z hz => ?_, fun B f T hO hH _ _ => ?_⟩
  · rw [Finset.mem_singleton.1 hz]
    exact hα B f
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hβ B
    rcases Finset.mem_union.1 hz with h | h
    · exact hZ B Ξ z h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact IsAlgebraic.of_pow two_pos (by rw [hr]; exact isAlgebraic_nat _)
  obtain ⟨x, hx, ex⟩ := B.mem_LL0C.1 (hH.1 _ (Finset.mem_singleton_self _))
  have i0 := gα B.toPre f B.LL0 (B.embLL.comp B.LL0.val.toRingHom) ⟨⟨x, hx⟩, ex⟩
  have i1 := gα B.toPre f B.LL B.embLL ⟨x, ex⟩
  have h2 : ∀ z ∈ _, ∃ x, B.embLL x = z := fun z hz => B.mem_LLC.1 (hH.2 z hz)
  refine ⟨fun X hX sel hsel J hJ => ?_, fun C W V S N G => ?_,
    hok B.toPre B.LL B.embLL B.embE B.embE_φ₀ (gβ B.toPre B.LL B.embLL (h2 _ (Finset.mem_insert_self _ _)))⟩
  · have hf := (TwFin.tw_fin B f T).1
    have ht := isTwist_of_mem_set B f T
    refine exists_colIn B X f hX (of_over hO).1 (of_over hO).2 (avoid B.toPre)
      (fun u => ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Exists.intro u rfl))))), B.T_ne_pde u⟩)
      (fun i => ⟨Or.inr (Or.inl (Exists.intro i rfl)), (B.host.pde_ne_g i).1.symm, (B.host.pde_ne_g i).2.symm⟩)
      (fun _ hp h => mem_avoid_of_dvd _ hp h)
      _ hf (.inl (.inl rfl)) (.inl (.inr (.inl rfl))) (.inl (.inr (.inr rfl))) ht
      (fun ξ hξ => gZ B.toPre _ hf B.LL B.embLL
        (fun z hz => h2 z (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))) ξ hξ (ht ξ hξ).1)
      (fun j => valuesIn_of (m1 _ f j) _ i1) (valuesIn_of (m2 _ f) _ i1) (fun i => ?_) sel hsel J hJ
    obtain ⟨s, hs⟩ := h2 _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    exact ⟨s, B.embLL.injective (by rw [map_pow, hs, hr, map_natCast])⟩
  · exact ⟨fun j => valuesIn_of (m1 _ f j) _ i0, valuesIn_of (m2 _ f) _ i0, valuesIn_of (m3 _ f) _ i0,
      valuesIn_of (m4 _ f) _ i0, valuesIn_of (m5 _ f) _ i0⟩
end GlobalTheory.Mem.Col2.InEx
