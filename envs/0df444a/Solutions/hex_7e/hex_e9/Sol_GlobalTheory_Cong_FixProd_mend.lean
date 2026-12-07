-- Prove2me | solution 1 for GlobalTheory.Cong.FixProd.mend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:42:22.882797+00:00
-- url     : https://prove2.me/submissions/76616a83-637c-4f8e-a30d-bb8c6fa5057c

import Mathlib
import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_a7.hex_a5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_b8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLocalIntegralPointsMemOpenSubgroupDefi
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorFixedByProductLocalLevels
import Theorems.hex_52.hex_94.Thm_GlobalTheory_Cong_FixProd_rU_mul
import Theorems.hex_28.hex_71.Thm_GlobalTheory_Cong_FixProd_locU_le_finU
import Theorems.hex_32.hex_01.Thm_GlobalTheory_Cong_FixProd_avg_apply
import Theorems.hex_2f.hex_74.Thm_GlobalTheory_Cong_FixProd_avg_comm
import Theorems.hex_ad.hex_ac.Thm_GlobalTheory_Cong_FixProd_avg_of_fixed
import Theorems.hex_7f.hex_24.Thm_GlobalTheory_Cong_FixProd_avg_fixed
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_e8.hex_f6.Thm_GlobalTheory_CuspGeneric_avg_comm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_5e.hex_98.Thm_GlobalTheory_DefU_LocRet_commute_ret
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_07.hex_20.Thm_GlobalTheory_LocDict_Lifts_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL
noncomputable section
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.FixProd
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace GlobalTheory.Cong.FixProd
theorem _root_.solution (U : Submodule ℂ (UA E a → ℂ)) (hU : IsAutRepU U) (w : HeightOneSpectrum (𝓞 E))
    (K : Subgroup (UA E a)) (hKw : K ≤ locU a w) (hKc : IsCompact (K : Set (UA E a)))
    {φw : UA E a → ℂ} (hφwU : φw ∈ U) (hφw0 : φw ≠ 0) (hφwK : ∀ k ∈ K, RU E a k φw = φw)
    {φ : UA E a → ℂ} (hφU : φ ∈ U) (hφ0 : φ ≠ 0) :
    ∃ ψ ∈ U, ψ ≠ 0 ∧ (∀ k ∈ K, RU E a k ψ = ψ) ∧
      ∀ y : UA E a, (∀ x ∈ locU a w, Commute y x) → RU E a y φ = φ → RU E a y ψ = ψ := by
  classical

  let S := Submodule.span ℂ (Set.range fun g : UA E a => RU E a g φ)
  have hSU : S ≤ U := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hU.stable g φ hφU)
  have hSst : ∀ x, ∀ f ∈ S, RU E a x f ∈ S := by
    intro x f hf
    have : S ≤ S.comap (RU E a x) := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      show RU E a x (RU E a g φ) ∈ S
      rw [← rU_mul]
      exact Submodule.subset_span ⟨_, rfl⟩)
    exact this hf
  have hφS : φ ∈ S := by
    have h1 : RU E a 1 φ = φ := by rw [map_one]; rfl
    rw [← h1]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hSeq : S = U := by
    rcases hU.irred S hSU hSst with h | h
    · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ hφS)) hφ0
    · exact h
  have hφwS : φw ∈ S := hSeq ▸ hφwU
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hφwS

  let r : UA E a → UA E a := fun g => (GlobalTheory.DefU.LocRet.ret w a g : UA E a)
  have hr : ∀ g, r g ∈ locU a w := fun g => (GlobalTheory.DefU.LocRet.ret w a g).2
  have hd : ∀ g, ∀ x ∈ locU a w, Commute ((r g)⁻¹ * g) x := fun g x hx =>
    GlobalTheory.DefU.LocRet.commute_ret g ⟨x, hx⟩
  have hsplit : ∀ g, RU E a g φ = RU E a ((r g)⁻¹ * g) (RU E a (r g) φ) := by
    intro g
    rw [← rU_mul, (hd g (r g) (hr g)).eq, mul_inv_cancel_left]

  have hKf : K ≤ finU E a := hKw.trans (locU_le_finU w)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let K' : Subgroup K :=
    { carrier := {k | ∀ g ∈ c.support, RU E a (k : UA E a) (RU E a (r g) φ) = RU E a (r g) φ}
      mul_mem' := fun {x y} hx hy g hg => by
        show RU E a ((x : UA E a) * (y : UA E a)) _ = _
        rw [rU_mul, hy g hg, hx g hg]
      one_mem' := fun g _ => by
        show RU E a 1 _ = _
        rw [map_one]; rfl
      inv_mem' := fun {x} hx g hg => by
        have h := hx g hg
        show RU E a ((x : UA E a)⁻¹) _ = _
        calc _ = RU E a ((x : UA E a)⁻¹) (RU E a (x : UA E a) (RU E a (r g) φ)) := by rw [h]
          _ = _ := by rw [← rU_mul, inv_mul_cancel, map_one]; rfl }
  have hK'o : IsOpen (K' : Set K) := by
    have e : (K' : Set K) =
        ⋂ g ∈ c.support, {k : K | RU E a (k : UA E a) (RU E a (r g) φ) = RU E a (r g) φ} := by
      ext k
      rw [Set.mem_iInter₂]
      rfl
    rw [e]
    refine isOpen_biInter_finset fun g _ => ?_
    have ho := (hU.aut _ (hU.stable (r g) φ hφU)).level
    have hcont : Continuous fun k : K => (⟨(k : UA E a), hKf k.2⟩ : finU E a) :=
      continuous_subtype_val.subtype_mk _
    exact ho.preimage hcont
  haveI : Finite (K ⧸ K') := Subgroup.quotient_finite_of_isOpen K' hK'o
  letI : Fintype (K ⧸ K') := Fintype.ofFinite _
  have hA : avg K K' φw = c.sum fun g b => b • RU E a ((r g)⁻¹ * g) (avg K K' (RU E a (r g) φ)) := by
    rw [← hc, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, hsplit g, avg_comm K K' (fun k hk => hd g k (hKw hk))]
  by_cases h0 : ∀ g ∈ c.support, avg K K' (RU E a (r g) φ) = 0
  · exfalso
    have hz : avg K K' φw = 0 := by
      rw [hA, Finsupp.sum]
      exact Finset.sum_eq_zero fun g hg => by rw [h0 g hg, map_zero, smul_zero]
    rw [avg_of_fixed K K' hφwK] at hz
    have hcard : (Fintype.card (K ⧸ K') : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(QuotientGroup.mk 1 : K ⧸ K')⟩).ne'
    exact hφw0 ((smul_eq_zero.1 hz).resolve_left hcard)
  · push_neg at h0
    obtain ⟨g, hg, hne⟩ := h0
    refine ⟨avg K K' (RU E a (r g) φ), ?_, hne, ?_, ?_⟩
    · rw [avg_apply]
      exact Submodule.sum_mem _ fun q _ => hU.stable _ _ (hU.stable _ _ hφU)
    · exact avg_fixed K K' (fun k hk => hk g hg)
    · intro y hy hyφ
      rw [← avg_comm K K' (fun k hk => hy k (hKw hk)), ← rU_mul, (hy (r g) (hr g)).eq, rU_mul, hyφ]
end GlobalTheory.Cong.FixProd
