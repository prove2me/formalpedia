-- Prove2me | solution 1 for GlobalTheory.HeckePointIdent.exists_quot_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:36:10.597381+00:00
-- url     : https://prove2.me/submissions/23b891b1-65cc-479f-990f-c31a17998e8f

import Mathlib
import Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetOfSelfDual
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKerLatticeBounds
import Definitions.hex_aa.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePoint
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_0d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionTrivialOfConjugatePlaceSelfDual
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetFrBorOfLift
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_HeckePointIdent_trForm_apply
import Theorems.hex_18.hex_2f.Thm_Formalism_HermitianLatticeCounting_P_DualLatticeIndexBis_trForm_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_dd.hex_86.Thm_Formalism_L2_Col_IsInertNbr_smul_le
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G
  ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
open GlobalTheory GlobalTheory.HeckePointIdent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
set_option maxHeartbeats 800000
namespace GlobalTheory.HeckePointIdent
theorem _root_.solution {n : ℕ} (G : Matrix (Fin n) (Fin n) E) (ξ : E) (A A' : Datum H)
    (Λ : Submodule (𝓞 E) (Fin n → E)) (φ : A.La ≃ₗ[𝓞 E] Λ)
    (hE : ∀ a b, ((A.EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (ξ * herm G (φ a : Fin n → E) (φ b)))
    (hsd : ∀ v : Fin n → E, (∀ y ∈ Λ, ∃ m : ℤ, Algebra.trace ℚ E (ξ * herm G v y) = m) ↔ v ∈ Λ)
    {p : ℕ} (hp : p ≠ 0) (gam : A.La →ₗ[𝓞 E] A'.La) (θ : A'.La →ₗ[𝓞 E] A.La) (hθ : ∀ a, θ (gam a) = (p ^ 2) • a)
    (hEF : ∀ a b, A.EF (θ a) (θ b) = (p : ℤ) ^ 2 * A'.EF a b) (P Q : Ideal (𝓞 E)) (N : ℕ)
    (h1 : (Ideal.span {(p : 𝓞 E)} * P) • (⊤ : Submodule (𝓞 E) A.La) ≤ LinearMap.range θ)
    (h2 : Q • LinearMap.range θ ≤ Ideal.span {(p : 𝓞 E)} • (⊤ : Submodule (𝓞 E) A.La))
    (h3 : Nat.card (↥(Ideal.span {(p : 𝓞 E)} • (⊤ : Submodule (𝓞 E) A.La)) ⧸
      (LinearMap.range θ).comap (Ideal.span {(p : 𝓞 E)} • (⊤ : Submodule (𝓞 E) A.La)).subtype) = N) :
    ∃ j : A'.La →ₗ[𝓞 E] (Fin n → E), Function.Injective j ∧ (∀ b, p • j b = (φ (θ b) : Fin n → E)) ∧
      (∀ a, j (gam a) = p • (φ a : Fin n → E)) ∧
      (∀ a b, ((A'.EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (ξ * herm G (j a) (j b))) ∧
      P • Λ ≤ LinearMap.range j ∧ Q • LinearMap.range j ≤ Λ ∧
      (∀ v : Fin n → E, (∀ y ∈ LinearMap.range j, ∃ m : ℤ, Algebra.trace ℚ E (ξ * herm G v y) = m) ↔
        v ∈ LinearMap.range j) ∧
      (LinearMap.range j ⊓ Λ).toAddSubgroup.relIndex Λ.toAddSubgroup = N := by
  have hp0 : (p : E) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  let j : A'.La →ₗ[𝓞 E] (Fin n → E) := (p : E)⁻¹ • (Λ.subtype ∘ₗ φ.toLinearMap ∘ₗ θ)
  have hj : ∀ b, p • j b = (φ (θ b) : Fin n → E) := fun b => by
    show p • ((p : E)⁻¹ • (φ (θ b) : Fin n → E)) = _
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hp0, one_smul]
  have hc : ∀ {u v : Fin n → E}, p • u = p • v → u = v := fun {u v} h => by
    rw [← Nat.cast_smul_eq_nsmul E, ← Nat.cast_smul_eq_nsmul E] at h
    exact smul_right_injective _ hp0 h
  have hφn : ∀ (m : ℕ) a, (φ (m • a) : Fin n → E) = m • (φ a : Fin n → E) := fun m a => by rw [map_nsmul]; rfl
  have hφs : ∀ (s : 𝓞 E) a, (φ (s • a) : Fin n → E) = s • (φ a : Fin n → E) := fun m a => by rw [map_smul]; rfl
  have hps : ∀ a : A.La, (p : 𝓞 E) • a = p • a := fun a => Nat.cast_smul_eq_nsmul _ _ _
  have hjg : ∀ a, j (gam a) = p • (φ a : Fin n → E) := fun a => hc (by rw [hj, hθ, hφn, smul_smul, sq])
  have hiso : ∀ a b, ((A'.EF a b : ℤ) : ℚ) = trForm G ξ (j a) (j b) := fun a b => by
    have e := hE (θ a) (θ b)
    rw [hEF, ← trForm_apply, ← hj, ← hj, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, nsmul_eq_mul] at e
    push_cast at e
    apply mul_left_cancel₀ (pow_ne_zero 2 hpQ)
    rw [e]; ring
  have hmemp : ∀ a : A.La, a ∈ Ideal.span {(p : 𝓞 E)} • (⊤ : Submodule (𝓞 E) A.La) ↔ ∃ b, p • b = a := fun a => by
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨b, _, e⟩ => ⟨b, (hps b).symm.trans e⟩, fun ⟨b, e⟩ => ⟨b, trivial, (hps b).trans e⟩⟩
  have hrange : ∀ a, (φ a : Fin n → E) ∈ LinearMap.range j ↔ p • a ∈ LinearMap.range θ := fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, φ.injective (Subtype.ext (by rw [← hj, e, hφn]))⟩,
      fun ⟨b, e⟩ => ⟨b, hc (by rw [hj, e, hφn])⟩⟩
  refine ⟨j, fun a b e => ?_, hj, hjg, hiso, ?_, ?_, fun v => ⟨fun hv => ?_, ?_⟩, ?_⟩
  · apply A'.unimod.1
    ext x
    have : ((A'.EF a x : ℤ) : ℚ) = A'.EF b x := by rw [hiso, hiso, e]
    exact_mod_cast this
  · refine Submodule.smul_le.2 fun s hs v hv => ?_
    obtain ⟨a, ha⟩ := φ.surjective ⟨v, hv⟩
    rw [show v = (φ a : Fin n → E) by rw [ha], ← hφs, hrange, ← hps, smul_smul]
    exact h1 (Submodule.smul_mem_smul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hs) Submodule.mem_top)
  · refine Submodule.smul_le.2 fun s hs v ⟨b, hb⟩ => ?_
    obtain ⟨a, ha⟩ := (hmemp _).1 (h2 (Submodule.smul_mem_smul hs (LinearMap.mem_range_self θ b)))
    have : s • v = (φ a : Fin n → E) := hc (by rw [← hφn, ha, hφs, ← hj, hb, smul_comm])
    rw [this]
    exact (φ a).2
  · choose f hf using fun b => hv (j b) (LinearMap.mem_range_self j b)
    have hf' : ∀ b, (f b : ℚ) = trForm G ξ v (j b) := fun b => (hf b).symm
    let f' : A'.La →+ ℤ := AddMonoidHom.mk' f fun a b => by
      have : ((f (a + b) : ℤ) : ℚ) = f a + f b := by rw [hf', hf', hf', map_add, map_add]
      exact_mod_cast this
    obtain ⟨b₀, hb₀⟩ := A'.unimod.2 f'.toIntLinearMap
    have hz : ∀ a, trForm G ξ (v - j b₀) (φ a : Fin n → E) = 0 := fun a => by
      apply mul_left_cancel₀ hpQ
      rw [mul_zero, ← nsmul_eq_mul, ← map_nsmul, ← hjg, map_sub, AddMonoidHom.sub_apply, ← hf', ← hiso, hb₀]
      exact sub_self _
    have hm : v - j b₀ ∈ Λ := (hsd _).1 fun y hy => by
      obtain ⟨a, ha⟩ := φ.surjective ⟨y, hy⟩
      exact ⟨0, by rw [show y = (φ a : Fin n → E) by rw [ha], Int.cast_zero]; exact hz a⟩
    obtain ⟨a₀, ha₀⟩ := φ.surjective ⟨_, hm⟩
    have e0 : v - j b₀ = (φ a₀ : Fin n → E) := by rw [ha₀]
    have : a₀ = 0 := by
      apply A.unimod.1
      ext x
      have : ((A.EF a₀ x : ℤ) : ℚ) = 0 := by rw [hE, ← e0]; exact hz x
      rw [map_zero]
      exact_mod_cast this
    rw [this, map_zero] at e0
    exact ⟨b₀, (sub_eq_zero.1 e0).symm⟩
  · rintro ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨_, (hiso a b).symm⟩
  · let f : A.La →+ (Fin n → E) := (Λ.subtype ∘ₗ φ.toLinearMap).toAddMonoidHom
    let m : A.La →+ A.La := nsmulAddMonoidHom p
    have e1 : Λ.toAddSubgroup = (⊤ : AddSubgroup A.La).map f := by
      ext v
      exact ⟨fun hv => ⟨φ.symm ⟨v, hv⟩, trivial, congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)⟩,
        fun ⟨a, _, e⟩ => e ▸ (φ a).2⟩
    have e2 : (Ideal.span {(p : 𝓞 E)} • (⊤ : Submodule (𝓞 E) A.La)).toAddSubgroup = (⊤ : AddSubgroup A.La).map m := by
      ext v
      exact (hmemp v).trans ⟨fun ⟨b, e⟩ => ⟨b, trivial, e⟩, fun ⟨b, _, e⟩ => ⟨b, e⟩⟩
    have e3 : (LinearMap.range j ⊓ Λ).toAddSubgroup.comap f = (LinearMap.range θ).toAddSubgroup.comap m := by
      ext a
      exact ⟨fun h => (hrange a).1 h.1, fun h => ⟨(hrange a).2 h, (φ a).2⟩⟩
    rw [e1, ← AddSubgroup.relIndex_comap, e3, AddSubgroup.relIndex_comap, ← e2, ← h3]
    rfl
end GlobalTheory.HeckePointIdent
