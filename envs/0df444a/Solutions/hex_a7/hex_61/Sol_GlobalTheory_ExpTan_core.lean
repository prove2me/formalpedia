-- Prove2me | solution 1 for GlobalTheory.ExpTan.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:36:51.818904+00:00
-- url     : https://prove2.me/submissions/c9d37c66-8e24-404f-83c9-1dbc76ec673e

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRepresents
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsDerivAtOfSurjective
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Theorems.hex_cf.hex_e2.Thm_GlobalTheory_ExpTan_isDerivAt_smul
import Theorems.hex_87.hex_d7.Thm_GlobalTheory_ExpTan_isDerivAt_add
import Theorems.hex_a3.hex_33.Thm_GlobalTheory_ExpTan_eq_of_isDerivAt
import Theorems.hex_99.hex_63.Thm_GlobalTheory_ExpTan_isZero_unique
import Theorems.hex_d1.hex_b0.Thm_GlobalTheory_ExpTan_isZero_one
import Theorems.hex_3e.hex_8d.Thm_GlobalTheory_ExpTan_isZero_iff_eq_one
import Theorems.hex_d0.hex_02.Thm_GlobalTheory_ExpTan_IsJet_unique
import Theorems.hex_a5.hex_b3.Thm_P2M_GlobalTheory_ExpTan_exists_isDerivAt__98ff7e136dce
import Theorems.hex_67.hex_22.Thm_GlobalTheory_ExpTan_isJet_iff
import Theorems.hex_09.hex_94.Thm_GlobalTheory_ExpTan_gtTanR_iff
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_0c.hex_4b.Thm_GlobalTheory_ExpTan_exists_model
import Theorems.hex_09.hex_d9.Thm_GlobalTheory_ExpTan_le_wchart_iff
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_25.hex_7f.Thm_GlobalTheory_HolHomOnto_exists_isDerivAt_of_surjective
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_HolHom_holAt_of_isHolTo
import Theorems.hex_88.hex_e6.Thm_GlobalTheory_HolHom_isDerivAt_constVec_iff
import Theorems.hex_03.hex_87.Thm_GlobalTheory_HolHom_isHolTo_of_holAt
import Theorems.hex_61.hex_3c.Thm_GlobalTheory_HolHom_map_zero_eq_one
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_18.hex_f1.Thm_GlobalTheory_TorusExt_isZero_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_d7.hex_08.Thm_GlobalTheory_TorusModel_exists_model
import Theorems.hex_c8.hex_88.Thm_GlobalTheory_TorusModel_isAdd_unique
import Theorems.hex_cd.hex_0b.Thm_GlobalTheory_TorusModel_isPull_unique
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2c.hex_47.Thm_P2M_GlobalTheory_ConstTanRed_comp_gt_T_cc023716ebeb
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTan
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HolHom GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {D : DegPre ℂ} {y : Sp ℂ ⟶ Sp ℂ} {g : ℕ}
variable {H : Over (Sp ℂ)} [GrpObj H] {Φ : ∀ T, (T ⟶ H) ≃ GtPt D T} {e : (Fin g → ℂ) → (Over.mk y ⟶ H)}
namespace GlobalTheory.ExpTan
theorem _root_.solution (hG : GlobalFnsSt) (hy : y = 𝟙 _) (ex : (Fin g → ℂ) → GtPt D (Over.mk y))
    (add : ∀ z z', (ex z).IsAdd (ex z') (ex (z + z'))) (onto : Function.Surjective ex)
    (hb : IsHolTo Set.univ (fun z => (show Sp ℂ ⟶ _ from (ex z).b.left)))
    (hs : ∀ x j, DifferentiableOn ℂ (fun z => coordVal (ex z) x j)
      {z | ⊤ ≤ LB.wchart D.P.L (DegPre.gtφT D _ (ex z).b x) j})
    (ker : {z | (ex z).IsZero}.Countable) :
    (∀ ν, GtTanR ν → ∃! z₀, IsJet ex ν z₀) ∧ (∀ z₀, ∃! ν, IsJet ex ν z₀) ∧ (∀ ν z₀, IsJet ex ν z₀ → GtTanR ν) ∧
      ∀ (m : ℕ) (cf : Fin m → ℂ) (v : Fin m → GtPt D (epsR ℂ)) (z : Fin m → (Fin g → ℂ)) ν,
        (∀ i, IsJet ex (v i) (z i)) → (GtComb cf v ν ↔ IsJet ex ν (∑ i, cf i • z i)) := by
  subst hy
  obtain ⟨H, _, Φ, hsm, hΦ, hH⟩ := exists_model hG D
  obtain ⟨e, rfl⟩ : ∃ e : (Fin g → ℂ) → (Over.mk (𝟙 (Sp ℂ)) ⟶ H), ex = fun z => Φ _ (e z) :=
    ⟨fun z => (Φ _).symm (ex z), funext fun z => ((Φ _).apply_symm_apply _).symm⟩
  have he : ∀ z w, e (z + w) = e z * e w := fun z w => (Φ _).injective (isAdd_unique (add z w) (hΦ.2 _ _ _))
  have he0 : e 0 = 1 := map_zero_eq_one he
  have hol : ∀ z, HolAt (fun z => (e z).left) z := fun z => by
    refine hH _ _ e z (holAt_of_isHolTo hb (Set.mem_univ z)) fun χ j hj => (hs χ j).differentiableAt ?_
    have key : ∀ t, ⊤ ≤ LB.wchart D.P.L (DegPre.gtφT D _ (Φ _ (e t)).b χ) j ↔
        ⊤ ≤ (Φ _ (e t)).b.left ⁻¹ᵁ LB.wchart D.P.L (DegPre.gtφT D _ (𝟙 D.P.A) χ) j := fun t => by
      rw [← le_wchart_iff, funext (ConstTanRed.comp_gtφT D (Φ _ (e t)).b _ _ (Category.comp_id _) χ)]
    exact (holAt_of_isHolTo hb (Set.mem_univ z) _ ((key z).1 hj)).1.mono fun t ht => (key t).2 ht
  have hol' : IsHolTo Set.univ (fun z => (show Sp ℂ ⟶ _ from (e z).left)) :=
    isHolTo_of_holAt isOpen_univ fun z _ => hol z
  have iff := isJet_iff hΦ rfl (hol 0)
  have ex₁ : ∀ w, ∃ ν, IsJet (fun z => Φ _ (e z)) ν w := fun w =>
    let ⟨v, hv⟩ := exists_isDerivAt' rfl (hol 0) w
    ⟨_, (iff v w).2 hv⟩
  refine ⟨fun ν hν => ?_, fun w => existsUnique_of_exists_of_unique (ex₁ w) fun _ _ => IsJet.unique,
    fun ν w h => ?_, fun m cf v z ν hv => ?_⟩
  · obtain ⟨v, rfl⟩ := (Φ _).surjective ν
    obtain ⟨w, hw⟩ := GlobalTheory.HolHomOnto.exists_isDerivAt_of_surjective H _ rfl hsm g e he
      (fun x => let ⟨z, hz⟩ := onto (Φ _ x); ⟨z, (Φ _).injective hz⟩) hol' v.left (Over.w v)
      (((gtTanR_iff hΦ v).1 hν).trans (by rw [he0]))
    refine ⟨w, (iff v w).2 hw, fun w' h' => by_contra fun hne => ?_⟩
    have h₁ : ∀ t : ℂ, t • (w' - w) ∈ {z | (Φ _ (e z)).IsZero} := fun t => by
      refine (isZero_iff_eq_one hΦ _).2 (mul_right_cancel (b := e (t • w)) ?_)
      rw [← he, _root_.one_mul, ← smul_add, sub_add_cancel]
      exact eq_of_isDerivAt he hol' ((iff v w').1 h') hw t
    have h₂ : (Set.univ : Set ℂ).Countable :=
      (ker.preimage_of_injOn (f := fun t : ℂ => t • (w' - w))
        (smul_left_injective ℂ (sub_ne_zero.2 hne)).injOn).mono fun t _ => h₁ t
    exact not_countable_complex h₂
  · obtain ⟨v, rfl⟩ := (Φ _).surjective ν
    exact (gtTanR_iff hΦ v).2 (((iff v w).1 h).1.trans (congrArg (fun q => q.left) he0))
  · have zero : ∀ p : GtPt D (epsR ℂ), p.IsZero → IsJet (fun z => Φ _ (e z)) p 0 := fun p hp => by
      rw [isZero_unique hp (isZero_one hΦ _), iff]
      have : (1 : epsR ℂ ⟶ H).left = constVec (e 0).left := by
        rw [he0]
        exact congrArg (fun q : epsR ℂ ⟶ H => q.left) (MonObj.comp_one
          (Over.homMk (spMap (algebraMap ℂ (DualNumber ℂ))) (Category.comp_id _) : epsR ℂ ⟶ Over.mk (𝟙 (Sp ℂ)))).symm
      rw [this]
      exact isDerivAt_constVec_iff.2 fun _ _ _ => map_zero _
    have plus : ∀ p p' p'' w w', IsJet (fun z => Φ _ (e z)) p w → IsJet (fun z => Φ _ (e z)) p' w' →
        (GtPt.IsAdd p p' p'' ↔ IsJet (fun z => Φ _ (e z)) p'' (w + w')) := fun p p' p'' w w' h h' => by
      obtain ⟨a, rfl⟩ := (Φ _).surjective p
      obtain ⟨a', rfl⟩ := (Φ _).surjective p'
      have h₁ := (iff _ _).2 (isDerivAt_add he (hol 0) (Category.comp_id _).symm ((iff _ _).1 h) ((iff _ _).1 h'))
      exact ⟨fun q => isAdd_unique (hΦ.2 _ a a') q ▸ h₁, fun q => h₁.unique q ▸ hΦ.2 _ a a'⟩
    have scale : ∀ (c : ℂ) p p' w, IsJet (fun z => Φ _ (e z)) p w →
        (GtPt.IsPull (spMap (epsScaleR c)) p p' ↔ IsJet (fun z => Φ _ (e z)) p' (c • w)) := fun c p p' w h => by
      obtain ⟨a, rfl⟩ := (Φ _).surjective p
      let κ : epsR ℂ ⟶ epsR ℂ := Over.homMk (spMap (epsScaleR c)) (by
        show spMap (epsScaleR c) ≫ spMap (algebraMap ℂ (DualNumber ℂ)) = spMap (algebraMap ℂ (DualNumber ℂ))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg spMap (RingHom.ext fun x => (TrivSqZeroExt.map _).commutes x))
      have h₁ := (iff (κ ≫ a) _).2 (isDerivAt_smul ((iff _ _).1 h) c)
      exact ⟨fun q => isPull_unique (k := κ) (hΦ.1 _ _ κ a) q ▸ h₁, fun q => h₁.unique q ▸ hΦ.1 _ _ κ a⟩
    let ps : Fin (m + 1) → (Fin g → ℂ) := Fin.partialSum fun i => cf i • z i
    have hl : ps (Fin.last m) = ∑ i, cf i • z i := by
      simp only [ps, Fin.partialSum, Fin.val_last]
      rw [List.take_of_length_le (by simp), List.sum_ofFn]
    constructor
    · rintro ⟨u, p, hu, h₀, hp, rfl⟩
      rw [← hl]
      refine Fin.induction (motive := fun k => IsJet (fun z => Φ _ (e z)) (p k) (ps k)) ?_ (fun i ih => ?_) _
      · simpa only [ps, Fin.partialSum_zero] using zero _ h₀
      · simpa only [ps, Fin.partialSum_succ] using (plus _ _ _ _ _ ih ((scale _ _ _ _ (hv i)).1 (hu i))).1 (hp i)
    · intro h
      choose J hJ using ex₁
      refine ⟨fun i => J (cf i • z i), fun k => J (ps k), fun i => (scale _ _ _ _ (hv i)).2 (hJ _), ?_,
        fun i => (plus _ _ _ _ _ (hJ _) (hJ _)).2 ?_, (hJ _).unique (hl ▸ h)⟩
      · have := (zero _ (isZero_one hΦ _)).unique (hJ 0)
        simp only [ps, Fin.partialSum_zero, ← this]
        exact isZero_one hΦ _
      · simpa only [ps, Fin.partialSum_succ] using hJ (ps i.succ)
end GlobalTheory.ExpTan
