-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.unfoldC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:41:35.054859+00:00
-- url     : https://prove2.me/submissions/70e2fc35-984a-4fb7-9f2b-dd54b6e79ab3

import Definitions.hex_88.hex_20.Def_Development_WeilBound_ThetaLifts_LatticeBasics_Unfold0
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_57.hex_c3.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_UnipUGood
import Definitions.hex_9c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingZeroMeanNormalizedSubgroup
import Definitions.hex_4c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumSetIntegralFundamentalDomainEqZeroByOrbits
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_26.hex_5b.Thm_GlobalTheory_OrbitUnfold_tsum_setIntegral_eq_zero
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_ThK_Dbl_IsEmb_rat
import Theorems.hex_2a.hex_02.Thm_GlobalTheory_ThK_Dbl_Law_rat
import Theorems.hex_4f.hex_bf.Thm_GlobalTheory_ThK_Dbl_Law_rmul_eq
import Theorems.hex_f6.hex_40.Thm_GlobalTheory_ThK_Dbl_continuous_detInv
import Theorems.hex_bb.hex_fb.Thm_GlobalTheory_ThK_Dbl_countable_ratU
import Theorems.hex_52.hex_40.Thm_GlobalTheory_ThK_Dbl_detInv_mul
import Theorems.hex_bd.hex_12.Thm_GlobalTheory_ThK_Dbl_detInv_rat
import Theorems.hex_b9.hex_0f.Thm_GlobalTheory_ThK_Dbl_mem_parabolic_GL2_iff
import Theorems.hex_68.hex_5d.Thm_GlobalTheory_ThK_Dbl_mem_stab
import Theorems.hex_ad.hex_82.Thm_GlobalTheory_ThK_Dbl_neg_iff
import Theorems.hex_8f.hex_f4.Thm_GlobalTheory_ThK_Dbl_norm_detInv
import Theorems.hex_85.hex_88.Thm_GlobalTheory_ThK_Dbl_ratE_inj
import Theorems.hex_cc.hex_95.Thm_GlobalTheory_UnfoldNormal_unfold_zero_mean
import Theorems.hex_a8.hex_a1.Thm_P2M_GlobalTheory_ThK_Dbl_Law_diag__9055cc9b790f
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {χ : Chr F E} {z : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
end GlobalTheory.ThK.Dbl
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {χ : Chr F E} {z : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
end GlobalTheory.ThK.Dbl
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {χ : Chr F E} {z : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
end GlobalTheory.ThK.Dbl
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {χ : Chr F E} {z : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
open Classical
theorem solution (hO : OffOpen) (hU : PositivityTheory.ThKEnd.Grp.UnipUGood) {B : Base F E} {r s : ℕ} (hB : B.IsGood σ) (hY : Y.IsSkew σ B r s)
    (d0 : Y.J.det ≠ 0) [LocallyCompactSpace (UA σ Y.J)] [SecondCountableTopology (UA σ Y.J)] [T2Space (UA σ Y.J)]
    (hχ : IsHecke F E χ) (he : ∀ h h', IsEmb h h' (e (h, h'))) (ce : Continuous e) (cf : Continuous f) (hf : Law χ z f)
    {Ê : G2 σ Y → ℂ} (hs : ∀ x, HasSum (eisTerm f x) (Ê x)) {μ : Measure (UA σ Y.J)} {D : Set (UA σ Y.J)} (hμ : μ.IsHaarMeasure)
    (hD : IsFundamentalDomain (ratU σ Y.J) D μ) (hi : Integrable (fun g => f (e (1, g))) μ) {φ : UA σ Y.J → ℂ} (hφ : IsRapid φ)
    (hc : IsCusp Y φ) (h : UA σ Y.J) (hfin : ∑' q : Cos σ Y, ∫⁻ x in D, ‖eisTerm f (e (h, x)) q * detInv χ x * φ x‖ₑ ∂μ ≠ ⊤) :
    ∫ h' in D, Ê (e (h, h')) * detInv χ h' * φ h' ∂μ = ∫ g, f (e (1, g)) * detInv χ g * φ (h * g) ∂μ := by
  haveI := countable_ratU (σ := σ) (Y := Y)
  haveI := GlobalTheory.Doubling.isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  haveI : Countable (rat2 σ Y) := by
    haveI : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.toEquiv.symm
    haveI : Countable (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) := inferInstanceAs (Countable (_ → _ → E))
    haveI : Countable (GL (Fin n ⊕ Fin n) E) := Units.val_injective.countable
    exact (Set.countable_range (Matrix.GeneralLinearGroup.map (n := Fin n ⊕ Fin n) (inclR (F := F) (E := E) (AF F)))).preimage
      Subtype.val_injective
  letI := cosAct he
  let T : Cos σ Y → UA σ Y.J → ℂ := fun q x => eisTerm f (e (h, x)) q * detInv χ x * φ x
  have cK : ∀ q, Continuous fun x => eisTerm f (e (h, x)) q * detInv χ x := fun q =>
    (cf.comp (continuous_const.mul (ce.comp (Continuous.prodMk_right h)))).mul (continuous_detInv hχ)
  have cT : ∀ q, Continuous (T q) := fun q => (cK q).mul hφ.1
  have sa : Summable fun q => ∫ x in D, T q x ∂μ := Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun q =>
    toReal_enorm (∫ x in D, T q x ∂μ) ▸ ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hfin q) (enorm_integral_le_lintegral_enorm _)
  have nd : ∀ (δ : ratU σ Y.J) q, Neg e (δ • q) ↔ Neg e q := fun δ q => by
    rw [neg_iff he, neg_iff he]
    have k : ∀ (δ η : ratU σ Y.J), δ • (Quotient.mk _ (ratE he η) : Cos σ Y) = Quotient.mk _ (ratE he (η * δ⁻¹)) := fun δ η =>
      congrArg (Quotient.mk _) (Subtype.ext (by simp [ratE, ← map_mul]))
    exact not_congr ⟨fun ⟨η, hη⟩ => ⟨η * δ⁻¹⁻¹, by rw [← k, hη, inv_smul_smul]⟩, fun ⟨η, hη⟩ => ⟨η * δ⁻¹, by rw [← k, hη]⟩⟩
  have neg : ∑' q, ∫ x in D, (if Neg e q then T q x else 0) ∂μ = 0 := by
    refine GlobalTheory.OrbitUnfold.tsum_setIntegral_eq_zero _ μ (ratU σ Y.J) (Cos σ Y) D hD (fun q x => if Neg e q then T q x else 0)
      (fun q => by split_ifs; exacts [(cT q).measurable, measurable_const]) (fun δ q x => ?_)
      (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun q => lintegral_mono fun x => by split_ifs; exacts [le_rfl, by simp]))
      fun q 𝓖 h𝓖 ig => ?_
    · rw [nd]
      refine if_congr Iff.rfl ?_ rfl
      change eisTerm f _ (rmul _ q) * _ * _ = _
      rw [hf.rmul_eq hχ, detInv_mul, detInv_rat hχ δ.2, one_mul, hφ.2.1 _ δ.2]
      simp [T, ratE, ← map_mul]
    by_cases hq : Neg e q
    swap
    · simp [hq]
    simp only [if_pos hq] at ig ⊢
    obtain ⟨U, u1, u2, u3, u4⟩ := hO F E σ B n Y r s hB hY e he _ q.out.2 hq
    obtain ⟨g, -⟩ := hU F E σ hB.cm n Y (.inr hY.skew) d0 U
    obtain ⟨κ, 𝓜, k1, k2, k3⟩ := g.ex
    have st := mem_stab he q
    have mv : ∀ δ x, q.out.1 * e (h, δ * x) = q.out.1 * e (1, δ) * q.out.1⁻¹ * (q.out.1 * e (h, x)) := fun δ x => by
      simp [mul_assoc, ← map_mul]
    refine GlobalTheory.UnfoldNormal.unfold_zero_mean _ μ _ (unipU σ Y U) (Set.Countable.mono (fun x hx => ((st x).1 hx).1)
      (Set.countable_coe_iff.1 countable_ratU)).to_subtype g.closed (fun δ hδ => u4 δ ((st δ).1 hδ).1 ((st δ).1 hδ).2) κ 𝓜 k1 ?_
      (by simp [k3]) _ φ (cK q).measurable hφ.1.measurable (fun m hm x => ?_) (fun δ hδ x => ?_)
      (fun δ hδ => hφ.2.1 δ ((st δ).1 hδ).1) (hc U u1 u2 κ 𝓜 k1 k2) 𝓖 h𝓖 ig
    · refine (Subgroup.ext fun m => ?_ : (ratU σ Y.J).subgroupOf (unipU σ Y U) =
        ((MulAction.stabilizer (ratU σ Y.J) q).map (ratU σ Y.J).subtype).subgroupOf (unipU σ Y U)) ▸ k2
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, st]
      exact ⟨fun h => ⟨h, mem_parabolic_GL2_iff.2 ((u3 m m.2).imp fun _ => And.left)⟩, And.left⟩
    · obtain ⟨t, t1, t2, t3⟩ := u3 m hm
      simp only [eisTerm]
      rw [mv, hf _ t _ t1, t2, detInv_mul, detInv, t3]; simp
    · simp only [eisTerm]
      rw [mv, hf.rat hχ ((st δ).1 hδ).2 (mul_mem (mul_mem q.out.2 ((he _ _).rat (one_mem _) ((st δ).1 hδ).1)) (inv_mem q.out.2)),
        detInv_mul, detInv_rat hχ ((st δ).1 hδ).1, one_mul]
  obtain ⟨C, hC⟩ := hφ.2.2 0
  let k : UA σ Y.J → ℂ := fun g => f (e (1, g)) * detInv χ g * φ (h * g)
  have ik : Integrable k μ := by
    simp only [k, mul_assoc]
    exact hi.mul_bdd (c := C) ((continuous_detInv hχ).mul (hφ.1.comp (continuous_const_mul h))).aestronglyMeasurable
      (.of_forall fun g => by simpa [norm_detInv] using hC (h * g))
  have op : ∀ δ : ratU σ Y.J, ∀ x, T (Quotient.mk _ (ratE he δ)) x = k (h⁻¹ * (δ • x)) := fun δ x => by
    simp only [k, T, hf.out hχ, ratE, Subgroup.smul_def, smul_eq_mul]
    rw [← Law.diag' hf d0 he h (e (1, h⁻¹ * _)), ← map_mul, ← map_mul, detInv_mul, detInv_mul, detInv_rat hχ δ.2, mul_inv_cancel_left,
      hφ.2.1 _ δ.2]
    have : detInv χ h * detInv χ h⁻¹ = 1 := by rw [← detInv_mul, mul_inv_cancel, detInv_rat hχ (one_mem _)]
    simp only [Prod.mk_mul_mk, one_mul, mul_one, mul_inv_cancel_left]
    linear_combination (-(f (e (h, δ * x)) * detInv χ x * φ x)) * this
  have sb : ∀ (p : Cos σ Y → Prop) [DecidablePred p], Summable fun q => if p q then ∫ x in D, T q x ∂μ else 0 := fun p _ =>
    Summable.of_norm_bounded sa.norm fun q => by split_ifs; exacts [le_rfl, by simp]
  calc _ = ∫ x in D, ∑' q, T q x ∂μ := integral_congr_ae (.of_forall fun x => (((hs _).mul_right _).mul_right _).tsum_eq.symm)
    _ = ∑' q, ∫ x in D, T q x ∂μ := integral_tsum (fun q => (cT q).aestronglyMeasurable) hfin
    _ = ∑' q, ((if Neg e q then ∫ x in D, T q x ∂μ else 0) + if ¬ Neg e q then ∫ x in D, T q x ∂μ else 0) :=
        tsum_congr fun q => by by_cases hq : Neg e q <;> simp [hq]
    _ = ∑' q, if ¬ Neg e q then ∫ x in D, T q x ∂μ else 0 := by
        rw [(sb (Neg e)).tsum_add (sb fun q => ¬ Neg e q), add_eq_right]
        refine Eq.trans ?_ neg
        exact tsum_congr fun q => by by_cases hq : Neg e q <;> simp [hq]
    _ = ∑' δ : ratU σ Y.J, ∫ x in D, k (h⁻¹ * (δ • x)) ∂μ := by
        rw [← (ratE_inj he).tsum_eq]
        · exact tsum_congr fun δ => by rw [if_pos (by rw [neg_iff he, not_not]; exact ⟨δ, rfl⟩)]; simp only [op]
        · intro q hq
          by_contra hn
          exact hq (if_neg (not_not.2 ((neg_iff he q).2 hn)))
    _ = _ := by
        rw [← hD.integral_eq_tsum'' (fun x => k (h⁻¹ * x)) (ik.comp_mul_left h⁻¹), integral_mul_left_eq_self k]
