-- Prove2me | solution 1 for GlobalTheory.T.lintegral_fundamentalSet_conj_finiteIndex_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:30:46.681239+00:00
-- url     : https://prove2.me/submissions/65ec23e6-559c-4921-9251-39b1b4f38be4

import Mathlib
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_bb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroupStatement
import Theorems.hex_bb.hex_45.Thm_GlobalTheory_FrameMeasureClosed_measInv_holds
import Theorems.hex_6a.hex_24.Thm_GlobalTheory_SubgroupUnfold_ae_mem_orbit_satFrames
import Theorems.hex_c9.hex_5b.Thm_GlobalTheory_SubgroupUnfold_isIsom_inv
import Theorems.hex_99.hex_f1.Thm_GlobalTheory_SubgroupUnfold_isIsom_mul
import Theorems.hex_d7.hex_8a.Thm_GlobalTheory_SubgroupUnfold_isIsom_of_mem
import Theorems.hex_70.hex_32.Thm_GlobalTheory_SubgroupUnfold_isOrth_lact_iso
import Theorems.hex_db.hex_c1.Thm_GlobalTheory_SubgroupUnfold_muF_lact_iso
import Theorems.hex_f0.hex_6d.Thm_GlobalTheory_Unfold_continuous_lact
import Theorems.hex_fb.hex_29.Thm_GlobalTheory_Unfold_cpt_lact
import Theorems.hex_af.hex_fb.Thm_GlobalTheory_Unfold_cpt_mem_satFrames_iff
import Theorems.hex_1a.hex_c8.Thm_GlobalTheory_Unfold_lintegral_unfold
import Theorems.hex_b4.hex_cc.Thm_GlobalTheory_Unfold_measurableSet_satFrames
import Theorems.hex_e1.hex_8d.Thm_GlobalTheory_Unfold_rmul_mem_satFrames_iff
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_Unfold_unique_translate
import Theorems.hex_b4.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_countable_GL
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
namespace GlobalTheory.SubgroupUnfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem tsum_indicator_satFrames (Y : Data E r) {x0' : Frame Y.Ψ r} {FF' : Set (V (nd Y))}
    (hF' : IsFundSet Y x0' FF') (δ : GL (Fin r) E) (Γ : Subgroup (GL (Fin r) E))
    (hsub : Y.Γ.map (MulAut.conj δ).toMonoidHom ≤ Γ)
    (hidx : (Y.Γ.map (MulAut.conj δ).toMonoidHom).relIndex Γ ≠ 0) (x : Frame Y.Ψ r)
    (hx : ∀ g ∈ Γ, ∃ γ' ∈ Y.Γ, lact (γ'⁻¹ * (δ⁻¹ * g)) x ∈ GlobalTheory.Unfold.satFrames Y x0' FF') :
    ∑' γ : Γ, (GlobalTheory.Unfold.satFrames Y x0' FF').indicator (1 : Frame Y.Ψ r → ℝ≥0∞)
        (lact (δ⁻¹ * (γ : GL (Fin r) E)) x) =
      ((Y.Γ.map (MulAut.conj δ).toMonoidHom).relIndex Γ : ℝ≥0∞) := by
  classical
  set S := GlobalTheory.Unfold.satFrames Y x0' FF' with hSdef
  set H := Y.Γ.map (MulAut.conj δ).toMonoidHom with hHdef
  have hmem : ∀ γ' ∈ Y.Γ, δ * γ' * δ⁻¹ ∈ Γ := fun γ' hγ' =>
    hsub ⟨γ', hγ', by simp [MulAut.conj_apply]⟩
  let A : Set Γ := {γ | lact (δ⁻¹ * (γ : GL (Fin r) E)) x ∈ S}
  let f : A → Γ ⧸ H.subgroupOf Γ := fun a => QuotientGroup.mk (a.1⁻¹)
  have inj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [f] at hab
    rw [QuotientGroup.eq, inv_inv, Subgroup.mem_subgroupOf, Subgroup.mem_map] at hab
    obtain ⟨γ', hγ', he⟩ := hab
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv] at he
    have he' : (a : GL (Fin r) E) = δ * γ' * δ⁻¹ * b := mul_inv_eq_iff_eq_mul.mp he.symm
    have e : lact (δ⁻¹ * (a : GL (Fin r) E)) x = lact γ' (lact (δ⁻¹ * (b : GL (Fin r) E)) x) := by
      rw [← FundSetPf.lact_mul, he']
      congr 1
      group
    have h1 : lact (1 : GL (Fin r) E)⁻¹ (lact (δ⁻¹ * (a : GL (Fin r) E)) x) ∈ S := by
      rw [inv_one, FundSetPf.lact_one]; exact ha
    have h2 : lact γ'⁻¹ (lact (δ⁻¹ * (a : GL (Fin r) E)) x) ∈ S := by
      rw [e, FundSetPf.lact_inv]; exact hb
    have h3 := GlobalTheory.Unfold.unique_translate Y hF' Y.Γ.one_mem hγ' h1 h2
    subst h3
    have : a = b := Subtype.ext (by rw [he']; group)
    subst this
    rfl
  have surj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨γ', hγ', hm⟩ := hx ((g⁻¹ : Γ) : GL (Fin r) E) (g⁻¹).2
      let c : Γ := ⟨δ * γ'⁻¹ * δ⁻¹, hmem _ (Y.Γ.inv_mem hγ')⟩
      refine ⟨⟨c * g⁻¹, ?_⟩, ?_⟩
      · show lact (δ⁻¹ * ((c * g⁻¹ : Γ) : GL (Fin r) E)) x ∈ S
        have e : δ⁻¹ * ((c * g⁻¹ : Γ) : GL (Fin r) E) = γ'⁻¹ * (δ⁻¹ * ((g⁻¹ : Γ) : GL (Fin r) E)) := by
          simp only [c, Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rw [e]; exact hm
      · simp only [f]
        rw [QuotientGroup.eq, inv_inv, inv_mul_cancel_right, Subgroup.mem_subgroupOf, Subgroup.mem_map]
        exact ⟨γ'⁻¹, Y.Γ.inv_mem hγ', by simp [c, MulAut.conj_apply]⟩
  have hA : ∀ γ : Γ, S.indicator (1 : Frame Y.Ψ r → ℝ≥0∞) (lact (δ⁻¹ * (γ : GL (Fin r) E)) x) =
      A.indicator (fun _ => (1 : ℝ≥0∞)) γ := by
    intro γ
    by_cases h : γ ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ S from h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ S from h)]
  rw [tsum_congr hA, ← tsum_subtype A (fun _ => (1 : ℝ≥0∞))]
  have e2 := (Equiv.ofBijective f ⟨inj, surj⟩).tsum_eq (fun _ => (1 : ℝ≥0∞))
  rw [e2]
  have hc : Nat.card (Γ ⧸ H.subgroupOf Γ) ≠ 0 := by
    rwa [← Subgroup.index_eq_card]
  haveI : Finite (Γ ⧸ H.subgroupOf Γ) := Nat.finite_of_card_ne_zero hc
  haveI := Fintype.ofFinite (Γ ⧸ H.subgroupOf Γ)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_eq_nat_card, Subgroup.relIndex, Subgroup.index_eq_card]
end GlobalTheory.SubgroupUnfold
end
section
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
namespace GlobalTheory.SubgroupUnfold
theorem lintegral_fundSet_conj_subgroup : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X X' : Data E r) (hΨ : X'.Ψ = X.Ψ) (δ : GL (Fin r) E) (x0 : Frame X.Ψ r) (x0' : Frame X'.Ψ r) (FF : Set (V (nd X))) (FF' : Set (V (nd X'))) (Φ : Frame X.Ψ r → ℝ≥0∞), X'.Gm = X.Gm → X'.p0 = X.p0 → (∀ v w, herm X.Gm ((δ : Matrix (Fin r) (Fin r) E).mulVec v) ((δ : Matrix (Fin r) (Fin r) E).mulVec w) = herm X.Gm v w) → X'.Γ.map (MulAut.conj δ).toMonoidHom ≤ X.Γ → (X'.Γ.map (MulAut.conj δ).toMonoidHom).relIndex X.Γ ≠ 0 → IsOrth X x0 → IsOrth X' x0' → IsFundSet X x0 FF → IsFundSet X' x0' FF' → Measurable Φ → (∀ γ ∈ X.Γ, ∀ x ∈ X.dom, Φ (lact γ x) = Φ x) → (∀ b ∈ Bor X.Ψ r, ∀ x ∈ X.dom, Φ (rmul x b) = Φ x) → ∫⁻ z in FF', Φ (lact δ (hΨ ▸ cpt X' x0' z)) ∂(muF X' x0') = ((X'.Γ.map (MulAut.conj δ).toMonoidHom).relIndex X.Γ : ℝ≥0∞) * ∫⁻ z in FF, Φ (cpt X x0 z) ∂(muF X x0) := by
  intro E _ _ _ r X X' hΨ δ x0 x0' FF FF' Φ hG hp hδ hsub hidx ho ho' hF hF' hΦm hΦΓ hΦB
  cases X'
  dsimp only at hΨ hG hp
  subst hΨ hG hp
  classical
  have := FundSetPf.countable_GL (E := E) (r := r)
  have hδ' : IsIsom X.Gm δ := hδ
  have hS : MeasurableSet (GlobalTheory.Unfold.satFrames X x0' FF') :=
    GlobalTheory.Unfold.measurableSet_satFrames _ ho' hF'.1 hF'.2.1
  let ψ : Frame X.Ψ r → ℝ≥0∞ := fun x =>
    Φ x * (GlobalTheory.Unfold.satFrames X x0' FF').indicator 1 (lact δ⁻¹ x)
  have hψm : Measurable ψ :=
    hΦm.mul ((measurable_const.indicator hS).comp (GlobalTheory.Unfold.continuous_lact X δ⁻¹).measurable)
  have hψB : ∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, ψ (rmul x b) = ψ x := by
    intro x hx b hb
    simp only [ψ, hΦB b hb x hx, FundSetPf.lact_rmul]
    congr 1
    by_cases hm : lact δ⁻¹ x ∈ GlobalTheory.Unfold.satFrames X x0' FF'
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem
        ((GlobalTheory.Unfold.rmul_mem_satFrames_iff X x0' FF' _ hb).2 hm)]; rfl
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem
        (fun h => hm ((GlobalTheory.Unfold.rmul_mem_satFrames_iff X x0' FF' _ hb).1 h))]
  have ho'X : IsOrth X x0' := ho'
  have hFF'm : @MeasurableSet (V (nd X)) _ FF' := hF'.1

  have stepA : ∫⁻ z in FF', Φ (lact δ (cpt X x0' z)) ∂muF X x0' =
      ∫⁻ z, ψ (cpt X (lact δ x0') z) ∂muF X (lact δ x0') := by
    rw [muF_lact_iso X hδ' x0', ← lintegral_indicator hFF'm]
    refine lintegral_congr fun z => ?_
    simp only [ψ, GlobalTheory.Unfold.cpt_lact, FundSetPf.lact_inv]
    by_cases hz : z ∈ FF'
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem
        ((GlobalTheory.Unfold.cpt_mem_satFrames_iff X ho'X FF' z).2 hz)]
      simp
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem
        (fun h => hz ((GlobalTheory.Unfold.cpt_mem_satFrames_iff X ho'X FF' z).1 h))]
      simp
  have stepB := GlobalTheory.FrameMeasureClosed.measInv_holds r X x0 (lact δ x0') ho
    (isOrth_lact_iso X hδ' ho'X) ψ hψm hψB
  have stepC := GlobalTheory.Unfold.lintegral_unfold GlobalTheory.FrameMeasureClosed.measInv_holds r X x0 ho FF hF
    ψ hψm hψB
  have hgood : ∀ᵐ z ∂muF X x0, ∀ g : X.Γ, ∃ γ' ∈ _, lact (γ'⁻¹ * (δ⁻¹ * (g : GL (Fin r) E)))
      (cpt X x0 z) ∈ GlobalTheory.Unfold.satFrames _ x0' FF' :=
    ae_all_iff.2 fun g => ae_mem_orbit_satFrames _ ho' hF' ho
      (isIsom_mul (isIsom_inv hδ') (isIsom_of_mem X g.2))
  change ∫⁻ z in FF', Φ (lact δ (cpt X x0' z)) ∂muF X x0' = _
  rw [stepA, ← stepB, stepC, mul_comm, ← lintegral_mul_const' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hF.1, ae_restrict_of_ae hgood] with z hz hg
  have hx : cpt X x0 z ∈ X.dom := hF.2.1 hz
  have e : ∀ γ : X.Γ, ψ (lact γ.1 (cpt X x0 z)) = Φ (cpt X x0 z) *
      (GlobalTheory.Unfold.satFrames X x0' FF').indicator 1 (lact (δ⁻¹ * γ.1) (cpt X x0 z)) := by
    intro γ
    simp only [ψ, hΦΓ γ.1 γ.2 _ hx, FundSetPf.lact_mul]
  rw [tsum_congr e, ENNReal.tsum_mul_left]
  congr 1
  exact tsum_indicator_satFrames _ hF' δ X.Γ hsub hidx _ (fun g hg' => hg ⟨g, hg'⟩)
end GlobalTheory.SubgroupUnfold
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X X' : Data E r) (hΨ : X'.Ψ = X.Ψ) (δ : GL (Fin r) E) (x0 : Frame X.Ψ r) (x0' : Frame X'.Ψ r) (FF : Set (V (nd X))) (FF' : Set (V (nd X'))) (Φ : Frame X.Ψ r → ℝ≥0∞), X'.Gm = X.Gm → X'.p0 = X.p0 → (∀ v w, herm X.Gm ((δ : Matrix (Fin r) (Fin r) E).mulVec v) ((δ : Matrix (Fin r) (Fin r) E).mulVec w) = herm X.Gm v w) → X'.Γ.map (MulAut.conj δ).toMonoidHom ≤ X.Γ → (X'.Γ.map (MulAut.conj δ).toMonoidHom).relIndex X.Γ ≠ 0 → IsOrth X x0 → IsOrth X' x0' → IsFundSet X x0 FF → IsFundSet X' x0' FF' → Measurable Φ → (∀ γ ∈ X.Γ, ∀ x ∈ X.dom, Φ (lact γ x) = Φ x) → (∀ b ∈ Bor X.Ψ r, ∀ x ∈ X.dom, Φ (rmul x b) = Φ x) → ∫⁻ z in FF', Φ (lact δ (hΨ ▸ cpt X' x0' z)) ∂(muF X' x0') = ((X'.Γ.map (MulAut.conj δ).toMonoidHom).relIndex X.Γ : ℝ≥0∞) * ∫⁻ z in FF, Φ (cpt X x0 z) ∂(muF X x0) := by
  first | exact @GlobalTheory.SubgroupUnfold.lintegral_fundSet_conj_subgroup | exact GlobalTheory.SubgroupUnfold.lintegral_fundSet_conj_subgroup | (intros; apply GlobalTheory.SubgroupUnfold.lintegral_fundSet_conj_subgroup <;> assumption)
