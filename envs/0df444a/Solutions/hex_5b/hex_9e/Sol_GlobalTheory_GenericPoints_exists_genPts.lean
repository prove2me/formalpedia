-- Prove2me | solution 1 for GlobalTheory.GenericPoints.exists_genPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:07:26.274483+00:00
-- url     : https://prove2.me/submissions/3f006458-26f6-4292-ac6d-6305daef683c

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsChartLoc
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_GenericPoints_exists_chart_loc
import Theorems.hex_4d.hex_9a.Thm_GlobalTheory_GenericPoints_exists_genFrm
import Theorems.hex_2c.hex_c9.Thm_GlobalTheory_GenericPoints_hasVal_of_chart
import Theorems.hex_4e.hex_e1.Thm_GlobalTheory_GenericPoints_valR_gen_trans
import Theorems.hex_03.hex_00.Thm_GlobalTheory_GenericPoints_hasVal_smul
import Theorems.hex_ab.hex_3f.Thm_GlobalTheory_GenericPoints_sval_resGen
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.GenericPoints
open GlobalTheory.FieldBaseChange GlobalTheory.Points GlobalTheory.TuplePoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
namespace GlobalTheory.GenericPoints
theorem _root_.solution (A : AnArc (𝓞 E)) (t : SAB H (Sp ℂ⟦X⟧)) (L : RigLB t.G) (hb : L = t.PP)
    (x : A.V → (Over.mk (spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) ⟶ t.G)) (τ : A.V → L.L.ι → ℂ⟦X⟧)
    (add : ∀ v v', x (v + v') = x v * x v') (lin : ∀ (e : 𝓞 E) v, x (A.actV e v) = x v ≫ t.act.act e)
    (frm : ∀ v, IsFrm L.L (x v).left (τ v))
    (rig : ∀ j, ⊤ ≤ (x 0).left ⁻¹ᵁ L.L.U j →
      τ 0 j = valR (𝟙 (Sp ℂ⟦X⟧)) ((L.L.pull (eSec t.G)).U (fun _ => j)) (L.rig.s (fun _ => j)).val)
    (sig : ∀ (j : ℕ) [NeZero j] (α : A.X), ∀ th ∈ A.Theta j α, ∃ (m : ℕ) (σ : Out.H0 L.L j),
      ValsAt (fun v => (x v).left) τ σ (fun v => HahnSeries.single (m : ℤ) (1 : ℂ) * A.FSum j α th v))
    (span : ∀ (j : ℕ) [NeZero j] (σ : Out.H0 L.L j), ∃ f, IsComb A j Set.univ f ∧
      ValsAt (fun v => (x v).left) τ σ f ∧ ((∀ v, f v = 0) → ∀ i, σ.f i = 0))
    (clear : ∀ k : ℕ, 1 ≤ k → ∀ s, ∃ (r : ℂ⟦X⟧) (σ : Out.H0 L.L k), r ≠ 0 ∧
      resGen (K := ℂ⸨X⸩) t.G L.L k σ = algebraMap ℂ⟦X⟧ ℂ⸨X⸩ r • s) :
    ∃ Φ : GenPts A t (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)), ∀ v,
      (Φ.x v).left = spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) ≫ (x v).left ∧ ∀ (jL : L.L.ι) (j : t.PP.L.ι), HEq jL j →
        ⊤ ≤ (x v).left ⁻¹ᵁ L.L.U jL → Φ.τ v j = (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) (τ v jL) := by
  subst hb
  have hL := t.PP.isLB
  have hid : spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧) = 𝟙 _ := Spec.map_id _
  let q : Over.mk (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)) ⟶ Over.mk (spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧)) :=
    Over.homMk (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)) (by
      show _ ≫ spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧) = _
      rw [hid]; exact Category.comp_id _)
  choose τ' hτ' eτ' using fun v => exists_genFrm hL (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) (x v).left (τ v) (frm v)
  have f₁ : ∀ v, fib (q ≫ x v) ≫ pullback.fst _ _ = spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) ≫ (x v).left :=
    fun v => pullback.lift_fst _ _ _
  have f₂ : ∀ v, fib (q ≫ x v) ≫ pullback.snd _ _ = 𝟙 _ := fun v => pullback.lift_snd _ _ _
  have key : ∀ {j : ℕ} (σ : Out.H0 t.PP.L j) (f : A.V → ℂ⸨X⸩), ValsAt (fun v => (x v).left) τ σ f → ∀ v,
      HasVal (L := t.PP.L) (p := pullback.fst t.G.hom (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩))) (m := j)
        (resGen t.G t.PP.L j σ) (fib (q ≫ x v)) (τ' v) (f v) := fun σ f h v => by
    obtain ⟨j₀, h₀⟩ := exists_chart_loc hL (x v).left
    refine hasVal_of_chart _ _ (by rw [f₁]; exact hτ' v) (j := j₀)
      (by rw [f₁]; exact FormalValue.top_le_comp h₀ _) ?_
    rw [sval_resGen t.G t.PP.L _ σ (x v).left _ (f₁ v) h₀, eτ' v j₀ h₀]
    exact h v j₀ h₀
  have hsig : ∀ (j : ℕ) (α : A.X) (th : (Fin A.gB → ℂ) → ℂ),
      ∃ s : SecP t.PP.L (pullback.fst t.G.hom (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩))) j, ∀ [NeZero j], th ∈ A.Theta j α →
        ∀ v, HasVal s (fib (q ≫ x v)) (τ' v) (A.FSum j α th v) := fun j α th => by
    by_cases h : NeZero j ∧ th ∈ A.Theta j α
    · have := h.1
      obtain ⟨m, σ, hσ⟩ := sig j α th h.2
      refine ⟨(HahnSeries.single (-m : ℤ) (1 : ℂ) : ℂ⸨X⸩) • resGen t.G t.PP.L j σ, fun _ v => ?_⟩
      have e := hasVal_smul _ (HahnSeries.single (-m : ℤ) (1 : ℂ) : ℂ⸨X⸩) _ _ (f₂ v) (key σ _ hσ v)
      rwa [← _root_.mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, _root_.mul_one, HahnSeries.single_zero_one,
        _root_.one_mul] at e
    · exact ⟨DVR.SecOps.secZero, fun hth => absurd ⟨inferInstance, hth⟩ h⟩
  choose sg hsg using hsig
  have hcl : ∀ (j : ℕ) [NeZero j] (s : SecOver (pullback.snd t.G.hom (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)))
      (LB.LinComb t.PP.L (K := Fin 1) (fun _ => pullback.fst t.G.hom (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)))
        (fun _ => (j : ℤ)))), ∃ (c : ℂ⸨X⸩) (σ : Out.H0 t.PP.L j), c ≠ 0 ∧ s = c • resGen t.G t.PP.L j σ :=
    fun j _ s => by
      obtain ⟨r, σ, hr, e⟩ := clear j NeZero.one_le s
      have hr' : algebraMap ℂ⟦X⟧ ℂ⸨X⸩ r ≠ 0 := fun h => hr (IsFractionRing.injective ℂ⟦X⟧ ℂ⸨X⸩ (h.trans (map_zero _).symm))
      exact ⟨(algebraMap ℂ⟦X⟧ ℂ⸨X⸩ r)⁻¹, σ, inv_ne_zero hr', by rw [e, inv_smul_smul₀ hr']⟩
  refine ⟨{ x := fun v => q ≫ x v
            add := fun v v' => by rw [add, MonObj.comp_mul]
            lin := fun e v => by rw [lin, Category.assoc]
            τ := τ'
            frm := hτ'
            rig := fun j hj => ?_
            sig := sg
            val := fun j _ α th hth v => hsg j α th hth v
            span := fun j _ s => ?_
            sep := fun j _ s hs i => ?_ }, fun v => ⟨rfl, fun jL j h hj => ?_⟩⟩
  · have h0 : x 0 = 1 := by
      have := add 0 0
      rw [add_zero] at this
      exact left_eq_mul.1 this
    have h1 : (x 0).left = eSec t.G := by
      rw [h0]
      show spMap (algebraMap ℂ⟦X⟧ ℂ⟦X⟧) ≫ eSec t.G = _
      rw [hid]; exact Category.id_comp _
    obtain ⟨j₀, h₀⟩ := exists_chart_loc hL (x 0).left
    have h₀' := FormalValue.top_le_comp h₀ (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩))
    have hj' : ⊤ ≤ (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) ≫ (x 0).left) ⁻¹ᵁ t.PP.L.U j := hj
    rw [(hτ' 0).2 j j₀ (fun _ hz => ⟨hj' hz, h₀' hz⟩), eτ' 0 j₀ h₀, rig j₀ h₀]
    rw [h1] at hj' h₀' h₀
    refine Eq.trans ?_ (valR_gen_trans (eSec t.G) t.PP.rig t.PP.rigGen (spMap (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)) j j₀ hj' h₀').symm
    refine congrArg₂ (· * ·) (by rw [h1]) ?_
    refine (valR_spMap_comp _ (𝟙 (Sp ℂ⟦X⟧)) ((t.PP.L.pull (eSec t.G)).U (fun _ => j₀))
      (fun _ hz => Set.mem_iInter.2 fun _ => h₀ hz) _).symm.trans ?_
    rw [Category.comp_id]
  · obtain ⟨c, σ, -, rfl⟩ := hcl j s
    obtain ⟨f, ⟨n, r, α, th, h₁, h₂⟩, hf, -⟩ := span j σ
    refine ⟨fun v => c * f v, ⟨n, fun i => c * r i, α, th, fun i => ⟨trivial, (h₁ i).2⟩, fun v => ?_⟩,
      fun v => hasVal_smul _ c _ _ (f₂ v) (key σ f hf v)⟩
    simp only [h₂, Finset.mul_sum, _root_.mul_assoc]
  · obtain ⟨c, σ, hc, rfl⟩ := hcl j s
    obtain ⟨f, -, hf, hz⟩ := span j σ
    have hσ : (show SecOver t.G.hom _ from σ) = 0 := DVR.SecOps.sec_ext (hz fun v => by
      obtain ⟨j₀, h₀⟩ := exists_chart_loc hL (fib (q ≫ x v) ≫ pullback.fst _ _)
      have e := (hasVal_smul _ c _ _ (f₂ v) (key σ f hf v) j₀ h₀).symm.trans (hs v j₀ h₀)
      rw [f₁] at h₀
      rw [zero_mul, mul_eq_zero, mul_eq_zero] at e
      exact (e.resolve_right (((hτ' v).1 j₀ h₀).pow j).ne_zero).resolve_left hc)
    have e : c • resGen (K := ℂ⸨X⸩) t.G t.PP.L j σ = 0 := by
      rw [show resGen (K := ℂ⸨X⸩) t.G t.PP.L j σ = 0 from (congrArg _ hσ).trans (map_zero _), smul_zero]
    exact congrArg (fun s => LB.Sec.f s i) e
  · obtain rfl := eq_of_heq h
    exact eτ' v jL hj
end GlobalTheory.GenericPoints
