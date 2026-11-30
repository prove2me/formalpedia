-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.GC.valuation_ge_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:25:08.394148+00:00
-- url     : https://prove2.me/submissions/acd8c2d2-5712-4e04-a23f-65018461da75

import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_69.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadTie
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Theorems.hex_93.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_exists_chart_top
import Theorems.hex_17.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_vpt_ext
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551
import Theorems.hex_b5.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_prB
import Theorems.hex_74.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_evalTop_res
import Theorems.hex_dd.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_evalTop_comp
import Theorems.hex_47.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_evalTop_app_res
import Theorems.hex_45.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_evalTop_const
import Theorems.hex_78.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_evalTop_comp_id
import Theorems.hex_ac.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_nonneg
import Theorems.hex_fe.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_v_alg_unit
import Theorems.hex_cf.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_evalTop_top
import Theorems.hex_14.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_wchart_top_comp
import Theorems.hex_78.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_evalTop_pullGen_val
import Theorems.hex_65.hex_f8.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam_B_over_b90d6b47a702
import Theorems.hex_03.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_toUnit_TK_left
import Theorems.hex_c3.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_fst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.DVR.GC
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing
section Points
variable {V : Type} [CommRing V] [IsDomain V] (F : Type) [Field F] [Algebra (FractionRing V) F]
end Points
section Sep
variable {V : Type} [CommRing V] [IsDomain V] (F : Type) [Field F] [Algebra (FractionRing V) F]
  (P : PolAV (Spec (CommRingCat.of V)))
end Sep
section Fam
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F]
  [Algebra (FractionRing R) F]
end Fam
section Eval
variable {V : Type} [CommRing V] [IsDomain V] (F : Type) [Field F] [Algebra (FractionRing V) F]
end Eval
section EvalMore
end EvalMore
section Val
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)}
end Val
section PullGen
end PullGen
section ValMain
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)}
private theorem zF_comp_famφ (α : D.toPre.X) (i : Fin 4) :
    (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i =
      DegPre.jFR (R := V) F ≫ ((η[D.toPre.P.A]).left ≫ D.toPre.famφB α i) := by
  rw [famφ_eq, ← Category.assoc, zF_prB, Category.assoc]
private theorem wchart_eq_whole_of_preimage_eq_whole {X Y : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (φ : K → (Y ⟶ X))
    (j : K → L.ι) (h : ∀ k, φ k ⁻¹ᵁ L.U (j k) = ⊤) : LB.wchart L φ j = ⊤ := by
  refine top_unique fun x _ => ?_
  change x ∈ ⋂ k, (φ k).base ⁻¹' (L.U (j k) : Set X)
  rw [Set.mem_iInter]
  intro k
  have hx : x ∈ φ k ⁻¹ᵁ L.U (j k) := by rw [h k]; trivial
  exact hx
private theorem preimage_wchart_eq_whole_of_wchart_comp_eq_whole {X Y Z : Scheme.{0}} (L : LB X) {K : Type} [Fintype K]
    (φ : K → (Y ⟶ X)) (g : Z ⟶ Y) (j : K → L.ι) (h : LB.wchart L (fun k => g ≫ φ k) j = ⊤) :
    g ⁻¹ᵁ LB.wchart L φ j = ⊤ := by
  refine top_unique fun x _ => ?_
  have hx : x ∈ LB.wchart L (fun k => g ≫ φ k) j := by rw [h]; trivial
  change x ∈ ⋂ k, (g ≫ φ k).base ⁻¹' (L.U (j k) : Set X) at hx
  change g.base x ∈ ⋂ k, (φ k).base ⁻¹' (L.U (j k) : Set X)
  rw [Set.mem_iInter] at hx ⊢
  intro k
  simpa using hx k
private theorem eval_top_const_section_eq (ζ : F) (W0 : (DegPre.BF D.toPre F).left.Opens)
    (hZ : (DegPre.zF D.toPre F).left ⁻¹ᵁ W0 = ⊤) :
    evalTop _ hZ (((DegPre.zF D.toPre F).left.app W0).hom (DegPre.constBF D.toPre F ζ W0)) = ζ := by
  rw [DegPre.constBF, evalTop_app_res _ le_top (Scheme.Hom.preimage_top _) hZ]
  have h1 := evalTop_comp_id (DegPre.zF D.toPre F).left (fst (TF (R := V) F) D.toPre.P.A).left zF_fst
    (by rw [Scheme.Hom.preimage_top, Scheme.Hom.preimage_top]) ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom ζ)
  rw [evalTop_top] at h1
  exact h1.trans (congrArg (fun φ => φ.hom ζ) (Scheme.ΓSpecIso (CommRingCat.of F)).inv_hom_id)
end ValMain
end ReciprocityTheory.ChartRestriction.G.DVR.GC
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.GC
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)}
namespace ReciprocityTheory.ChartRestriction.G.DVR.GC
theorem _root_.solution (hϖ : Irreducible ϖ) (hv : ValOver ϖ F v) {k : ℕ} {α : D.toPre.X}
    {s : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k))} {r : ℚ} {x : F}
    (hs : VGe D F v k α s r) (hx : Val0 D F k α s x) : ((r : ℚ) : WithTop ℚ) ≤ v x := by
  classical
  obtain ⟨n, a, σ, σF, hσ, ha, hsum⟩ := hs
  obtain ⟨τ, -, hτ, hxj⟩ := hx
  have hL := D.toPre.P.isLB
  let ch : (Spec (CommRingCat.of V) ⟶ D.toPre.P.A.left) → D.toPre.P.L.ι :=
    fun q => Classical.choose (exists_chart_top D.toPre.P.L hL q)
  have hch : ∀ q, q ⁻¹ᵁ D.toPre.P.L.U (ch q) = ⊤ :=
    fun q => Classical.choose_spec (exists_chart_top D.toPre.P.L hL q)
  have he : (η[D.toPre.P.A]).left ≫ D.toPre.P.A.hom = 𝟙 _ := Over.w (η[D.toPre.P.A])
  have heB : ∀ i, ((η[D.toPre.P.A]).left ≫ D.toPre.famφB α i) ≫ D.toPre.P.A.hom = 𝟙 _ :=
    fun i => by rw [Category.assoc, famφB_over, he]
  let j : Fin 4 → D.toPre.P.L.ι := fun i => ch ((η[D.toPre.P.A]).left ≫ D.toPre.famφB α i)
  have hinjB : ∀ i i', DegPre.jFR (R := V) F ≫ ((η[D.toPre.P.A]).left ≫ D.toPre.famφB α i) =
      DegPre.jFR (R := V) F ≫ ((η[D.toPre.P.A]).left ≫ D.toPre.famφB α i') → j i = j i' :=
    fun i i' h => congrArg ch (vpt_ext F D.toPre.P (heB i) (heB i') h)
  have hφcoh : ∀ k₁ k₂, DegPre.famφ D.toPre F α k₁ = DegPre.famφ D.toPre F α k₂ → j k₁ = j k₂ := by
    intro k₁ k₂ h
    apply hinjB
    rw [← zF_comp_famφ, ← zF_comp_famφ, h]
  have hWB : LB.wchart D.toPre.P.L (fun i => (η[D.toPre.P.A]).left ≫ D.toPre.famφB α i) j = ⊤ :=
    wchart_eq_whole_of_preimage_eq_whole _ _ _ (fun i => hch _)
  have hW : LB.wchart D.toPre.P.L (fun i => (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i) j = ⊤ := by
    have h := wchart_top_comp D.toPre.P.L (fun i => (η[D.toPre.P.A]).left ≫ D.toPre.famφB α i)
      (DegPre.jFR (R := V) F) j hWB
    simpa only [zF_comp_famφ] using h
  have hZ : (DegPre.zF D.toPre F).left ⁻¹ᵁ LB.wchart D.toPre.P.L (DegPre.famφ D.toPre F α) j = ⊤ :=
    preimage_wchart_eq_whole_of_wchart_comp_eq_whole _ _ _ _ hW
  have hC := hτ j (fun _ => ch (η[D.toPre.P.A]).left)
    (fun k₁ k₂ h => by
      simp only [zF_comp_famφ] at h
      exact hinjB k₁ k₂ h)
    (fun _ _ _ => rfl)
    (fun k u h => by
      have key2 : jFK (R := V) F ≫ ((toUnit (TK V)).left ≫ eSec D.toPre.P.A) =
          DegPre.jFR (R := V) F ≫ (η[D.toPre.P.A]).left := by
        rw [toUnit_TK_left]; simp only [eSec, DegPre.jFR, Category.assoc]
      simp only [zF_comp_famφ, key2] at h
      exact congrArg ch (vpt_ext F D.toPre.P (heB k) he h))
  have hW' : LB.wchart D.toPre.P.L (fun _ : PUnit.{1} => jFK (R := V) F ≫ ((toUnit (TK V)).left ≫ eSec D.toPre.P.A))
      (fun _ => ch (η[D.toPre.P.A]).left) = ⊤ :=
    wchart_eq_whole_of_preimage_eq_whole _ _ _ (fun _ => by
      simp only [Scheme.Hom.comp_preimage]
      rw [show (eSec D.toPre.P.A) ⁻¹ᵁ D.toPre.P.L.U (ch (η[D.toPre.P.A]).left) = ⊤ from hch _,
        Scheme.Hom.preimage_top, Scheme.Hom.preimage_top])
  have hUK : LB.wchart D.toPre.P.L (fun _ : PUnit.{1} => (toUnit (TK V)).left ≫ eSec D.toPre.P.A)
      (fun _ => ch (η[D.toPre.P.A]).left) = ⊤ :=
    wchart_eq_whole_of_preimage_eq_whole _ _ _ (fun _ => by
      simp only [Scheme.Hom.comp_preimage]
      rw [show (eSec D.toPre.P.A) ⁻¹ᵁ D.toPre.P.L.U (ch (η[D.toPre.P.A]).left) = ⊤ from hch _,
        Scheme.Hom.preimage_top])
  have hUV : LB.wchart D.toPre.P.L (fun _ : PUnit.{1} => eSec D.toPre.P.A)
      (fun _ => ch (η[D.toPre.P.A]).left) = ⊤ :=
    wchart_eq_whole_of_preimage_eq_whole _ _ _ (fun _ => hch _)
  have hIv : LB.wchart D.toPre.P.L (fun i => (DegPre.zF D.toPre F).left ≫ DegPre.famφ D.toPre F α i) j ⊓
      LB.wchart D.toPre.P.L (fun _ : PUnit.{1} => jFK (R := V) F ≫ ((toUnit (TK V)).left ≫ eSec D.toPre.P.A))
        (fun _ => ch (η[D.toPre.P.A]).left) = ⊤ := by
    rw [hW, hW', top_inf_eq]
  have hT : evalTop _ hW (τ.s j).val = evalTop _ hW' ((LB.pullGen D.toPre.P.L _ _
      (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK k) (jFK (R := V) F)).s (fun _ => ch (η[D.toPre.P.A]).left)).val := by
    erw [← evalTop_res inf_le_left hW hIv, ← evalTop_res inf_le_right hW' hIv]
    exact congrArg (fun u => evalTop _ hIv (Units.val u)) hC
  obtain ⟨w, hw⟩ : ∃ w : Vˣ, evalTop _ hUV (D.toPre.rig.s (fun _ => ch (η[D.toPre.P.A]).left)).val = (w : V) :=
    ⟨Units.map (evalTop _ hUV).toMonoidHom (D.toPre.rig.s _), rfl⟩
  have hT2 : evalTop _ hW' ((LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK k)
      (jFK (R := V) F)).s (fun _ => ch (η[D.toPre.P.A]).left)).val =
      algebraMap (FractionRing V) F (algebraMap V (FractionRing V) (w : V)) ^ k := by
    have h2 := evalTop_pullGen_val (algebraMap (FractionRing V) F) (jFK (R := V) F) rfl D.toPre.P.L
      (fun _ : PUnit.{1} => (toUnit (TK V)).left ≫ eSec D.toPre.P.A) (fun _ => (k : ℤ) * 1)
      (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK k) (fun _ => ch (η[D.toPre.P.A]).left) hUK hW'
    have h3 := evalTop_pullGen_val (algebraMap V (FractionRing V)) ((toUnit (TK V)).left) toUnit_TK_left
      D.toPre.P.L (fun _ : PUnit.{1} => eSec D.toPre.P.A) (fun _ => 1) D.toPre.rig
      (fun _ => ch (η[D.toPre.P.A]).left) hUV hUK
    rw [hw] at h3
    have h4 : evalTop _ hUK ((GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK k).s
        (fun _ => ch (η[D.toPre.P.A]).left)).val =
        (evalTop _ hUK (D.toPre.rigK.s (fun _ => ch (η[D.toPre.P.A]).left)).val) ^ k :=
      map_pow (evalTop _ hUK) _ k
    refine h2.trans ?_
    rw [h4, map_pow]
    congr 1
    rw [DegPre.rigK]
    exact congrArg (algebraMap (FractionRing V) F) h3
  have hvT : v (evalTop _ hW (τ.s j).val) = 0 := by
    rw [hT, hT2, AddValuation.map_pow, v_alg_unit hv w, smul_zero]
  have hE := congrArg (evalTop _ hW) (hxj j)
  erw [map_mul, evalTop_const, evalTop_res _ hZ hW] at hE
  rw [hsum j, map_sum] at hE
  have hE2 : ∑ i, a i * evalTop _ hZ (((DegPre.zF D.toPre F).left.app _).hom ((σF i).f j)) =
      x * evalTop _ hW (τ.s j).val := by
    refine Eq.trans ?_ hE
    refine Eq.trans ?_ (map_sum (evalTop _ hZ) _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    erw [map_mul, eval_top_const_section_eq _ _ hZ]
    rfl
  have hfam : (fun k => (DegPre.prB D.toPre F).left ≫ D.toPre.famφB α k) = DegPre.famφ D.toPre F α :=
    funext fun k => (famφ_eq D.toPre F α k).symm
  have hZ' : (DegPre.zF D.toPre F).left ⁻¹ᵁ LB.wchart D.toPre.P.L
      (fun k => (DegPre.prB D.toPre F).left ≫ D.toPre.famφB α k) j = ⊤ := by
    rw [hfam]; exact hZ
  have hZ'' : (DegPre.zF D.toPre F).left ⁻¹ᵁ (LB.wchart D.toPre.P.L (DegPre.famφ D.toPre F α) j ⊓
      LB.wchart D.toPre.P.L (fun k => (DegPre.prB D.toPre F).left ≫ D.toPre.famφB α k) j) = ⊤ := by
    refine top_unique fun y _ => ?_
    have h1 : y ∈ (DegPre.zF D.toPre F).left ⁻¹ᵁ LB.wchart D.toPre.P.L (DegPre.famφ D.toPre F α) j := by
      rw [hZ]; trivial
    have h2 : y ∈ (DegPre.zF D.toPre F).left ⁻¹ᵁ LB.wchart D.toPre.P.L
        (fun k => (DegPre.prB D.toPre F).left ≫ D.toPre.famφB α k) j := by
      rw [hZ']; trivial
    show (DegPre.zF D.toPre F).left.base y ∈ (LB.wchart D.toPre.P.L (DegPre.famφ D.toPre F α) j ⊓
      LB.wchart D.toPre.P.L (fun k => (DegPre.prB D.toPre F).left ≫ D.toPre.famφB α k) j)
    exact TopologicalSpace.Opens.mem_inf.2 ⟨h1, h2⟩
  have hηU : (η[D.toPre.P.A]).left ⁻¹ᵁ LB.wchart D.toPre.P.L (D.toPre.famφB α) j = ⊤ :=
    preimage_wchart_eq_whole_of_wchart_comp_eq_whole D.toPre.P.L (D.toPre.famφB α) (η[D.toPre.P.A]).left j hWB
  have hP : ((DegPre.zF D.toPre F).left ≫ (DegPre.prB D.toPre F).left) ⁻¹ᵁ
      LB.wchart D.toPre.P.L (D.toPre.famφB α) j = ⊤ := by
    rw [zF_prB, Scheme.Hom.comp_preimage, hηU, Scheme.Hom.preimage_top]
  have hbnn : ∀ i, (0 : WithTop ℚ) ≤ v (evalTop _ hZ (((DegPre.zF D.toPre F).left.app _).hom ((σF i).f j))) := by
    intro i
    have hs' := hσ i j j (by
      intro k₁ k₂ h
      rcases k₁ with k₁ | k₁ <;> rcases k₂ with k₂ | k₂ <;>
        simp only [Sum.elim_inl, Sum.elim_inr, ← famφ_eq] at h ⊢ <;> exact hφcoh _ _ h)
    simp only [resTop, map_one, _root_.one_mul] at hs'
    erw [← evalTop_app_res _ inf_le_left hZ hZ'', ← hs',
      evalTop_app_res _ _ (by rw [← Scheme.Hom.comp_preimage]; exact hP) hZ'']
    have hb := evalTop_comp F ((DegPre.zF D.toPre F).left ≫ (DegPre.prB D.toPre F).left)
      (η[D.toPre.P.A]).left (zF_prB D.toPre F) (LB.wchart D.toPre.P.L (D.toPre.famφB α) j) hηU hP ((σ i).f j)
    exact le_of_le_of_eq (v_alg_nonneg hϖ hv _) (congrArg v hb).symm
  have hterm : ∀ i, ((r : ℚ) : WithTop ℚ) ≤
      v (a i * evalTop _ hZ (((DegPre.zF D.toPre F).left.app _).hom ((σF i).f j))) := fun i => by
    rw [AddValuation.map_mul]
    calc ((r : ℚ) : WithTop ℚ) = ((r : ℚ) : WithTop ℚ) + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add (ha i) (hbnn i)
  have hvx : v (x * evalTop _ hW (τ.s j).val) = v x := by rw [AddValuation.map_mul, hvT, add_zero]
  rw [← hvx, ← hE2]
  exact Finset.sum_induction _ (fun y => ((r : ℚ) : WithTop ℚ) ≤ v y)
    (fun y z hy hz => le_trans (le_min hy hz) (v.map_add y z)) (by simp) (fun i _ => hterm i)
end ReciprocityTheory.ChartRestriction.G.DVR.GC
