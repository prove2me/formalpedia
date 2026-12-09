-- Prove2me | solution 1 for CondGeoVerif.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T09:40:37.927995+00:00
-- url     : https://prove2.me/submissions/21775679-f9dc-42a9-b6dc-38e8cf6a6d0c

import Definitions.hex_36.hex_36.Def_CondGeoVerif_Mprog
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Definitions.hex_b5.hex_74.Def_CondGeoVerif_Jprog
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_e6.hex_c0.Def_CondGeoVerif_projClass
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
-- CGHilbertMomentsCompact
section CGSource0

open Set Metric
open scoped RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_weak_hilbert_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (R : ℝ) :
    IsCompact ((toWeakSpace ℝ E) '' closedBall (0:E) R) := by
  let T (f : WeakDual ℝ E) : WeakSpace ℝ E :=
    toWeakSpace ℝ E ((InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f))
  have hm : Continuous T := by
    apply WeakBilin.continuous_of_continuous_eval
    intro g
    let x := (InnerProductSpace.toDual ℝ E).symm g
    have H (f : WeakDual ℝ E) :
        g ((InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f)) = f x := by
      rw [← InnerProductSpace.toDual_symm_apply,real_inner_comm,InnerProductSpace.toDual_symm_apply]
      rfl
    change Continuous (fun f : WeakDual ℝ E => g ((InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f)))
    simp_rw [H]
    exact WeakDual.eval_continuous x
  have HC := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) R).image hm
  convert HC using 1
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ E) z),?_,?_⟩
    · change (InnerProductSpace.toDual ℝ E) z ∈ closedBall (0 : StrongDual ℝ E) R
      simpa only [Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using hz
    · simp [T]
  · rintro ⟨f,hf,rfl⟩
    refine ⟨(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual f),?_,rfl⟩
    simp only [mem_preimage,Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] at hf ⊢
    exact hf

theorem cg_protocol_weak_hilbert_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    {R : ℝ} (hb : S ⊆ closedBall (0:E) R) : IsCompact ((toWeakSpace ℝ E) '' S) := by
  have H : IsClosed ((toWeakSpace ℝ E) '' S) := by
    have h := hc.toWeakSpace_closure ℝ
    rw [hs.closure_eq] at h
    rw [h]
    exact isClosed_closure
  exact (cg_protocol_weak_hilbert_ball R).of_isClosed_subset H (Set.image_mono hb)

theorem cg_protocol_hilbert_moment_compact {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} (hc : Convex ℝ S) (hs : IsClosed S)
    {R : ℝ} (hb : S ⊆ closedBall (0:E) R) (F : I → StrongDual ℝ E) :
    IsCompact ((fun x i => F i x) '' S) := by
  let G (x : WeakSpace ℝ E) (i : I) := F i ((toWeakSpace ℝ E).symm x)
  have hg : Continuous G := continuous_pi fun i =>
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip (F i)
  have H := (cg_protocol_weak_hilbert_compact hc hs hb).image hg
  rw [Set.image_image] at H
  exact H

end CondGeoVerif
end CGSource0

-- CGL2ClipBox
section CGSource1

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

abbrev cgL2 {X : Type*} [MeasurableSpace X] (P : Measure X) := Lp ℝ 2 P

noncomputable def cgL2Box {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] :
    Set (cgL2 P) := Icc 0 (Lp.const 2 P 1)

theorem cg_protocol_clip_memLp {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (e : X → ℝ) (he : Measurable e) (h01 : ∀ x, 0 ≤ e x ∧ e x ≤ 1) :
    MemLp e 2 P :=
  (memLp_const (1:ℝ)).of_le he.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => by
    simpa [Real.norm_eq_abs,abs_of_nonneg (h01 x).1] using (h01 x).2))

theorem cg_protocol_L2Box_ae {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (e : cgL2 P) :
    e ∈ cgL2Box P ↔ ∀ᵐ x ∂P, 0 ≤ e x ∧ e x ≤ 1 := by
  constructor
  · intro h
    filter_upwards [(Lp.coeFn_nonneg e).2 h.1, (Lp.coeFn_le _ _).2 h.2, Lp.coeFn_const (p:=2) (μ:=P) (1:ℝ)] with x xlo xhi h1
    rw [h1] at xhi
    exact ⟨xlo,xhi⟩
  · intro h
    refine ⟨(Lp.coeFn_nonneg e).1 (h.mono fun _ hx => hx.1),(Lp.coeFn_le _ _).1 ?_⟩
    filter_upwards [h,Lp.coeFn_const (p:=2) (μ:=P) (1:ℝ)] with x hx h1
    exact h1.symm ▸ hx.2

theorem cg_protocol_L2Box_toLp {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {e : X → ℝ} (he : Measurable e) (h01 : ∀ x, 0 ≤ e x ∧ e x ≤ 1) :
    (cg_protocol_clip_memLp P e he h01).toLp e ∈ cgL2Box P := by
  apply (cg_protocol_L2Box_ae P _).2
  filter_upwards [MemLp.coeFn_toLp (cg_protocol_clip_memLp P e he h01)] with x hx
  exact hx.symm ▸ h01 x

theorem cg_protocol_L2Box_repr {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (u : cgL2 P) (hu : u ∈ cgL2Box P) :
    ∃ e : X → ℝ, Measurable e ∧ (∀ x, 0 ≤ e x ∧ e x ≤ 1) ∧ u =ᵐ[P] e := by
  let g := (Lp.aestronglyMeasurable u).aemeasurable.mk u
  have hg : Measurable g := (Lp.aestronglyMeasurable u).aemeasurable.measurable_mk
  let e (x : X) := min 1 (max 0 (g x))
  have h : (u : X → ℝ) =ᵐ[P] g := (Lp.aestronglyMeasurable u).aemeasurable.ae_eq_mk
  refine ⟨e, measurable_const.min (measurable_const.max hg),fun _ => ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩,?_⟩
  filter_upwards [h,(cg_protocol_L2Box_ae P u).1 hu] with x hx hb
  dsimp [e]
  rw [← hx,max_eq_right hb.1,min_eq_right hb.2]

theorem cg_protocol_L2Box_compact {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] :
    Convex ℝ (cgL2Box P) ∧ IsClosed (cgL2Box P) ∧ cgL2Box P ⊆ closedBall (0:cgL2 P) 1 := by
  refine ⟨?_,isClosed_Icc,?_⟩
  · intro x hx y hy a b ha hb hab
    apply (cg_protocol_L2Box_ae P _).2
    filter_upwards [(cg_protocol_L2Box_ae P _).1 hx,(cg_protocol_L2Box_ae P _).1 hy,
      Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y] with p hx hy hadd has hbs
    rw [hadd]
    change 0 ≤ (a • x) p + (b • y) p ∧ (a • x) p + (b • y) p ≤ 1
    rw [has,hbs]
    change 0 ≤ a * x p + b*y p ∧ a*x p+b*y p ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      (add_le_add (mul_le_of_le_one_right ha hx.2) (mul_le_of_le_one_right hb hy.2)).trans_eq hab⟩
  · intro e he
    have H : ‖e‖ ≤ ‖Lp.const 2 P (1:ℝ)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(cg_protocol_L2Box_ae P e).1 he,Lp.coeFn_const (p:=2) (μ:=P) (1:ℝ)] with p hp h
      rw [h]
      simpa only [Real.norm_eq_abs,abs_of_nonneg hp.1,Function.const_apply,abs_one] using hp.2
    rw [Lp.norm_const] at H
    · simpa using H
    · norm_num

end CondGeoVerif
end CGSource1

-- CGCompactSupport
section CGSource2

open Set Metric
open scoped RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_max_fiber {E : Type*} [TopologicalSpace E] [T2Space E]
    {S : Set (E × ℝ)} (hS : IsCompact S) (b : E)
    (hb : ∃ t, (b,t) ∈ S) :
    ∃ t, (b,t) ∈ S ∧ ∀ y, (b,y) ∈ S → y ≤ t := by
  let T := S ∩ (Prod.fst ⁻¹' ({b} : Set E))
  have hT : IsCompact T := hS.inter_right ((isClosed_singleton : IsClosed ({b} : Set E)).preimage continuous_fst)
  obtain ⟨v,hv⟩ := hb
  obtain ⟨p,hp,hmax⟩ := hT.exists_isMaxOn (show T.Nonempty from ⟨(b,v),hv,rfl⟩) (by fun_prop : ContinuousOn Prod.snd T)
  refine ⟨p.2,?_,fun y hy => hmax (show (b,y) ∈ T from ⟨hy,rfl⟩)⟩
  have H : p.1 = b := hp.2
  simpa [← H] using hp.1

theorem cg_protocol_approx_fiber_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (E × ℝ)} (hS : IsClosed S) (hc : Convex ℝ S) (b : E)
    {t ε : ℝ} (hb : (b,t) ∈ S) (ht : ∀ y, (b,y) ∈ S → y ≤ t) (hε : 0 < ε) :
    ∃ f : StrongDual ℝ E, ∀ q ∈ S, q.2 + f (q.1-b) ≤ t + ε := by
  have hnb : (b,t+ε) ∉ S := fun h => (not_le_of_gt (lt_add_of_pos_right _ hε)) (ht _ h)
  obtain ⟨L,a,ha,ha'⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℝ) hc hS hnb
  change a < L (b,t+ε) at ha'
  let c := L (0,1)
  let A : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have he (p : E × ℝ) : L p = A p.1 + p.2*c := by
    have H : p = (p.1,0) + p.2 • (0,1) := by ext <;> simp
    rw [H,map_add,map_smul]
    change L (p.1,0) + p.2 * L (0,1) = _
    simp [A,c]
  have hcp : 0 < c := by
    have H := ha (b,t) hb
    change L (b,t) < a at H
    rw [he] at H ha'
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hε.le h]
  refine ⟨c⁻¹ • A,fun q hq => ?_⟩
  have H := ha q hq
  change L q < a at H
  rw [he] at H ha'
  have H' : c * (q.2 + (c⁻¹ • A) (q.1-b)) ≤ c*(t+ε) := by
    rw [map_sub]
    change c*(q.2 + (c⁻¹ * A q.1 - c⁻¹ * A b)) ≤ _
    have hcc : c*c⁻¹ = 1 := mul_inv_cancel₀ hcp.ne'
    calc
      _ = c*q.2 + (A q.1-A b) := by
        rw [mul_add,mul_sub,← mul_assoc,← mul_assoc,hcc,one_mul,one_mul]
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left H' hcp

end CondGeoVerif
end CGSource2

-- CGAllocationCore
section CGSource3

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory

namespace CondGeoVerif
open scoped Matrix MatrixOrder

theorem cg_ind_bounds (v : Bool) : 0 ≤ ind v ∧ ind v ≤ 1 := by cases v <;> simp [ind]
theorem cg_ind_measurable : Measurable ind := Measurable.of_discrete

theorem cg_coordinate_mean (r : ℕ) (i : Fin r) :
    ∫ z : Vec r, z i ∂(gauss r) = 0 := by
  let L : Vec r →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin r => ℝ) i
  exact integral_strongDual_stdGaussian L

theorem cg_const_alloc {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    (fun _ => η) ∈ errorAllocs j η r := by
  refine ⟨measurable_const,fun _ => ⟨hη0,hη1⟩,by simp,?_⟩
  intro _ i
  rw [integral_mul_const,cg_coordinate_mean,zero_mul]

theorem cg_alloc_subset {r : ℕ} {η : ℝ} : errorAllocs 1 η r ⊆ errorAllocs 0 η r := by
  intro e he
  exact ⟨he.1,he.2.1,he.2.2.1,fun h => False.elim ((by decide : (0 : Fin 2) ≠ 1) h)⟩

theorem cg_bounded_alloc_integrable {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) : Integrable e (gauss r) := by
  apply Integrable.of_bound he.aestronglyMeasurable 1
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]
  exact (hb z).2

theorem cg_bounded_obj_integrable {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) {D : Vec r → Bool} (hD : Measurable D) :
    Integrable (fun z => e z * ind (D z)) (gauss r) := by
  apply cg_bounded_alloc_integrable (he.mul (cg_ind_measurable.comp hD))
  intro z
  have H := cg_ind_bounds (D z)
  exact ⟨mul_nonneg (hb z).1 H.1, (mul_le_of_le_one_right (hb z).1 H.2).trans (hb z).2⟩

noncomputable def cgObj {r : ℕ} (D : Vec r → Bool) (e : Vec r → ℝ) : ℝ :=
  ∫ z, e z * ind (D z) ∂(gauss r)

theorem cg_obj_range {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (hb : ∀ z, 0 ≤ e z ∧ e z ≤ 1) {D : Vec r → Bool} (hD : Measurable D) :
    0 ≤ cgObj D e ∧ cgObj D e ≤ 1 := by
  constructor
  · exact integral_nonneg (fun z => mul_nonneg (hb z).1 (cg_ind_bounds _).1)
  · have H := integral_mono (cg_bounded_obj_integrable he hb hD)
      (integrable_const (1 : ℝ) (μ:=gauss r)) (fun z =>
        (mul_le_of_le_one_right (hb z).1 (cg_ind_bounds _).2).trans (hb z).2)
    simpa [cgObj] using H

theorem cg_Mprog_bdd {r : ℕ} (j : Fin 2) (η : ℝ) {D : Vec r → Bool} (hD : Measurable D) :
    BddAbove (cgObj D '' errorAllocs j η r) := by
  refine ⟨1,?_⟩
  rintro _ ⟨e,he,rfl⟩
  exact (cg_obj_range he.1 he.2.1 hD).2

theorem cg_Mprog_bounds {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {D : Vec r → Bool} (hD : Measurable D) : 0 ≤ Mprog j η D ∧ Mprog j η D ≤ 1 := by
  let e : Vec r → ℝ := fun _ => η
  have he : e ∈ errorAllocs j η r := cg_const_alloc j hη0 hη1
  change 0 ≤ sSup (cgObj D '' errorAllocs j η r) ∧ _
  refine ⟨(cg_obj_range he.1 he.2.1 hD).1.trans
    (le_csSup (cg_Mprog_bdd j η hD) ⟨e,he,rfl⟩),?_⟩
  exact csSup_le ⟨_,⟨e,he,rfl⟩⟩ (fun _ ⟨a,ha,hr⟩ => hr ▸ (cg_obj_range ha.1 ha.2.1 hD).2)

theorem cg_Mprog_order {r : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {D : Vec r → Bool}
    (hD : Measurable D) : Mprog 1 η D ≤ Mprog 0 η D := by
  change sSup (cgObj D '' errorAllocs 1 η r) ≤ sSup (cgObj D '' errorAllocs 0 η r)
  apply csSup_le (Set.Nonempty.image _ ⟨fun _ => η,cg_const_alloc 1 hη0 hη1⟩)
  rintro _ ⟨e,he,rfl⟩
  exact le_csSup (cg_Mprog_bdd 0 η hD) ⟨e,cg_alloc_subset he,rfl⟩

theorem cg_Mprog_false {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Mprog j η (fun _ : Vec r => false) = 0 := by
  have he : errorAllocs j η r |>.Nonempty := ⟨fun _ => η,cg_const_alloc j hη0 hη1⟩
  have h : (cgObj (fun _ : Vec r => false) '' errorAllocs j η r) = {0} := by
    ext x
    constructor
    · rintro ⟨e,_,rfl⟩
      simp [cgObj,ind]
    · intro H
      obtain ⟨e,he⟩ := he
      exact ⟨e,he,by simpa [cgObj,ind] using H.symm⟩
  change sSup (cgObj (fun _ : Vec r => false) '' errorAllocs j η r)=0
  rw [h,csSup_singleton]

theorem cg_matVec_measurable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (matVec A) := by
  unfold matVec
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun x : Vec n => ∑ j : Fin n, A i j * x j)
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable

theorem cg_Dfga_joint {k : ℕ} (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (fun p : Vec k × Vec k => Dfga f g A p.1 p.2) := by
  have h := hg.comp (((cg_matVec_measurable Aᵀ).comp measurable_fst).add
    ((cg_matVec_measurable (sqrtGram A)).comp measurable_snd))
  have hh : (fun p : Vec k × Vec k => Dfga f g A p.1 p.2) =
      fun p => if g (matVec Aᵀ p.1 + matVec (sqrtGram A) p.2) ≠ f p.1 then true else false := by
    funext p
    by_cases h : g (matVec Aᵀ p.1 + matVec (sqrtGram A) p.2) ≠ f p.1 <;> simp [Dfga,h]
  rw [hh]
  exact measurable_const.ite ((measurableSet_eq_fun h (hf.comp measurable_fst)).compl) measurable_const

theorem cg_Dfga_diagonal {k : ℕ} (f : Vec k → Bool) (u z : Vec k) :
    Dfga f f (1 : Matrix (Fin k) (Fin k) ℝ) u z = false := by
  have h₀ : sqrtGram (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := by simp [sqrtGram,CFC.sqrt_zero]
  have h₁ : matVec (1 : Matrix (Fin k) (Fin k) ℝ) u = u := by simp [matVec]
  have h₂ : matVec (0 : Matrix (Fin k) (Fin k) ℝ) z = 0 := by simp [matVec]
  simp [Dfga, h₀,h₁,h₂]

theorem cg_Jprog_diagonal {k : ℕ} (f : Vec k → Bool) (j : Fin 2) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Jprog j f f 1 η=0 := by
  have h (u : Vec k) : Dfga f f (1 : Matrix (Fin k) (Fin k) ℝ) u = fun _ => false :=
    funext (cg_Dfga_diagonal f u)
  simp [Jprog,h,cg_Mprog_false j hη0 hη1]

end CondGeoVerif
end CGSource3

-- CGVolumetricNet
section CGSource4

open MeasureTheory Set Metric
open scoped ENNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A finite collection of r-separated centers in a bounded ball has a
dimension-proportional logarithmic size bound, by disjoint smaller balls. -/
theorem cg_card_separated_ball (s : Finset E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y) :
    (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  let c : ℝ≥0∞ := (volume : Measure E) (ball 0 1)
  have hc : 0 < c := measure_ball_pos volume _ (by norm_num)
  have hc' : c ≠ ∞ := measure_ball_ne_top
  have hb (x : E) {a : ℝ} (ha : 0 < a) :
      (volume : Measure E) (ball x a) = ENNReal.ofReal (a ^ d) * c :=
    Measure.addHaar_ball_of_pos volume x ha
  have hd : Set.PairwiseDisjoint (↑s : Set E) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0 : E) (R+r) := by
    intro y hy
    simp only [mem_iUnion, mem_ball] at hy ⊢
    obtain ⟨x, hx, hdist⟩ := hy
    have H := dist_triangle y x (0 : E)
    simp only [dist_zero_right] at H ⊢
    linarith [hs x hx, (show dist y (0 : E) = ‖y‖ from dist_zero_right y)]
  have heq : (volume : Measure E) (⋃ x ∈ s, ball x r) =
      (s.card : ℝ≥0∞) * (ENNReal.ofReal (r ^ d) * c) := by
    rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)]
    simp_rw [hb _ hr]
    simp
  have hle := measure_mono (μ := (volume : Measure E)) hsub
  rw [heq, hb 0 (by linarith)] at hle
  have ht := ENNReal.toReal_mono (b := ENNReal.ofReal ((R+r)^d) * c)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ r^d by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (R+r)^d by positivity)] at ht
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc'
  have hu : (s.card : ℝ) * r^d ≤ (R+r)^d := by
    rw [← mul_assoc] at ht
    exact le_of_mul_le_mul_right ht hcR
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr d)).mpr hu

/-- An internal finite net of a bounded set, with a volumetric size bound. -/
theorem cg_internal_net_of_bounded {A : Set E} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ 2*r) ∧
      (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  classical
  let Ok (s : Finset E) : Prop := (↑s : Set E) ⊆ A ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r ≤ dist x y
  let B : ℝ := ((R+r)/r) ^ Module.finrank ℝ E
  let P (n : ℕ) := ∃ s : Finset E, Ok s ∧ s.card = n
  have hsize {s : Finset E} (hs : Ok s) : (s.card : ℝ) ≤ B :=
    cg_card_separated_ball s hR hr (fun x hx => hA x (hs.1 hx)) hs.2
  have hsizeNat {s : Finset E} (hs : Ok s) : s.card ≤ ⌈B⌉₊ := by
    exact_mod_cast (hsize hs).trans (Nat.le_ceil B)
  have hzero : P 0 := ⟨∅, by simp [Ok], by simp⟩
  let N := Nat.findGreatest P ⌈B⌉₊
  obtain ⟨s, hs, hcard⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s, hs.1, ?_, hsize hs⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun H => (by linarith [h x H, dist_self x] : False)
  let t := insert x s
  have ht : Ok t := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hh : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      exact hh.elim (fun h => h ▸ hx) (fun hn => hs.1 hn)
    · intro y hy z hz hyz
      have hay : y = x ∨ y ∈ s := Finset.mem_insert.mp hy
      have haz : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      rcases hay with hyx | hys
      · rcases haz with hzx | hzs
        · exact (hyz (hyx.trans hzx.symm)).elim
        · rw [hyx]; exact (h z hzs).le
      · rcases haz with hzx | hzs
        · rw [hzx, dist_comm]; exact (h y hys).le
        · exact hs.2 y hys z hzs hyz
  have htc : t.card = N + 1 := by rw [show t = insert x s from rfl, Finset.card_insert_of_notMem hxs, hcard]
  have hmax := Nat.le_findGreatest (hsizeNat ht) (show P t.card from ⟨t, ht, rfl⟩)
  change t.card ≤ N at hmax
  omega

end

end CGSource4

-- CGFrameNet
section CGSource5

open Set Metric ProjLikeRetr.Stiefel
open scoped Matrix

namespace CondGeoVerif

private noncomputable def cgVecMat {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin k) :=
  WithLp.toLp 2 (fun p => W p.1 p.2)

private theorem cg_vecMat_norm {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ) :
    ‖cgVecMat W‖ = frob W := by
  rw [EuclideanSpace.norm_eq, frob]
  congr 1
  simpa only [cgVecMat, Finset.univ_product_univ, Finset.sum_product,
    Real.norm_eq_abs, sq_abs] using
    (Finset.sum_product (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin k)))
      (f := fun p : Fin d × Fin k => W p.1 p.2 ^ 2))

private theorem cg_vecMat_dist {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) :
    dist (cgVecMat W) (cgVecMat W') = frob (W-W') := by
  rw [dist_eq_norm, ← cg_vecMat_norm]
  rfl

theorem cg_stiefel_frob {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : frob W = Real.sqrt k := by
  have hh : Wᵀ * W = 1 := hW
  have hcol (j : Fin k) : ∑ i : Fin d, W i j ^ 2 = 1 := by
    have H := congrFun (congrFun hh j) j
    simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two] at H ⊢
    exact H
  unfold frob
  congr 1
  rw [Finset.sum_comm]
  simp [hcol]

/-- At fixed feature count, the logarithm of the number of frame candidates
grows at most linearly with ambient dimension. -/
theorem cg_stiefel_finite_net (d k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Net : Finset (Matrix (Fin d) (Fin k) ℝ), (↑Net : Set _) ⊆ stiefel d k ∧
      (∀ W ∈ stiefel d k, ∃ V ∈ Net, frob (W-V) ≤ ρ) ∧
      (Net.card : ℝ) ≤ ((Real.sqrt k + ρ/2)/(ρ/2)) ^ (d*k) := by
  classical
  let A := cgVecMat '' stiefel d k
  have hA (z : EuclideanSpace ℝ (Fin d × Fin k)) (hz : z ∈ A) :
      ‖z‖ ≤ Real.sqrt k := by
    rcases hz with ⟨W, hW, rfl⟩
    rw [cg_vecMat_norm, cg_stiefel_frob hW]
  obtain ⟨S, hS, hnet, hc⟩ := cg_internal_net_of_bounded
    (A := A) (Real.sqrt_nonneg k) (show 0 < ρ/2 by linarith) hA
  let decode (z : EuclideanSpace ℝ (Fin d × Fin k)) : Matrix (Fin d) (Fin k) ℝ :=
    fun i j => z (i,j)
  have he (z : EuclideanSpace ℝ (Fin d × Fin k)) : cgVecMat (decode z) = z := by
    ext p; rfl
  have hd (W : Matrix (Fin d) (Fin k) ℝ) : decode (cgVecMat W) = W := by
    ext i j; rfl
  refine ⟨S.image decode, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨W, hW, rfl⟩ := hS hz
    simpa [hd] using hW
  · intro W hW
    obtain ⟨z, hz, hzdist⟩ := hnet (cgVecMat W) ⟨W,hW,rfl⟩
    refine ⟨decode z, Finset.mem_image.mpr ⟨z,hz,rfl⟩, ?_⟩
    rw [← cg_vecMat_dist, he]
    linarith
  · have hcard := (show ((S.image decode).card : ℝ) ≤ (S.card : ℝ) by exact_mod_cast Finset.card_image_le)
    refine hcard.trans ?_
    simpa [finrank_euclideanSpace] using hc

end CondGeoVerif

end CGSource5

-- CGGaussianFrame
section CGSource6

open MeasureTheory ProbabilityTheory ProjLikeRetr.Stiefel
open scoped Matrix RealInnerProductSpace

namespace CondGeoVerif

theorem cg_matVec_continuous {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (matVec W) := by
  have h : matVec W = (fun x => W.toEuclideanLin x) := by
    funext x
    exact (Matrix.toEuclideanLin_apply W x).symm
  rw [h]
  exact W.toEuclideanLin.continuous_of_finiteDimensional

private theorem cg_transpose_adjoint {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    Wᵀ.toEuclideanLin = W.toEuclideanLin.adjoint := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1

theorem cg_matVec_mul {m n p : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin p) ℝ) (x : Vec p) :
    matVec W (matVec V x) = matVec (W * V) x := by
  unfold matVec
  rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]

theorem cg_norm_frame {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) (t : Vec k) :
    ‖matVec W t‖ = ‖t‖ := by
  have hWt : Wᵀ * W = 1 := hW
  have hh : ⟪matVec W t, matVec W t⟫ = ⟪t, matVec Wᵀ (matVec W t)⟫ := by
    simpa only [Matrix.toEuclideanLin_apply, matVec] using
      (show ⟪W.toEuclideanLin t, W.toEuclideanLin t⟫ =
          ⟪t, Wᵀ.toEuclideanLin (W.toEuclideanLin t)⟫ by
        rw [cg_transpose_adjoint, LinearMap.adjoint_inner_right])
  rw [cg_matVec_mul, hWt] at hh
  have h1 : matVec (1 : Matrix (Fin k) (Fin k) ℝ) t = t := by simp [matVec]
  rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (matVec W t), norm_nonneg t]

theorem cg_gauss_frame_map {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) : (gauss d).map (matVec Wᵀ) = gauss k := by
  have hmeas : Measurable (matVec Wᵀ) := (cg_matVec_continuous Wᵀ).measurable
  letI : IsProbabilityMeasure ((gauss d).map (matVec Wᵀ)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  calc
    charFun ((gauss d).map (matVec Wᵀ)) t = charFun (gauss d) (matVec W t) := by
      rw [charFun_apply, charFun_apply,
        integral_map hmeas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      congr 1
      funext x
      have hh : ⟪matVec Wᵀ x, t⟫ = ⟪x, matVec W t⟫ := by
        simpa only [Matrix.toEuclideanLin_apply, matVec] using
          (show ⟪Wᵀ.toEuclideanLin x, t⟫ = ⟪x, W.toEuclideanLin t⟫ by
            rw [← LinearMap.adjoint_inner_right, ← cg_transpose_adjoint, Matrix.transpose_transpose])
      rw [hh]
    _ = charFun (gauss k) t := by rw [charFun_stdGaussian, charFun_stdGaussian, cg_norm_frame hW]

end CondGeoVerif

end CGSource6

-- CGFrameMoments
section CGSource7

open Set MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace ENNReal NNReal

namespace CondGeoVerif

private noncomputable def cgRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    StrongDual ℝ (Vec n) :=
  innerSL ℝ (WithLp.toLp 2 (M i))

private theorem cgRow_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (x : Vec n) : cgRow M i x = matVec M x i := by
  rw [cgRow, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [matVec, Matrix.mulVec, dotProduct, mul_comm]

private theorem cgRow_integrable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Integrable (fun x : Vec n => (matVec M x i)^2) (gauss n) := by
  simp_rw [← cgRow_apply]
  have h : MemLp (cgRow M i) 2 (gauss n) :=
    (IsGaussian.memLp_two_id (μ := gauss n)).continuousLinearMap_comp (cgRow M i)
  exact h.integrable_sq

private theorem cgRow_square {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (∫ x, (matVec M x i)^2 ∂(gauss n)) = ∑ j, M i j ^ 2 := by
  simp_rw [← cgRow_apply]
  have h := variance_dual_stdGaussian (cgRow M i)
  rw [variance_eq_integral (cgRow M i).continuous.aemeasurable, integral_strongDual_stdGaussian] at h
  simpa only [sub_zero, cgRow, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq] using h

theorem cg_matVec_integrable_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun x => ‖matVec M x‖ ^ 2) (gauss n) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ (fun i _ => cgRow_integrable M i)

theorem cg_matVec_mean_norm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (∫ x, ‖matVec M x‖ ^ 2 ∂(gauss n)) = frob M ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => cgRow_integrable M i)]
  simp_rw [cgRow_square]
  rw [frob, Real.sq_sqrt (by positivity)]

theorem cg_frob_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frob Mᵀ = frob M := by
  unfold frob
  congr 1
  simpa [Matrix.transpose_apply] using
    (Finset.sum_comm (f := fun (i : Fin n) (j : Fin m) => M j i ^ 2))

theorem cg_matVec_sub {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) :
    matVec M x - matVec N x = matVec (M - N) x := by
  unfold matVec
  rw [Matrix.sub_mulVec]
  rfl

theorem cg_frame_tail {d k : ℕ} (W W' : Matrix (Fin d) (Fin k) ℝ) {r : ℝ≥0}
    (hr : 0 < r) :
    gauss d {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ≤
      ENNReal.ofReal (frob (W - W') ^ 2 / (r : ℝ) ^ 2) := by
  let M := (W - W')ᵀ
  let g : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (‖matVec M x‖ ^ 2)
  have hg : Measurable g := by
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((cg_matVec_continuous M).norm.pow 2).measurable)
  have hpos : 0 < (r : ℝ) ^ 2 := by positivity
  have ht : {x | (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x)} ⊆
      {x | ENNReal.ofReal ((r : ℝ)^2) ≤ g x} := by
    intro x hx
    change (r : ℝ≥0∞) < edist (matVec Wᵀ x) (matVec W'ᵀ x) at hx
    rw [edist_dist, dist_eq_norm, cg_matVec_sub, ← Matrix.transpose_sub] at hx
    change (r : ℝ≥0∞) < ENNReal.ofReal ‖matVec M x‖ at hx
    have hh : (r : ℝ) < ‖matVec M x‖ := by
      by_contra! h
      have hh' := ENNReal.ofReal_le_ofReal h
      exact hx.not_ge (by simpa using hh')
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ r.2 hh.le 2)
  refine (measure_mono ht).trans ?_
  refine (meas_ge_le_lintegral_div hg.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans_eq ?_
  change ((∫⁻ x, ENNReal.ofReal (‖matVec M x‖ ^ 2) ∂(gauss d)) /
      ENNReal.ofReal ((r : ℝ) ^ 2)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (cg_matVec_integrable_norm_sq M)
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖matVec M x‖),
      cg_matVec_mean_norm_sq, cg_frob_transpose, ENNReal.ofReal_div_of_pos hpos]

end CondGeoVerif

end CGSource7

-- CGCoupling
section CGSource8

open Set MeasureTheory
open scoped ENNReal NNReal

/-- Two variables with the same marginal can disagree in label only by
entering a small exceptional set or by being separated by a fixed distance. -/
theorem cg_compact_coupling {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    (f : Y → Bool) (hf : Measurable f) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      (u v : X → Y), Measurable u → Measurable v →
      μ.map u = ν → μ.map v = ν →
      μ {x | f (u x) ≠ f (v x)} ≤ (ε + ε) + (ε + ε) +
        μ {x | (r : ℝ≥0∞) < edist (u x) (v x)} := by
  let A : Set Y := f ⁻¹' {false}
  let B : Set Y := f ⁻¹' {true}
  have hA : MeasurableSet A := hf (measurableSet_singleton _)
  have hB : MeasurableSet B := hf (measurableSet_singleton _)
  obtain ⟨K, hKA, hK, hδK⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top ν A) he
  obtain ⟨L, hLB, hL, hδL⟩ := hB.exists_isCompact_sdiff_lt (measure_ne_top ν B) he
  have hdis : Disjoint K L := by
    refine Set.disjoint_left.mpr ?_
    intro x hxK hxL
    have h0 : f x = false := hKA hxK
    have h1 : f x = true := hLB hxL
    simp [h0] at h1
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hK hL.isClosed hdis
  let bad : Set Y := (K ∪ L)ᶜ
  have hbad : MeasurableSet bad := (hK.isClosed.measurableSet.union hL.isClosed.measurableSet).compl
  have hsmall : ν bad ≤ ε + ε := by
    have hib : bad ⊆ (A \ K) ∪ (B \ L) := by
      intro x hx
      have hk : x ∉ K ∧ x ∉ L := by simpa [bad] using hx
      cases hfx : f x
      · exact Or.inl ⟨hfx, hk.1⟩
      · exact Or.inr ⟨hfx, hk.2⟩
    exact (measure_mono hib).trans ((measure_union_le _ _).trans (add_le_add hδK.le hδL.le))
  refine ⟨r, hr, ?_⟩
  intro X _ μ u v hu hv hum hvm
  have hsub : {x | f (u x) ≠ f (v x)} ⊆
      (u ⁻¹' bad ∪ v ⁻¹' bad) ∪ {x | (r : ℝ≥0∞) < edist (u x) (v x)} := by
    intro x hx
    by_cases hux : u x ∈ bad
    · exact Or.inl (Or.inl hux)
    by_cases hvx : v x ∈ bad
    · exact Or.inl (Or.inr hvx)
    have hux' : u x ∈ K ∨ u x ∈ L := by exact not_not.mp hux
    have hvx' : v x ∈ K ∨ v x ∈ L := by exact not_not.mp hvx
    change f (u x) ≠ f (v x) at hx
    rcases hux' with huK | huL <;> rcases hvx' with hvK | hvL
    · exact (hx ((show f (u x) = false from hKA huK).trans
        (show f (v x) = false from hKA hvK).symm)).elim
    · exact Or.inr (hsep _ huK _ hvL)
    · apply Or.inr
      change (r : ℝ≥0∞) < edist (u x) (v x)
      rw [edist_comm]
      exact hsep _ hvK _ huL
    · exact (hx ((show f (u x) = true from hLB huL).trans
        (show f (v x) = true from hLB hvL).symm)).elim
  have hx : μ (u ⁻¹' bad) = ν bad := by rw [← hum, Measure.map_apply hu hbad]
  have hy : μ (v ⁻¹' bad) = ν bad := by rw [← hvm, Measure.map_apply hv hbad]
  have hp : μ (u ⁻¹' bad ∪ v ⁻¹' bad) ≤ (ε + ε) + (ε + ε) := by
    calc
      _ ≤ μ (u ⁻¹' bad) + μ (v ⁻¹' bad) := measure_union_le _ _
      _ = ν bad + ν bad := congrArg₂ (· + ·) hx hy
      _ ≤ _ := add_le_add hsmall hsmall
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hp le_rfl))

end CGSource8

-- CGModulus
section CGSource9

open Set Filter
open scoped Topology

/-- Uniform small-scale control of bounded nonnegative values produces a
monotone envelope, with no restriction on the size of the index type. -/
theorem boundedEnvelope_of_uniform {I : Type*} (r p : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, r i ≤ δ → p i ≤ ε) :
    ∃ ω : ℝ → ℝ, MonotoneOn ω (Ici 0) ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) ∧
      Tendsto ω (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      ∀ i s, r i ≤ s → p i ≤ ω s := by
  let values (s : ℝ) : Set ℝ := {0} ∪ {x | ∃ i : I, r i ≤ s ∧ p i = x}
  have hzero (s : ℝ) : 0 ∈ values s := Or.inl (by simp)
  have hnonempty (s : ℝ) : (values s).Nonempty := ⟨0, hzero s⟩
  have hnested {s t : ℝ} (hst : s ≤ t) : values s ⊆ values t := by
    rintro x (hx | ⟨i, hi, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i, hi.trans hst, rfl⟩
  have hbound (s : ℝ) : BddAbove (values s) := by
    refine ⟨1, ?_⟩
    rintro x (hx | ⟨i, hi, rfl⟩)
    · have h : x = 0 := hx
      simp [h]
    · exact (hp i).2
  have hlow (s : ℝ) : 0 ≤ sSup (values s) := le_csSup (hbound s) (hzero s)
  refine ⟨fun s => sSup (values s), ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact csSup_le_csSup (hbound t) (hnonempty s) (hnested hst)
  · intro s _
    refine ⟨hlow s, csSup_le (hnonempty s) ?_⟩
    exact (hbound s).elim fun b hb => by
      rintro x (hx | ⟨i, hi, rfl⟩)
      · have h : x = 0 := hx
        simp [h]
      · exact (hp i).2
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδp⟩ := hu (ε / 2) (by linarith)
    have hball : Metric.ball (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hball] with s hs
    have hs' : s ≤ δ := by
      have hh := Metric.mem_ball.mp hs
      rw [Real.dist_eq, sub_zero] at hh
      exact (le_abs_self s).trans hh.le
    have hupper : sSup (values s) ≤ ε / 2 := by
      refine csSup_le (hnonempty s) ?_
      rintro x (hx | ⟨i, hi, rfl⟩)
      · have h : x = 0 := hx
        linarith
      · exact hδp i (hi.trans hs')
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlow s)]
    linarith
  · intro i s h
    exact le_csSup (hbound s) (Or.inr ⟨i, h, rfl⟩)

end CGSource9

-- CGExactA3
section CGSource10

open MeasureTheory ProjLikeRetr.Stiefel
open scoped Matrix ENNReal NNReal Topology

namespace CondGeoVerif

/-- **Lemma A.3 (Dimension-independent disagreement modulus)** (Chen, *The Conditional Geometry of
Statistical Verification*, manuscript, October 2026, sha256 07a66d18…, p.15 = PDF p.18). For a
Borel rule `f : ℝᵏ → {−1, 1}` there is a nondecreasing `ω_f : [0, ∞) → [0, 1]` with
`ω_f(s) → 0` as `s ↓ 0` such that, in every ambient dimension `d`, orthonormal `k`-frames `W, W'`
satisfy `P{f(WᵀX) ≠ f(W'ᵀX)} ≤ ω_f(‖W − W'‖_F)`, `X ∼ N(0, I_d)`. Consequently a Euclidean
`ρ`-net of a set of orthonormal frames is a prediction-disagreement `ω_f(ρ)`-net.

**Formalization Note** `ω_f` is chosen before `d`. The net clause is stated for every set of
orthonormal frames and every net of orthonormal frames, compact or not. -/
theorem lemma_A_3 {k : ℕ} (f : Vec k → Bool) (hf : Measurable f) :
    ∃ ω : ℝ → ℝ, MonotoneOn ω (Set.Ici 0) ∧ (∀ s : ℝ, 0 ≤ s → 0 ≤ ω s ∧ ω s ≤ 1) ∧
      Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ d : ℕ, ∀ W ∈ stiefel d k, ∀ W' ∈ stiefel d k,
        (gauss d {x | frameRule f W x ≠ frameRule f W' x}).toReal ≤ ω (frob (W - W'))) ∧
      (∀ d : ℕ, ∀ S Net : Set (Matrix (Fin d) (Fin k) ℝ), S ⊆ stiefel d k → Net ⊆ stiefel d k →
        ∀ ρ : ℝ, 0 ≤ ρ → (∀ W ∈ S, ∃ W' ∈ Net, frob (W - W') ≤ ρ) →
          ∀ W ∈ S, ∃ W' ∈ Net,
            (gauss d {x | frameRule f W x ≠ frameRule f W' x}).toReal ≤ ω ρ) := by
  let I := Σ d : ℕ, {W : Matrix (Fin d) (Fin k) ℝ // W ∈ stiefel d k} ×
    {W : Matrix (Fin d) (Fin k) ℝ // W ∈ stiefel d k}
  let r : I → ℝ := fun i => frob (i.2.1.val - i.2.2.val)
  let p : I → ℝ := fun i =>
    (gauss i.1 {x | frameRule f i.2.1.val x ≠ frameRule f i.2.2.val x}).toReal
  have hr (i : I) : 0 ≤ r i := Real.sqrt_nonneg _
  have hp (i : I) : 0 ≤ p i ∧ p i ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    change (gauss i.1 _).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    apply ENNReal.toReal_mono (by simp)
    calc
      _ ≤ gauss i.1 Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, r i ≤ δ → p i ≤ ε := by
    intro ε hε
    let a := ENNReal.ofReal (ε / 8)
    have ha : a ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    obtain ⟨b, hb, hcouple⟩ := cg_compact_coupling (gauss k) f hf ha
    let δ := (b : ℝ) * Real.sqrt (ε / 2)
    have hb' : (0 : ℝ) < (b : ℝ) := hb
    have hδ : 0 < δ := mul_pos hb' (Real.sqrt_pos.mpr (by linarith))
    refine ⟨δ, hδ, ?_⟩
    intro i hi
    let W := i.2.1.val
    let W' := i.2.2.val
    have hm := hcouple (gauss i.1) (matVec Wᵀ) (matVec W'ᵀ)
      (cg_matVec_continuous Wᵀ).measurable (cg_matVec_continuous W'ᵀ).measurable
      (cg_gauss_frame_map i.2.1.property) (cg_gauss_frame_map i.2.2.property)
    have hsq : frob (W - W') ^ 2 ≤ δ ^ 2 := by
      change frob (W - W') ≤ δ at hi
      have hh : 0 ≤ frob (W - W') := Real.sqrt_nonneg _
      nlinarith
    have htail : frob (W - W') ^ 2 / (b : ℝ)^2 ≤ ε / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        _ ≤ δ ^ 2 := hsq
        _ = _ := by dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hbound := hm.trans (add_le_add le_rfl
      ((cg_frame_tail W W' hb).trans (ENNReal.ofReal_le_ofReal htail)))
    change (gauss i.1 {x | f (matVec Wᵀ x) ≠ f (matVec W'ᵀ x)}).toReal ≤ ε
    have htotal : (a + a) + (a + a) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      dsimp [a]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1 <;> ring
    rw [htotal] at hbound
    simpa [ENNReal.toReal_ofReal (le_of_lt hε)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  obtain ⟨ω, hmono, hb, hlim, henvelope⟩ := boundedEnvelope_of_uniform r p hr hp hu
  refine ⟨ω, hmono, hb, hlim, ?_, ?_⟩
  · intro d W hW W' hW'
    exact henvelope ⟨d, ⟨⟨W, hW⟩, ⟨W', hW'⟩⟩⟩ _ le_rfl
  · intro d S Net hS hN ρ hρ hnet W hW
    obtain ⟨W', hm, hd⟩ := hnet W hW
    exact ⟨W', hm, henvelope ⟨d, ⟨⟨W, hS hW⟩, ⟨W', hN hm⟩⟩⟩ ρ hd⟩

end CondGeoVerif


end CGSource10

-- CGProjectionNet
section CGSource11

open MeasureTheory Set Filter ProjLikeRetr.Stiefel
open scoped Matrix Topology

namespace CondGeoVerif

noncomputable def cgDisagreement {d : ℕ} (f g : Vec d → Bool) : ℝ :=
  (gauss d).real {x | f x ≠ g x}

theorem cg_disagreement_triangle {d : ℕ} (f g h : Vec d → Bool) :
    cgDisagreement f h ≤ cgDisagreement f g + cgDisagreement g h := by
  let A : Set (Vec d) := {x | f x ≠ g x}
  let B : Set (Vec d) := {x | g x ≠ h x}
  have hh : {x | f x ≠ h x} ⊆ A ∪ B := by
    intro x hx
    by_cases hfg : f x = g x
    · exact Or.inr (fun hgh => hx (hfg.trans hgh))
    · exact Or.inl hfg
  have H := (measure_mono (μ := gauss d) hh).trans (measure_union_le A B)
  have htop : gauss d A + gauss d B ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hr := ENNReal.toReal_mono htop H
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  exact hr

theorem cg_projected_rule_disagreement {d k : ℕ} (f g : Vec k → Bool)
    (hf : Measurable f) (hg : Measurable g) {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : W ∈ stiefel d k) :
    cgDisagreement (frameRule f W) (frameRule g W) = cgDisagreement f g := by
  have hme : MeasurableSet {z : Vec k | f z ≠ g z} := (measurableSet_eq_fun hf hg).compl
  have H : {x | frameRule f W x ≠ frameRule g W x} =
      matVec Wᵀ ⁻¹' {z | f z ≠ g z} := rfl
  unfold cgDisagreement Measure.real
  rw [H, ← Measure.map_apply (cg_matVec_continuous Wᵀ).measurable hme, cg_gauss_frame_map hW]

private theorem cg_fixed_scale {k : ℕ} (f : Vec k → Bool) (hf : Measurable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℕ, ∀ W ∈ stiefel d k, ∀ V ∈ stiefel d k,
      frob (W-V) ≤ r → cgDisagreement (frameRule f W) (frameRule f V) ≤ ε := by
  obtain ⟨ω, hmono, hb, hlim, hpoint, _⟩ := lemma_A_3 f hf
  have hs : ∀ᶠ s in nhdsWithin (0 : ℝ) (Ioi 0), ω s < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨s, hspos, hsmall⟩ : ∃ s ∈ Ioi (0 : ℝ), ω s < ε := by
    have H := hs.and self_mem_nhdsWithin
    obtain ⟨s, hp, hs⟩ := H.exists
    exact ⟨s, hs, hp⟩
  refine ⟨s, hspos, ?_⟩
  intro d W hW V hV hd
  have hsI : s ∈ Ici (0 : ℝ) := le_of_lt (show 0 < s from hspos)
  have hdI : frob (W-V) ∈ Ici (0 : ℝ) := Real.sqrt_nonneg _
  exact (hpoint d W hW V hV).trans ((hmono hdI hsI hd).trans hsmall.le)

theorem cg_finite_family_scale {k : ℕ} (F : Finset (Vec k → Bool))
    (hf : ∀ f ∈ F, Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ f ∈ F, ∀ d : ℕ, ∀ W ∈ stiefel d k, ∀ V ∈ stiefel d k,
      frob (W-V) ≤ r → cgDisagreement (frameRule f W) (frameRule f V) ≤ ε := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert f F hnot ih =>
    obtain ⟨s, hs, hF⟩ := ih (fun g hg => hf g (Finset.mem_insert_of_mem hg))
    obtain ⟨t, ht, hf'⟩ := cg_fixed_scale f (hf f (Finset.mem_insert_self _ _)) hε
    refine ⟨min s t, lt_min hs ht, ?_⟩
    intro g hg d W hW V hV hd
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hf' d W hW V hV (hd.trans (min_le_right _ _))
    · exact hF g hg d W hW V hV (hd.trans (min_le_left _ _))

/-- A finite alphabet for the feature-space rules lifts to a finite family of
frame-based rules, with a frame count exponential in ambient dimension. -/
theorem cg_projection_family_net {k : ℕ} {F : Set (Vec k → Bool)}
    (T : Finset (Vec k → Bool)) (hT : (↑T : Set _) ⊆ F)
    (hF : ∀ f ∈ F, Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hrule : ∀ f ∈ F, ∃ g ∈ T, cgDisagreement f g ≤ ε/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, ∃ H : Finset (Vec d → Bool),
      (↑H : Set _) ⊆ projClass (k := k) (↑T : Set (Vec k → Bool)) d ∧
      (∀ h ∈ projClass F d, ∃ h' ∈ H, cgDisagreement h h' ≤ ε) ∧
      (H.card : ℝ) ≤ (T.card : ℝ) * C ^ (d*k) := by
  classical
  obtain ⟨ρ, hρ, hscale⟩ := cg_finite_family_scale T
    (fun f hf => hF f (hT hf)) (show 0 < ε/2 by linarith)
  refine ⟨(Real.sqrt k + ρ/2)/(ρ/2), (le_div_iff₀ (by linarith)).mpr (by
    linarith [Real.sqrt_nonneg (k : ℝ)]), ?_⟩
  intro d
  obtain ⟨Wnet, hWnet, hcov, hnum⟩ := cg_stiefel_finite_net d k hρ
  let H := (T ×ˢ Wnet).image (fun (p : (Vec k → Bool) × Matrix (Fin d) (Fin k) ℝ) =>
    frameRule p.1 p.2)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨⟨f,W⟩, hFW, rfl⟩ := Finset.mem_image.mp hh
    have hm := Finset.mem_product.mp hFW
    exact ⟨f,hm.1,W,hWnet hm.2,rfl⟩
  · intro h hh
    obtain ⟨f,hf,W,hW,rfl⟩ := hh
    obtain ⟨g,hg,hfg⟩ := hrule f hf
    obtain ⟨V,hV,hWV⟩ := hcov W hW
    refine ⟨frameRule g V, Finset.mem_image.mpr
      ⟨(g,V), Finset.mem_product.mpr ⟨hg,hV⟩, rfl⟩, ?_⟩
    have h1 := cg_projected_rule_disagreement f g (hF f hf) (hF g (hT hg)) hW
    have h2 := hscale g hg d W hW V (hWnet hV) hWV
    have h3 := cg_disagreement_triangle (frameRule f W) (frameRule g W) (frameRule g V)
    linarith
  · have hh : (H.card : ℝ) ≤ ((T ×ˢ Wnet).card : ℝ) := by exact_mod_cast Finset.card_image_le
    rw [Finset.card_product, Nat.cast_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hnum (by positivity))

end CondGeoVerif

end CGSource11

-- CGDualVariational
section CGSource12

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_inner_integrable {r : ℕ} (a : Vec r) :
    Integrable (fun z : Vec r => ⟪a,z⟫) (gauss r) :=
  (IsGaussian.memLp_dual (gauss r) (innerSL ℝ a) 2 (by finiteness)).integrable (by norm_num)

theorem cg_protocol_mul_clip_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (e f : X → ℝ) (he : Measurable e) (h01 : ∀ x, 0 ≤ e x ∧ e x ≤ 1) (hf : Integrable f μ) :
    Integrable (fun x => e x * f x) μ := by
  refine hf.norm.mono' (he.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [] with x
  rw [norm_mul, Real.norm_eq_abs (e x),abs_of_nonneg (h01 x).1]
  exact mul_le_of_le_one_left (norm_nonneg (f x)) (h01 x).2

theorem cg_protocol_dual_hinge_integrable {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    (α : ℝ) (γ : Vec r) :
    Integrable (fun z => max (ind (D z) - α - ⟪γ,z⟫) 0) (gauss r) := by
  have H := cg_bounded_alloc_integrable (cg_ind_measurable.comp hD) (fun z => cg_ind_bounds (D z))
  let L (z : Vec r) := ind (D z)-α-⟪γ,z⟫
  have hL : Integrable L (gauss r) := (H.sub (integrable_const α)).sub (cg_protocol_inner_integrable γ)
  have hm : Measurable L := ((cg_ind_measurable.comp hD).sub_const α).sub (innerSL ℝ γ).continuous.measurable
  refine hL.norm.mono' ((hm.max measurable_const).aestronglyMeasurable) ?_
  filter_upwards [] with x
  change ‖max (L x) 0‖ ≤ ‖L x‖
  by_cases h : 0 ≤ L x
  · rw [max_eq_left h]
  · simp [max_eq_right (le_of_not_ge h)]

noncomputable def cgDualAffine {r : ℕ} (η : ℝ) (D : Vec r → Bool)
    (α : ℝ) (γ : Vec r) (e : Vec r → ℝ) : ℝ :=
  (∫ z, e z * ind (D z) ∂(gauss r)) + α*(η - ∫ z,e z ∂(gauss r)) -
    ∫ z, e z * ⟪γ,z⟫ ∂(gauss r)

theorem cg_protocol_dual_affine_formula {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    {e : Vec r → ℝ} (he : Measurable e) (h01 : ∀ x, 0 ≤ e x ∧ e x ≤ 1)
    (η α : ℝ) (γ : Vec r) :
    cgDualAffine η D α γ e = η*α + ∫ z,e z * (ind (D z)-α-⟪γ,z⟫) ∂(gauss r) := by
  have hi := cg_bounded_obj_integrable he h01 hD
  have hE := cg_bounded_alloc_integrable he h01
  have hg := cg_protocol_mul_clip_integrable e (fun z => ⟪γ,z⟫)
    he h01 (cg_protocol_inner_integrable γ)
  have heα : Integrable (fun z => e z * α) (gauss r) := hE.mul_const α
  have H : (fun z => e z * (ind (D z)-α-⟪γ,z⟫)) =
      (fun z => (e z * ind (D z)-e z*α)-e z*⟪γ,z⟫) := by ext z; ring
  unfold cgDualAffine
  rw [H]
  have HD := integral_sub (hi.sub heα) hg
  have HH := integral_sub hi heα
  change (∫ z, (e z*ind (D z) - e z*α)-e z*⟪γ,z⟫ ∂(gauss r)) = _ at HD
  change (∫ z, e z*ind (D z) - e z*α ∂(gauss r)) = _ at HH
  rw [HD]
  change _ = _ + ((∫ z, e z*ind (D z)-e z*α ∂(gauss r)) - ∫ z,e z*⟪γ,z⟫ ∂(gauss r))
  rw [HH,integral_mul_const]
  ring

theorem cg_protocol_dual_variational {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    (η α : ℝ) (γ : Vec r) :
    (∀ e : Vec r → ℝ, Measurable e → (∀ z, 0 ≤ e z ∧ e z ≤ 1) →
      cgDualAffine η D α γ e ≤ dualObj η D α γ) ∧
    ∃ e : Vec r → ℝ, Measurable e ∧ (∀ z, 0 ≤ e z ∧ e z ≤ 1) ∧
      cgDualAffine η D α γ e = dualObj η D α γ := by
  let L (z : Vec r) := ind (D z) - α - ⟪γ,z⟫
  have hL : Measurable L :=
    ((cg_ind_measurable.comp hD).sub_const α).sub (innerSL ℝ γ).continuous.measurable
  have hLi : Integrable L (gauss r) :=
    ((cg_bounded_alloc_integrable (cg_ind_measurable.comp hD) (fun z => cg_ind_bounds (D z))).sub
      (integrable_const α)).sub (cg_protocol_inner_integrable γ)
  constructor
  · intro e he h01
    rw [cg_protocol_dual_affine_formula hD he h01]
    unfold dualObj
    apply add_le_add_right
    exact integral_mono (cg_protocol_mul_clip_integrable e L he h01 hLi)
      (cg_protocol_dual_hinge_integrable hD α γ) (fun z => by
        change e z * L z ≤ max (L z) 0
        by_cases h : 0 ≤ L z
        · rw [max_eq_left h]
          exact mul_le_of_le_one_left h (h01 z).2
        · rw [max_eq_right (le_of_not_ge h)]
          exact mul_nonpos_of_nonneg_of_nonpos (h01 z).1 (le_of_not_ge h))
  · let e := {z | 0 ≤ L z}.indicator (fun _ => (1:ℝ))
    have he : Measurable e := measurable_const.indicator (measurableSet_le measurable_const hL)
    have h01 (z) : 0 ≤ e z ∧ e z ≤ 1 := by
      classical
      by_cases h : 0 ≤ L z <;> simp [e,h]
    refine ⟨e,he,h01,?_⟩
    rw [cg_protocol_dual_affine_formula hD he h01]
    unfold dualObj
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    change e z * L z = max (L z) 0
    by_cases h : 0 ≤ L z <;> simp [e,h,max_eq_left, max_eq_right, le_of_not_ge]

theorem cg_protocol_feasible_inner_zero {r : ℕ} {η : ℝ} {e : Vec r → ℝ}
    (he : e ∈ errorAllocs 1 η r) (γ : Vec r) :
    (∫ z, e z * ⟪γ,z⟫ ∂(gauss r)) = 0 := by
  have hform (z : Vec r) : e z * ⟪γ,z⟫ = ∑ i, γ i * (z i * e z) := by
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (i : Fin r) : Integrable (fun z : Vec r => γ i * (z i * e z)) (gauss r) := by
    let L : StrongDual ℝ (Vec r) := PiLp.proj 2 (fun _ : Fin r => ℝ) i
    have H := (IsGaussian.memLp_dual (gauss r) L 2 (by finiteness)).integrable (by norm_num)
    have HH : Integrable (fun z : Vec r => e z * z i) (gauss r) :=
      cg_protocol_mul_clip_integrable e (fun z => L z) he.1 he.2.1 H
    simpa only [mul_comm (e _) (_ : ℝ)] using HH.const_mul (γ i)
  simp_rw [hform]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul,fun i => he.2.2.2 rfl i]
  simp

theorem cg_protocol_weak_duality {r : ℕ} {η : ℝ} {D : Vec r → Bool} (hD : Measurable D)
    (h0 : 0 ≤ η) (h1 : η ≤ 1) (α : ℝ) (γ : Vec r) :
    Mprog 1 η D ≤ dualObj η D α γ := by
  have hne := Set.Nonempty.image (cgObj D) (show (errorAllocs 1 η r).Nonempty from
    ⟨_,cg_const_alloc 1 h0 h1⟩)
  change sSup (cgObj D '' errorAllocs 1 η r) ≤ _
  apply csSup_le hne
  rintro _ ⟨e,he,rfl⟩
  have H := (cg_protocol_dual_variational hD η α γ).1 e he.1 he.2.1
  unfold cgDualAffine at H
  rw [he.2.2.1,cg_protocol_feasible_inner_zero he γ,sub_self,mul_zero,add_zero,sub_zero] at H
  exact H

end CondGeoVerif
end CGSource12

-- CGPrimalMoments
section CGSource13

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

abbrev cgMomentBase (r : ℕ) := ℝ × Vec r

noncomputable def cgPrimalFeature {r : ℕ} (i : Fin r) : cgL2 (gauss r) :=
  (IsGaussian.memLp_dual (gauss r) (PiLp.proj 2 (fun _ : Fin r => ℝ) i) 2
    (by finiteness)).toLp (fun z : Vec r => z i)

noncomputable def cgPrimalDisagree {r : ℕ} (D : Vec r → Bool) (hD : Measurable D) :
    cgL2 (gauss r) :=
  (cg_protocol_clip_memLp _ _ (cg_ind_measurable.comp hD) (fun z => cg_ind_bounds (D z))).toLp
    (fun z => ind (D z))

noncomputable def cgPrimalMM {r : ℕ} (D : Vec r → Bool) (hD : Measurable D) :
    cgL2 (gauss r) →ₗ[ℝ] (cgMomentBase r × ℝ) where
  toFun e := ((innerSL ℝ (Lp.const 2 (gauss r) 1) e,
    WithLp.toLp 2 (fun i => innerSL ℝ (cgPrimalFeature i) e)),
    innerSL ℝ (cgPrimalDisagree D hD) e)
  map_add' e g := by
    refine Prod.ext (Prod.ext (by simp [inner_add_right]) ?_) (by simp [inner_add_right])
    ext i
    change innerSL ℝ (cgPrimalFeature i) (e+g) = _ + _
    exact map_add _ _ _
  map_smul' c e := by
    refine Prod.ext (Prod.ext (by simp) ?_) (by simp)
    ext i
    change innerSL ℝ (cgPrimalFeature i) (c • e) = c • _
    exact map_smul _ _ _

noncomputable def cgPrimalValues {r : ℕ} (D : Vec r → Bool) (e : Vec r → ℝ) : cgMomentBase r × ℝ :=
  ((∫ z, e z ∂(gauss r),WithLp.toLp 2 fun i => ∫ z, z i * e z ∂(gauss r)),
    ∫ z,e z * ind (D z) ∂(gauss r))

theorem cg_protocol_inner_L2_represent {X : Type*} [MeasurableSpace X] {P : Measure X}
    (a b : cgL2 P) {f g : X → ℝ} (hf : a =ᵐ[P] f) (hg : b =ᵐ[P] g) :
    innerSL ℝ a b = ∫ x, f x*g x ∂P := by
  rw [innerSL_apply_apply,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

theorem cg_protocol_primal_MM_rep {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    (u : cgL2 (gauss r)) {e : Vec r → ℝ} (he : u =ᵐ[gauss r] e) :
    cgPrimalMM D hD u = cgPrimalValues D e := by
  have HC := cg_protocol_inner_L2_represent (Lp.const 2 (gauss r) 1) u (Lp.coeFn_const 2 (gauss r) (1:ℝ)) he
  have HD := cg_protocol_inner_L2_represent (cgPrimalDisagree D hD) u
    (MemLp.coeFn_toLp (cg_protocol_clip_memLp _ _ (cg_ind_measurable.comp hD) (fun z => cg_ind_bounds (D z)))) he
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simpa [cgPrimalMM,cgPrimalValues] using HC
  · ext i
    have H := cg_protocol_inner_L2_represent (cgPrimalFeature i) u
      (MemLp.coeFn_toLp (IsGaussian.memLp_dual (gauss r) (PiLp.proj 2 (fun _ : Fin r => ℝ) i) 2 (by finiteness))) he
    exact H
  · change innerSL ℝ (cgPrimalDisagree D hD) u = _
    rw [HD]
    change (∫ x, ind (D x) * e x ∂(gauss r)) = ∫ x, e x * ind (D x) ∂(gauss r)
    simp_rw [mul_comm (ind (D _)) (e _)]

theorem cg_protocol_primal_moments_compact {r : ℕ} (D : Vec r → Bool) (hD : Measurable D) :
    IsCompact ((cgPrimalMM D hD) '' cgL2Box (gauss r)) ∧
    Convex ℝ ((cgPrimalMM D hD) '' cgL2Box (gauss r)) := by
  obtain ⟨hc,hs,hb⟩ := cg_protocol_L2Box_compact (gauss r)
  refine ⟨?_,hc.linear_image _⟩
  let G (x : WeakSpace ℝ (cgL2 (gauss r))) := cgPrimalMM D hD ((toWeakSpace ℝ _).symm x)
  have he (f : StrongDual ℝ (cgL2 (gauss r))) :
      Continuous (fun x : WeakSpace ℝ (cgL2 (gauss r)) => f ((toWeakSpace ℝ _).symm x)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (cgL2 (gauss r))).flip f
  have HG : Continuous G := by
    refine (Continuous.prodMk ?_ (he _))
    refine Continuous.prodMk (he _) ?_
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi (fun i => he (innerSL ℝ (cgPrimalFeature i)))
  have HH := (cg_protocol_weak_hilbert_compact hc hs hb).image HG
  rw [Set.image_image] at HH
  exact HH

theorem cg_protocol_primal_moments_range {r : ℕ} {D : Vec r → Bool} (hD : Measurable D)
    (p : cgMomentBase r × ℝ) :
    p ∈ (cgPrimalMM D hD) '' cgL2Box (gauss r) ↔
      ∃ e : Vec r → ℝ, Measurable e ∧ (∀ z, 0 ≤ e z ∧ e z ≤ 1) ∧ cgPrimalValues D e = p := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨e,he,h01,hr⟩ := cg_protocol_L2Box_repr _ u hu
    exact ⟨e,he,h01,(cg_protocol_primal_MM_rep hD u hr).symm⟩
  · rintro ⟨e,he,h01,rfl⟩
    let h := cg_protocol_clip_memLp (gauss r) e he h01
    exact ⟨h.toLp e,cg_protocol_L2Box_toLp _ he h01,
      cg_protocol_primal_MM_rep hD _ (MemLp.coeFn_toLp h)⟩

end CondGeoVerif
end CGSource13

-- CGPrimalAttain
section CGSource14

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_primal_feasible_fiber {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (t : ℝ) :
    (((η,0),t) : cgMomentBase r × ℝ) ∈ (cgPrimalMM D hD) '' cgL2Box (gauss r) ↔
      ∃ e ∈ errorAllocs 1 η r, (∫ z, e z * ind (D z) ∂(gauss r)) = t := by
  rw [cg_protocol_primal_moments_range hD]
  constructor
  · rintro ⟨e,he,h01,h⟩
    refine ⟨e,⟨he,h01,?_⟩,congrArg Prod.snd h⟩
    refine ⟨congrArg (fun z : cgMomentBase r × ℝ => z.1.1) h,fun _ i => ?_⟩
    exact congrArg (fun z : cgMomentBase r × ℝ => z.1.2 i) h
  · rintro ⟨e,h,t_eq⟩
    refine ⟨e,h.1,h.2.1,Prod.ext (Prod.ext h.2.2.1 ?_) t_eq⟩
    ext i
    exact h.2.2.2 rfl i

theorem cg_protocol_primal_exact {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ e ∈ errorAllocs 1 η r, (∫ z, e z * ind (D z) ∂(gauss r)) = Mprog 1 η D := by
  let S := (cgPrimalMM D hD) '' cgL2Box (gauss r)
  have hc : IsCompact S := (cg_protocol_primal_moments_compact D hD).1
  let b : cgMomentBase r := (η,0)
  have H : ∃ t, (b,t) ∈ S := ⟨_,(cg_protocol_primal_feasible_fiber hD _).2
    ⟨(fun _ => η),cg_const_alloc 1 h0 h1,rfl⟩⟩
  obtain ⟨t,ht,htmax⟩ := cg_protocol_max_fiber hc b H
  obtain ⟨e,he,het⟩ := (cg_protocol_primal_feasible_fiber hD t).1 ht
  refine ⟨e,he,het.trans ?_⟩
  change t = sSup (cgObj D '' errorAllocs 1 η r)
  apply le_antisymm
  · exact le_csSup (cg_Mprog_bdd 1 η hD) ⟨e,he,het⟩
  · refine csSup_le ⟨t,⟨e,he,het⟩⟩ ?_
    rintro y ⟨z,hz,rfl⟩
    exact htmax _ ((cg_protocol_primal_feasible_fiber hD _).2 ⟨z,hz,rfl⟩)

theorem cg_protocol_affine_gauss_moment {r : ℕ} {e : Vec r → ℝ} (he : Measurable e)
    (h01 : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (γ : Vec r) :
    (∫ z, e z * ⟪γ,z⟫ ∂(gauss r)) =
      ⟪γ, (WithLp.toLp 2 fun i : Fin r => ∫ z,z i*e z ∂(gauss r) : Vec r)⟫ := by
  have H (z : Vec r) : e z * ⟪γ,z⟫ = ∑ i, γ i*(z i*e z) := by
    simp only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (i : Fin r) : Integrable (fun z : Vec r => γ i*(z i*e z)) (gauss r) := by
    let L : StrongDual ℝ (Vec r) := PiLp.proj 2 (fun _ : Fin r => ℝ) i
    have H := (IsGaussian.memLp_dual (gauss r) L 2 (by finiteness)).integrable (by norm_num)
    have HH : Integrable (fun z : Vec r => e z * z i) (gauss r) :=
      cg_protocol_mul_clip_integrable e (fun z => L z) he h01 H
    simpa only [mul_comm (e _) (_ : ℝ)] using HH.const_mul (γ i)
  simp_rw [H]
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp [integral_const_mul,PiLp.inner_apply,Real.inner_apply,mul_comm]

set_option maxHeartbeats 850000 in
theorem cg_protocol_approx_dual_gap {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 ≤ η) (h1 : η ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (γ : Vec r), dualObj η D α γ ≤ Mprog 1 η D + ε := by
  let S := (cgPrimalMM D hD) '' cgL2Box (gauss r)
  let b : cgMomentBase r := (η,0)
  obtain ⟨hc,hconv⟩ := cg_protocol_primal_moments_compact D hD
  obtain ⟨e,he,hm⟩ := cg_protocol_primal_exact hD h0 h1
  have hb : (b,Mprog 1 η D) ∈ S := (cg_protocol_primal_feasible_fiber hD _).2 ⟨e,he,hm⟩
  have hmax (t : ℝ) (ht : (b,t) ∈ S) : t ≤ Mprog 1 η D := by
    obtain ⟨u,hu,hrt⟩ := (cg_protocol_primal_feasible_fiber hD t).1 ht
    exact le_csSup (cg_Mprog_bdd 1 η hD) ⟨u,hu,hrt⟩
  obtain ⟨F,hF⟩ := cg_protocol_approx_fiber_support hc.isClosed hconv b hb hmax hε
  let a := F (1,0)
  let L : StrongDual ℝ (Vec r) := F.comp (ContinuousLinearMap.inr ℝ ℝ (Vec r))
  let v := (InnerProductSpace.toDual ℝ (Vec r)).symm L
  let α := -a
  let γ := -v
  refine ⟨α,γ,?_⟩
  obtain ⟨p,hp,hp01,hpd⟩ := (cg_protocol_dual_variational hD η α γ).2
  have hpS : cgPrimalValues D p ∈ S := (cg_protocol_primal_moments_range hD _).2 ⟨p,hp,hp01,rfl⟩
  have H := hF _ hpS
  have hx (x : cgMomentBase r) : F x = x.1*a + ⟪v,x.2⟫ := by
    have H : x = x.1 • (1,0) + (0,x.2) := by ext <;> simp
    conv_lhs => rw [H,map_add,map_smul]
    have Hv : ⟪v,x.2⟫ = L x.2 := InnerProductSpace.toDual_symm_apply
    change x.1*F (1,0) + F (0,x.2) = _
    rw [Hv]
    simp [a,L]
  rw [hx] at H
  simp only [cgPrimalValues,b,Prod.fst_sub,Prod.snd_sub,sub_zero] at H
  rw [← cg_protocol_affine_gauss_moment hp hp01 v] at H
  rw [← hpd]
  unfold cgDualAffine α γ
  simp_rw [inner_neg_left,mul_neg,integral_neg]
  linarith

end CondGeoVerif
end CGSource14

-- CGGaussianHalfMoments
section CGSource15

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace CondGeoVerif

theorem cg_protocol_gauss_real_half (v : ℝ≥0) :
    (1:ℝ)/2 ≤ (gaussianReal 0 v).real (Iic 0) := by
  let Q := gaussianReal 0 v
  have H : Q.map (fun x => -x) = Q := by
    simpa [Q] using (gaussianReal_map_neg (μ:=0) (v:=v))
  have E : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by
    ext x; simp [Set.mem_Iic,Set.mem_Ici,neg_nonpos]
  have HE : Q.real (Iic 0) = Q.real (Ici 0) := by
    unfold Measure.real
    calc
      _ = ((Q.map (fun x : ℝ => -x)) (Iic 0)).toReal := congrArg (fun m : Measure ℝ => (m (Iic 0)).toReal) H.symm
      _ = _ := by rw [Measure.map_apply measurable_neg measurableSet_Iic,E]
  have HU : Iic (0:ℝ) ∪ Ici 0 = univ := by ext x; simp [le_total x 0]
  have H1 := measureReal_union_le (μ:=Q) (Iic 0) (Ici 0)
  rw [HU,show Q.real univ = 1 by simp,← HE] at H1
  change 1/2 ≤ Q.real (Iic 0)
  linarith

theorem cg_protocol_gauss_dual_map {r : ℕ} (γ : Vec r) :
    (gauss r).map (fun z => ⟪γ,z⟫) = gaussianReal 0 (NNReal.mk (‖γ‖^2) (sq_nonneg _)) := by
  let L : StrongDual ℝ (Vec r) := innerSL ℝ γ
  have H := IsGaussian.map_eq_gaussianReal (μ := gauss r) L
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian,innerSL_apply_norm] at H
  have HL : (fun z : Vec r => ⟪γ,z⟫) = (L : Vec r → ℝ) := by
    funext z
    simp [L,innerSL_apply_apply]
  rw [HL]
  simpa only [Real.toNNReal_of_nonneg (sq_nonneg ‖γ‖)] using H

theorem cg_protocol_gauss_half {r : ℕ} (γ : Vec r) :
    (1:ℝ)/2 ≤ (gauss r).real {z | ⟪γ,z⟫ ≤ 0} := by
  have H := cg_protocol_gauss_real_half (NNReal.mk (‖γ‖^2) (sq_nonneg _))
  rw [← cg_protocol_gauss_dual_map γ] at H
  unfold Measure.real at H ⊢
  have hm : Measurable (fun z : Vec r => ⟪γ,z⟫) := (innerSL ℝ γ).continuous.measurable
  rw [Measure.map_apply hm measurableSet_Iic] at H
  exact H

theorem cg_protocol_gaussian_exp_first_integral :
    (∫ x in Ioi (0:ℝ), x * Real.exp (-(x^2/2))) = 1 := by
  have H := integral_mul_cexp_neg_mul_sq (b := ((1:ℂ)/2)) (by norm_num)
  have he (x : ℝ) : ((x * Real.exp (-(x^2/2)) : ℝ) : ℂ) =
      (x:ℂ) * Complex.exp (-((1:ℂ)/2)*(x:ℂ)^2) := by
    push_cast
    congr 2
    ring
  have HC : ((∫ x in Ioi (0:ℝ), x * Real.exp (-(x^2/2)) : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal (μ := volume.restrict (Ioi (0:ℝ))) (f := fun x => x * Real.exp (-(x^2/2)))]
    simp_rw [he]
    simpa using H
  exact_mod_cast HC

theorem cg_protocol_gauss_unit_pos :
    (∫ x, max x 0 ∂(gaussianReal 0 1)) = (Real.sqrt (2*Real.pi))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have H : (fun x => gaussianPDFReal 0 1 x • max x 0) =
      (Ioi (0:ℝ)).indicator (fun x => (Real.sqrt (2*Real.pi))⁻¹ * (x * Real.exp (-(x^2/2)))) := by
    ext x
    by_cases h : 0 < x
    · simp [Set.indicator_of_mem, h, gaussianPDFReal_def, max_eq_left h.le,smul_eq_mul]
      ring
    · simp [h,Set.indicator_of_notMem,max_eq_right (le_of_not_gt h),smul_eq_mul]
  rw [H,integral_indicator measurableSet_Ioi,integral_const_mul,cg_protocol_gaussian_exp_first_integral,mul_one]

theorem cg_protocol_gauss_dual_pos {r : ℕ} (γ : Vec r) :
    (∫ x, max (⟪γ,x⟫) 0 ∂(gauss r)) = ‖γ‖ / Real.sqrt (2*Real.pi) := by
  have hm : Measurable (fun z : Vec r => ⟪γ,z⟫) := (innerSL ℝ γ).continuous.measurable
  rw [← integral_map (f:=fun a : ℝ => max a 0) hm.aemeasurable
    ((measurable_id.max measurable_const).aestronglyMeasurable),cg_protocol_gauss_dual_map]
  have H := gaussianReal_map_const_mul (μ:=0) (v:=1) ‖γ‖
  rw [mul_zero,mul_one] at H
  rw [← H,integral_map (f:=fun a : ℝ => max a 0) (by fun_prop)
    ((measurable_id.max measurable_const).aestronglyMeasurable)]
  have E (x : ℝ) : max (‖γ‖ * x) 0 = ‖γ‖ * max x 0 := by
    by_cases h : 0 ≤ x
    · rw [max_eq_left h,max_eq_left (mul_nonneg (norm_nonneg _) h)]
    · rw [max_eq_right (le_of_not_ge h),max_eq_right (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (le_of_not_ge h)),mul_zero]
  simp_rw [E,integral_const_mul,cg_protocol_gauss_unit_pos,div_eq_mul_inv]

end CondGeoVerif
end CGSource15

-- CGDualCompactBounds
section CGSource16

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_dual_one_zero {r : ℕ} (η : ℝ) (D : Vec r → Bool) :
    dualObj η D 1 0 = η := by
  unfold dualObj
  have H (z : Vec r) : max (ind (D z)-1-⟪(0:Vec r),z⟫) 0 = 0 := by
    rw [inner_zero_left,sub_zero,max_eq_right]
    exact sub_nonpos.mpr (cg_ind_bounds _).2
  simp_rw [H,integral_zero,mul_one,add_zero]

set_option maxHeartbeats 850000 in
theorem cg_protocol_dual_alpha_clamp {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (hη : η < 1 / 2) {α : ℝ} (ha : α < 0) (γ : Vec r) :
    dualObj η D 0 γ < dualObj η D α γ := by
  let S : Set (Vec r) := {z | ⟪γ,z⟫ ≤ 0}
  have hS : MeasurableSet S := measurableSet_le (innerSL ℝ γ).continuous.measurable measurable_const
  let f (z : Vec r) := max (ind (D z) - 0 - ⟪γ,z⟫) 0
  let g (z : Vec r) := max (ind (D z) - α - ⟪γ,z⟫) 0
  let e := S.indicator (fun _ => -α)
  have he : Integrable e (gauss r) := (integrable_const _).indicator hS
  have hf : Integrable f (gauss r) := cg_protocol_dual_hinge_integrable hD 0 γ
  have hg : Integrable g (gauss r) := cg_protocol_dual_hinge_integrable hD α γ
  have H : (∫ z, f z+e z ∂(gauss r)) ≤ ∫ z,g z ∂(gauss r) := by
    apply integral_mono (hf.add he) hg
    intro z
    change f z+e z ≤ g z
    by_cases hz : z ∈ S
    · have hsmall : ⟪γ,z⟫ ≤ 0 := hz
      have hb := (cg_ind_bounds (D z)).1
      rw [show e z = -α from indicator_of_mem hz _]
      dsimp [f,g]
      rw [max_eq_left (by linarith),max_eq_left (by linarith)]
      linarith
    · rw [show e z = 0 from indicator_of_notMem hz _,add_zero]
      change max (ind (D z)-0-⟪γ,z⟫) 0 ≤ max (ind (D z)-α-⟪γ,z⟫) 0
      exact max_le_max_right 0 (by linarith)
  have E : (∫ z,e z ∂(gauss r)) = (-α)*(gauss r).real S := by
    unfold e
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_comm]
  rw [integral_add hf he,E] at H
  have HH := mul_le_mul_of_nonneg_left (cg_protocol_gauss_half γ) (show 0 ≤ -α by linarith)
  have Hpos : 0 < (-α)*(1/2-η) := mul_pos (by linarith) (by linarith)
  change η*0 + (∫ z,f z ∂(gauss r)) < η*α + (∫ z,g z ∂(gauss r))
  change (-α)*(1/2) ≤ (-α)*(gauss r).real S at HH
  nlinarith only [H,HH,Hpos]

theorem cg_protocol_dual_large_alpha {r : ℕ} {η α : ℝ} (h0 : 0 < η) (hα : 1 < α)
    (D : Vec r → Bool) (γ : Vec r) : dualObj η D 1 0 < dualObj η D α γ := by
  rw [cg_protocol_dual_one_zero]
  unfold dualObj
  have H : (0:ℝ) ≤ ∫ z, max (ind (D z)-α-⟪γ,z⟫) 0 ∂(gauss r) := integral_nonneg (fun _ => le_max_right _ _)
  nlinarith [mul_pos h0 (sub_pos.mpr hα)]

theorem cg_protocol_dual_norm_lower {r : ℕ} {η α : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (hα : 0 ≤ α) (γ : Vec r) :
    ‖γ‖ / Real.sqrt (2*Real.pi) - α + η*α ≤ dualObj η D α γ := by
  let f (z : Vec r) := max ⟪-γ,z⟫ 0
  have hf : Integrable f (gauss r) := by
    have H := cg_protocol_dual_hinge_integrable (D := fun _ => false) measurable_const 0 γ
    simpa [f,ind,inner_neg_left] using H
  have H := integral_mono (hf.sub (integrable_const α)) (cg_protocol_dual_hinge_integrable hD α γ)
    (fun z => by
      change f z - α ≤ max (ind (D z)-α-⟪γ,z⟫) 0
      by_cases h : 0 ≤ ⟪-γ,z⟫
      · change max ⟪-γ,z⟫ 0 - α ≤ _
        rw [max_eq_left h,inner_neg_left]
        exact (by linarith [(cg_ind_bounds (D z)).1] : -⟪γ,z⟫-α ≤ ind (D z)-α-⟪γ,z⟫).trans (le_max_left _ _)
      · change max ⟪-γ,z⟫ 0 - α ≤ _
        rw [max_eq_right (le_of_not_ge h)]
        exact (by linarith : 0-α ≤ (0:ℝ)).trans (le_max_right _ _))
  have HI : (∫ z, f z-α ∂(gauss r)) = ‖γ‖ / Real.sqrt (2*Real.pi) - α := by
    have HH := integral_sub hf (integrable_const (μ := gauss r) α)
    change (∫ z, f z-α ∂(gauss r)) = _ at HH
    rw [HH,show (∫ z,f z ∂(gauss r)) = ‖-γ‖ / Real.sqrt (2*Real.pi) from cg_protocol_gauss_dual_pos (-γ)]
    simp
  change (∫ z, f z-α ∂(gauss r)) ≤ _ at H
  rw [HI] at H
  unfold dualObj
  linarith

theorem cg_protocol_dual_norm_bound {r : ℕ} {η α : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 ≤ η) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (γ : Vec r)
    (hq : dualObj η D α γ ≤ η) :
    ‖γ‖ ≤ Real.sqrt (2*Real.pi) * (1+η) := by
  have H := cg_protocol_dual_norm_lower (η:=η) hD hα0 γ
  have hP : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [mul_comm]
  exact (div_le_iff₀ hP).mp (by linarith [mul_nonneg h0 hα0])

theorem cg_protocol_dual_bound_lt_four {η : ℝ} (hη : η < 1/2) :
    Real.sqrt (2*Real.pi)*(1+η) < 4 := by
  have H : Real.sqrt (2*Real.pi) < 8/3 := (Real.sqrt_lt' (by norm_num)).mpr
    (by linarith [Real.pi_lt_d2])
  calc
    _ < Real.sqrt (2*Real.pi)*(3/2) :=
      mul_lt_mul_of_pos_left (by linarith) (Real.sqrt_pos.mpr (by positivity))
    _ < 4 := by linarith

theorem cg_protocol_dual_min_bounds {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 < η) (h1 : η < 1/2) (α : ℝ) (γ : Vec r)
    (hmin : IsDualMin η D α γ) :
    0 ≤ α ∧ α ≤ 1 ∧ ‖γ‖ ≤ Real.sqrt (2*Real.pi)*(1+η) := by
  have hq := hmin 1 0
  rw [cg_protocol_dual_one_zero] at hq
  have hA : 0 ≤ α := le_of_not_gt (fun h => (not_lt_of_ge (hmin 0 γ))
    (cg_protocol_dual_alpha_clamp hD h1 h γ))
  have hB : α ≤ 1 := le_of_not_gt (fun h => (not_lt_of_ge (hmin 1 0))
    (cg_protocol_dual_large_alpha h0 h D γ))
  exact ⟨hA,hB,cg_protocol_dual_norm_bound hD h0.le hA hB γ hq⟩

noncomputable def cgDualCompact (r : ℕ) : Set (ℝ × Vec r) :=
  Icc 0 1 ×ˢ closedBall 0 4

theorem cg_protocol_dual_compact_dominates {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 < η) (h1 : η < 1/2) (α : ℝ) (γ : Vec r) :
    ∃ p ∈ cgDualCompact r, dualObj η D p.1 p.2 ≤ dualObj η D α γ := by
  have hbase : ((1:ℝ),(0:Vec r)) ∈ cgDualCompact r := ⟨⟨by norm_num,le_rfl⟩,by simp⟩
  by_cases hn : η ≤ dualObj η D α γ
  · exact ⟨(1,0),hbase,(cg_protocol_dual_one_zero η D).le.trans hn⟩
  have hB : α ≤ 1 := by
    by_contra! h
    exact hn ((cg_protocol_dual_one_zero η D).ge.trans (cg_protocol_dual_large_alpha h0 h D γ).le)
  let a := max α 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have ha1 : a ≤ 1 := max_le hB zero_le_one
  have hq : dualObj η D a γ ≤ dualObj η D α γ := by
    by_cases h : 0 ≤ α
    · rw [show a = α from max_eq_left h]
    · rw [show a = 0 from max_eq_right (le_of_not_ge h)]
      exact (cg_protocol_dual_alpha_clamp hD h1 (lt_of_not_ge h) γ).le
  have hc : ‖γ‖ ≤ 4 := (cg_protocol_dual_norm_bound hD h0.le ha0 ha1 γ
    (hq.trans (le_of_not_ge hn))).trans (cg_protocol_dual_bound_lt_four h1).le
  exact ⟨(a,γ),⟨⟨ha0,ha1⟩,by simpa using hc⟩,hq⟩

end CondGeoVerif
end CGSource16

-- CGDualMinContinuity
section CGSource17

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace CondGeoVerif

theorem cg_protocol_dual_compact_isCompact (r : ℕ) : IsCompact (cgDualCompact r) := by
  exact isCompact_Icc.prod (isCompact_closedBall _ _)

theorem cg_protocol_dual_compact_ne (r : ℕ) : (cgDualCompact r).Nonempty :=
  ⟨(0,0),⟨⟨le_rfl,zero_le_one⟩,by simp⟩⟩

set_option maxHeartbeats 850000 in
theorem cg_protocol_dual_continuous_on {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) :
    ContinuousOn (fun p : ℝ × Vec r => dualObj η D p.1 p.2) (cgDualCompact r) := by
  unfold dualObj
  apply (continuous_const.mul continuous_fst).continuousOn.add
  let G (p : ℝ × Vec r) (z : Vec r) := max (ind (D z)-p.1-⟪p.2,z⟫) 0
  change ContinuousOn (fun p => ∫ z,G p z ∂(gauss r)) _
  have gBound : Integrable (fun z : Vec r => 2+4*‖z‖) (gauss r) :=
    (integrable_const (2:ℝ)).add ((IsGaussian.integrable_id (μ:=gauss r)).norm.const_mul (4:ℝ))
  refine continuousOn_of_dominated (F:=G) (bound:=fun z : Vec r => 2+4*‖z‖) ?_ ?_ gBound ?_
  · intro p _
    exact (cg_protocol_dual_hinge_integrable hD p.1 p.2).aestronglyMeasurable
  · rintro p ⟨hp0,hp1⟩
    filter_upwards [] with z
    have H := norm_inner_le_norm (𝕜 := ℝ) p.2 z
    have H' : ‖p.2‖ ≤ 4 := by simpa using hp1
    have H'' : |⟪p.2,z⟫| ≤ 4*‖z‖ := (by simpa only [Real.norm_eq_abs] using H :
      |⟪p.2,z⟫| ≤ ‖p.2‖*‖z‖).trans (mul_le_mul_of_nonneg_right H' (norm_nonneg _))
    have hα : 0 ≤ p.1 := hp0.1
    change ‖max (ind (D z)-p.1-⟪p.2,z⟫) 0‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith only [hα,(cg_ind_bounds (D z)).2,(neg_le_abs _).trans H'']
    · positivity
  · filter_upwards [] with z
    have H : Continuous (fun p : ℝ × Vec r => ⟪p.2,z⟫) :=
      (continuous_id.inner continuous_const).comp continuous_snd
    exact (((continuous_const.sub continuous_fst).sub H).max continuous_const).continuousOn

theorem cg_protocol_exact_dual {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ (α : ℝ) (γ : Vec r), IsDualMin η D α γ ∧ Mprog 1 η D = dualObj η D α γ := by
  obtain ⟨p,hp,hmin⟩ := (cg_protocol_dual_compact_isCompact r).exists_isMinOn
    (cg_protocol_dual_compact_ne r) (cg_protocol_dual_continuous_on hD)
  have H (α : ℝ) (γ : Vec r) : dualObj η D p.1 p.2 ≤ dualObj η D α γ := by
    obtain ⟨q,hq,hval⟩ := cg_protocol_dual_compact_dominates hD h0 h1 α γ
    exact (hmin hq).trans hval
  refine ⟨p.1,p.2,H,le_antisymm (cg_protocol_weak_duality hD h0.le (by linarith) p.1 p.2) ?_⟩
  by_contra! h
  obtain ⟨a,g,ha⟩ := cg_protocol_approx_dual_gap hD h0.le (by linarith)
    (ε := (dualObj η D p.1 p.2 - Mprog 1 η D)/2) (by linarith)
  linarith [H a g]

end CondGeoVerif
end CGSource17

-- CGDenseAllocation
section CGSource18

set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CondGeoVerif

theorem cg_obj_l1_bound {r : ℕ} {e f : Vec r → ℝ} (he : Measurable e) (hf : Measurable f)
    (he1 : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (hf1 : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    {D : Vec r → Bool} (hD : Measurable D) :
    |cgObj D e-cgObj D f| ≤ ∫ z, dist (e z) (f z) ∂(gauss r) := by
  have hi := cg_bounded_obj_integrable he he1 hD
  have hj := cg_bounded_obj_integrable hf hf1 hD
  have hm := ((cg_bounded_alloc_integrable he he1).sub (cg_bounded_alloc_integrable hf hf1)).norm
  unfold cgObj
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (hi.sub hj).norm (by simpa only [dist_eq_norm,Pi.sub_apply] using hm) fun z => ?_
  rw [← sub_mul,norm_mul,dist_eq_norm,Real.norm_eq_abs (ind (D z)),
    abs_of_nonneg (cg_ind_bounds _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (cg_ind_bounds _).2

noncomputable def allocLp {r : ℕ} {η : ℝ} {j : Fin 2} (e : errorAllocs j η r) :
    Lp ℝ 1 (gauss r) :=
  (cg_bounded_alloc_integrable e.2.1 e.2.2.1).toL1 e.1

theorem allocLp_ae {r : ℕ} {η : ℝ} {j : Fin 2} (e : errorAllocs j η r) :
    allocLp e =ᵐ[gauss r] e.1 :=
  (cg_bounded_alloc_integrable e.2.1 e.2.2.1).coeFn_toL1

theorem allocLp_dist_eq {r : ℕ} {η : ℝ} {j : Fin 2} (e f : errorAllocs j η r) :
    dist (allocLp e) (allocLp f) = ∫ z, dist (e.1 z) (f.1 z) ∂(gauss r) := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [allocLp_ae e,allocLp_ae f] with z h1 h2
  rw [h1,h2]

theorem cg_has_dense_allocs {r : ℕ} (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ seq : ℕ → errorAllocs j η r,
      ∀ e : errorAllocs j η r, ∀ δ > (0 : ℝ),
        ∃ n, dist (allocLp e) (allocLp (seq n)) < δ := by
  let T := Set.range (allocLp (r:=r) (η:=η) (j:=j))
  let v : errorAllocs j η r := ⟨fun _ => η,cg_const_alloc j hη0 hη1⟩
  letI : Nonempty T := ⟨⟨allocLp v,⟨v,rfl⟩⟩⟩
  letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology (Lp ℝ 1 (gauss r)) := inferInstance
  let u : ℕ → T := TopologicalSpace.denseSeq T
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq T
  have hchoose (n : ℕ) : ∃ v, allocLp v = (u n).val := (u n).property
  choose seq hseq using hchoose
  refine ⟨seq,fun e δ hδ => ?_⟩
  let b : T := ⟨allocLp e,⟨e,rfl⟩⟩
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hu b δ hδ
  refine ⟨n,?_⟩
  rw [hseq]
  exact hn

theorem cg_obj_approx_with_dense {r : ℕ} {η : ℝ} {j : Fin 2}
    (seq : ℕ → errorAllocs j η r)
    (hseq : ∀ e : errorAllocs j η r, ∀ δ > (0 : ℝ), ∃ n, dist (allocLp e) (allocLp (seq n)) < δ)
    (e : errorAllocs j η r) {D : Vec r → Bool} (hD : Measurable D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, cgObj D e.1 - δ < cgObj D (seq n).1 := by
  obtain ⟨n,hn⟩ := hseq e δ hδ
  have hb := cg_obj_l1_bound e.2.1 (seq n).2.1 e.2.2.1 (seq n).2.2.1 hD
  rw [← allocLp_dist_eq e (seq n)] at hb
  exact ⟨n,by linarith [le_abs_self (cgObj D e.1-cgObj D (seq n).1)]⟩

theorem cg_Mprog_eq_iSup {r : ℕ} {η : ℝ} {j : Fin 2}
    (seq : ℕ → errorAllocs j η r)
    (hseq : ∀ e : errorAllocs j η r, ∀ δ > (0 : ℝ), ∃ n, dist (allocLp e) (allocLp (seq n)) < δ)
    {D : Vec r → Bool} (hD : Measurable D) :
    Mprog j η D = ⨆ n, cgObj D (seq n).1 := by
  have hb : BddAbove (range fun n => cgObj D (seq n).1) := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (cg_obj_range (seq n).2.1 (seq n).2.2.1 hD).2
  apply le_antisymm
  · change sSup (cgObj D '' errorAllocs j η r) ≤ (⨆ n, cgObj D (seq n).1)
    have hne : (cgObj D '' errorAllocs j η r).Nonempty :=
      ⟨cgObj D (seq 0).1,⟨(seq 0).1,(seq 0).2,rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨e,he,rfl⟩
    by_contra! h
    let δ := (cgObj D e - (⨆ n, cgObj D (seq n).1))/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨n,hn⟩ := cg_obj_approx_with_dense seq hseq ⟨e,he⟩ hD hδ
    have hh := le_ciSup hb n
    dsimp [δ] at hn
    linarith
  · apply ciSup_le
    intro n
    exact le_csSup (cg_Mprog_bdd j η hD) ⟨(seq n).1,(seq n).2,rfl⟩

theorem cg_obj_param_measurable {A : Type*} [MeasurableSpace A] {r : ℕ}
    (D : A → Vec r → Bool) (hD : Measurable (fun p : A × Vec r => D p.1 p.2))
    (e : Vec r → ℝ) (he : Measurable e) :
    Measurable (fun u => cgObj (D u) e) := by
  have hm : Measurable (fun p : A × Vec r => e p.2 * ind (D p.1 p.2)) :=
    (he.comp measurable_snd).mul (cg_ind_measurable.comp hD)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=gauss r)).measurable

theorem cg_Mprog_param_measurable {A : Type*} [MeasurableSpace A] {r : ℕ}
    (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (D : A → Vec r → Bool) (hD : Measurable (fun p : A × Vec r => D p.1 p.2)) :
    Measurable (fun u => Mprog j η (D u)) := by
  obtain ⟨seq,hseq⟩ := cg_has_dense_allocs (r:=r) j hη0 hη1
  have hh : (fun u => Mprog j η (D u)) = fun u => ⨆ n, cgObj (D u) (seq n).1 := by
    funext u
    exact cg_Mprog_eq_iSup seq hseq (hD.comp (measurable_const.prodMk measurable_id))
  rw [hh]
  exact Measurable.iSup fun n => cg_obj_param_measurable D hD _ (seq n).2.1

end CondGeoVerif
end CGSource18

-- CGSelection
section CGSource19

set_option autoImplicit false
open Set MeasureTheory

namespace CondGeoVerif

theorem cg_measurable_first {A : Type*} [MeasurableSpace A]
    (P : A → ℕ → Prop) (hP : ∀ n, MeasurableSet {u | P u n}) (h : ∀ u, ∃ n, P u n) :
    ∃ choice : A → ℕ, Measurable choice ∧ ∀ u, P u (choice u) := by
  classical
  let c : A → ℕ := fun u => Nat.find (h u)
  refine ⟨c,measurable_to_countable' (fun n => ?_),fun u => Nat.find_spec (h u)⟩
  have he : c ⁻¹' ({n} : Set ℕ) = {u | P u n} ∩ ⋂ i : Fin n, {u | ¬ P u i.val} := by
    ext u
    change c u=n ↔ u ∈ _
    rw [Set.mem_inter_iff,Set.mem_iInter]
    change c u=n ↔ P u n ∧ ∀ i : Fin n, ¬ P u i.val
    rw [show c u = Nat.find (h u) by rfl,Nat.find_eq_iff]
    exact and_congr_right (fun _ => ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩)
  rw [he]
  exact (hP n).inter (MeasurableSet.iInter fun i => (hP i.val).compl)

theorem cg_joint_select {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (s : A → ℕ) (hs : Measurable s) (f : ℕ → B → C) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun p : A × B => f (s p.1) p.2) := by
  have hf' : Measurable (fun p : ℕ×B => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  exact hf'.comp ((hs.comp measurable_fst).prodMk measurable_snd)

theorem cg_near_optimal_allocations {A : Type*} [MeasurableSpace A] {r : ℕ}
    (j : Fin 2) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (D : A → Vec r → Bool) (hD : Measurable (fun p : A × Vec r => D p.1 p.2))
    (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : A → Vec r → ℝ, Measurable (fun p : A × Vec r => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η r ∧ Mprog j η (D u) - ξ ≤ cgObj (D u) (e u)) ∧
    Measurable (fun u => Mprog j η (D u)) := by
  obtain ⟨seq,hseq⟩ := cg_has_dense_allocs (r:=r) j hη0 hη1
  let P := fun u n => Mprog j η (D u)-ξ < cgObj (D u) (seq n).1
  have hm := cg_Mprog_param_measurable j hη0 hη1 D hD
  have hP (n : ℕ) : MeasurableSet {u | P u n} :=
    measurableSet_lt (hm.sub measurable_const) (cg_obj_param_measurable D hD _ (seq n).2.1)
  have he (u : A) : ∃ n, P u n := by
    have hu : Measurable (D u) := hD.comp (measurable_const.prodMk measurable_id)
    have hb : BddAbove (range fun n => cgObj (D u) (seq n).1) := by
      refine ⟨1,?_⟩
      rintro _ ⟨n,rfl⟩
      exact (cg_obj_range (seq n).2.1 (seq n).2.2.1 hu).2
    have hs := cg_Mprog_eq_iSup seq hseq hu
    have hn : Mprog j η (D u)-ξ < ⨆ n, cgObj (D u) (seq n).1 := by rw [← hs]; linarith
    exact (lt_ciSup_iff hb).mp hn
  obtain ⟨choice,hchoice,hgood⟩ := cg_measurable_first P hP he
  refine ⟨⟨fun u => (seq (choice u)).1, cg_joint_select choice hchoice
    (fun n => (seq n).1) (fun n => (seq n).2.1),fun u => ⟨(seq (choice u)).2,(hgood u).le⟩⟩,hm⟩

theorem cg_lemma_B_2 {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : IsContraction A) (j : Fin 2) (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : Vec k → Vec k → ℝ, Measurable (fun p : Vec k × Vec k => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η k ∧
        Mprog j η (Dfga f g A u) - ξ ≤ ∫ z, e u z * ind (Dfga f g A u z) ∂(gauss k)) ∧
    Measurable (fun u => Mprog j η (Dfga f g A u)) := by
  exact cg_near_optimal_allocations j hη0.le (by linarith) (Dfga f g A) (cg_Dfga_joint f g hf hg A) ξ hξ

end CondGeoVerif
end CGSource19

-- CGMeasurablePreferredMin
section CGSource20

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology

namespace CondGeoVerif

theorem cg_protocol_compact_min_dense {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : ℕ → X) (hs : DenseRange s) (f : X → ℝ) (hf : Continuous f) (p : X)
    (hp : ∀ x, f p ≤ f x) : (⨅ n, f (s n)) = f p := by
  apply le_antisymm _ (le_ciInf (fun i => hp _))
  by_contra! h
  have E : IsOpen (f ⁻¹' Iio (⨅ n, f (s n))) := isOpen_Iio.preimage hf
  obtain ⟨i,hi⟩ := hs.exists_mem_open E ⟨p,h⟩
  have B : BddBelow (range (fun n => f (s n))) := ⟨f p,fun _ ⟨n,hn⟩ => hn ▸ hp _⟩
  exact (not_lt_of_ge (ciInf_le B i)) hi

theorem cg_protocol_measurable_near_min {Θ X : Type*} [MeasurableSpace Θ]
    [PseudoMetricSpace X] [SecondCountableTopology X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    (f : Θ → X → ℝ) (hf : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable (fun θ => f θ x))
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : Θ → X, Measurable a ∧ ∀ θ x, f θ (a θ) ≤ f θ x + ε := by
  classical
  let s := denseSeq X
  have hs : DenseRange s := denseRange_denseSeq X
  let V (θ : Θ) := ⨅ n, f θ (s n)
  have hV : Measurable V := Measurable.iInf (fun i => hfm (s i))
  have hmin (θ : Θ) : ∃ p, V θ = f θ p ∧ ∀ x, f θ p ≤ f θ x := by
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn (show (univ : Set X).Nonempty from univ_nonempty)
      (hf θ).continuousOn
    have H (x) : f θ p ≤ f θ x := hp (mem_univ x)
    exact ⟨p,cg_protocol_compact_min_dense s hs _ (hf θ) p H,H⟩
  let good (θ : Θ) (i : ℕ) := f θ (s i) < V θ + ε
  have hex (θ : Θ) : ∃ i, good θ i := by
    obtain ⟨p,hp,_⟩ := hmin θ
    exact hs.exists_mem_open (isOpen_Iio.preimage (hf θ)) ⟨p,by change f θ p < V θ + ε; linarith⟩
  let n (θ : Θ) := Nat.find (hex θ)
  have hn : Measurable n := measurable_find hex (fun i =>
    measurableSet_lt (hfm (s i)) (hV.add_const ε))
  refine ⟨fun θ => s (n θ),Measurable.of_discrete.comp hn,?_⟩
  intro θ x
  have H := Nat.find_spec (hex θ)
  obtain ⟨p,hp,hpx⟩ := hmin θ
  exact (show f θ (s (n θ)) < V θ + ε from H).le.trans
    (by rw [hp]; exact add_le_add_left (hpx x) ε)

set_option maxHeartbeats 850000 in
theorem cg_protocol_measurable_preferred_min {Θ X : Type*} [MeasurableSpace Θ]
    [PseudoMetricSpace X] [SecondCountableTopology X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    (f : Θ → X → ℝ) (hf : ∀ θ, Continuous (f θ)) (hfm : ∀ x, Measurable (fun θ => f θ x))
    (R : X → ℝ) (hR : Continuous R) (hR0 : ∀ x, 0 ≤ R x)
    (hp : ∀ θ, ∃ p, (∀ x, f θ p ≤ f θ x) ∧ (∀ x, f θ x = f θ p → R p ≤ R x) ∧
        ∀ x, f θ x = f θ p → R x = R p → x = p) :
    ∃ a : Θ → X, Measurable a ∧ ∀ θ x, f θ (a θ) ≤ f θ x := by
  classical
  let w (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hw (n) : 0 < w n := by dsimp [w]; positivity
  have hwT : Tendsto w atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose p hpMin hpR hpU using hp
  have H (n : ℕ) := cg_protocol_measurable_near_min (fun θ x => f θ x + w n*R x)
    (fun θ => (hf θ).add (continuous_const.mul hR))
    (fun x => (hfm x).add_const _) (ε:=(w n)^2) (sq_pos_of_pos (hw n))
  choose a ha hA using H
  refine ⟨p,?_ ,hpMin⟩
  apply measurable_of_tendsto_metrizable ha
  apply tendsto_pi_nhds.mpr
  intro θ
  apply tendsto_nhds_of_unique_mapClusterPt
  intro x hx
  obtain ⟨ψ,hxT,hψ⟩ := hx.exists_seq_tendsto
  have hW : Tendsto (fun n => w (ψ n)) atTop (𝓝 0) := hwT.comp hψ
  have hF : Tendsto (fun n => f θ (a (ψ n) θ)) atTop (𝓝 (f θ x)) := (hf θ).continuousAt.tendsto.comp hxT
  have hRT : Tendsto (fun n => R (a (ψ n) θ)) atTop (𝓝 (R x)) := hR.continuousAt.tendsto.comp hxT
  have hval (n : ℕ) : f θ (a n θ) ≤ f θ (p θ) + w n*R (p θ) + (w n)^2 := by
    have HH := hA n θ (p θ)
    linarith only [HH,mul_nonneg (hw n).le (hR0 (a n θ))]
  have hpen (n : ℕ) : R (a n θ) ≤ R (p θ) + w n := by
    have HH := hA n θ (p θ)
    apply le_of_mul_le_mul_left _ (hw n)
    nlinarith only [HH,hpMin θ (a n θ)]
  have HF : f θ x ≤ f θ (p θ) := by
    have HT : Tendsto (fun n => f θ (p θ) + w (ψ n)*R (p θ) + (w (ψ n))^2) atTop (𝓝 (f θ (p θ))) := by
      simpa using (tendsto_const_nhds.add (hW.mul_const (R (p θ)))).add (hW.pow 2)
    exact le_of_tendsto_of_tendsto' hF HT (fun n => hval (ψ n))
  have HR : R x ≤ R (p θ) := by
    have HT : Tendsto (fun n => R (p θ) + w (ψ n)) atTop (𝓝 (R (p θ))) := by
      simpa using (tendsto_const_nhds.add hW)
    exact le_of_tendsto_of_tendsto' hRT HT (fun n => hpen (ψ n))
  have HE := HF.antisymm (hpMin θ x)
  exact hpU θ x HE (HR.antisymm (hpR θ x HE))

end CondGeoVerif
end CGSource20

-- CGDualMeasurable
section CGSource21

open MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_dual_midsubeq {r : ℕ} {η : ℝ} {D : Vec r → Bool} (hD : Measurable D)
    (a b : ℝ × Vec r) :
    dualObj η D ((a.1+b.1)/2) ((1/2:ℝ) • (a.2+b.2)) ≤
      (dualObj η D a.1 a.2 + dualObj η D b.1 b.2)/2 := by
  let c (z : Vec r) := max (ind (D z)-a.1-⟪a.2,z⟫) 0
  let d (z : Vec r) := max (ind (D z)-b.1-⟪b.2,z⟫) 0
  let e (z : Vec r) := max (ind (D z)-(a.1+b.1)/2-⟪((1/2:ℝ) • (a.2+b.2)),z⟫) 0
  have hc : Integrable c (gauss r) := cg_protocol_dual_hinge_integrable hD a.1 a.2
  have hd : Integrable d (gauss r) := cg_protocol_dual_hinge_integrable hD b.1 b.2
  have he : Integrable e (gauss r) := cg_protocol_dual_hinge_integrable hD _ _
  have H : (∫ z, e z ∂(gauss r)) ≤ ∫ z, (c z+d z)/2 ∂(gauss r) := by
    apply integral_mono he ((hc.add hd).div_const 2)
    intro z
    dsimp [e,c,d]
    rw [real_inner_smul_left,inner_add_left]
    apply max_le
    · linarith only [le_max_left (ind (D z)-a.1-⟪a.2,z⟫) 0,
        le_max_left (ind (D z)-b.1-⟪b.2,z⟫) 0]
    · positivity
  rw [integral_div,integral_add hc hd] at H
  change η*((a.1+b.1)/2)+(∫ z,e z ∂(gauss r)) ≤
    ((η*a.1+∫ z,c z ∂(gauss r))+(η*b.1+∫ z,d z ∂(gauss r)))/2
  linarith

noncomputable def cgDualPreference {r : ℕ} (p : ℝ × Vec r) : ℝ := p.1^2 + ‖p.2‖^2

theorem cg_protocol_dual_prefer_mid {r : ℕ} (a b : ℝ × Vec r) :
    cgDualPreference ((a.1+b.1)/2,(1/2:ℝ) • (a.2+b.2)) +
      cgDualPreference (a-b)/4 = (cgDualPreference a + cgDualPreference b)/2 := by
  unfold cgDualPreference
  simp only [Prod.fst_sub,Prod.snd_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (by norm_num : (0:ℝ)≤1/2),mul_pow]
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring

theorem cg_protocol_dual_compact_mid {r : ℕ} {a b : ℝ × Vec r}
    (ha : a ∈ cgDualCompact r) (hb : b ∈ cgDualCompact r) :
    ((a.1+b.1)/2,(1/2:ℝ) • (a.2+b.2)) ∈ cgDualCompact r := by
  have hc : Convex ℝ (cgDualCompact r) := (convex_Icc 0 1).prod (convex_closedBall 0 4)
  have H := hc ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2+1/2=1)
  have E : ((a.1+b.1)/2,(1/2:ℝ) • (a.2+b.2)) = (1/2:ℝ) • a + (1/2:ℝ) • b := by
    apply Prod.ext
    · change (a.1+b.1)/2 = (1/2:ℝ)*a.1+(1/2:ℝ)*b.1
      ring
    · change (1/2:ℝ) • (a.2+b.2) = (1/2:ℝ) • a.2 + (1/2:ℝ) • b.2
      rw [smul_add]
  rwa [E]

set_option maxHeartbeats 850000 in
theorem cg_protocol_dual_pref {r : ℕ} {η : ℝ} {D : Vec r → Bool} (hD : Measurable D) :
    ∃ p : cgDualCompact r,
      (∀ x : cgDualCompact r, dualObj η D p.val.1 p.val.2 ≤ dualObj η D x.val.1 x.val.2) ∧
      (∀ x : cgDualCompact r, dualObj η D x.val.1 x.val.2 = dualObj η D p.val.1 p.val.2 →
        cgDualPreference p.val ≤ cgDualPreference x.val) ∧
      ∀ x : cgDualCompact r, dualObj η D x.val.1 x.val.2 = dualObj η D p.val.1 p.val.2 →
        cgDualPreference x.val = cgDualPreference p.val → x = p := by
  let f (z : ℝ × Vec r) := dualObj η D z.1 z.2
  let K := cgDualCompact r
  have hK := cg_protocol_dual_compact_isCompact r
  obtain ⟨p,hp,hpmin⟩ := hK.exists_isMinOn (cg_protocol_dual_compact_ne r) (cg_protocol_dual_continuous_on hD)
  let T := K ∩ f ⁻¹' {f p}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have Hclosed : IsClosed {x : K | f x.val = f p} :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp (cg_protocol_dual_continuous_on hD)) continuous_const
  have hc : IsCompact T := by
    have H := Hclosed.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : K → ℝ × Vec r))
    convert H using 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
  have hr : Continuous (cgDualPreference (r:=r)) :=
    (continuous_fst.pow 2).add (continuous_snd.norm.pow 2)
  obtain ⟨q,hq,hqmin⟩ := hc.exists_isMinOn (show T.Nonempty from ⟨p,hp,rfl⟩) hr.continuousOn
  have hEq : f q = f p := hq.2
  refine ⟨⟨q,hq.1⟩,fun x => ?_,fun x hx => ?_,fun x hx hrx => ?_⟩
  · have H := hpmin x.property
    change f q ≤ f x.val
    rwa [hEq]
  · have H : x.val ∈ T := ⟨x.property,hx.trans hEq⟩
    exact hqmin H
  · let mid := ((x.val.1+q.1)/2,(1/2:ℝ) • (x.val.2+q.2))
    have hm : mid ∈ K := cg_protocol_dual_compact_mid x.property hq.1
    have H := cg_protocol_dual_midsubeq (η:=η) hD x.val q
    change f mid ≤ (f x.val+f q)/2 at H
    change f x.val = f q at hx
    rw [hx,hEq] at H
    have hEqMid : f mid = f p := le_antisymm (by linarith) (hpmin hm)
    have hB := hqmin (show mid ∈ T from ⟨hm,hEqMid⟩)
    change cgDualPreference q ≤ cgDualPreference mid at hB
    have E := cg_protocol_dual_prefer_mid x.val q
    change cgDualPreference mid + cgDualPreference (x.val-q)/4 = _ at E
    rw [hrx] at E
    change cgDualPreference mid + cgDualPreference (x.val-q)/4 = (cgDualPreference q+cgDualPreference q)/2 at E
    have H0 : cgDualPreference (x.val-q) ≤ 0 := by linarith
    have hs0 : x.val.1-q.1=0 := by
      dsimp [cgDualPreference] at H0
      nlinarith [sq_nonneg ‖x.val.2-q.2‖,sq_nonneg (x.val.1-q.1)]
    have hs1 : ‖x.val.2-q.2‖=0 := by
      dsimp [cgDualPreference] at H0
      nlinarith [sq_nonneg ‖x.val.2-q.2‖,sq_nonneg (x.val.1-q.1),norm_nonneg (x.val.2-q.2)]
    exact Subtype.ext (Prod.ext (sub_eq_zero.mp hs0) (sub_eq_zero.mp (norm_eq_zero.mp hs1)))

theorem cg_protocol_dual_section_measurable {Θ : Type} [MeasurableSpace Θ] {r : ℕ} {η : ℝ}
    (D : Θ → Vec r → Bool) (hD : Measurable (fun p : Θ × Vec r => D p.1 p.2)) (p : ℝ × Vec r) :
    Measurable (fun θ => dualObj η (D θ) p.1 p.2) := by
  have H : Measurable (fun q : Θ × Vec r => max (ind (D q.1 q.2)-p.1-⟪p.2,q.2⟫) 0) :=
    (((cg_ind_measurable.comp hD).sub_const p.1).sub
      ((innerSL ℝ p.2).continuous.measurable.comp measurable_snd)).max measurable_const
  exact measurable_const.add (H.stronglyMeasurable.integral_prod_right' (ν := gauss r)).measurable

theorem cg_protocol_measurable_dual_min {Θ : Type} [MeasurableSpace Θ] {r : ℕ} {η : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 2)
    (D : Θ → Vec r → Bool) (hD : Measurable (fun p : Θ × Vec r => D p.1 p.2)) :
    ∃ (α : Θ → ℝ) (γ : Θ → Vec r), Measurable α ∧ Measurable γ ∧
      ∀ θ, IsDualMin η (D θ) (α θ) (γ θ) := by
  have hsec (θ : Θ) : Measurable (D θ) := hD.comp (measurable_const.prodMk measurable_id)
  let K := cgDualCompact r
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (cg_protocol_dual_compact_isCompact r)
  letI : Nonempty K := (cg_protocol_dual_compact_ne r).to_subtype
  let f (θ : Θ) (p : K) := dualObj η (D θ) p.val.1 p.val.2
  let R (p : K) := cgDualPreference p.val
  have hct (θ : Θ) : Continuous (f θ) :=
    continuousOn_iff_continuous_restrict.mp (cg_protocol_dual_continuous_on (hsec θ))
  have hr0 (p : K) : 0 ≤ R p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hr : Continuous R :=
    ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)).comp continuous_subtype_val
  obtain ⟨a,ha,hA⟩ := cg_protocol_measurable_preferred_min f hct
    (fun p => cg_protocol_dual_section_measurable D hD p.val) R hr hr0
    (fun θ => cg_protocol_dual_pref (η:=η) (hsec θ))
  refine ⟨fun θ => (a θ).val.1,fun θ => (a θ).val.2,
    measurable_fst.comp (measurable_subtype_coe.comp ha),
    measurable_snd.comp (measurable_subtype_coe.comp ha),?_⟩
  intro θ x y
  obtain ⟨q,hq,hval⟩ := cg_protocol_dual_compact_dominates (hsec θ) h0 h1 x y
  exact (hA θ ⟨q,hq⟩).trans hval

end CondGeoVerif
end CGSource21

-- CGMassAllocation
section CGSource22

open MeasureTheory Set

namespace CondGeoVerif

section SplitIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem cg_two_level_integral {A : Set X} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (a b : ℝ) :
    (∫ x, (if x ∈ A then a else b) ∂μ) = μ.real A * a + (1 - μ.real A) * b := by
  have heq : (fun x => if x ∈ A then a else b) =
      A.indicator (fun _ => a) + Aᶜ.indicator (fun _ => b) := by
    funext x
    by_cases h : x ∈ A <;> simp [h, Set.indicator_apply]
  have hc : μ.real Aᶜ = 1 - μ.real A := by
    have H := measureReal_add_measureReal_compl (μ := μ) hA
    have Huniv : μ.real Set.univ = 1 := by simp
    linarith
  rw [heq]
  change (∫ x, A.indicator (fun _ => a) x + Aᶜ.indicator (fun _ => b) x ∂μ) = _
  rw [integral_add ((integrable_const a).indicator hA)
          ((integrable_const b).indicator hA.compl),
      integral_indicator_const a hA, integral_indicator_const b hA.compl, hc]
  rfl

end SplitIntegral

theorem cg_mass_allocation_value {r : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {D : Vec r → Bool} (hD : Measurable D) :
    Mprog 0 η D = min η ((gauss r {z | D z = true}).toReal) := by
  classical
  let A : Set (Vec r) := {z | D z = true}
  let m := (gauss r).real A
  have hA : MeasurableSet A := hD (measurableSet_singleton true)
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m ≤ 1 := by
    calc
      m ≤ (gauss r).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hInd : (fun z => ind (D z)) = A.indicator (fun _ => (1 : ℝ)) := by
    funext z
    cases h : D z <;> simp [A, ind, h, Set.indicator_apply]
  have hIndInt : (∫ z, ind (D z) ∂(gauss r)) = m := by
    rw [hInd, integral_indicator_const 1 hA]
    simp [m]
  have hIndIntegrable : Integrable (fun z => ind (D z)) (gauss r) := by
    rw [hInd]
    exact (integrable_const 1).indicator hA
  have hupper (e : Vec r → ℝ) (he : e ∈ errorAllocs 0 η r) :
      cgObj D e ≤ min η m := by
    apply le_min
    · have h := integral_mono (cg_bounded_obj_integrable he.1 he.2.1 hD)
        (cg_bounded_alloc_integrable he.1 he.2.1) (fun z =>
          mul_le_of_le_one_right (he.2.1 z).1 (cg_ind_bounds _).2)
      exact h.trans_eq he.2.2.1
    · have h := integral_mono (cg_bounded_obj_integrable he.1 he.2.1 hD)
        hIndIntegrable (fun z => mul_le_of_le_one_left (cg_ind_bounds _).1 (he.2.1 z).2)
      exact h.trans_eq hIndInt
  have hw (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
      (hmass : m * a + (1 - m) * b = η) :
      m * a ≤ Mprog 0 η D := by
    let e : Vec r → ℝ := fun z => if z ∈ A then a else b
    have hme : Measurable e := measurable_const.ite hA measurable_const
    have hbe : ∀ z, 0 ≤ e z ∧ e z ≤ 1 := by
      intro z
      by_cases Hz : z ∈ A <;> simp [e, Hz, ha, hb]
    have he : e ∈ errorAllocs 0 η r := by
      refine ⟨hme, hbe, ?_, ?_⟩
      · exact (cg_two_level_integral (μ := gauss r) hA a b).trans hmass
      · intro h
        exact ((by decide : (0 : Fin 2) ≠ 1) h).elim
    have ho : (fun z => e z * ind (D z)) = A.indicator (fun _ => a) := by
      funext z
      rw [congrFun hInd z]
      by_cases Hz : z ∈ A <;> simp [e, Hz, Set.indicator_apply]
    have hh : cgObj D e = m * a := by
      unfold cgObj
      rw [ho, integral_indicator_const a hA]
      rfl
    change m * a ≤ sSup (cgObj D '' errorAllocs 0 η r)
    exact le_csSup (cg_Mprog_bdd 0 η hD) ⟨e, he, hh⟩
  change Mprog 0 η D = min η m
  apply le_antisymm
  · change sSup (cgObj D '' errorAllocs 0 η r) ≤ _
    refine csSup_le (Set.Nonempty.image _ ⟨fun _ => η, cg_const_alloc 0 hη0.le hη1.le⟩) ?_
    rintro _ ⟨e, he, rfl⟩
    exact hupper e he
  · by_cases h : η ≤ m
    · have hm : 0 < m := hη0.trans_le h
      rw [min_eq_left h]
      have heq : m * (η / m) = η := by field_simp
      have hh := hw (η / m) 0 ⟨div_nonneg hη0.le hm.le, (div_le_one hm).mpr h⟩
        (by norm_num) (by rw [heq, mul_zero, add_zero])
      simpa only [heq] using hh
    · have hm : 0 < 1 - m := by linarith
      rw [min_eq_right (le_of_not_ge h)]
      have heq : (1 - m) * ((η - m) / (1 - m)) = η - m := by field_simp
      have hh := hw 1 ((η - m) / (1 - m)) (by norm_num)
        ⟨div_nonneg (by linarith) hm.le, (div_le_one hm).mpr (by linarith)⟩ (by rw [mul_one, heq]; ring)
      simpa using hh

end CondGeoVerif

end CGSource22

-- CGDualMassMeasurable
section CGSource23

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace CondGeoVerif

theorem cg_protocol_dual_zero_zero {r : ℕ} (η : ℝ) {D : Vec r → Bool} (hD : Measurable D) :
    dualObj η D 0 0 = (gauss r {z | D z = true}).toReal := by
  let S : Set (Vec r) := {z | D z = true}
  have HS : MeasurableSet S := hD (measurableSet_singleton true)
  have E (z : Vec r) : max (ind (D z)-0-⟪(0:Vec r),z⟫) 0 = S.indicator (fun _ => (1:ℝ)) z := by
    rw [inner_zero_left,sub_zero,sub_zero,max_eq_left (cg_ind_bounds _).1]
    cases h : D z <;> simp [h,S,ind]
  unfold dualObj
  simp_rw [mul_zero,zero_add,E]
  rw [integral_indicator HS,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem cg_protocol_mass_weak_dual {r : ℕ} {η : ℝ} {D : Vec r → Bool}
    (hD : Measurable D) (h0 : 0 ≤ η) (h1 : η ≤ 1) (α : ℝ) :
    Mprog 0 η D ≤ dualObj η D α 0 := by
  have hne := Set.Nonempty.image (cgObj D) (show (errorAllocs 0 η r).Nonempty from
    ⟨_,cg_const_alloc 0 h0 h1⟩)
  change sSup (cgObj D '' errorAllocs 0 η r) ≤ _
  apply csSup_le hne
  rintro _ ⟨e,he,rfl⟩
  have H := (cg_protocol_dual_variational hD η α 0).1 e he.1 he.2.1
  unfold cgDualAffine at H
  simp only [inner_zero_left,mul_zero,integral_zero,he.2.2.1,sub_self,add_zero,sub_zero] at H
  exact H

theorem cg_protocol_mass_dual_family {Θ : Type} [MeasurableSpace Θ] {r : ℕ} {η : ℝ}
    (h0 : 0 < η) (h1 : η < 1 / 2)
    (D : Θ → Vec r → Bool) (hD : Measurable (fun q : Θ × Vec r => D q.1 q.2)) :
    ∃ α : Θ → ℝ, Measurable α ∧ ∀ θ, α θ ∈ ({0, 1} : Set ℝ) ∧
      (∀ a : ℝ, dualObj η (D θ) (α θ) 0 ≤ dualObj η (D θ) a 0) ∧
      Mprog 0 η (D θ) = dualObj η (D θ) (α θ) 0 := by
  classical
  let p (θ : Θ) := (gauss r {z | D θ z = true}).toReal
  have hp : Measurable p :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (hD (measurableSet_singleton true)))
  let α (θ : Θ) : ℝ := if η ≤ p θ then 1 else 0
  have hα : Measurable α :=
    Measurable.ite (measurableSet_le measurable_const hp) measurable_const measurable_const
  refine ⟨α,hα,?_⟩
  intro θ
  have hs : Measurable (D θ) := hD.comp (measurable_const.prodMk measurable_id)
  have H := cg_mass_allocation_value h0 (by linarith) hs
  have E : Mprog 0 η (D θ) = dualObj η (D θ) (α θ) 0 := by
    change Mprog 0 η (D θ) = min η (p θ) at H
    rw [H]
    by_cases h : η ≤ p θ
    · simp [α,h,min_eq_left h,cg_protocol_dual_one_zero]
    · have h' : p θ ≤ η := le_of_not_ge h
      rw [min_eq_right h',show α θ=0 from if_neg h,cg_protocol_dual_zero_zero η hs]
  refine ⟨?_,fun a => ?_,E⟩
  · by_cases h : η ≤ p θ <;> simp [α,h]
  · rw [← E]
    exact cg_protocol_mass_weak_dual hs h0.le (by linarith) a

end CondGeoVerif
end CGSource23

-- CGProtocolAllocation
section CGSource24

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace CondGeoVerif

theorem cg_protocol_obj_le_add_dist {k : ℕ} (D : Vec k → Bool) (hD : Measurable D)
    (e a : Vec k → ℝ) (he : Measurable e) (ha : Measurable a)
    (heB : ∀ z, 0 ≤ e z ∧ e z ≤ 1) (haB : ∀ z, 0 ≤ a z ∧ a z ≤ 1) :
    cgObj D e ≤ cgObj D a +
      dist ((cg_bounded_alloc_integrable he heB).toL1 e)
        ((cg_bounded_alloc_integrable ha haB).toL1 a) := by
  let eL := (cg_bounded_alloc_integrable he heB).toL1 e
  let aL := (cg_bounded_alloc_integrable ha haB).toL1 a
  change cgObj D e ≤ cgObj D a + dist eL aL
  have H : dist eL aL = ∫ z, |e z - a z| ∂(gauss k) := by
    rw [dist_edist, show edist eL aL = ∫⁻ z, edist (e z) (a z) ∂(gauss k) from
      Integrable.edist_toL1_toL1 e a _ _]
    change (∫⁻ z, edist (e z) (a z) ∂(gauss k)).toReal = ∫ z, |(e-a) z| ∂(gauss k)
    simp_rw [← Real.norm_eq_abs]
    rw [integral_norm_eq_lintegral_enorm ((cg_bounded_alloc_integrable he heB).sub
      (cg_bounded_alloc_integrable ha haB)).aestronglyMeasurable]
    simp only [Pi.sub_apply, edist_eq_enorm_sub]
  rw [H]
  apply sub_le_iff_le_add'.mp
  unfold cgObj
  rw [← integral_sub (cg_bounded_obj_integrable he heB hD) (cg_bounded_obj_integrable ha haB hD)]
  apply integral_mono ((cg_bounded_obj_integrable he heB hD).sub (cg_bounded_obj_integrable ha haB hD))
    (((cg_bounded_alloc_integrable he heB).sub (cg_bounded_alloc_integrable ha haB)).abs)
  intro x
  change e x * ind (D x) - a x * ind (D x) ≤ |e x - a x|
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_abs_self (e x - a x)) (cg_ind_bounds _).1).trans
    (mul_le_of_le_one_right (abs_nonneg _) (cg_ind_bounds _).2)

set_option maxHeartbeats 850000 in
theorem cg_protocol_alloc_countable {k : ℕ} (j : Fin 2) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ∃ a : ℕ → Vec k → ℝ, (∀ l, a l ∈ errorAllocs j η k) ∧
      ∀ (D : Vec k → Bool), Measurable D → Mprog j η D = ⨆ l, cgObj D (a l) := by
  classical
  let F := errorAllocs j η k
  let T (a : F) : Vec k →₁[gauss k] ℝ := (cg_bounded_alloc_integrable a.2.1 a.2.2.1).toL1 a.1
  let R := Set.range T
  let t₀ : F := ⟨fun _ => η, cg_const_alloc j h0 h1⟩
  letI : Nonempty R := ⟨⟨T t₀,⟨t₀,rfl⟩⟩⟩
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  letI : SecondCountableTopology (Vec k →₁[gauss k] ℝ) := Lp.SecondCountableTopology
  let p := denseSeq R
  let s (l : ℕ) : F := Classical.choose (p l).property
  have hs (l) : T (s l) = (p l).val := Classical.choose_spec (p l).property
  let a (l : ℕ) := (s l).val
  refine ⟨a,(fun l => (s l).property),?_⟩
  intro D hD
  have B : BddAbove (range (fun l => cgObj D (a l))) :=
    ⟨1,fun _ ⟨l,hl⟩ => hl ▸ (cg_obj_range (s l).2.1 (s l).2.2.1 hD).2⟩
  apply le_antisymm
  · have hNon : (cgObj D '' F).Nonempty := ⟨cgObj D t₀,⟨t₀,t₀.property,rfl⟩⟩
    change sSup (cgObj D '' F) ≤ _
    apply csSup_le hNon
    rintro _ ⟨v,hv,rfl⟩
    let x : F := ⟨v,hv⟩
    by_contra! h
    let y : R := ⟨T x,⟨x,rfl⟩⟩
    let r := cgObj D v - ⨆ l, cgObj D (a l)
    have hr : r > 0 := sub_pos.mpr h
    obtain ⟨l,hl⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq R) y r hr
    change dist (T x) (p l).val < r at hl
    rw [← hs l] at hl
    have H := cg_protocol_obj_le_add_dist D hD v (a l) hv.1 (s l).2.1 hv.2.1 (s l).2.2.1
    change cgObj D v ≤ cgObj D (a l) + dist (T x) (T (s l)) at H
    have H' := le_ciSup B l
    dsimp [r] at hl
    linarith
  · apply ciSup_le
    intro l
    exact le_csSup (cg_Mprog_bdd j η hD) ⟨a l,(s l).property,rfl⟩

set_option maxHeartbeats 850000 in
theorem cg_protocol_measurable_alloc {k : ℕ} (j : Fin 2) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (D : Vec k → Vec k → Bool) (hD : Measurable (fun z : Vec k × Vec k => D z.1 z.2))
    (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : Vec k → Vec k → ℝ, Measurable (fun p : Vec k × Vec k => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η k ∧
        Mprog j η (D u) - ξ ≤ ∫ z, e u z * ind (D u z) ∂(gauss k)) ∧
    Measurable (fun u => Mprog j η (D u)) := by
  classical
  obtain ⟨a,ha,haSup⟩ := cg_protocol_alloc_countable j h0 h1 (k := k)
  let score (l : ℕ) (u : Vec k) := cgObj (D u) (a l)
  have hp (l : ℕ) : Measurable (score l) := by
    have H : Measurable (fun p : Vec k × Vec k => a l p.2 * ind (D p.1 p.2)) :=
      ((ha l).1.comp measurable_snd).mul (cg_ind_measurable.comp hD)
    exact (H.stronglyMeasurable.integral_prod_right' (ν := gauss k)).measurable
  have hm (u : Vec k) : Mprog j η (D u) = ⨆ l, score l u :=
    haSup _ (hD.comp (measurable_const.prodMk measurable_id))
  have hm' : Measurable (fun u => Mprog j η (D u)) := by
    simp_rw [hm]
    exact Measurable.iSup hp
  let good (u : Vec k) (l : ℕ) : Prop := Mprog j η (D u) - ξ < score l u
  have hex (u : Vec k) : ∃ l, good u l := by
    dsimp [good]
    rw [hm]
    by_contra! H
    have h := ciSup_le H
    linarith
  let ix (u : Vec k) := Nat.find (hex u)
  have hix : Measurable ix :=
    measurable_find hex (fun l => measurableSet_lt (hm'.sub_const ξ) (hp l))
  let e (u z : Vec k) := a (ix u) z
  refine ⟨⟨e,?_,fun u => ⟨ha (ix u),(Nat.find_spec (hex u)).le⟩⟩,hm'⟩
  have hfun : Measurable (fun p : ℕ × Vec k => a p.1 p.2) :=
    measurable_from_prod_countable_right (fun l => (ha l).1)
  exact hfun.comp ((hix.comp measurable_fst).prodMk measurable_snd)

end CondGeoVerif
end CGSource24

-- CGProtocolAllocationGeneral
section CGSource25

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace CondGeoVerif

set_option maxHeartbeats 850000 in
theorem cg_protocol_measurable_alloc_general {Θ : Type} [MeasurableSpace Θ] {k : ℕ} (j : Fin 2) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (D : Θ → Vec k → Bool) (hD : Measurable (fun z : Θ × Vec k => D z.1 z.2))
    (ξ : ℝ) (hξ : 0 < ξ) :
    (∃ e : Θ → Vec k → ℝ, Measurable (fun p : Θ × Vec k => e p.1 p.2) ∧
      ∀ u, e u ∈ errorAllocs j η k ∧
        Mprog j η (D u) - ξ ≤ ∫ z, e u z * ind (D u z) ∂(gauss k)) ∧
    Measurable (fun u => Mprog j η (D u)) := by
  classical
  obtain ⟨a,ha,haSup⟩ := cg_protocol_alloc_countable j h0 h1 (k := k)
  let score (l : ℕ) (u : Θ) := cgObj (D u) (a l)
  have hp (l : ℕ) : Measurable (score l) := by
    have H : Measurable (fun p : Θ × Vec k => a l p.2 * ind (D p.1 p.2)) :=
      ((ha l).1.comp measurable_snd).mul (cg_ind_measurable.comp hD)
    exact (H.stronglyMeasurable.integral_prod_right' (ν := gauss k)).measurable
  have hm (u : Θ) : Mprog j η (D u) = ⨆ l, score l u :=
    haSup _ (hD.comp (measurable_const.prodMk measurable_id))
  have hm' : Measurable (fun u => Mprog j η (D u)) := by
    simp_rw [hm]
    exact Measurable.iSup hp
  let good (u : Θ) (l : ℕ) : Prop := Mprog j η (D u) - ξ < score l u
  have hex (u : Θ) : ∃ l, good u l := by
    dsimp [good]
    rw [hm]
    by_contra! H
    have h := ciSup_le H
    linarith
  let ix (u : Θ) := Nat.find (hex u)
  have hix : Measurable ix :=
    measurable_find hex (fun l => measurableSet_lt (hm'.sub_const ξ) (hp l))
  let e (u : Θ) (z : Vec k) := a (ix u) z
  refine ⟨⟨e,?_,fun u => ⟨ha (ix u),(Nat.find_spec (hex u)).le⟩⟩,hm'⟩
  have hfun : Measurable (fun p : ℕ × Vec k => a p.1 p.2) :=
    measurable_from_prod_countable_right (fun l => (ha l).1)
  exact hfun.comp ((hix.comp measurable_fst).prodMk measurable_snd)


end CondGeoVerif
end CGSource25
open MeasureTheory ProbabilityTheory Set Metric CondGeoVerif
open scoped ENNReal NNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1500000 in
theorem solution {r : ℕ} (hr : 1 ≤ r) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    (∀ D : Vec r → Bool, Measurable D →
      (∃ e ∈ errorAllocs 1 η r, ∫ z, e z * ind (D z) ∂(gauss r) = Mprog 1 η D) ∧
      (∃ (α : ℝ) (γ : Vec r), IsDualMin η D α γ ∧ Mprog 1 η D = dualObj η D α γ) ∧
      (∀ (α : ℝ) (γ : Vec r), IsDualMin η D α γ →
        0 ≤ α ∧ α ≤ 1 ∧ ‖γ‖ ≤ Real.sqrt (2 * Real.pi) * (1 + η)) ∧
      Mprog 0 η D = min η (gauss r {z | D z = true}).toReal ∧
      (∃ α ∈ ({0, 1} : Set ℝ), (∀ α' : ℝ, dualObj η D α 0 ≤ dualObj η D α' 0) ∧
        Mprog 0 η D = dualObj η D α 0)) ∧
    Real.sqrt (2 * Real.pi) * (1 + η) < 4 ∧
    (∀ (Θ : Type) [MeasurableSpace Θ] [StandardBorelSpace Θ] (D : Θ → Vec r → Bool),
      Measurable (fun p : Θ × Vec r => D p.1 p.2) →
        Measurable (fun θ => Mprog 1 η (D θ)) ∧
        (∃ (α : Θ → ℝ) (γ : Θ → Vec r), Measurable α ∧ Measurable γ ∧
          ∀ θ, IsDualMin η (D θ) (α θ) (γ θ)) ∧
        (∀ ζ : ℝ, 0 < ζ → ∃ e : Θ → Vec r → ℝ, Measurable (fun p : Θ × Vec r => e p.1 p.2) ∧
          ∀ θ, e θ ∈ errorAllocs 1 η r ∧
            Mprog 1 η (D θ) - ζ ≤ ∫ z, e θ z * ind (D θ z) ∂(gauss r)) ∧
        (∃ α : Θ → ℝ, Measurable α ∧ ∀ θ, α θ ∈ ({0, 1} : Set ℝ) ∧
          (∀ α' : ℝ, dualObj η (D θ) (α θ) 0 ≤ dualObj η (D θ) α' 0) ∧
          Mprog 0 η (D θ) = dualObj η (D θ) (α θ) 0)) := by
  refine ⟨?_,cg_protocol_dual_bound_lt_four hη1,?_⟩
  · intro D hD
    have Hunit : Measurable (fun p : Unit × Vec r => D p.2) := hD.comp measurable_snd
    obtain ⟨a,_,ha⟩ := cg_protocol_mass_dual_family hη0 hη1 (fun _ : Unit => D) Hunit
    exact ⟨cg_protocol_primal_exact hD hη0.le (by linarith),
      cg_protocol_exact_dual hD hη0 hη1,fun α γ hm =>
        cg_protocol_dual_min_bounds hD hη0 hη1 α γ hm,
      cg_mass_allocation_value hη0 (by linarith) hD,⟨a (),ha ()⟩⟩
  · intro Θ _ _ D hD
    refine ⟨(cg_protocol_measurable_alloc_general 1 hη0.le (by linarith) D hD 1 zero_lt_one).2,
      cg_protocol_measurable_dual_min hη0 hη1 D hD, ?_,
      cg_protocol_mass_dual_family hη0 hη1 D hD⟩
    intro ζ hζ
    exact (cg_protocol_measurable_alloc_general 1 hη0.le (by linarith) D hD ζ hζ).1
#print axioms solution
