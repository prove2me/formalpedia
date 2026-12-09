-- Prove2me | solution 1 for CondGeoVerif.envelope_order_diag
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T06:29:27.225472+00:00
-- url     : https://prove2.me/submissions/83394a04-4cd3-43e4-8f8b-f21558902f17

import Definitions.hex_b5.hex_74.Def_CondGeoVerif_Jprog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic
section Source0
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
end Source0
section Source1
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
end Source1
section Source2
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set MeasureTheory

namespace CondGeoVerif

theorem cg_obj_indicator {r : ℕ} {D : Vec r → Bool} (hD : Measurable D) :
    cgObj D (fun _ => 1) = (gauss r {z | D z=true}).toReal := by
  have hS : MeasurableSet {z | D z=true} := measurableSet_eq_fun hD measurable_const
  have E : (fun z => 1 * ind (D z)) =
      Set.indicator {z | D z=true} (fun _ => (1 : ℝ)) := by
    funext z
    cases h : D z <;> simp [h,ind]
  unfold cgObj
  rw [E, integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem cg_Jprog_order {k : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (f g : Vec k → Bool) (hf : Measurable f) (hg : Measurable g)
    (A : Matrix (Fin k) (Fin k) ℝ) : Jprog 1 f g A η ≤ Jprog 0 f g A η := by
  let D := Dfga f g A
  have hD : Measurable (fun p : Vec k × Vec k => D p.1 p.2) := cg_Dfga_joint f g hf hg A
  have hsec (u) : Measurable (D u) := hD.comp (measurable_const.prodMk measurable_id)
  let m := fun u => (gauss k {z | D u z = true}).toReal
  have hm : Measurable m := by
    have he : m = fun u => cgObj (D u) (fun _ => 1) := funext fun u => (cg_obj_indicator (hsec u)).symm
    rw [he]
    exact cg_obj_param_measurable D hD _ measurable_const
  have hmb (u) : 0 ≤ m u ∧ m u ≤ 1 := by
    change 0 ≤ (gauss k {z | D u z=true}).toReal ∧ (gauss k {z | D u z=true}).toReal ≤ 1
    rw [← cg_obj_indicator (hsec u)]
    exact cg_obj_range measurable_const (fun _ => by norm_num) (hsec u)
  have h_int (j : Fin 2) : Integrable (fun u => 2 * Mprog j η (D u)-m u) (gauss k) := by
    have hj := cg_Mprog_param_measurable j hη0 hη1 D hD
    refine Integrable.of_bound ((measurable_const.mul hj).sub hm).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun u => ?_)
    have H := cg_Mprog_bounds j hη0 hη1 (hsec u)
    obtain ⟨h0,h1⟩ := hmb u
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [H.1,H.2]
  have hh (u : Vec k) : 2*Mprog 1 η (D u)-m u ≤ 2*Mprog 0 η (D u)-m u := by
    have H := cg_Mprog_order hη0 hη1 (hsec u)
    linarith
  change (∫ u, 2*Mprog 1 η (D u)-m u ∂(gauss k)) ≤
    ∫ u, 2*Mprog 0 η (D u)-m u ∂(gauss k)
  exact integral_mono (h_int 1) (h_int 0) hh

theorem cg_envelope_order_diag {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    (∀ f g : Vec k → Bool, Measurable f → Measurable g →
      ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A → Jprog 1 f g A η ≤ Jprog 0 f g A η) ∧
    (∀ f : Vec k → Bool, Measurable f → ∀ j : Fin 2, Jprog j f f 1 η = 0) := by
  exact ⟨fun f g hf hg A _ => cg_Jprog_order hη0.le (by linarith) f g hf hg A,
    fun f _ j => cg_Jprog_diagonal f j hη0.le (by linarith)⟩

end CondGeoVerif
end Source2
section Source3
set_option autoImplicit false
open MeasureTheory CondGeoVerif

theorem solution {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    (∀ f g : Vec k → Bool, Measurable f → Measurable g →
      ∀ A : Matrix (Fin k) (Fin k) ℝ, IsContraction A → Jprog 1 f g A η ≤ Jprog 0 f g A η) ∧
    (∀ f : Vec k → Bool, Measurable f → ∀ j : Fin 2, Jprog j f f 1 η = 0) := by
  exact CondGeoVerif.cg_envelope_order_diag hk hη0 hη1
end Source3
#print axioms solution
