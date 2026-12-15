-- Prove2me | solution 1 for PathORAMCap.lemma_4_16
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:14:46.846278+00:00
-- url     : https://prove2.me/submissions/b142414d-900a-497c-9752-340650f08347

import Mathlib
import Definitions.hex_2f.hex_b5.Def_PathORAMCap_Leaf

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open PathORAMCap

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PathGaps

private theorem gap_surv (r : ℝ) (hr : 0 < r) (x : ℝ) :
    expMeasure r (Ioi x) = ENNReal.ofReal (Real.exp (-(r * max x 0))) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h : expMeasure r (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r*x)) else 0) := by
    change (volume.withDensity (exponentialPDF r)) (Iic x) = _
    rw [withDensity_apply _ measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hr]
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h]
  split_ifs with hx
  · rw [max_eq_left hx, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hx)))
  · simp [max_eq_right (le_of_not_ge hx)]

private def gap_wedge (r t : ℝ) (s : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ s ∧ p.1 + t/r < p.2}

private theorem gap_wedge_meas (r t : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (gap_wedge r t s) :=
  (measurable_fst hs).inter (measurableSet_lt (measurable_fst.add measurable_const) measurable_snd)

/-- Integrate over one ordering. For nonnegative x, multiplying the density at x by
    the survival probability at x+t/r gives half the rate-2r density times exp(-t). -/
private theorem gap_wedge_mass (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (expMeasure r).prod (expMeasure r) (gap_wedge r t s) =
      expMeasure (2*r) s * (expMeasure 1 (Ioi t) / 2) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let f := fun x : ℝ => ENNReal.ofReal (Real.exp (-(r * max (x + t/r) 0)))
  have hf : Measurable f := by unfold f; fun_prop
  have hd : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  have cross (x : ℝ) : expMeasure r (Prod.mk x ⁻¹' gap_wedge r t s) = s.indicator f x := by
    by_cases hx : x ∈ s
    · have he : Prod.mk x ⁻¹' gap_wedge r t s = Ioi (x + t/r) := by
        ext y
        simp [gap_wedge,hx]
      rw [he, gap_surv r hr, indicator_of_mem hx]
    · have he : Prod.mk x ⁻¹' gap_wedge r t s = ∅ := by
        ext y
        simp [gap_wedge,hx]
      rw [he, measure_empty, indicator_of_notMem hx]
  rw [Measure.prod_apply (gap_wedge_meas r t hs)]
  simp_rw [cross]
  rw [lintegral_indicator hs]
  change (∫⁻ x in s, f x ∂(volume.withDensity (exponentialPDF r))) =
    (volume.withDensity (exponentialPDF (2*r))) s * _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hd hf hs, withDensity_apply _ hs,
    ← lintegral_mul_const _ (show Measurable (exponentialPDF (2*r)) from
      (measurable_exponentialPDFReal (2*r)).ennreal_ofReal)]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply]
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, gap_surv 1 one_pos,
        max_eq_left ht, one_mul]
    unfold f
    rw [max_eq_left (add_nonneg hx (div_nonneg ht hr.le)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add, ← mul_div_assoc, mul_assoc, ← Real.exp_add]
    rw [show -(r * x) + -(r * (x + t / r)) = -(2*r*x) + -t by field_simp; ring]
    ring
  · rw [exponentialPDF_of_neg (lt_of_not_ge hx), exponentialPDF_of_neg (lt_of_not_ge hx),
        zero_mul, zero_mul]

private theorem gap_joint_nonneg (r : ℝ) (hr : 0 < r)
    (s : Set ℝ) (hs : MeasurableSet s) (t : ℝ) (ht : 0 ≤ t) :
    ((expMeasure r).prod (expMeasure r)).map
        (fun p : ℝ × ℝ => (min p.1 p.2, r * |p.1 - p.2|)) (s ×ˢ Ioi t) =
      expMeasure (2*r) s * expMeasure 1 (Ioi t) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have htr := div_nonneg ht hr.le
  have hpre : (fun p : ℝ × ℝ => (min p.1 p.2, r * |p.1 - p.2|)) ⁻¹' (s ×ˢ Ioi t) =
      gap_wedge r t s ∪ Prod.swap ⁻¹' gap_wedge r t s := by
    ext ⟨x,y⟩
    change (min x y ∈ s ∧ t < r*|x-y|) ↔
      (x ∈ s ∧ x + t/r < y) ∨ (y ∈ s ∧ y + t/r < x)
    rw [← div_lt_iff₀' hr]
    rcases le_total x y with hxy|hyx
    · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy), or_iff_left (by rintro ⟨-,h⟩; linarith)]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
    · rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx), or_iff_right (by rintro ⟨-,h⟩; linarith)]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  have hd : Disjoint (gap_wedge r t s) (Prod.swap ⁻¹' gap_wedge r t s) := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ ⟨-,h₁⟩ ⟨-,h₂⟩
    change x + t/r < y at h₁
    change y + t/r < x at h₂
    linarith
  have hm := gap_wedge_meas r t hs
  rw [Measure.map_apply (by fun_prop) (hs.prod measurableSet_Ioi), hpre,
      measure_union hd (measurable_swap hm), ← Measure.map_apply measurable_swap hm,
      Measure.prod_swap, gap_wedge_mass r hr t ht s hs, ← mul_add, ENNReal.add_halves]

/-- Two independent exponential clocks give an independent first arrival and scaled gap. -/
theorem pair_law (r : ℝ) (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).map
        (fun p : ℝ × ℝ => (min p.1 p.2, r * |p.1 - p.2|)) =
      (expMeasure (2*r)).prod (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (expMeasure (2*r)) := isProbabilityMeasure_expMeasure (by positivity)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ := ((expMeasure r).prod (expMeasure r)).map
    (fun p : ℝ × ℝ => (min p.1 p.2, r * |p.1 - p.2|))
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (by fun_prop)
  let span : (expMeasure 1).FiniteSpanningSetsIn (range Ioi) :=
    { set := fun i => Ioi (-(i:ℝ))
      set_mem := fun i => ⟨-(i:ℝ),rfl⟩
      finite := fun i => measure_lt_top _ _
      spanning := by
        apply Set.eq_univ_of_forall
        intro x
        obtain ⟨n,hn⟩ := exists_nat_gt (-x)
        exact mem_iUnion.mpr ⟨n, show -(n:ℝ) < x by linarith⟩ }
  symm
  refine Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
    ((borel_eq_generateFrom_Ioi ℝ).symm.trans BorelSpace.measurable_eq.symm)
    MeasurableSpace.isPiSystem_measurableSet isPiSystem_Ioi
    (expMeasure (2*r)).toFiniteSpanningSetsIn span ?_
  rintro s hs _ ⟨t, rfl⟩
  change MeasurableSet s at hs
  by_cases ht : 0 ≤ t
  · exact gap_joint_nonneg r hr s hs t ht
  have hneg := le_of_not_ge ht
  have hzero : expMeasure 1 (Ioi 0) = 1 := by rw [gap_surv 1 one_pos]; simp
  have hfull : μ (Set.univ ×ˢ Ioi (0:ℝ))ᶜ = 0 := by
    apply (prob_compl_eq_zero_iff (MeasurableSet.univ.prod measurableSet_Ioi)).mpr
    exact (gap_joint_nonneg r hr univ MeasurableSet.univ 0 le_rfl).trans (by rw [hzero, measure_univ, one_mul])
  have heq : (s ×ˢ Ioi t) ∩ (Set.univ ×ˢ Ioi (0:ℝ)) = s ×ˢ Ioi 0 := by
    ext p
    change (p.1 ∈ s ∧ t < p.2) ∧ p.1 ∈ univ ∧ 0 < p.2 ↔ p.1 ∈ s ∧ 0 < p.2
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩, fun h => ⟨⟨h.1,hneg.trans_lt h.2⟩,mem_univ _,h.2⟩⟩
  change μ (s ×ˢ Ioi t) = _
  rw [← measure_inter_conull hfull, heq]
  exact (gap_joint_nonneg r hr s hs 0 le_rfl).trans (by rw [hzero, gap_surv 1 one_pos t, max_eq_right hneg]; simp)

end PathGaps

end


namespace PathGaps
open PathORAMCap
abbrev V (n : ℕ) := Σ k : Fin n, Leaf k

def child {n : ℕ} (x : Leaf n) (b : Bool) : Leaf (n+1) :=
  ⟨x.toList ++ [b], by simp⟩

@[simp] theorem child_toList {n : ℕ} (x : Leaf n) (b : Bool) :
    (child x b).toList = x.toList ++ [b] := rfl

theorem child_inj {n : ℕ} : Function.Injective (fun p : Leaf n × Bool => child p.1 p.2) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  have e : x.toList ++ [b] = y.toList ++ [c] := congrArg List.Vector.toList h
  have eq := List.append_inj e (by simp)
  exact Prod.ext (Subtype.ext eq.1) (List.cons.inj eq.2).1

private theorem child_onto {n : ℕ} (y : Leaf (n+1)) : ∃ x b, child (n:=n) x b = y := by
  have hn : y.toList ≠ [] := by
    intro h; have hlen := congrArg List.length h; simp at hlen
  refine ⟨⟨y.toList.dropLast, by simp⟩,y.toList.getLast hn,?_⟩
  exact Subtype.ext (List.dropLast_append_getLast hn)

def low {n : ℕ} (x : Leaf n) : V (n+1) := ⟨Fin.last n, x⟩
def high {n : ℕ} (v : V n) : V (n+1) := ⟨v.1.castSucc, v.2⟩

private def splitNode (n : ℕ) (v : V (n+1)) : V n ⊕ Leaf n :=
  Fin.lastCases (motive := fun k : Fin (n+1) => Leaf k → V n ⊕ Leaf n)
    (fun x => Sum.inr x) (fun i x => Sum.inl ⟨i,x⟩) v.1 v.2

def vsplit (n : ℕ) : V n ⊕ Leaf n ≃ V (n+1) where
  toFun := Sum.elim high low
  invFun := splitNode n
  left_inv := by
    rintro (⟨i,x⟩|x) <;> simp [splitNode, high, low]
  right_inv := by
    rintro ⟨i,x⟩
    induction i using Fin.lastCases <;> simp [splitNode, high, low]

@[simp] theorem vsplit_inl {n : ℕ} (x : V n) : vsplit n (.inl x) = high x := rfl
@[simp] theorem vsplit_inr {n : ℕ} (x : Leaf n) : vsplit n (.inr x) = low x := rfl

noncomputable def minE {n : ℕ} {Ω : Type*} (E : Leaf n → Ω → ℝ) (v : List Bool) (ω : Ω) : ℝ :=
  ⨅ y : {y : Leaf n // v <+: y.toList}, E y.1 ω

noncomputable def contract {n : ℕ} {Ω : Type*} (E : Leaf (n+1) → Ω → ℝ) (x : Leaf n) (ω : Ω) :=
  min (E (child x false) ω) (E (child x true) ω)

private theorem inhabited_prefix {n : ℕ} (v : List Bool) (hv : v.length ≤ n) :
    Nonempty {y : Leaf n // v <+: y.toList} :=
  ⟨⟨⟨v ++ List.replicate (n-v.length) false, by simp [Nat.add_sub_of_le hv]⟩,
    List.prefix_append _ _⟩⟩

theorem minE_contract {n : ℕ} {Ω : Type*} (E : Leaf (n+1) → Ω → ℝ)
    (v : List Bool) (hv : v.length ≤ n) : minE E v = minE (contract E) v := by
  have := inhabited_prefix v hv
  have := inhabited_prefix (n:=n+1) v (by omega)
  funext ω
  unfold minE
  apply le_antisymm
  · apply le_ciInf
    rintro ⟨x,hx⟩
    apply le_min
    · exact ciInf_le (f := fun y : {y : Leaf (n+1) // v <+: y.toList} => E y.1 ω) (Set.finite_range _).bddBelow ⟨child x false,hx.trans (List.prefix_append _ _)⟩
    · exact ciInf_le (f := fun y : {y : Leaf (n+1) // v <+: y.toList} => E y.1 ω) (Set.finite_range _).bddBelow ⟨child x true,hx.trans (List.prefix_append _ _)⟩
  · apply le_ciInf
    rintro ⟨y,hy⟩
    obtain ⟨x,b,rfl⟩ := child_onto y
    have hx : v <+: x.toList := by
      rw [List.prefix_iff_eq_take] at hy ⊢
      rw [child_toList,List.take_append_of_le_length (by simpa using hv)] at hy
      exact hy
    apply le_trans (ciInf_le (Set.finite_range _).bddBelow ⟨x,hx⟩)
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem minE_self {n : ℕ} {Ω : Type*} (E : Leaf n → Ω → ℝ) (x : Leaf n) :
    minE E x.toList = E x := by
  have := inhabited_prefix (n:=n) x.toList (by simp)
  funext ω
  unfold minE
  apply le_antisymm
  · exact ciInf_le (f := fun y : {y : Leaf n // x.toList <+: y.toList} => E y.1 ω) (Set.finite_range _).bddBelow ⟨x,by simp⟩
  · apply le_ciInf
    rintro ⟨y,hy⟩
    have e : x = y := Subtype.ext (hy.eq_of_length (by simp))
    subst y
    exact le_rfl

end PathGaps

namespace PathGaps
noncomputable section

-- Probability argument begins
abbrev arrivals (ι : Type) [Fintype ι] (r : ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => expMeasure r)

def joined {n : ℕ} (p : Leaf n ⊕ Leaf n) : Leaf (n+1) :=
  Sum.elim (fun x => child x false) (fun x => child x true) p

theorem joined_inj {n : ℕ} : Function.Injective (joined (n := n)) := by
  intro a b hab
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg Sum.inl (congrArg Prod.fst (child_inj (a₁ := (x,false)) (a₂ := (y,false)) hab))
    | inr y => exact False.elim (by have h := child_inj (a₁ := (x,false)) (a₂ := (y,true)) hab; simp at h)
  | inr x =>
    cases b with
    | inl y => exact False.elim (by have h := child_inj (a₁ := (x,true)) (a₂ := (y,false)) hab; simp at h)
    | inr y => exact congrArg Sum.inr (congrArg Prod.fst (child_inj (a₁ := (x,true)) (a₂ := (y,true)) hab))

theorem reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ι → κ) (hf : Function.Injective f) :
    MeasurePreserving (fun x : κ → ℝ => fun i => x (f i))
      (Measure.pi fun _ : κ => μ) (Measure.pi fun _ : ι => μ) := by
  have hi : iIndepFun (fun i : κ => (Function.eval i : (κ → ℝ) → ℝ)) (Measure.pi fun _ : κ => μ) :=
    iIndepFun_pi (Ω := fun _ : κ => ℝ) (μ := fun _ => μ) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have hm : ∀ i : ι, HasLaw (Function.eval (f i) : (κ → ℝ) → ℝ) μ (Measure.pi fun _ : κ => μ) :=
    fun i => (measurePreserving_eval (fun _ : κ => μ) (f i)).hasLaw
  exact ((hi.precomp hf).hasLaw_pi hm).measurePreserving (measurable_pi_iff.2 fun i => measurable_pi_apply (f i))

def cut {n : ℕ} (r : ℝ) (x : Leaf (n+1) → ℝ) : (Leaf n → ℝ) × (Leaf n → ℝ) :=
  (fun i => min (x (child i false)) (x (child i true)),
   fun i => r * |x (child i false) - x (child i true)|)

theorem cut_preserving (n : ℕ) (r : ℝ) (hr : 0 < r) :
    MeasurePreserving (cut (n := n) r) (arrivals (Leaf (n+1)) r)
      ((arrivals (Leaf n) (2*r)).prod (arrivals (Leaf n) 1)) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure (by positivity : (0:ℝ) < 2*r)
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have h1 := reindex (expMeasure r) (joined (n := n)) joined_inj
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Leaf n ⊕ Leaf n => ℝ) (fun _ => expMeasure r)
  have h3 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Leaf n)
    (fun _ => expMeasure r) (fun _ => expMeasure r)).symm
  have hp : MeasurePreserving (fun p : ℝ × ℝ => (min p.1 p.2, r * |p.1 - p.2|))
      ((expMeasure r).prod (expMeasure r)) ((expMeasure (2*r)).prod (expMeasure 1)) :=
    ⟨by fun_prop, pair_law r hr⟩
  have h4 := measurePreserving_pi (α := fun _ : Leaf n => ℝ × ℝ) (β := fun _ => ℝ × ℝ)
    (fun _ => (expMeasure r).prod (expMeasure r)) (fun _ => (expMeasure (2*r)).prod (expMeasure 1))
    (f := fun _ => fun p => (min p.1 p.2, r * |p.1 - p.2|)) (fun _ => hp)
  have h5 := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Leaf n)
    (fun _ => expMeasure (2*r)) (fun _ => expMeasure 1)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

theorem reassoc {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (a : Measure A) (b : Measure B) (c : Measure C) [IsProbabilityMeasure a]
    [IsProbabilityMeasure b] [IsProbabilityMeasure c] :
    MeasurePreserving (fun p : (A × B) × C => ((p.1.1,p.2),p.1.2))
      ((a.prod b).prod c) ((a.prod c).prod b) := by
  have sw : MeasurePreserving Prod.swap (b.prod c) (c.prod b) := Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc a c b).symm.comp
    (((MeasurePreserving.id a).prod sw).comp (measurePreserving_prodAssoc a b c))

def merge (n : ℕ) (p : (V n → ℝ) × (Leaf n → ℝ)) : V (n+1) → ℝ :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (vsplit n)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : V n ⊕ Leaf n => ℝ)).symm p)

theorem merge_preserving (n : ℕ) :
    MeasurePreserving (merge n) ((arrivals (V n) 1).prod (arrivals (Leaf n) 1)) (arrivals (V (n+1)) 1) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  exact (measurePreserving_piCongrLeft (α := fun _ => ℝ) (fun _ => expMeasure 1) (vsplit n)).comp
    (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : V n ⊕ Leaf n => ℝ) (fun _ => expMeasure 1))

def coord {n : ℕ} (i : Leaf n) (x : Leaf n → ℝ) := x i

def outputs {n : ℕ} (r : ℝ) (x : Leaf n → ℝ) : (V n → ℝ) × ℝ :=
  (fun v => r * 2 ^ (n - v.1.val - 1) *
    |minE coord (v.2.toList ++ [false]) x - minE coord (v.2.toList ++ [true]) x|,
    minE coord [] x)

theorem output_high {n : ℕ} (r : ℝ) (x : Leaf (n+1) → ℝ) (v : V n) :
    (outputs r x).1 (high v) = (outputs (2*r) (cut r x).1).1 v := by
  change r * 2 ^ (n+1 - v.1.val - 1) *
      |minE (coord (n:=n+1)) (v.2.toList ++ [false]) x -
        minE (coord (n:=n+1)) (v.2.toList ++ [true]) x| = _
  have len (b : Bool) : (v.2.toList ++ [b]).length ≤ n := by
    simp only [List.length_append, List.Vector.toList_length, List.length_singleton]
    exact v.1.isLt
  rw [minE_contract _ _ (len false), minE_contract _ _ (len true)]
  have p : r * (2 : ℝ) ^ (n+1 - v.1.val - 1) = 2*r * 2 ^ (n - v.1.val - 1) := by
    have hv := v.1.isLt
    rw [show n+1 - v.1.val - 1 = n-v.1.val-1+1 by omega, pow_succ]
    ring
  rw [p]
  rfl

theorem output_low {n : ℕ} (r : ℝ) (x : Leaf (n+1) → ℝ) (i : Leaf n) :
    (outputs r x).1 (low i) = (cut r x).2 i := by
  change r * 2 ^ (n+1 - n - 1) *
      |minE (coord (n:=n+1)) (child i false).toList x -
        minE (coord (n:=n+1)) (child i true).toList x| = _
  rw [minE_self, minE_self, show n+1 - n - 1 = 0 by omega, pow_zero, mul_one]
  rfl

theorem outputs_step (n : ℕ) (r : ℝ) :
    outputs (n:=n+1) r =
      Prod.map (merge n) id ∘
        (fun p : ((V n → ℝ) × ℝ) × (Leaf n → ℝ) => ((p.1.1,p.2),p.1.2)) ∘
          Prod.map (outputs (n:=n) (2*r)) id ∘ cut r := by
  funext x
  apply Prod.ext
  · change (outputs r x).1 = merge n ((outputs (2*r) (cut r x).1).1, (cut r x).2)
    funext v
    obtain ⟨u,rfl⟩ := (vsplit n).surjective v
    unfold merge
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    cases u with
    | inl u => rw [vsplit_inl]; exact output_high r x u
    | inr i => rw [vsplit_inr]; exact output_low r x i
  · change minE (coord (n:=n+1)) [] x = minE coord [] (cut r x).1
    rw [minE_contract _ [] (by simp)]
    rfl

theorem tree_preserving (n : ℕ) (r : ℝ) (hr : 0 < r) :
    MeasurePreserving (outputs (n:=n) r) (arrivals (Leaf n) r)
      ((arrivals (V n) 1).prod (expMeasure (r * 2^n))) := by
  induction n generalizing r with
  | zero =>
    have := isProbabilityMeasure_expMeasure hr
    have : IsEmpty (V 0) := ⟨fun x => Fin.elim0 x.1⟩
    let e : V 0 → ℝ := isEmptyElim
    let i : Leaf 0 := List.Vector.nil
    have he : outputs (n:=0) r = Prod.mk e ∘ (Function.eval i : (Leaf 0 → ℝ) → ℝ) := by
      funext x
      apply Prod.ext
      · funext v; exact isEmptyElim v
      · change minE (coord (n:=0)) i.toList x = x i
        rw [minE_self]
        rfl
    have h0 : MeasurePreserving (Prod.mk e) (expMeasure r) ((Measure.dirac e).prod (expMeasure r)) :=
      ⟨by fun_prop, (Measure.dirac_prod e).symm⟩
    rw [he, pow_zero, mul_one, show arrivals (V 0) 1 = Measure.dirac e from Measure.pi_of_empty _ e]
    exact h0.comp (measurePreserving_eval (fun _ : Leaf 0 => expMeasure r) i)
  | succ n ih =>
    have ht : 0 < 2*r := by positivity
    have := isProbabilityMeasure_expMeasure ht
    have := isProbabilityMeasure_expMeasure zero_lt_one
    have := isProbabilityMeasure_expMeasure (by positivity : 0 < 2*r * (2:ℝ)^n)
    have h1 := cut_preserving n r hr
    have h2 := (ih (2*r) ht).prod (MeasurePreserving.id (arrivals (Leaf n) 1))
    have h3 := reassoc (arrivals (V n) 1) (expMeasure (2*r * 2^n)) (arrivals (Leaf n) 1)
    have h4 := (merge_preserving n).prod (MeasurePreserving.id (expMeasure (2*r * 2^n)))
    rw [outputs_step, show r * (2:ℝ)^(n+1) = 2*r * 2^n by rw [pow_succ]; ring]
    exact h4.comp (h3.comp (h2.comp h1))

end
end PathGaps

open PathGaps
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (ρ : ℝ) (hρ : 0 < ρ) (E : Leaf ℓ → Ω → ℝ)
    (hind : iIndepFun E P) (hlaw : ∀ y, P.map (E y) = expMeasure ρ) :
    let Emin : List Bool → Ω → ℝ := fun v ω => ⨅ y : {y : Leaf ℓ // v <+: y.toList}, E y.1 ω
    let Γ : (Σ k : Fin ℓ, Leaf k) → Ω → ℝ := fun v ω =>
      ρ * 2 ^ (ℓ - v.1.val - 1) *
        |Emin (v.2.toList ++ [false]) ω - Emin (v.2.toList ++ [true]) ω|
    iIndepFun Γ P ∧ (∀ v, P.map (Γ v) = expMeasure 1) ∧
      IndepFun (fun ω v => Γ v ω) (Emin []) P := by
  intro Emin Γ
  have := isProbabilityMeasure_expMeasure hρ
  have := isProbabilityMeasure_expMeasure zero_lt_one
  have := isProbabilityMeasure_expMeasure (by positivity : 0 < ρ * (2:ℝ)^ℓ)
  have he : ∀ y, HasLaw (E y) (expMeasure ρ) P := by
    intro y
    exact ⟨AEMeasurable.of_map_ne_zero (by rw [hlaw y]; exact NeZero.ne _), hlaw y⟩
  have hvec : HasLaw (fun ω y => E y ω) (arrivals (Leaf ℓ) ρ) P := hind.hasLaw_pi he
  have hall : HasLaw (fun ω => ((fun v => Γ v ω), Emin [] ω))
      ((arrivals (V ℓ) 1).prod (expMeasure (ρ * 2^ℓ))) P :=
    (tree_preserving ℓ ρ hρ).hasLaw.comp hvec
  have hg : HasLaw (fun ω v => Γ v ω) (arrivals (V ℓ) 1) P :=
    measurePreserving_fst.hasLaw.comp hall
  have hm : HasLaw (Emin []) (expMeasure (ρ * 2^ℓ)) P :=
    measurePreserving_snd.hasLaw.comp hall
  have hc : ∀ v, HasLaw (Γ v) (expMeasure 1) P := fun v =>
    (measurePreserving_eval (fun _ : V ℓ => expMeasure 1) v).hasLaw.comp hg
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hc).mpr hg, fun v => (hc v).map_eq,
    (indepFun_iff_hasLaw_prodMk_prod hg hm).mpr hall⟩
