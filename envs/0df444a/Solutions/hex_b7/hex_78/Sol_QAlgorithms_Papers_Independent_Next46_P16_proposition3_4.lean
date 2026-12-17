-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P16.proposition3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T09:43:57.833689+00:00
-- url     : https://prove2.me/submissions/81c90d5e-6d0d-4bc8-92ae-e488d1963624

import Theorems.hex_6f.hex_03.Thm_QAlgorithms_Papers_Independent_Next46_P16_lemma3_2
import Theorems.hex_48.hex_52.Thm_QAlgorithms_Papers_Independent_Next46_P16_theorem3_12
import Theorems.hex_e1.hex_b4.Thm_QAlgorithms_Papers_Independent_Next46_P16_proposition3_15
import Definitions.hex_3e.hex_71.Def_QAlgorithms_Papers_Independent_Next46_P16


noncomputable section

open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open scoped BigOperators ENNReal Topology
open QAlgorithms.Papers.Independent.Next46.P16
namespace SchwartzFrechet

variable {n : ℕ}

lemma test_zero (f : Schwartz n) : testAction 0 0 f = f := by
  have h (A : Fin n → Schwartz n →L[ℂ] Schwartz n) (g : Schwartz n) :
      multiAction A 0 g = g := by
    unfold multiAction
    induction List.finRange n with
    | nil => rfl
    | cons i l ih => simp
  rw [testAction, h, h]

abbrev inc (n : ℕ) : Schwartz n →L[ℂ] CanonicalHilbert n :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

lemma scaled_form (T : CanonicalOperator n) (x : CanonicalHilbert n) (M : ℝ)
    (h : ∀ g : Schwartz n, ‖inc n g‖ ≤ 1 → ‖inner ℂ x (T (inc n g))‖ ≤ M)
    (v : CanonicalHilbert n) : ‖inner ℂ x (T v)‖ ≤ M * ‖v‖ := by
  have dense : DenseRange (inc n) := SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine dense.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro g
  by_cases hg : inc n g = 0
  · simp [hg]
  have hn := norm_pos_iff.mpr hg
  have ha := h ((‖inc n g‖ : ℂ)⁻¹ • g) (by
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact le_of_eq (inv_mul_cancel₀ hn.ne'))
  rw [map_smul, map_smul, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_eq_div] at ha
  exact (div_le_iff₀ hn).mp ha

open Topology

abbrev Idx (n : ℕ) := MultiIndex n × MultiIndex n × MultiIndex n × MultiIndex n
structure Pair (n : ℕ) where
  f : Schwartz n
  g : Schwartz n
  hf : ‖inc n f‖ ≤ 1
  hg : ‖inc n g‖ ≤ 1

instance : TopologicalSpace (Pair n) := ⊥
instance : DiscreteTopology (Pair n) := ⟨rfl⟩
def zeroPair (n : ℕ) : Pair n := ⟨0,0,by rw [map_zero, norm_zero]; exact zero_le_one,by rw [map_zero, norm_zero]; exact zero_le_one⟩
abbrev Table (n : ℕ) := BoundedContinuousFunction (Pair n) ℂ
abbrev Ambient (n : ℕ) := CanonicalOperator n × (Idx n → Table n)

def valAt (T : CanonicalOperator n) (i : Idx n) (p : Pair n) : ℂ :=
  inner ℂ (inc n (testAction i.1 i.2.2.1 p.f))
    (T (inc n (testAction i.2.1 i.2.2.2 p.g)))

def bound (T : CanonicalOperator n) (i : Idx n) :=
  operatorFormBound T i.1 i.2.1 i.2.2.1 i.2.2.2

lemma le_bound (S : SchwartzOperator n) (i : Idx n) (p : Pair n) :
    ‖valAt S.val i p‖ ≤ bound S.val i :=
  le_csSup (S.property i.1 i.2.1 i.2.2.1 i.2.2.2) ⟨p.f,p.g,p.hf,p.hg,rfl⟩

def table (i : Idx n) : SchwartzOperator n →ₗ[ℂ] Table n where
  toFun S := BoundedContinuousFunction.ofNormedAddCommGroup
    (valAt S.val i) continuous_of_discreteTopology (bound S.val i) (le_bound S i)
  map_add' S T := by
    ext p
    change valAt (S.val + T.val) i p = valAt S.val i p + valAt T.val i p
    simp [valAt, inner_add_right]
  map_smul' c S := by
    ext p
    change valAt (c • S.val) i p = c • valAt S.val i p
    simp [valAt, inner_smul_right]

lemma bound_eq (S : SchwartzOperator n) (i : Idx n) : bound S.val i = ‖table i S‖ := by
  have h := le_bound S i (zeroPair n)
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, (zeroPair n).f,(zeroPair n).g,(zeroPair n).hf,(zeroPair n).hg,rfl⟩
    · rintro _ ⟨f,g,hf,hg,rfl⟩
      exact (table i S).norm_coe_le_norm ⟨f,g,hf,hg⟩
  · exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans h)).mpr (le_bound S i)

lemma op_le (S : SchwartzOperator n) : ‖S.val‖ ≤ ‖table 0 S‖ := by
  apply S.val.opNorm_le_bound (norm_nonneg _)
  intro v
  have hh := scaled_form (ContinuousLinearMap.id ℂ (CanonicalHilbert n))
    (S.val v) (‖table 0 S‖ * ‖v‖) (by
      intro f hf
      rw [ContinuousLinearMap.id_apply, norm_inner_symm]
      refine scaled_form S.val (inc n f) _ ?_ v
      intro g hg
      have h := (table (0 : Idx n) S).norm_coe_le_norm ⟨f,g,hf,hg⟩
      change ‖inner ℂ (inc n (testAction 0 0 f)) (S.val (inc n (testAction 0 0 g)))‖ ≤ _ at h
      rwa [test_zero, test_zero] at h) (S.val v)
  rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), sq] at hh
  by_cases hv : S.val v = 0
  · rw [hv, norm_zero]; positivity
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hv)

def emb (n : ℕ) : SchwartzOperator n →ₗ[ℂ] Ambient n :=
  (schwartzSubmodule n).subtype.prod (LinearMap.pi table)



theorem graph_closed : IsClosed (Set.range (emb n)) := by
  have he : Set.range (emb n) =
      ⋂ (i : Idx n) (p : Pair n), {z : Ambient n | z.2 i p = valAt z.1 i p} := by
    ext z
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, rfl⟩ i p
      rfl
    intro hz
    have hS : IsSchwartzOperator z.1 := by
      intro a ar b br
      let i : Idx n := (a,ar,b,br)
      refine ⟨‖z.2 i‖, ?_⟩
      rintro _ ⟨f,g,hf,hg,rfl⟩
      have h := (z.2 i).norm_coe_le_norm ⟨f,g,hf,hg⟩
      rw [hz] at h
      exact h
    refine ⟨⟨z.1,hS⟩, Prod.ext rfl ?_⟩
    funext i
    exact BoundedContinuousFunction.ext (fun p => (hz i p).symm)
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro p
  apply isClosed_eq
  · exact (continuous_eval_const p).comp ((continuous_apply i).comp continuous_snd)
  · unfold valAt
    fun_prop


lemma dist_table (S T : SchwartzOperator n) (i : Idx n) :
    dist (table i T) (table i S) = bound (T.val - S.val) i := by
  rw [dist_eq_norm, ← map_sub, ← bound_eq]
  rfl

theorem inducing (n : ℕ) :
    letI : TopologicalSpace (SchwartzOperator n) := schwartzOperatorTopology n
    IsInducing (emb n) := by
  let : TopologicalSpace (SchwartzOperator n) := schwartzOperatorTopology n
  have basic (S : SchwartzOperator n) (i : Idx n) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ T in 𝓝 S, dist (table i T) (table i S) < ε := by
    have ho : IsOpen {T : SchwartzOperator n | dist (table i T) (table i S) < ε} := by
      apply TopologicalSpace.GenerateOpen.basic
      refine ⟨S,i.1,i.2.1,i.2.2.1,i.2.2.2,ε,hε,?_⟩
      ext T
      simp only [Set.mem_ofPred_eq, dist_table, bound]
    exact ho.mem_nhds (show dist (table i S) (table i S) < ε by simpa)
  constructor
  apply le_antisymm
  · apply continuous_iff_le_induced.mp
    apply Continuous.prodMk
    · refine continuous_iff_continuousAt.mpr fun S => Metric.tendsto_nhds.mpr ?_
      intro ε hε
      filter_upwards [basic S 0 ε hε] with T h
      change dist T.val S.val < ε
      rw [dist_eq_norm]
      rw [dist_eq_norm, ← map_sub] at h
      exact lt_of_le_of_lt (op_le (T-S)) h
    · apply continuous_pi
      intro i
      exact continuous_iff_continuousAt.mpr fun S => Metric.tendsto_nhds.mpr (basic S i)
  · apply le_generateFrom
    rintro _ ⟨S,a,ar,b,br,ε,hε,rfl⟩
    let i : Idx n := (a,ar,b,br)
    apply isOpen_induced_iff.mpr
    refine ⟨{z : Ambient n | dist (z.2 i) (table i S) < ε},
      isOpen_lt (by fun_prop) continuous_const, ?_⟩
    ext T
    change dist (table i T) (table i S) < ε ↔ _
    rw [dist_table]
    rfl

theorem group_of_embedding {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℂ E] [Module ℂ F]
    [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalAddGroup F]
    (f : E →ₗ[ℂ] F) (h : IsInducing f) : IsTopologicalAddGroup E where
  continuous_add := by
    apply h.continuous_iff.mpr
    simp only [Function.comp_def, map_add]
    exact (h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd)
  continuous_neg := by
    apply h.continuous_iff.mpr
    simp only [Function.comp_def, map_neg]
    exact h.continuous.neg

end SchwartzFrechet
open SchwartzFrechet Topology

end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass)
open scoped ENNReal ComplexConjugate
namespace NuclearSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma polar (T A : H →L[ℂ] H) (h : ∀ x, ‖T x‖ = ‖A x‖) :
    ∃ C : H →L[ℂ] H, ∀ x, C (A x) = T x := by
  let K := (LinearMap.range A.toLinearMap).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e := A.toLinearMap.codRestrict K (fun x => Submodule.le_topologicalClosure _
    (LinearMap.mem_range_self _ x))
  have hd : DenseRange e := by
    change DenseRange (Set.inclusion (show Set.range A ⊆ closure (Set.range A) from subset_closure) ∘ Set.rangeFactorization A)
    exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
      Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  let D := T.toLinearMap.extendOfNorm e
  refine ⟨D.comp K.orthogonalProjectionOnto,fun x => ?_⟩
  change D (K.orthogonalProjectionOnto (e x : H)) = T x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact LinearMap.extendOfNorm_eq (f:=T.toLinearMap) hd
    ⟨1,fun y => by rw [one_mul]; exact (h y).le⟩ x

end NuclearSchwartz
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate
namespace PolyAdj
variable {n : ℕ}
abbrev J (n : ℕ) : Schwartz n →L[ℂ] CanonicalHilbert n := SchwartzMap.toLpCLM ℂ ℂ 2 volume

lemma pos_symm (i : Fin n) (f g : Schwartz n) :
    inner ℂ (J n (position i f)) (J n g) = inner ℂ (J n f) (J n (position i g)) := by
  by_cases h : Function.HasTemperateGrowth (fun y : Configuration n => (y i : ℂ))
  · simp only [J, SchwartzMap.toLpCLM_apply, SchwartzMap.inner_toL2_toL2_eq]
    apply integral_congr_ae
    filter_upwards with x
    simp [position, SchwartzMap.smulLeftCLM_apply_apply h]; ring
  · simp [position, SchwartzMap.smulLeftCLM, h]

lemma mom_symm (i : Fin n) (f g : Schwartz n) :
    inner ℂ (J n (momentum i f)) (J n g) = inner ℂ (J n f) (J n (momentum i g)) := by
  let v : Configuration n := Pi.single i 1
  have hm (u : Schwartz n) : momentum i u = (-Complex.I) • (∂_{v} u) := by rfl
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).comp
    Complex.conjCLE.toContinuousLinearMap
  have hh := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f g L v
  have he (z w : ℂ) : L z w = inner ℂ z w := by
    change conj z * w = _
    rw [RCLike.inner_apply, mul_comm]
  simp only [he] at hh
  rw [hm, hm, map_smul, map_smul, inner_smul_left, inner_smul_right]
  simp only [J, SchwartzMap.toLpCLM_apply, SchwartzMap.inner_toL2_toL2_eq, hh]
  simp

end PolyAdj
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open PolyAdj
open scoped ComplexConjugate
namespace PForm
variable {n : ℕ}
abbrev W (n : ℕ) := List (Fin n ⊕ Fin n)
lemma append (s t : W n) (f : Schwartz n) :
    wordAction (s++t) f = wordAction s (wordAction t f) := by
  induction s with
  | nil => rfl
  | cons a l ih => cases a <;> simp [wordAction,ih]

lemma dual (s : W n) (f g : Schwartz n) :
    inner ℂ (J n (wordAction s.reverse f)) (J n g) =
    inner ℂ (J n f) (J n (wordAction s g)) := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    rw [List.reverse_cons,append,ih]
    cases a with
    | inl i => exact pos_symm i _ _
    | inr i => exact mom_symm i _ _

lemma adj (p : CanonicalPolynomial n) (f g : Schwartz n) :
    inner ℂ (J n (canonicalAction (canonicalAdjoint p) f)) (J n g) =
    inner ℂ (J n f) (J n (canonicalAction p g)) := by
  induction p with
  | nil => simp [canonicalAdjoint,canonicalAction]
  | cons t l ih =>
    change inner ℂ (J n ((star t.1 • wordAction t.2.reverse + canonicalAction
      (canonicalAdjoint l)) f)) (J n g) = inner ℂ (J n f) (J n ((t.1 • wordAction t.2 +
      canonicalAction l) g))
    simp only [add_apply, smul_apply, map_add,map_smul,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,dual,ih]
    simp

lemma exists_multi (A : Fin n → Schwartz n →L[ℂ] Schwartz n)
    (h : ∀ i, ∃ s : W n, ∀ f, wordAction s f = A i f) (a : MultiIndex n) :
    ∃ s : W n, ∀ f, wordAction s f = multiAction A a f := by
  have pow (i : Fin n) (k : ℕ) : ∃ t : W n, ∀ f, wordAction t f =
      (A i : Schwartz n → Schwartz n)^[k] f := by
    induction k with
    | zero => exact ⟨[],fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := h i
      obtain ⟨t,ht⟩ := ih
      exact ⟨s++t,fun f => by rw [append,hs,ht,Function.iterate_succ_apply']⟩
  unfold multiAction
  induction List.finRange n with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨s,hs⟩ := pow i (a i)
    obtain ⟨t,ht⟩ := ih
    exact ⟨s++t,fun f => by rw [append,hs,ht,List.foldr_cons]⟩

lemma as_poly (a b : MultiIndex n) :
    ∃ p : CanonicalPolynomial n, ∀ f, canonicalAction p f = testAction a b f := by
  obtain ⟨s,hs⟩ := exists_multi momentum (fun i => ⟨[.inr i], fun f => rfl⟩) b
  obtain ⟨t,ht⟩ := exists_multi position (fun i => ⟨[.inl i], fun f => rfl⟩) a
  exact ⟨[(1,s++t)],fun f => by simp [canonicalAction,append,hs,ht,testAction]⟩
end PForm
end


noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open QAlgorithms.Papers.Independent.Dependency50.P13 (IsTraceClass)
open NuclearSchwartz
attribute [local instance] canonicalComplexCalculus canonicalRealCalculus canonicalRealNonUnitalCalculus


namespace PForm
open PolyAdj
variable {n : ℕ}
lemma factor (n : ℕ) (hn : 0 < n) (T : CanonicalOperator n)
    (hT : IsSchwartzOperator T) :
    ∃ U V : CanonicalHilbert n →L[ℂ] Schwartz n,
      ∀ x, J n (U (((J n).comp V).adjoint x)) = T x := by
  let P := T.adjoint.comp T
  have hp : P.IsPositive := T.isPositive_adjoint_comp_self
  have char := (theorem3_12 n hn).1
  have ht := ((char T).mp hT).2
  have hP : IsSchwartzOperator P := by
    apply (char P).mpr
    rw [hp.isSelfAdjoint.adjoint_eq]
    exact ⟨fun x => ht (T x),fun x => ht (T x)⟩
  let A := CFC.sqrt P
  have ha : A.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive A).mp (CFC.sqrt_nonneg P)
  have hA : IsSchwartzOperator A := proposition3_15 n hn P hP hp
  let R := CFC.sqrt A
  have hr : R.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive R).mp (CFC.sqrt_nonneg A)
  have hR : IsSchwartzOperator R := proposition3_15 n hn A hA ha
  have hsq : A * A = P := CFC.sqrt_mul_sqrt_self P ((ContinuousLinearMap.nonneg_iff_isPositive P).mpr hp)
  have hsq' : R * R = A := CFC.sqrt_mul_sqrt_self A ((ContinuousLinearMap.nonneg_iff_isPositive A).mpr ha)
  have normEq (x : CanonicalHilbert n) : ‖T x‖ = ‖A x‖ := by
    have e : inner ℂ (T x) (T x) = inner ℂ (A x) (A x) := by
      rw [← ContinuousLinearMap.adjoint_inner_left T, ← ContinuousLinearMap.adjoint_inner_left A,
        ha.isSelfAdjoint.adjoint_eq]
      change inner ℂ (P x) x = inner ℂ ((A * A) x) x
      rw [hsq]
    have h := congrArg norm e
    simp [inner_self_eq_norm_sq_to_K] at h
    nlinarith [norm_nonneg (T x),norm_nonneg (A x)]
  obtain ⟨C,hC⟩ := polar T A normEq
  let X := C.comp R
  have ex (x : CanonicalHilbert n) : X (R x) = T x := by
    change C ((R * R) x) = T x
    rw [hsq',hC]
  have e : X.comp X.adjoint = T.comp C.adjoint := by
    rw [show X.adjoint = R.comp C.adjoint from
      (ContinuousLinearMap.adjoint_comp C R).trans (by rw [hr.isSelfAdjoint.adjoint_eq])]
    ext x : 1
    exact ex (C.adjoint x)
  have hXX : IsSchwartzOperator (X.comp X.adjoint) := by
    apply (char _).mpr
    rw [ContinuousLinearMap.adjoint_comp X X.adjoint, ContinuousLinearMap.adjoint_adjoint,e]
    exact ⟨fun x => ((char T).mp hT).1 _,fun x => ((char T).mp hT).1 _⟩
  have side (a b : MultiIndex n) : BddAbove (operatorFormValues X a 0 b 0) := by
    obtain ⟨M,hM⟩ := hXX a a b b
    refine ⟨Real.sqrt M,?_⟩
    rintro _ ⟨f,g,hf,hg,rfl⟩
    let y := schwartzToHilbert (testAction a b f)
    have hb : ‖X.adjoint y‖ ≤ Real.sqrt M := by
      apply Real.le_sqrt_of_sq_le
      have h : ‖inner ℂ y (X (X.adjoint y))‖ ≤ M := hM ⟨f,f,hf,hf,rfl⟩
      rw [← ContinuousLinearMap.adjoint_inner_left X,inner_self_eq_norm_sq_to_K,
        norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
      exact h
    have z : testAction (0:MultiIndex n) 0 g = g := by
      have hz (D : Fin n → Schwartz n →L[ℂ] Schwartz n) (f : Schwartz n) : multiAction D 0 f = f := by
        unfold multiAction
        induction List.finRange n with
        | nil => rfl
        | cons i l ih => simp
      rw [testAction,hz,hz]
    rw [z,← ContinuousLinearMap.adjoint_inner_left X]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hg).trans hb)
  obtain ⟨U,hu⟩ := lemma3_2 n hn X side
  obtain ⟨V,hv⟩ := lemma3_2 n hn R (fun a b => hR a 0 b 0)
  have eq : (J n).comp V = R := by ext x : 1; exact hv x
  refine ⟨U,V,fun x => ?_⟩
  rw [eq,hr.isSelfAdjoint.adjoint_eq]
  exact (hu _).trans (ex x)
end PForm
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open SchwartzFrechet PolyAdj
namespace PForm
variable {n : ℕ}

def Strong (T : CanonicalOperator n) (p q : CanonicalPolynomial n) (B : CanonicalOperator n) :=
  ∀ f : Schwartz n, ∃ g : Schwartz n,
    J n g = T (J n (canonicalAction q f)) ∧ B (J n f) = J n (canonicalAction p g)
def Weak (T : CanonicalOperator n) (p q : CanonicalPolynomial n) (B : CanonicalOperator n) :=
  ∀ f g : Schwartz n, inner ℂ (J n f) (B (J n g)) =
    inner ℂ (J n (canonicalAction (canonicalAdjoint p) f)) (T (J n (canonicalAction q g)))

lemma create (hn : 0 < n) (T : SchwartzOperator n) (p q : CanonicalPolynomial n) :
    ∃ B, Strong T.val p q B := by
  obtain ⟨U,V,h⟩ := factor n hn T.val T.property
  let D := (J n).comp ((canonicalAction (canonicalAdjoint q)).comp V)
  have he (f : Schwartz n) : D.adjoint (J n f) =
      ((J n).comp V).adjoint (J n (canonicalAction q f)) := by
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    exact adj q (V x) f
  refine ⟨(J n).comp ((canonicalAction p).comp (U.comp D.adjoint)),fun f =>
    ⟨U (D.adjoint (J n f)),?_,rfl⟩⟩
  rw [he,h]

lemma weak {T B : CanonicalOperator n} {p q : CanonicalPolynomial n} (h : Strong T p q B) :
    Weak T p q B := by
  intro f g
  obtain ⟨w,hw,hB⟩ := h g
  rw [← hw,hB,adj]

lemma uniq {T B A : CanonicalOperator n} {p q : CanonicalPolynomial n}
    (h : Weak T p q B) (k : Weak T p q A) : B = A := by
  have dense : DenseRange (J n) := SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ENNReal) ≠ ⊤)
  ext x : 1
  refine dense.induction_on x (isClosed_eq B.continuous A.continuous) ?_
  intro g
  apply ext_inner_left ℂ
  intro y
  refine dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  exact (h f g).trans (k f g).symm

lemma norm_bound (B : CanonicalOperator n) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ f g, ‖J n f‖ ≤ 1 → ‖J n g‖ ≤ 1 → ‖inner ℂ (J n f) (B (J n g))‖ ≤ M) :
    ‖B‖ ≤ M := by
  apply B.opNorm_le_bound hM
  intro v
  have hh := scaled_form (ContinuousLinearMap.id ℂ (CanonicalHilbert n))
    (B v) (M * ‖v‖) (by
      intro f hf
      rw [ContinuousLinearMap.id_apply,norm_inner_symm]
      exact scaled_form B (J n f) M (fun g hg => hb f g hf hg) v) (B v)
  rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at hh
  by_cases hv : B v = 0
  · rw [hv,norm_zero]; positivity
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hv)

lemma exact_norm {T B : CanonicalOperator n} {p q : CanonicalPolynomial n}
    (h : Weak T p q B) : BddAbove (polynomialFormValues T p q) ∧
    sSup (polynomialFormValues T p q) = ‖B‖ := by
  have up : ‖B‖ ∈ upperBounds (polynomialFormValues T p q) := by
    rintro _ ⟨f,g,hf,hg,rfl⟩
    change ‖inner ℂ (J n (canonicalAction (canonicalAdjoint p) f)) (T (J n (canonicalAction q g)))‖ ≤ _
    rw [← h]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf).trans
      ((B.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hg)))
  have hz : ‖J n 0‖ ≤ 1 := by rw [map_zero,norm_zero]; exact zero_le_one
  have z : 0 ∈ polynomialFormValues T p q := ⟨0,0,hz,hz,by simp [show schwartzToHilbert (0 : Schwartz n) = 0 from map_zero (J n)]⟩
  refine ⟨⟨_,up⟩,le_antisymm (csSup_le ⟨_,z⟩ up) (norm_bound B _
    (le_csSup ⟨_,up⟩ z) ?_)⟩
  intro f g hf hg
  rw [h]
  exact le_csSup ⟨_,up⟩ ⟨f,g,hf,hg,rfl⟩

def extMap (hn : 0 < n) (p q : CanonicalPolynomial n) :
    SchwartzOperator n →ₗ[ℂ] CanonicalOperator n where
  toFun T := (create hn T p q).choose
  map_add' S T := by
    apply uniq (weak (create hn (S+T) p q).choose_spec)
    intro f g
    change _ = inner ℂ _ ((S.val + T.val) _)
    rw [add_apply,inner_add_right,weak (create hn S p q).choose_spec,
      weak (create hn T p q).choose_spec,add_apply,inner_add_right]
  map_smul' c T := by
    apply uniq (weak (create hn (c • T) p q).choose_spec)
    intro f g
    change _ = inner ℂ _ ((c • T.val) _)
    rw [RingHom.id_apply,smul_apply,inner_smul_right,weak (create hn T p q).choose_spec,
      smul_apply,inner_smul_right]

end PForm
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open SchwartzFrechet PolyAdj Topology
namespace PForm
variable {n : ℕ}

private lemma baire {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] : BaireSpace Z := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Z
  infer_instance

lemma topo (hn : 0 < n) : schwartzOperatorTopology n = polynomialTopology n := by
  apply le_antisymm
  · let : TopologicalSpace (SchwartzOperator n) := schwartzOperatorTopology n
    have hi : IsInducing (emb n) := inducing n
    have hc : IsClosedEmbedding (emb n) :=
      ⟨⟨hi, fun S T h => Subtype.ext (congrArg Prod.fst h)⟩, graph_closed⟩
    let : IsTopologicalAddGroup (SchwartzOperator n) := group_of_embedding _ hi
    let : ContinuousSMul ℂ (SchwartzOperator n) :=
      hi.continuousSMul (continuous_id : Continuous (id : ℂ → ℂ))
        (fun {c S} => map_smul (emb n) c S)
    let := hc.IsCompletelyMetrizableSpace
    let : BaireSpace (SchwartzOperator n) := baire
    have hval : Continuous (fun S : SchwartzOperator n => S.val) :=
      continuous_fst.comp hi.continuous
    apply le_generateFrom
    rintro _ ⟨S,p,q,ε,hε,rfl⟩
    let L := extMap hn p q
    have hw (T : SchwartzOperator n) : Weak T.val p q (L T) :=
      weak (create hn T p q).choose_spec
    have hcon : Continuous (fun T => ‖L T‖) := by
      apply Seminorm.continuous_of_lowerSemicontinuous ((normSeminorm ℂ _).comp L)
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro M
      change IsClosed {T : SchwartzOperator n | ‖L T‖ ≤ M}
      by_cases hM : 0 ≤ M
      · let F (r : Pair n) (A : CanonicalOperator n) :=
          ‖inner ℂ (J n (canonicalAction (canonicalAdjoint p) r.f))
            (A (J n (canonicalAction q r.g)))‖
        have eq : {T : SchwartzOperator n | ‖L T‖ ≤ M} =
            ⋂ r : Pair n, {T : SchwartzOperator n | F r T.val ≤ M} := by
          ext T
          simp only [Set.mem_iInter, Set.mem_ofPred_eq]
          constructor
          · intro h r
            have b := (exact_norm (hw T)).1
            refine le_trans (le_csSup b ?_) (((exact_norm (hw T)).2).le.trans h)
            exact ⟨r.f,r.g,r.hf,r.hg,rfl⟩
          · intro h
            apply norm_bound _ M hM
            intro f g hf hg
            rw [hw]
            exact h ⟨f,g,hf,hg⟩
        rw [eq]
        refine isClosed_iInter fun r => isClosed_le ?_ continuous_const
        have hF : Continuous (F r) := by unfold F; fun_prop
        exact hF.comp hval
      · rw [show {T : SchwartzOperator n | ‖L T‖ ≤ M} = ∅ from
            Set.eq_empty_of_forall_notMem fun T h => hM ((norm_nonneg _).trans h)]
        exact isClosed_empty
    have h : Continuous (fun T : SchwartzOperator n => sSup (polynomialFormValues (T.val - S.val) p q)) := by
      change Continuous (fun T : SchwartzOperator n => sSup (polynomialFormValues (T-S).val p q))
      simp_rw [fun T => (exact_norm (hw T)).2]
      exact hcon.comp (continuous_id.sub (continuous_const (y:=S)))
    exact isOpen_lt h continuous_const
  · apply le_generateFrom
    rintro _ ⟨S,a,c,b,d,ε,hε,rfl⟩
    obtain ⟨p,hp⟩ := as_poly a b
    obtain ⟨q,hq⟩ := as_poly c d
    have ha : canonicalAdjoint (canonicalAdjoint p) = p := by
      induction p with
      | nil => rfl
      | cons t l ih =>
        simp [canonicalAdjoint,List.map_map,Function.comp_def]
    apply TopologicalSpace.GenerateOpen.basic
    refine ⟨S,canonicalAdjoint p,q,ε,hε,?_⟩
    simp only [operatorFormBound,operatorFormValues,polynomialFormValues,ha,hp,hq]
end PForm
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open PForm
theorem solution (n : ℕ) (hn : 0 < n) :
    (∀ (T : SchwartzOperator n) (pL pR : CanonicalPolynomial n),
      BddAbove (polynomialFormValues T.val pL pR) ∧
      ∃! B : CanonicalOperator n,
        (∀ f : Schwartz n, ∃ g : Schwartz n,
          schwartzToHilbert g = T.val (schwartzToHilbert (canonicalAction pR f)) ∧
          B (schwartzToHilbert f) = schwartzToHilbert (canonicalAction pL g)) ∧
        sSup (polynomialFormValues T.val pL pR) = ‖B‖) ∧
    schwartzOperatorTopology n = polynomialTopology n := by
  refine ⟨?_,topo hn⟩
  intro T p q
  obtain ⟨B,hB⟩ := create hn T p q
  obtain ⟨hb,he⟩ := exact_norm (weak hB)
  exact ⟨hb,B,⟨hB,he⟩,fun A hA => uniq (weak (T:=T.val) (p:=p) (q:=q) (B:=A) hA.1) (weak hB)⟩
end
