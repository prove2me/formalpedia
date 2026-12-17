-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P16.proposition3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T07:10:57.446774+00:00
-- url     : https://prove2.me/submissions/5aed1bae-69eb-4ee4-a257-b27deb8844fe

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

theorem solution (n : ℕ) (hn : 0 < n) :
    letI : TopologicalSpace (SchwartzOperator n) := schwartzOperatorTopology n
    IsTopologicalAddGroup (SchwartzOperator n) ∧
      ContinuousSMul ℂ (SchwartzOperator n) ∧
      LocallyConvexSpace ℝ (SchwartzOperator n) ∧
      TopologicalSpace.IsCompletelyMetrizableSpace (SchwartzOperator n) := by
  clear hn
  let : TopologicalSpace (SchwartzOperator n) := schwartzOperatorTopology n
  have hi : IsInducing (emb n) := inducing n
  have hc : IsClosedEmbedding (emb n) :=
    ⟨⟨hi, fun S T h => Subtype.ext (congrArg Prod.fst h)⟩, graph_closed⟩
  refine ⟨group_of_embedding (emb n) hi, ?_, ?_, hc.IsCompletelyMetrizableSpace⟩
  · exact hi.continuousSMul (continuous_id : Continuous (id : ℂ → ℂ))
      (fun {c S} => map_smul (emb n) c S)
  · exact IsInducing.locallyConvexSpace (f := (emb n).restrictScalars ℝ) hi

end
