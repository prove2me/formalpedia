-- Prove2me | solution 1 for EthierKurtz.auto_M02DirectedMartingales_8ea9d764_directed_optional_sampling
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:34:03.037844+00:00
-- url     : https://prove2.me/submissions/480d0767-5042-4857-aea8-d0cbc22b3e67

import Definitions.hex_db.hex_ba.Def_auto_M02DirectedMartingales_8ea9d764_SeparableFromAbove
import Definitions.hex_19.hex_29.Def_auto_M02DirectedMartingales_8ea9d764_directedStoppedSigma

open MeasureTheory Filter
open scoped Topology ENNReal

namespace EKCounterexample

universe u v w
set_option linter.unusedVariables false

/-- Index lattice: finite sets of reals ordered by reverse inclusion. -/
@[ext] structure Idx : Type u where
  s : Finset ℝ

noncomputable instance : Lattice Idx where
  le x y := y.s ⊆ x.s
  lt x y := y.s ⊆ x.s ∧ ¬ x.s ⊆ y.s
  le_refl x := Finset.Subset.refl _
  le_trans x y z h1 h2 := Finset.Subset.trans h2 h1
  lt_iff_le_not_ge x y := Iff.rfl
  le_antisymm x y h1 h2 := Idx.ext (Finset.Subset.antisymm h2 h1)
  sup x y := ⟨x.s ∩ y.s⟩
  inf x y := ⟨x.s ∪ y.s⟩
  le_sup_left x y := Finset.inter_subset_left
  le_sup_right x y := Finset.inter_subset_right
  sup_le x y z h1 h2 := Finset.subset_inter h1 h2
  inf_le_left x y := Finset.subset_union_left
  inf_le_right x y := Finset.subset_union_right
  le_inf x y z h1 h2 := Finset.union_subset h1 h2

theorem Idx.le_iff (x y : Idx) : x ≤ y ↔ y.s ⊆ x.s := Iff.rfl

open Classical in
noncomputable instance : MetricSpace Idx where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases h1 : x = y <;> by_cases h2 : y = z <;> by_cases h3 : x = z <;>
      simp_all <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    simp [hne] at h

instance : DiscreteTopology Idx :=
  DiscreteTopology.of_forall_le_dist one_pos (fun x y hne => by
    classical
    show (1:ℝ) ≤ (if x = y then 0 else 1)
    simp [hne])

instance : MeasurableSpace Idx := ⊤

instance : BorelSpace Idx := ⟨borel_eq_top_of_discrete.symm⟩

/-- Sample space. -/
structure Om : Type v where
  val : Bool ⊕ (ℝ × Bool)

instance : MeasurableSpace Om := ⊤

def idx (ω : Om) : Option ℝ := match ω.val with
  | Sum.inl _ => none
  | Sum.inr p => some p.1

def bit (ω : Om) : Bool := match ω.val with
  | Sum.inl b => b
  | Sum.inr p => p.2

def pair (a : ℝ) : Set Om := {ω | idx ω = some a}

def Gt (t : Finset ℝ) : Set Om := {ω | bit ω = true ∧ ∀ a ∈ t, idx ω ≠ some a}

def Fs (x : Idx) : MeasurableSpace Om :=
  MeasurableSpace.generateFrom (Set.range pair ∪ {Gt x.s})

theorem pair_meas (x : Idx) (a : ℝ) : MeasurableSet[Fs x] (pair a) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨a, rfl⟩)

theorem Gt_meas (x : Idx) : MeasurableSet[Fs x] (Gt x.s) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr rfl)

theorem Fs_mono : Monotone Fs := by
  intro x y hxy
  apply MeasurableSpace.generateFrom_le
  rintro t (⟨a, rfl⟩ | rfl)
  · exact pair_meas y a
  · have : Gt x.s = Gt y.s ∩ ⋂ a ∈ x.s, (pair a)ᶜ := by
      ext ω
      simp only [Gt, pair, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun a ha => h2 a (hxy ha)⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
    rw [this]
    exact (Gt_meas y).inter (Finset.measurableSet_biInter _ (fun a _ => (pair_meas y a).compl))

def ℱ : Filtration Idx (⊤ : MeasurableSpace Om) where
  seq := Fs
  mono' := Fs_mono
  le' _ := le_top

def τ (ω : Om) : Idx := ⟨(idx ω).toFinset⟩

noncomputable def X (x : Idx) (ω : Om) : ℝ := (Gt x.s).indicator (fun _ => (1:ℝ)) ω

def w1 : Om := ⟨Sum.inl true⟩
def w0 : Om := ⟨Sum.inl false⟩

noncomputable def μ : Measure Om := (2⁻¹ : ℝ≥0∞) • (Measure.dirac w1 + Measure.dirac w0)

instance : IsProbabilityMeasure μ := ⟨by
  simp only [μ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

theorem ae_mu {p : Om → Prop} : (∀ᵐ ω ∂μ, p ω) ↔ p w1 ∧ p w0 := by
  rw [ae_iff]
  simp only [μ, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top), mul_eq_zero, ENNReal.inv_eq_zero,
    add_eq_zero, Set.indicator_apply_eq_zero, Set.mem_setOf_eq, Pi.one_apply, one_ne_zero,
    imp_false, not_not]
  simp

theorem X_ae (x y : Idx) : X x =ᵐ[μ] X y := by
  rw [Filter.EventuallyEq, ae_mu]
  constructor <;> simp [X, Gt, idx, bit, w1, w0, Set.indicator]

theorem X_int (x : Idx) : Integrable (X x) μ :=
  (integrable_const (1:ℝ)).indicator MeasurableSpace.measurableSet_top

theorem tau_le (ω : Om) (x : Idx) : τ ω ≤ x ↔ x.s ⊆ (idx ω).toFinset := Iff.rfl

theorem stopping_set_meas (x : Idx) : MeasurableSet[Fs x] {ω | τ ω ≤ x} := by
  by_cases h0 : x.s = ∅
  · have : {ω | τ ω ≤ x} = Set.univ := by
      ext ω; simp [tau_le, h0]
    rw [this]; exact @MeasurableSet.univ Om (Fs x)
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h0
    by_cases h1 : x.s = {a}
    · have : {ω | τ ω ≤ x} = pair a := by
        ext ω
        simp only [Set.mem_setOf_eq, tau_le, h1, pair]
        cases hω : idx ω with
        | none => simp
        | some b => simp [eq_comm]
      rw [this]; exact pair_meas x a
    · have : {ω | τ ω ≤ x} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, tau_le, Set.mem_empty_iff_false, iff_false]
        intro hsub
        cases hω : idx ω with
        | none => rw [hω] at hsub; simp at hsub; exact h0 hsub
        | some b =>
          rw [hω] at hsub
          simp only [Option.toFinset_some] at hsub
          rcases Finset.subset_singleton_iff.1 hsub with h | h
          · exact h0 h
          · have hab : a = b := by rw [h] at ha; simpa using ha
            exact h1 (hab ▸ h)
      rw [this]; exact @MeasurableSet.empty Om (Fs x)

/-- Measurable sets of the stopped sigma algebra satisfy the defining property. -/
theorem stopped_level {A : Set Om.{v}}
    (hA : MeasurableSet[EthierKurtz.directedStoppedSigma
      (ℱ : Filtration Idx.{u} (⊤ : MeasurableSpace Om.{v})) τ] A)
    (x : Idx.{u}) : MeasurableSet[Fs x] (A ∩ {ω | τ ω ≤ x}) := by
  refine MeasurableSpace.generateFrom_induction _
    (fun A _ => MeasurableSet[Fs x] (A ∩ {ω | τ ω ≤ x})) ?_ ?_ ?_ ?_ A hA
  · intro t ht _; exact ht.2 x
  · simp only [Set.empty_inter]; exact @MeasurableSet.empty Om (Fs x)
  · intro t _ ht
    have : tᶜ ∩ {ω | τ ω ≤ x} = {ω | τ ω ≤ x} ∩ (t ∩ {ω | τ ω ≤ x})ᶜ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq]; tauto
    rw [this]; exact (stopping_set_meas x).inter ht.compl
  · intro s _ hs
    rw [Set.iUnion_inter]; exact MeasurableSet.iUnion hs

/-- Invariant of the sigma algebra at the top level `⟨∅⟩`. -/
theorem big_pattern {E : Set Om} (hE : MeasurableSet[Fs ⟨∅⟩] E) :
    ∃ K : Set ℝ, K.Countable ∧ ∃ P : Bool → Prop,
      (∀ a ∉ K, ∀ b, ((⟨Sum.inr (a, b)⟩ : Om) ∈ E ↔ P b)) ∧
      (∀ b, ((⟨Sum.inl b⟩ : Om) ∈ E ↔ P b)) := by
  refine MeasurableSpace.generateFrom_induction _
    (fun E _ => ∃ K : Set ℝ, K.Countable ∧ ∃ P : Bool → Prop,
      (∀ a ∉ K, ∀ b, ((⟨Sum.inr (a, b)⟩ : Om) ∈ E ↔ P b)) ∧
      (∀ b, ((⟨Sum.inl b⟩ : Om) ∈ E ↔ P b))) ?_ ?_ ?_ ?_ E hE
  · intro t ht _
    rcases ht with ⟨c, rfl⟩ | rfl
    · refine ⟨{c}, Set.countable_singleton c, fun _ => False, ?_, ?_⟩
      · intro a ha b
        simp only [Set.mem_singleton_iff] at ha
        simp [pair, idx, ha]
      · intro b; simp [pair, idx]
    · refine ⟨∅, Set.countable_empty, fun b => b = true, ?_, ?_⟩
      · intro a _ b; simp [Gt, bit]
      · intro b; simp [Gt, bit]
  · exact ⟨∅, Set.countable_empty, fun _ => False, by simp, by simp⟩
  · intro t _ ht
    obtain ⟨K, hK, P, h1, h2⟩ := ht
    exact ⟨K, hK, fun b => ¬ P b, fun a ha b => by simp [h1 a ha b], fun b => by simp [h2 b]⟩
  · intro s _ hs
    choose K hK P h1 h2 using hs
    refine ⟨⋃ n, K n, Set.countable_iUnion hK, fun b => ∃ n, P n b, ?_, ?_⟩
    · intro a ha b
      simp only [Set.mem_iUnion, not_exists] at ha
      simp only [Set.mem_iUnion]
      exact exists_congr (fun n => h1 n a (ha n) b)
    · intro b
      simp only [Set.mem_iUnion]
      exact exists_congr (fun n => h2 n b)

/-- At level `⟨{a}⟩` the pair over `a` cannot be split. -/
theorem split_pattern (a : ℝ) {E : Set Om} (hE : MeasurableSet[Fs ⟨{a}⟩] E) :
    ((⟨Sum.inr (a, true)⟩ : Om) ∈ E ↔ (⟨Sum.inr (a, false)⟩ : Om) ∈ E) := by
  refine MeasurableSpace.generateFrom_induction _
    (fun E _ => ((⟨Sum.inr (a, true)⟩ : Om) ∈ E ↔ (⟨Sum.inr (a, false)⟩ : Om) ∈ E))
    ?_ ?_ ?_ ?_ E hE
  · intro t ht _
    rcases ht with ⟨c, rfl⟩ | rfl
    · simp [pair, idx]
    · simp [Gt, bit, idx]
  · simp
  · intro t _ ht; simp [ht]
  · intro s _ hs
    simp only [Set.mem_iUnion]
    exact exists_congr hs

theorem hInf' : Continuous (fun p : Idx.{u} × Idx.{u} => p.1 ⊓ p.2) := continuous_of_discreteTopology
theorem hSup' : Continuous (fun p : Idx.{u} × Idx.{u} => p.1 ⊔ p.2) := continuous_of_discreteTopology

theorem hIntervals' : ∀ u v : Idx.{w}, u ≤ v → EthierKurtz.SeparableFromAbove (Set.Icc u v) := by
  intro u v huv
  have hc : (Set.Icc u v).Countable := by
    have hsub : Set.Icc u v ⊆
        (fun t : Finset ℝ => (⟨t⟩ : Idx.{w})) '' (u.s.powerset : Set (Finset ℝ)) := by
      rintro w ⟨hw1, _⟩
      exact ⟨w.s, by simpa using (show w.s ⊆ u.s from hw1), rfl⟩
    exact ((u.s.powerset.finite_toSet.image _).countable).mono hsub
  obtain ⟨a, ha⟩ := hc.exists_eq_range ⟨u, le_refl u, huv⟩
  refine ⟨a, fun n => by rw [ha]; exact ⟨n, rfl⟩, ?_⟩
  intro w hw
  rw [ha] at hw
  obtain ⟨N, hN⟩ := hw
  refine ⟨fun _ => w, tendsto_const_nhds, N, fun n hn => ⟨⟨N, hn, hN.ge⟩, ?_⟩⟩
  apply IsLeast.isGLB
  refine ⟨⟨N, ⟨hn, hN.ge⟩, hN⟩, ?_⟩
  rintro _ ⟨i, ⟨_, hi⟩, rfl⟩
  exact hi

theorem hMart' : Martingale (X : Idx.{u} → Om.{v} → ℝ) ℱ μ := by
  refine ⟨fun x => ?_, fun i j _ => ?_⟩
  · exact stronglyMeasurable_const.indicator (Gt_meas x)
  · have h1 : μ[X j | ℱ i] =ᵐ[μ] μ[X i | ℱ i] := condExp_congr_ae (X_ae j i)
    have hsm : StronglyMeasurable[ℱ i] (X i) :=
      stronglyMeasurable_const.indicator (Gt_meas i)
    rw [condExp_of_stronglyMeasurable (ℱ.le i) hsm (X_int i)] at h1
    exact h1

theorem hRight' : ∀ u : Idx.{u}, ∀ ω : Om.{v},
    Tendsto (fun v : Idx.{u} => X (u ⊔ v) ω) (𝓝 u) (𝓝 (X u ω)) := by
  intro u ω
  rw [nhds_discrete Idx, tendsto_pure_left]
  intro s hs
  simpa using mem_of_mem_nhds hs

theorem hMeas' : Measurable (τ : Om.{v} → Idx.{u}) := measurable_from_top

theorem hStop' : IsStoppingTime (ℱ : Filtration Idx.{u} (⊤ : MeasurableSpace Om.{v}))
    (fun ω => ((τ : Om.{v} → Idx.{u}) ω : WithTop Idx.{u})) := by
  intro i
  simp only [WithTop.coe_le_coe]
  exact stopping_set_meas i

theorem hExhaust' : Tendsto
    (fun n : ℕ => (μ : Measure Om.{v}) {ω | (⟨∅⟩ : Idx.{u}) ≤ τ ω ∧ (τ ω : Idx.{u}) ≤ τ ω ∧ τ ω ≤ (⟨∅⟩ : Idx.{u})})
    atTop (𝓝 1) := by
  have hm1 : (w1 : Om.{v}) ∈ {ω | (⟨∅⟩ : Idx.{u}) ≤ τ ω ∧ (τ ω : Idx.{u}) ≤ τ ω ∧ τ ω ≤ (⟨∅⟩ : Idx.{u})} := by
    simp [τ, w1, idx, Idx.le_iff]
  have hm0 : (w0 : Om.{v}) ∈ {ω | (⟨∅⟩ : Idx.{u}) ≤ τ ω ∧ (τ ω : Idx.{u}) ≤ τ ω ∧ τ ω ≤ (⟨∅⟩ : Idx.{u})} := by
    simp [τ, w0, idx, Idx.le_iff]
  have : (μ : Measure Om.{v}) {ω | (⟨∅⟩ : Idx.{u}) ≤ τ ω ∧ (τ ω : Idx.{u}) ≤ τ ω ∧ τ ω ≤ (⟨∅⟩ : Idx.{u})} = 1 := by
    simp only [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem hm1,
      Measure.dirac_apply_of_mem hm0, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  rw [this]; exact tendsto_const_nhds

theorem hTail' : Tendsto
    (fun n : ℕ => ∫⁻ ω in {ω : Om.{v} | ¬ τ ω ≤ (⟨∅⟩ : Idx.{u})},
      ENNReal.ofReal |X (⟨∅⟩ : Idx.{u}) ω| ∂μ)
    atTop (𝓝 0) := by
  have : {ω : Om.{v} | ¬ τ ω ≤ (⟨∅⟩ : Idx.{u})} = ∅ := by
    ext ω; simp [Idx.le_iff]
  have h0 : ∀ n : ℕ, ∫⁻ ω in {ω : Om.{v} | ¬ τ ω ≤ (⟨∅⟩ : Idx.{u})},
      ENNReal.ofReal |X (⟨∅⟩ : Idx.{u}) ω| ∂μ = 0 := by
    intro n; rw [this, Measure.restrict_empty, lintegral_zero_measure]
  exact (tendsto_congr h0).2 tendsto_const_nhds

theorem hStoppedIntegrable' :
    Integrable (fun ω : Om.{v} => X ((τ : Om.{v} → Idx.{u}) ω) ω) μ := by
  have : (fun ω : Om.{v} => X ((τ : Om.{v} → Idx.{u}) ω) ω) =
      {ω | ω ∈ Gt ((τ : Om.{v} → Idx.{u}) ω).s}.indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases hω : ω ∈ Gt ((τ : Om.{v} → Idx.{u}) ω).s
    · rw [X, Set.indicator_of_mem hω,
        Set.indicator_of_mem (show ω ∈ {ω | ω ∈ Gt ((τ : Om.{v} → Idx.{u}) ω).s} from hω)]
    · rw [X, Set.indicator_of_notMem hω,
        Set.indicator_of_notMem (show ω ∉ {ω | ω ∈ Gt ((τ : Om.{v} → Idx.{u}) ω).s} from hω)]
  rw [this]
  exact (integrable_const (1:ℝ)).indicator MeasurableSpace.measurableSet_top

/-- The conclusion fails for the counterexample. -/
theorem conclusion_fails :
    ¬ (μ[(fun ω => X ((τ : Om.{v} → Idx.{u}) ω) ω) |
        EthierKurtz.directedStoppedSigma (ℱ : Filtration Idx.{u} (⊤ : MeasurableSpace Om.{v})) τ]
      =ᵐ[μ] (fun ω => X ((τ : Om.{v} → Idx.{u}) ω) ω)) := by
  intro hC
  set h := μ[(fun ω => X ((τ : Om.{v} → Idx.{u}) ω) ω) |
    EthierKurtz.directedStoppedSigma (ℱ : Filtration Idx.{u} (⊤ : MeasurableSpace Om.{v})) τ] with hh
  have hmeas : Measurable[EthierKurtz.directedStoppedSigma
      (ℱ : Filtration Idx.{u} (⊤ : MeasurableSpace Om.{v})) τ] h :=
    stronglyMeasurable_condExp.measurable
  rw [Filter.EventuallyEq, ae_mu] at hC
  obtain ⟨hv1, hv0⟩ := hC
  have hv1' : h w1 = 1 := by rw [hv1]; simp [X, τ, Gt, idx, bit, w1]
  have hv0' : h w0 = 0 := by rw [hv0]; simp [X, τ, Gt, idx, bit, w0]
  have hE : MeasurableSet[EthierKurtz.directedStoppedSigma
      (ℱ : Filtration Idx.{u} (⊤ : MeasurableSpace Om.{v})) τ] (h ⁻¹' {1}) :=
    hmeas (measurableSet_singleton 1)
  have htop := stopped_level hE ⟨∅⟩
  have huniv : {ω : Om.{v} | (τ : Om.{v} → Idx.{u}) ω ≤ (⟨∅⟩ : Idx.{u})} = Set.univ := by
    ext ω; simp [Idx.le_iff]
  rw [huniv, Set.inter_univ] at htop
  obtain ⟨K, hK, P, hP1, hP2⟩ := big_pattern htop
  have hPt : P true := (hP2 true).1 (by simpa [w1] using hv1')
  have hPf : ¬ P false := fun hp => by
    have := (hP2 false).2 hp
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
    rw [show (⟨Sum.inl false⟩ : Om.{v}) = w0 from rfl, hv0'] at this
    norm_num at this
  obtain ⟨a, ha⟩ : ∃ a, a ∉ K := by
    by_contra hall
    push Not at hall
    exact Cardinal.not_countable_real (hK.mono (fun x _ => hall x))
  have hsplit := split_pattern a (stopped_level hE ⟨{a}⟩)
  have hin : (⟨Sum.inr (a, true)⟩ : Om.{v}) ∈
      h ⁻¹' {1} ∩ {ω | (τ : Om.{v} → Idx.{u}) ω ≤ (⟨{a}⟩ : Idx.{u})} :=
    ⟨(hP1 a ha true).2 hPt, by simp [Idx.le_iff, τ, idx]⟩
  have hout := hsplit.1 hin
  exact hPf ((hP1 a ha false).1 hout.1)

end EKCounterexample

open EKCounterexample in
open EKCounterexample in
theorem solution : ¬ (∀ {I Ω : Type} [Lattice I] [MetricSpace I]
    [MeasurableSpace I] [BorelSpace I] [mΩ : MeasurableSpace Ω]
    (hInf : Continuous (fun p : I × I => p.1 ⊓ p.2))
    (hSup : Continuous (fun p : I × I => p.1 ⊔ p.2))
    (hIntervals : ∀ u v : I, u ≤ v → EthierKurtz.SeparableFromAbove (Set.Icc u v))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration I mΩ) (X : I → Ω → ℝ)
    (hMart : Martingale X ℱ μ)
    (hIntegrable : ∀ u : I, Integrable (X u) μ)
    (hRight : ∀ u : I, ∀ ω : Ω,
      Tendsto (fun v : I => X (u ⊔ v) ω) (𝓝 u) (𝓝 (X u ω)))
    (τ₁ τ₂ : Ω → I) (hMeas₁ : Measurable τ₁) (hMeas₂ : Measurable τ₂)
    (hStop₁ : IsStoppingTime ℱ (fun ω => (τ₁ ω : WithTop I)))
    (hStop₂ : IsStoppingTime ℱ (fun ω => (τ₂ ω : WithTop I)))
    (hOrder : ∀ ω, τ₁ ω ≤ τ₂ ω)
    (u v : ℕ → I)
    (hExhaust : Tendsto
      (fun n => μ {ω | u n ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ τ₂ ω ≤ v n})
      atTop (𝓝 1))
    (hTail : Tendsto
      (fun n => ∫⁻ ω in {ω | ¬ τ₂ ω ≤ v n}, ENNReal.ofReal |X (v n) ω| ∂μ)
      atTop (𝓝 0))
    (hStoppedIntegrable : Integrable (fun ω => X (τ₂ ω) ω) μ),
    μ[(fun ω => X (τ₂ ω) ω) | EthierKurtz.directedStoppedSigma ℱ τ₁] =ᵐ[μ]
      (fun ω => X (τ₁ ω) ω)) := by
  intro H
  exact conclusion_fails.{0, 0} (H (I := Idx.{0}) (Ω := Om.{0}) hInf' hSup' hIntervals' μ ℱ X hMart' X_int hRight' τ τ hMeas' hMeas'
    hStop' hStop' (fun ω => le_refl _) (fun _ => ⟨∅⟩) (fun _ => ⟨∅⟩) hExhaust'.{0, 0} hTail'.{0, 0}
    hStoppedIntegrable'.{0, 0})
