-- Prove2me | solution 2 for Kyprianou.Ch01.shiftedLatticeWalkJointlyMeasurable
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:58:45.029051+00:00
-- url     : https://prove2.me/submissions/0565da88-c710-4c72-8c64-6f0622e4c3d8

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace CPCE
open Classical

def B2 : Type := Bool
instance mB2 : MeasurableSpace B2 := ⊥

abbrev Ω0 := (ℝ × ℝ) × B2

lemma prod_eq_comap : (inferInstance : MeasurableSpace Ω0) =
    MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (ℝ × ℝ)) := by
  show MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd mB2 = _
  rw [show mB2 = ⊥ from rfl, MeasurableSpace.comap_bot, sup_bot_eq]

lemma meas_invariant (S : Set Ω0) (hS : MeasurableSet S) (x : ℝ × ℝ) (b b' : B2) :
    (x, b) ∈ S → (x, b') ∈ S := by
  have hS' : MeasurableSet[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (ℝ × ℝ))] S := by
    rw [← prod_eq_comap]; exact hS
  obtain ⟨T, -, hT⟩ := hS'
  intro h
  rw [← hT] at h ⊢
  exact h

def tt : B2 := (true : Bool)
def ff : B2 := (false : Bool)

def M : Set Ω0 := {p | p.1.2 = 0 ∧ p.2 = tt}

lemma M_not_meas : ¬ MeasurableSet M := by
  intro h
  have := meas_invariant M h ((0 : ℝ), (0 : ℝ)) tt ff ⟨rfl, rfl⟩
  exact Bool.false_ne_true this.2

noncomputable def law : Measure (ℝ × ℝ) := (expMeasure ((1 : ℝ≥0) : ℝ)).prod (Measure.dirac (-1 : ℝ))

noncomputable def Q0 : Measure Ω0 := law.prod (Measure.dirac tt)

instance : IsProbabilityMeasure (expMeasure ((1 : ℝ≥0) : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance : IsProbabilityMeasure law := by unfold law; infer_instance
instance : IsProbabilityMeasure Q0 := by unfold Q0; infer_instance

lemma M_null : Q0 M = 0 := by
  apply measure_mono_null (t := (univ ×ˢ ({0} : Set ℝ)) ×ˢ (univ : Set B2))
  · rintro p ⟨h1, -⟩; exact ⟨⟨trivial, h1⟩, trivial⟩
  · unfold Q0 law
    rw [Measure.prod_prod, Measure.prod_prod]
    simp

noncomputable def A : ℕ → Ω0 → ℝ := fun n w => if n = 0 then w.1.1 else 1
noncomputable def Mk : ℕ → Ω0 → ℝ := fun n w =>
  if n = 0 then w.1.2 else if n = 1 then M.indicator 1 w else 0

lemma head_eq : (fun w => (A 0 w, Mk 0 w)) = Prod.fst := by
  funext w; simp [A, Mk]

lemma Mk1_not_meas : ¬ Measurable (Mk 1) := by
  intro h
  apply M_not_meas
  have := h (measurableSet_singleton (1 : ℝ))
  convert this using 1
  ext w
  by_cases hw : w ∈ M <;> simp [Mk, hw]

noncomputable def g : Ω0 → (ℕ → ℝ) × (ℕ → ℝ) :=
  fun w => ((fun n : ℕ => A (n + 1) w), (fun n : ℕ => Mk (n + 1) w))

noncomputable def g1 : (ℕ → ℝ) × (ℕ → ℝ) := (fun _ => 1, fun n => if n = 0 then 1 else 0)
noncomputable def g0 : (ℕ → ℝ) × (ℕ → ℝ) := (fun _ => 1, fun _ => 0)

lemma g_eq (w : Ω0) : g w = if w ∈ M then g1 else g0 := by
  by_cases hw : w ∈ M
  · simp only [hw, if_true, g, g1, A, Mk]
    ext n <;> simp [hw]
  · simp only [hw, if_false, g, g0, A, Mk]
    ext n <;> simp [hw]

lemma indep0 (s : Set (ℝ × ℝ)) (t : Set ((ℕ → ℝ) × (ℕ → ℝ))) :
    Q0 (Prod.fst ⁻¹' s ∩ g ⁻¹' t) = Q0 (Prod.fst ⁻¹' s) * Q0 (g ⁻¹' t) := by
  have hpre : g ⁻¹' t = if g1 ∈ t then (if g0 ∈ t then univ else M) else
      (if g0 ∈ t then Mᶜ else ∅) := by
    ext w
    rw [mem_preimage, g_eq]
    by_cases hw : w ∈ M <;> by_cases h1 : g1 ∈ t <;> by_cases h0 : g0 ∈ t <;> simp [hw, h1, h0]
  have hMc : Q0 Mᶜ = 1 := by
    rw [compl_eq_univ_diff, measure_diff_null M_null, measure_univ]
  rw [hpre]
  by_cases h1 : g1 ∈ t <;> by_cases h0 : g0 ∈ t <;> simp only [h1, h0, if_true, if_false]
  · rw [inter_univ, measure_univ, mul_one]
  · rw [M_null, mul_zero]; exact measure_mono_null inter_subset_right M_null
  · rw [hMc, mul_one, ← diff_eq, measure_diff_null M_null]
  · rw [inter_empty, measure_empty, mul_zero]

end CPCE


open CPCE in
theorem solution : ¬ (∀
    {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (rate : ℝ≥0) (hrate : 0 < rate)
    (offspring : PMF ℕ) (hNoZeroJumps : offspring 1 = 0)
    (arrival marks : ℕ → Ω → ℝ)
    (jumpLaw : Measure ℝ) [IsProbabilityMeasure jumpLaw]
    (hSupport : jumpLaw
      {x : ℝ | ∃ k : ℕ, x = (k : ℝ) - 1} = 1)
    (hHeadLaw : HasLaw (fun w => (arrival 0 w, marks 0 w))
      ((expMeasure rate).prod jumpLaw) Q)
    (hHeadTailIndependent : IndepFun
      (fun w => (arrival 0 w, marks 0 w))
      (fun w => ((fun n : ℕ => arrival (n + 1) w),
                 (fun n : ℕ => marks (n + 1) w))) Q)
    (y : ℕ) (hy : 0 < y) (t : ℝ≥0) (ht : 0 < t) (k j : ℕ),
    Measurable
      (fun p : Ω × ℝ≥0 =>
        integerCompoundPoisson
          ((y - 1) + j)
          (fun n w => arrival (n + 1) w)
          (fun n w => marks (n + 1) w)
          p.2
          p.1)) := by
  intro h
  have hsupp : (Measure.dirac (-1 : ℝ)) {x : ℝ | ∃ k : ℕ, x = (k : ℝ) - 1} = 1 :=
    Measure.dirac_apply_of_mem ⟨0, by norm_num⟩
  have hoff : (PMF.pure (0 : ℕ)) 1 = 0 := by simp [PMF.pure_apply]
  have hLaw : HasLaw (fun w => (A 0 w, Mk 0 w))
      ((expMeasure ((1 : ℝ≥0) : ℝ)).prod (Measure.dirac (-1 : ℝ))) Q0 := by
    rw [head_eq]
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    unfold Q0
    rw [Measure.map_fst_prod]; simp [law]
  have hInd : IndepFun (fun w => (A 0 w, Mk 0 w))
      (fun w => ((fun n : ℕ => A (n + 1) w), (fun n : ℕ => Mk (n + 1) w))) Q0 := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    rw [head_eq]
    exact indep0 s t
  have hm := @h Ω0 _ Q0 _ 1 one_pos (PMF.pure 0) hoff A Mk (Measure.dirac (-1 : ℝ)) _ hsupp hLaw hInd
    1 one_pos 1 one_pos 0 0
  have hsec : Measurable (fun ω : Ω0 => integerCompoundPoisson ((1 - 1) + 0)
      (fun n w => A (n + 1) w) (fun n w => Mk (n + 1) w) 1 ω) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have hJ : ∀ ω : Ω0, ProbabilityTheory.jumpCount
      (fun n => ProbabilityTheory.arrival (fun n w => A (n + 1) w) n ω) 1 = 1 := by
    intro ω
    have harr : ∀ n, ProbabilityTheory.arrival (fun n w => A (n + 1) w) n ω = (n : ℝ) + 1 := by
      intro n
      simp [ProbabilityTheory.arrival, A]
    unfold ProbabilityTheory.jumpCount
    simp only [harr]
    apply le_antisymm
    · exact Nat.sInf_le (by simp)
    · apply le_csInf ⟨1, by simp⟩
      intro b hb
      simp only [Set.mem_setOf_eq] at hb
      by_contra hb0
      push_neg at hb0
      interval_cases b
      norm_num at hb
  have hMk01 : ∀ ω, Mk 1 ω = 0 ∨ Mk 1 ω = 1 := by
    intro ω; by_cases hw : ω ∈ M <;> simp [Mk, hw]
  have e : (fun ω : Ω0 => integerCompoundPoisson ((1 - 1) + 0)
      (fun n w => A (n + 1) w) (fun n w => Mk (n + 1) w) 1 ω) = fun ω => ⌊Mk 1 ω⌋ := by
    funext ω
    simp only [integerCompoundPoisson, ProbabilityTheory.compoundPoisson,
      ProbabilityTheory.piecewisePath, NNReal.coe_one, hJ ω]
    simp
  rw [e] at hsec
  apply Mk1_not_meas
  have : Mk 1 = (fun z : ℤ => (z : ℝ)) ∘ (fun ω => ⌊Mk 1 ω⌋) := by
    funext ω
    rcases hMk01 ω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [this]
  exact (measurable_from_top.comp hsec)
