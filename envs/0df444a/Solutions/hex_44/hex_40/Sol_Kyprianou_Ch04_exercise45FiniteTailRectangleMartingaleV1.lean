-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45FiniteTailRectangleMartingaleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:51:18.263698+00:00
-- url     : https://prove2.me/submissions/766d5b8f-a0f0-4201-9d01-f7963a4768e4

import Theorems.hex_82.hex_da.Thm_Kyprianou_Ch04_finiteOrderedGridCoverV1
import Theorems.hex_fd.hex_c2.Thm_Kyprianou_Ch04_exercise45OrderedTailRectWitnessV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Sort both finite coordinate sets and apply the ordered rectangle witness. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal)
      (r : ℕ → ℝ) (s : ℕ → NNReal) (n : ℕ),
      (∀ i, 0 < r i ∧ r i < b) → (∀ j, s j ≤ T) →
      ∃ (F G : Filtration ℕ inferInstance) (M : ℕ → ℕ → Ω → ℝ) (k l : ℕ),
        (∀ i ≤ k, Martingale (M i) F P) ∧
        Martingale (fun i => M i l) G P ∧
        (∀ᵐ w ∂P, ∀ i ≤ n, ∀ j ≤ n, ∃ u ≤ k, ∃ v ≤ l,
          A (r i) (s j) w-A b (s j) w = M u v w) ∧
        (∫⁻ w, (‖M k l w‖₊ : ENNReal)^2 ∂P) ≤
          ENNReal.ofReal ((T : ℝ) *
            (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal) := by
  intro A b hb hb1 T r s n hr hs
  classical
  let R := (Finset.range (n+1)).image (fun i => -r i)
  let S := (Finset.range (n+1)).image s
  have hR : R.Nonempty := ⟨-r 0,Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩
  have hS : S.Nonempty := ⟨s 0,Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩
  obtain ⟨u,hu,huR,huC⟩ := Kyprianou.Ch04.finiteOrderedGridCoverV1 R hR
  obtain ⟨v,hv,hvS,hvC⟩ := Kyprianou.Ch04.finiteOrderedGridCoverV1 S hS
  have hu' (i : ℕ) : 0 < -u i ∧ -u i < b := by
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (huR i)
    rw [← he,neg_neg]
    exact hr j
  have hv' (i : ℕ) : v i ≤ T := by
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hvS i)
    rw [← he]
    exact hs j
  obtain ⟨F,G,M,hF,hG,hrep,hE⟩ :=
    Kyprianou.Ch04.exercise45OrderedTailRectWitnessV1 P ν hν N hZero
      b hb hb1 T (fun i => -u i) v (R.card-1) (S.card-1)
      hu' (fun i j hij => neg_le_neg (hu hij)) hv' hv
  refine ⟨F,G,M,R.card-1,S.card-1,hF,hG,?_,hE⟩
  filter_upwards [hrep] with w hw
  intro i hi j hj
  obtain ⟨a,ha,hea⟩ := huC (-r i)
    (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
  obtain ⟨c,hc,hec⟩ := hvC (s j)
    (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)
  refine ⟨a,ha,c,hc,?_⟩
  simpa only [hea,hec,neg_neg] using hw a ha c hc
