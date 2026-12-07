-- Prove2me | solution 1 for GivenDegreeSeq.MLE.lemma_4_1
-- status  : ACCEPTED   (disprove)
-- author  : @pets
-- created : 2026-12-07T03:13:18.948363+00:00
-- url     : https://prove2.me/submissions/28504ea4-4f80-4316-8e90-34fa5bde3ed2

import Mathlib
import Definitions.hex_6a.hex_d9.Def_GivenDegreeSeq_MLE_BetaModel
open scoped BigOperators
open GivenDegreeSeq.FixedPoint GivenDegreeSeq.MLE
namespace DegreeLikelihood

noncomputable def boundaryDegrees : Fin 3 → ℝ := ![19 / 10, 19 / 10, 9 / 5]

theorem boundary_degree_bounds : ∀ i, (9/10 : ℝ) * ((3 : ℝ) - 1) ≤ boundaryDegrees i ∧
    boundaryDegrees i ≤ (19/20 : ℝ) * ((3 : ℝ) - 1) := by
  intro i
  fin_cases i <;> norm_num [boundaryDegrees]

theorem boundary_slack (B : Finset (Fin 3))
    (hB : (9/10 : ℝ)^2 * 3 ≤ (B.card : ℝ)) :
    (1/25 : ℝ) * 3^2 ≤ slack boundaryDegrees B := by
  have hc : B.card ≤ 3 := by
    simpa using Finset.card_le_univ B
  have hcard : B.card = 3 := by
    by_contra h
    have h' : (B.card : ℝ) ≤ 2 := by exact_mod_cast (show B.card ≤ 2 by omega)
    norm_num at hB
    linarith
  have hU : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hcard)
  subst B
  have hsum : (∑ i : Fin 3, boundaryDegrees i) = (28/5 : ℝ) := by
    rw [Fin.sum_univ_three]
    change (19/10 : ℝ) + 19/10 + 9/5 = 28/5
    norm_num
  norm_num [slack, hsum]

theorem boundary_no_MLEq (β : Fin 3 → ℝ) : ¬ MLEq boundaryDegrees β := by
  intro h
  have ex₀ : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have ex₁ : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have ex₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} := by decide
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  rw [ex₀, Finset.sum_insert (by decide), Finset.sum_singleton] at h₀
  rw [ex₁, Finset.sum_insert (by decide), Finset.sum_singleton] at h₁
  rw [ex₂, Finset.sum_insert (by decide), Finset.sum_singleton] at h₂
  have sym (i j : Fin 3) : edgeProb β i j = edgeProb β j i := by
    simp [edgeProb, add_comm]
  rw [sym 1 0] at h₁
  rw [sym 2 0, sym 2 1] at h₂
  change (9/5 : ℝ) = _ at h₂
  norm_num [boundaryDegrees] at h₀ h₁
  have hlt : edgeProb β 0 1 < 1 := by
    unfold edgeProb
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  linarith only [h₀,h₁,h₂,hlt]

#print axioms boundary_degree_bounds
#print axioms boundary_slack
#print axioms boundary_no_MLEq

end DegreeLikelihood

namespace DegreeLikelihood

noncomputable def targetPath (t : ℝ) : Fin 3 → ℝ :=
  ![t + 9/10, t + 9/10, 9/5]

noncomputable def betaPath (t : ℝ) : Fin 3 → ℝ :=
  let a := Real.log (t/(1-t))/2
  ![a, a, Real.log 9 - a]

private theorem betaPath_edge01 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    edgeProb (betaPath t) 0 1 = t := by
  let q := Real.log (t/(1-t))
  change Real.exp (q/2+q/2) / (1 + Real.exp (q/2+q/2)) = t
  rw [show q/2+q/2=q by ring]
  dsimp [q]
  have hpos : 0 < 1-t := sub_pos.mpr ht.2
  have ht0 : 0 < t := ht.1
  rw [Real.exp_log (div_pos ht0 hpos)]
  have hden : 0 < 1 + t / (1-t) := by positivity
  apply (div_eq_iff hden.ne').mpr
  field_simp [hpos.ne'] <;> ring

private theorem betaPath_edge02 (t : ℝ) :
    edgeProb (betaPath t) 0 2 = 9 / 10 := by
  let a := Real.log (t/(1-t))/2
  change Real.exp (a + (Real.log 9-a)) / (1 + Real.exp (a + (Real.log 9-a))) = _
  rw [show a + (Real.log 9-a) = Real.log 9 by ring, Real.exp_log (by norm_num : (0 : ℝ) < 9)] <;> norm_num

theorem betaPath_dbar {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    dbar (betaPath t) = targetPath t := by
  have ex₀ : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have ex₁ : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have ex₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} := by decide
  have h01 := betaPath_edge01 ht
  have h02 := betaPath_edge02 t
  have h12 : edgeProb (betaPath t) 1 2 = 9/10 := h02
  have sym (i j : Fin 3) : edgeProb (betaPath t) i j = edgeProb (betaPath t) j i := by
    simp [edgeProb, add_comm]
  funext i
  fin_cases i
  · change (∑ j ∈ Finset.univ.erase (0 : Fin 3), edgeProb (betaPath t) 0 j) = t+9/10
    rw [ex₀, Finset.sum_insert (by decide), Finset.sum_singleton, h01, h02]
  · change (∑ j ∈ Finset.univ.erase (1 : Fin 3), edgeProb (betaPath t) 1 j) = t+9/10
    rw [ex₁, Finset.sum_insert (by decide), Finset.sum_singleton, sym 1 0, h01, h12]
  · change (∑ j ∈ Finset.univ.erase (2 : Fin 3), edgeProb (betaPath t) 2 j) = 9/5
    rw [ex₂, Finset.sum_insert (by decide), Finset.sum_singleton, sym 2 0, sym 2 1, h02, h12]
    norm_num

theorem boundary_in_closure_dbar :
    boundaryDegrees ∈ closure (Set.range (fun b : Fin 3 → ℝ => dbar b)) := by
  have cont : Continuous targetPath := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [targetPath] <;> fun_prop
  have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have hsub : targetPath '' Set.Ioo (0 : ℝ) 1 ⊆ Set.range (fun b : Fin 3 → ℝ => dbar b) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨betaPath t, betaPath_dbar ht⟩
  have hh := mem_closure_image (cont.continuousAt : ContinuousAt targetPath (1 : ℝ)) h1
  have hend : targetPath 1 = boundaryDegrees := by
    funext i
    fin_cases i <;> norm_num [targetPath, boundaryDegrees]
  rw [← hend]
  exact closure_mono hsub hh

#print axioms boundary_in_closure_dbar
end DegreeLikelihood


open scoped BigOperators
open GivenDegreeSeq.MLE
namespace DegreeLikelihood

/-- This matches the posted threshold, not the paper's threshold.
The only explicit interface assumption is the literal three-vertex expectation. -/
theorem no_posted_mle_lemma_from_triangle_mean
    (triangleMean : ∀ (β : Fin 3 → ℝ) i,
      (∫ G, deg G i ∂ betaModel β) = dbar β i) :
    ¬ (∃ c₄ : ℝ → ℝ → ℝ → ℝ,
      (∀ K : Set (ℝ × ℝ × ℝ), IsCompact K →
        K ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) →
        BddAbove ((fun c : ℝ × ℝ × ℝ => c₄ c.1 c.2.1 c.2.2) '' K)) ∧
      ∀ c₁ c₂ c₃ : ℝ, c₁ ∈ Set.Ioo (0 : ℝ) 1 → c₂ ∈ Set.Ioo (0 : ℝ) 1 → 0 < c₃ →
        ∀ (n : ℕ) (d : Fin n → ℝ), d ∈ closure (R n) →
          (∀ i, c₂ * ((n : ℝ) - 1) ≤ d i ∧ d i ≤ c₁ * ((n : ℝ) - 1)) →
          (∀ B : Finset (Fin n), c₂ ^ 2 * (n : ℝ) ≤ (B.card : ℝ) →
            c₃ * (n : ℝ) ^ 2 ≤ slack d B) →
          ∃ βhat : Fin n → ℝ, GivenDegreeSeq.FixedPoint.MLEq d βhat ∧
            ‖βhat‖ ≤ c₄ c₁ c₂ c₃) := by
  rintro ⟨c₄, _, full⟩
  have hrange : Set.range (fun b : Fin 3 → ℝ => dbar b) ⊆ R 3 := by
    rintro _ ⟨b,rfl⟩
    exact ⟨b, funext (triangleMean b)⟩
  have hd : boundaryDegrees ∈ closure (R 3) :=
    closure_mono hrange boundary_in_closure_dbar
  rcases full (19/20) (9/10) (1/25)
      (by norm_num [Set.mem_Ioo]) (by norm_num [Set.mem_Ioo]) (by norm_num)
      3 boundaryDegrees hd boundary_degree_bounds boundary_slack with ⟨β,hβ,_⟩
  exact boundary_no_MLEq β hβ

#print axioms no_posted_mle_lemma_from_triangle_mean
end DegreeLikelihood

namespace GivenDegreeSeq.MLE
open MeasureTheory
open scoped BigOperators
open Classical
noncomputable section

private theorem edge_nonneg {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    0 ≤ FixedPoint.edgeProb β i j := by
  unfold FixedPoint.edgeProb
  positivity

private theorem edge_le_one {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    FixedPoint.edgeProb β i j ≤ 1 := by
  unfold FixedPoint.edgeProb
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem weight_nonneg {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    0 ≤ graphWeight β G := by
  unfold graphWeight
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact edge_nonneg β i j
  · exact sub_nonneg.mpr (edge_le_one β i j)

private theorem edge_symm {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    FixedPoint.edgeProb β i j = FixedPoint.edgeProb β j i := by
  simp [FixedPoint.edgeProb, add_comm]

private theorem integral_degree_sum {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    (∫ G, deg G i ∂ betaModel β) =
      ∑ G : SimpleGraph (Fin n), graphWeight β G * deg G i := by
  let : MeasurableSingletonClass (SimpleGraph (Fin n)) := ⟨fun G => by
    have h : ({G} : Set (SimpleGraph (Fin n))) =
        SimpleGraph.Adj ⁻¹' ({G.Adj} : Set (Fin n → Fin n → Prop)) := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h => congrArg SimpleGraph.Adj h, fun h => SimpleGraph.ext h⟩
    rw [h]
    exact SimpleGraph.measurable_adj (measurableSet_singleton _)⟩
  unfold betaModel
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro G _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (weight_nonneg β G)]
    rfl
  · intro G _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private def triangleGraph (t : Bool × Bool × Bool) : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun i j =>
    (i = 0 ∧ j = 1 ∧ t.1 = true) ∨
    (i = 0 ∧ j = 2 ∧ t.2.1 = true) ∨
    (i = 1 ∧ j = 2 ∧ t.2.2 = true))

private def graphBits (G : SimpleGraph (Fin 3)) : Bool × Bool × Bool :=
  (decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 1 2))

private def triangleEquiv : (Bool × Bool × Bool) ≃ SimpleGraph (Fin 3) where
  toFun := triangleGraph
  invFun := graphBits
  left_inv := by
    rintro ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp [graphBits, triangleGraph] <;> decide
  right_inv := by
    intro G
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [triangleGraph, graphBits, SimpleGraph.adj_comm] <;> exact G.adj_comm _ _

private theorem weight_triangle (β : Fin 3 → ℝ) (a b c : Bool) :
    graphWeight β (triangleGraph (a,b,c)) =
      (if a then FixedPoint.edgeProb β 0 1 else 1 - FixedPoint.edgeProb β 0 1) *
      (if b then FixedPoint.edgeProb β 0 2 else 1 - FixedPoint.edgeProb β 0 2) *
      (if c then FixedPoint.edgeProb β 1 2 else 1 - FixedPoint.edgeProb β 1 2) := by
  have h0 : Finset.univ.filter (fun j : Fin 3 => 0 < j) = {1,2} := by decide
  have h1 : Finset.univ.filter (fun j : Fin 3 => 1 < j) = {2} := by decide
  have h2 : Finset.univ.filter (fun j : Fin 3 => 2 < j) = ∅ := by decide
  unfold graphWeight
  rw [Fin.prod_univ_three]
  simp [h0,h1,h2, triangleGraph, Finset.prod_insert]

private theorem degree_triangle (a b c : Bool) (i : Fin 3) :
    deg (triangleGraph (a,b,c)) i =
      if i = 0 then (if a then 1 else 0) + (if b then 1 else 0)
      else if i = 1 then (if a then 1 else 0) + (if c then 1 else 0)
      else (if b then 1 else 0) + (if c then 1 else 0) := by
  unfold deg
  rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_three]
  fin_cases i <;> simp [triangleGraph]

theorem triangle_integral_degree_eq_dbar (β : Fin 3 → ℝ) (i : Fin 3) :
    (∫ G, deg G i ∂ betaModel β) = dbar β i := by
  rw [integral_degree_sum, ← triangleEquiv.sum_comp]
  change (∑ t : Bool × Bool × Bool, graphWeight β (triangleGraph t) *
    deg (triangleGraph t) i) = dbar β i
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, weight_triangle, degree_triangle]
  have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} := by decide
  fin_cases i <;> simp [dbar, h0,h1,h2, Finset.sum_insert, edge_symm β 1 0,
    edge_symm β 2 0, edge_symm β 2 1] <;> ring

end
end GivenDegreeSeq.MLE

#print axioms GivenDegreeSeq.MLE.triangle_integral_degree_eq_dbar


open scoped BigOperators
open GivenDegreeSeq.MLE

theorem solution :
    ¬ (∃ c₄ : ℝ → ℝ → ℝ → ℝ,
      (∀ K : Set (ℝ × ℝ × ℝ), IsCompact K →
        K ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) →
        BddAbove ((fun c : ℝ × ℝ × ℝ => c₄ c.1 c.2.1 c.2.2) '' K)) ∧
      ∀ c₁ c₂ c₃ : ℝ, c₁ ∈ Set.Ioo (0 : ℝ) 1 → c₂ ∈ Set.Ioo (0 : ℝ) 1 → 0 < c₃ →
        ∀ (n : ℕ) (d : Fin n → ℝ), d ∈ closure (R n) →
          (∀ i, c₂ * ((n : ℝ) - 1) ≤ d i ∧ d i ≤ c₁ * ((n : ℝ) - 1)) →
          (∀ B : Finset (Fin n), c₂ ^ 2 * (n : ℝ) ≤ (B.card : ℝ) →
            c₃ * (n : ℝ) ^ 2 ≤ slack d B) →
          ∃ βhat : Fin n → ℝ, GivenDegreeSeq.FixedPoint.MLEq d βhat ∧
            ‖βhat‖ ≤ c₄ c₁ c₂ c₃) :=
  DegreeLikelihood.no_posted_mle_lemma_from_triangle_mean GivenDegreeSeq.MLE.triangle_integral_degree_eq_dbar

#print axioms solution

