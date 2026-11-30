-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_solvable
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T13:17:41.266311+00:00
-- url     : https://prove2.me/submissions/1f806bff-7fd0-4313-8498-a97ca78aafc8

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_40.hex_48.Thm_FiniteEnergyPlane_disk_riemannHilbert_sum_smul
import Theorems.hex_b0.hex_9d.Thm_FiniteEnergyPlane_disk_riemannHilbert_eq_zero_of_zeros
import Theorems.hex_56.hex_8d.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_interpolating



/-! Sketch of `disk_riemannHilbert_solvable` over three published children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem disk_riemannHilbert_solvable_aux (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A (closedBall 0 1))
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (hk : HasLoopWind φ k) :
    let Sol : (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun f w =>
      ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = f z) ∧
      ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t
    (∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (closedBall 0 1) → ∃ w, Sol f w) ∧
      (∃ b : Fin (2 * k + 1) → ℂ → ℂ, (∀ i, Sol 0 (b i)) ∧ ∀ w, Sol 0 w →
        ∃! a : Fin (2 * k + 1) → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, w z = ∑ i, a i • b i z) ∧
      (k = 0 → ∀ w, Sol 0 w → (∃ z ∈ closedBall (0 : ℂ) 1, w z = 0) →
        ∀ z ∈ closedBall (0 : ℂ) 1, w z = 0) := by
  intro Sol
  have hφ0 : φ 0 ≠ 0 := hk.2.2.1 0
  have h1 : ccwLoop 1 0 = 1 := by simp [ccwLoop]
  have h1D : ccwLoop 1 0 ∈ closedBall (0 : ℂ) 1 := by simp [h1]
  have h1S : ccwLoop 1 0 ∈ sphere (0 : ℂ) 1 := by simp [h1]
  -- the homogeneous solutions vanishing at enough points vanish on `D`
  have hU := fun w (hw : Sol 0 w) => disk_riemannHilbert_eq_zero_of_zeros A hA φ hφ k hk w hw.1
    hw.2.1 hw.2.2
  -- `k` distinct interior points
  let z : Fin k → ℂ := fun j => ((((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) : ℝ)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hzinj : Function.Injective z := by
    intro i j h
    have h' : (((i : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = (((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) :=
      Complex.ofReal_injective h
    rw [div_left_inj' hk1.ne', add_left_inj] at h'
    exact Fin.ext (by exact_mod_cast h')
  have hzD : ∀ j, z j ∈ ball (0 : ℂ) 1 := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 < (k : ℝ) + 1 := by
      have := j.2
      have : ((j : ℕ) : ℝ) < k := by exact_mod_cast this
      linarith
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_lt_one hk1]
    exact hj
  have hX := fun f hf c r =>
    disk_riemannHilbert_exists_interpolating A hA φ hφ k hk f hf z hzinj hzD c r
  refine ⟨fun f hf => ?_, ?_, ?_⟩
  · obtain ⟨w, hw1, hw2, hw3, -⟩ := hX f hf 0 0
    exact ⟨w, hw1, hw2, hw3⟩
  · -- index the basis by `(Fin 2 × Fin k) ⊕ Fin 1`
    let e : (Fin 2 × Fin k) ⊕ Fin 1 ≃ Fin (2 * k + 1) :=
      (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
    let data : (Fin 2 × Fin k) ⊕ Fin 1 → (Fin k → ℂ) × ℝ := fun x =>
      match x with
      | Sum.inl (p, j) => (Pi.single j (if p = 0 then 1 else Complex.I), 0)
      | Sum.inr _ => (0, 1)
    choose B hB using fun x => hX (fun _ => 0) contDiffOn_const (data x).1 (data x).2
    let b : Fin (2 * k + 1) → ℂ → ℂ := fun i => B (e.symm i)
    have hb : ∀ i, Sol 0 (b i) := fun i =>
      ⟨(hB _).1, (hB _).2.1, (hB _).2.2.1⟩
    -- values of a combination at the interpolation points
    have hev : ∀ a : Fin (2 * k + 1) → ℝ,
        (∀ j, ∑ i, a i • b i (z j) =
          (a (e (Sum.inl (0, j))) : ℂ) + a (e (Sum.inl (1, j))) * Complex.I) ∧
        ∑ i, a i • b i (ccwLoop 1 0) = a (e (Sum.inr 0)) • φ 0 := by
      intro a
      refine ⟨fun j => ?_, ?_⟩
      · rw [← e.sum_comp]
        simp only [b, Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_two, (hB _).2.2.2.1, data]
        simp [Pi.single_apply, Complex.real_smul]
      · rw [← e.sum_comp]
        simp only [b, Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_two, (hB _).2.2.2.2, data]
        simp [smul_smul]
    refine ⟨b, hb, fun w hw => ?_⟩
    obtain ⟨ρ, hρ⟩ := hw.2.2 0
    let g : (Fin 2 × Fin k) ⊕ Fin 1 → ℝ := fun x =>
      match x with
      | Sum.inl (p, j) => if p = 0 then (w (z j)).re else (w (z j)).im
      | Sum.inr _ => ρ
    let a₀ : Fin (2 * k + 1) → ℝ := fun i => g (e.symm i)
    have ha₀ : ∀ x, a₀ (e x) = g x := fun x => by simp [a₀]
    refine ⟨a₀, ?_, ?_⟩
    · -- `w - ∑ a₀ i • b i` is a homogeneous solution vanishing at `2k + 1` conditions
      let b' : Option (Fin (2 * k + 1)) → ℂ → ℂ := fun o => o.elim w b
      let a' : Option (Fin (2 * k + 1)) → ℝ := fun o => o.elim 1 fun i => -a₀ i
      have hb' : ∀ o, Sol 0 (b' o) := fun o => by cases o <;> simp [b', hw, hb]
      have hv := disk_riemannHilbert_sum_smul A φ b' a' hb'
      have hvdef : (fun ζ => ∑ o, a' o • b' o ζ) = fun ζ => w ζ - ∑ i, a₀ i • b i ζ := by
        funext ζ
        simp [a', b', Fintype.sum_option, sub_eq_add_neg, ← Finset.sum_neg_distrib, neg_smul]
      have hv' : Sol 0 (fun ζ => w ζ - ∑ i, a₀ i • b i ζ) := by
        rw [← hvdef]; exact ⟨hv.1, hv.2.1, hv.2.2⟩
      have hzero := hU _ hv' (Finset.univ.image z) {ccwLoop 1 0}
        (by simpa using hzD) (by simpa using h1S)
        (by rw [Finset.card_image_of_injective _ hzinj]; simp)
        (by
          intro ζ hζ
          rcases Finset.mem_union.1 hζ with hζ | hζ
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hζ
            rw [(hev a₀).1 j, ha₀, ha₀]
            simp [g, Complex.re_add_im]
          · rw [Finset.mem_singleton.1 hζ, (hev a₀).2, ha₀]
            simp [g, hρ])
      intro ζ hζ
      exact sub_eq_zero.1 (hzero ζ hζ)
    · intro a ha
      funext i
      obtain ⟨x, rfl⟩ := e.surjective i
      rw [ha₀]
      rcases x with ⟨p, j⟩ | u
      · have hj := (ha (z j) (ball_subset_closedBall (hzD j))).trans ((hev a).1 j)
        fin_cases p
        · simpa [g] using (congrArg Complex.re hj).symm
        · simpa [g] using (congrArg Complex.im hj).symm
      · have hu : u = 0 := Subsingleton.elim _ _
        subst hu
        have hj := (ha _ h1D).trans (hev a).2
        rw [hρ] at hj
        exact (smul_left_injective ℝ hφ0 hj).symm
  · rintro rfl w hw ⟨ζ, hζD, hζ⟩
    rcases (mem_closedBall_zero_iff.1 hζD).lt_or_eq with hlt | heq
    · exact hU w hw {ζ} ∅ (by simpa using hlt) (by simp) (by simp)
        (by simpa using hζ)
    · exact hU w hw ∅ {ζ} (by simp) (by simpa using heq) (by simp)
        (by simpa using hζ)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A (closedBall 0 1))
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (hk : HasLoopWind φ k) :
    let Sol : (ℂ → ℂ) → (ℂ → ℂ) → Prop := fun f w =>
      ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z + A z (w z) = f z) ∧
      ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • φ t
    (∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (closedBall 0 1) → ∃ w, Sol f w) ∧
      (∃ b : Fin (2 * k + 1) → ℂ → ℂ, (∀ i, Sol 0 (b i)) ∧ ∀ w, Sol 0 w →
        ∃! a : Fin (2 * k + 1) → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, w z = ∑ i, a i • b i z) ∧
      (k = 0 → ∀ w, Sol 0 w → (∃ z ∈ closedBall (0 : ℂ) 1, w z = 0) →
        ∀ z ∈ closedBall (0 : ℂ) 1, w z = 0) :=
  disk_riemannHilbert_solvable_aux A hA φ hφ k hk
