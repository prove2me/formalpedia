-- Prove2me | solution 1 for MaxWeightInstab.rho_mem_subcritical
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:33:00.84615+00:00
-- url     : https://prove2.me/submissions/f929077b-6c18-44d7-8f54-5387b752b2cb

import Mathlib
import Definitions.hex_87.hex_c3.Def_MaxWeightInstab_rho
import Definitions.hex_c6.hex_b1.Def_MaxWeightInstab_subcriticalRegion
import Definitions.hex_52.hex_a6.Def_MaxWeightInstab_rRho

open MaxWeightInstab

private def capacity {J : ℕ} (ν : ℕ) (i : Fin (J + 1)) : ℕ :=
  if i = 0 then 1 else ν

-- The idle schedule and the schedules devoting one station to just one queue.
private def serve {J : ℕ} (ν : ℕ) (k : Option (Fin (J + 1))) (i : Fin (J + 1)) : ℕ :=
  if k = some i then capacity ν i else 0

private lemma serve_feasible {J : ℕ} (ν : ℕ) (k : Option (Fin (J + 1))) :
    ν * serve ν k 0 + ∑ j : Fin J, serve ν k j.succ ≤ ν := by
  cases k with
  | none => simp [serve]
  | some i =>
    cases i using Fin.cases with
    | zero => simp [serve, capacity, Ne.symm (Fin.succ_ne_zero _)]
    | succ j => simp [serve, capacity]

private def stationOpen (J ν : ℕ) : Set (Fin (J + 1) → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ (∑ i, x i / (capacity ν i : ℝ)) < 1}

private lemma isOpen_stationOpen (J ν : ℕ) : IsOpen (stationOpen J ν) := by
  rw [stationOpen, Set.ofPred_and, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter ?_
  exact isOpen_lt (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).div_const _) continuous_const

private def stationVertices (J ν : ℕ) : Set (Fin (J + 1) → ℝ) :=
  Set.range (fun k : Option (Fin (J + 1)) => fun i => (serve ν k i : ℝ))

private lemma station_subset {J ν : ℕ} (hν : 0 < ν) :
    stationOpen J ν ⊆ convexHull ℝ (stationVertices J ν) := by
  rintro x ⟨hx, hload⟩
  let p (i : Fin (J + 1)) := x i / (capacity ν i : ℝ)
  let w (k : Option (Fin (J + 1))) := k.elim (1 - ∑ i, p i) p
  have hc (i : Fin (J + 1)) : 0 < (capacity ν i : ℝ) := by
    unfold capacity
    split <;> positivity
  refine mem_convexHull_of_exists_fintype w (fun k i => (serve ν k i : ℝ))
    ?_ ?_ (fun k => ⟨k, rfl⟩) ?_
  · rintro (_ | i)
    · exact sub_nonneg.mpr hload.le
    · exact (div_pos (hx i) (hc i)).le
  · simp [Fintype.sum_option, w]
  · funext i
    simp [Finset.sum_apply, serve, w, p, mul_ite,
      div_mul_cancel₀ _ (hc i).ne']

private lemma station_rho (J ν : ℕ) (a : ℝ) (hν : 0 < ν) (ha : 0 < a)
    (h4 : rRho a ν < 1) :
    (fun i : Fin (J + 1) => Fin.cases (motive := fun _ => ℝ) a (fun _ => a / J) i) ∈
      stationOpen J ν := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j =>
      have hJ : 0 < J := Nat.zero_le j.val |>.trans_lt j.isLt
      exact div_pos ha (by exact_mod_cast hJ)
  · simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, capacity,
      Fin.succ_ne_zero, if_false, if_true, Nat.cast_one, div_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine lt_of_le_of_lt ?_ h4
    unfold rRho
    by_cases hJ : J = 0
    · simp [hJ, mul_add]
      positivity
    · have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ
      apply le_of_eq
      field_simp

theorem solution (J ν : ℕ) (a : ℝ) (hν : 0 < ν) (ha : 0 < a) (h4 : rRho a ν < 1) :
    rho a J ∈ subcriticalRegion J ν := by
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin (J + 1)) (Fin (J + 1)) ℝ ℝ
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have ho := isOpen_stationOpen J ν
  have hr := station_rho J ν a hν ha h4
  refine mem_interior.mpr ⟨e ⁻¹' (stationOpen J ν ×ˢ stationOpen J ν), ?_,
    (ho.prod ho).preimage he, hr, hr⟩
  intro x hx
  have hp : e x ∈ convexHull ℝ (stationVertices J ν ×ˢ stationVertices J ν) :=
    mk_mem_convexHull_prod (station_subset hν hx.1) (station_subset hν hx.2)
  have hm := Set.mem_image_of_mem e.symm.toLinearMap hp
  rw [LinearMap.image_convexHull] at hm
  change e.symm (e x) ∈ _ at hm
  rw [e.symm_apply_apply] at hm
  refine convexHull_mono ?_ hm
  rintro _ ⟨⟨u, v⟩, ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩, rfl⟩
  refine ⟨Sum.elim (serve ν k) (serve ν l), ⟨serve_feasible ν k, serve_feasible ν l⟩, ?_⟩
  funext q
  cases q <;> rfl
