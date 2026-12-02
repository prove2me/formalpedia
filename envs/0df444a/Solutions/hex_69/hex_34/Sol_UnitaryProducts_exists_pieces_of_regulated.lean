-- Prove2me | solution 1 for UnitaryProducts.exists_pieces_of_regulated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:23.621015+00:00
-- url     : https://prove2.me/submissions/c3e69cf1-c374-479e-a61b-1f3b6b5f12b0

module
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
public import Theorems.hex_f3.hex_19.Thm_UnitaryProducts_exists_local_osc_of_regulated
public import Theorems.hex_cd.hex_b1.Thm_UnitaryProducts_exists_switchTime_of_finset
public import Theorems.hex_72.hex_4f.Thm_UnitaryProducts_switchTime_mono
public import Theorems.hex_0e.hex_05.Thm_UnitaryProducts_switchTime_succ
public import Theorems.hex_c7.hex_4f.Thm_UnitaryProducts_switchTime_zero


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ} (hT : 0 ≤ T) (hH : Regulated H 0 T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (τ : ℕ → ℝ) (c : ℕ → ℝ), (∀ j, 0 < τ j) ∧ switchTime τ m = T ∧
      (∀ j < m, c j ∈ Icc 0 T) ∧
      (∀ j < m, ∀ t ∈ Ioo (switchTime τ j) (switchTime τ (j + 1)), ‖H t - H (c j)‖ ≤ ε) := by
  classical
  -- Step 1: every t ∈ [0, T] has one-sided neighbourhoods of radius δ(t) where H oscillates by
  -- at most ε; finitely many of the intervals (t - δ(t), t + δ(t)) cover [0, T].
  choose! δ hδpos hδ using fun t (ht : t ∈ Icc 0 T) ↦ exists_local_osc_of_regulated hH hε ht
  obtain ⟨F, hFsub, hcover⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).elim_nhds_subcover
    (fun t ↦ Ioo (t - δ t) (t + δ t))
    (fun t ht ↦ Ioo_mem_nhds (by linarith [hδpos t ht]) (by linarith [hδpos t ht]))
  -- Step 2: cut [0, T] at 0, T, the cover's centres and the ends of its intervals.
  set S : Finset ℝ := insert 0 (insert T (F ∪ F.image (fun t ↦ min (t + δ t) T)
    ∪ F.image (fun t ↦ max (t - δ t) 0))) with hSdef
  have hS : ∀ x ∈ S, x ≤ T := by
    intro x hx
    simp only [hSdef, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | (hx | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    exacts [hT, le_rfl, (hFsub x hx).2, min_le_right _ _,
      max_le (by linarith [(hFsub t ht).2, hδpos t (hFsub t ht)]) hT]
  obtain ⟨n, τ, hτ, hsw, hgap, -⟩ := exists_switchTime_of_finset hT
    (by simp [hSdef]) (by simp [hSdef]) hS
  have hmono := switchTime_mono fun j ↦ (hτ j).le
  have hlt : ∀ j, switchTime τ j < switchTime τ (j + 1) := fun j ↦ by
    rw [switchTime_succ]; linarith [hτ j]
  have hlo : ∀ j, 0 ≤ switchTime τ j := fun j ↦ by
    simpa [switchTime_zero] using hmono (Nat.zero_le j)
  have hhi : ∀ j < n, switchTime τ (j + 1) ≤ T := fun j hj ↦ hsw ▸ hmono hj
  -- Step 3: sample each piece at its midpoint p. The centre x of a cover interval containing p
  -- is not inside the piece, so the piece lies in one one-sided neighbourhood of x.
  refine ⟨n, τ, fun j ↦ (switchTime τ j + switchTime τ (j + 1)) / 2, hτ, hsw, fun j hj ↦
    ⟨by linarith [hlo j, hlt j], by linarith [hhi j hj, hlt j]⟩, fun j hj t ht ↦ ?_⟩
  set a := switchTime τ j
  set b := switchTime τ (j + 1)
  set p := (a + b) / 2
  have hab := hlt j
  have hp : p ∈ Ioo a b := ⟨by simp only [p]; linarith, by simp only [p]; linarith⟩
  have hpT : p ∈ Icc 0 T := ⟨by linarith [hlo j, hp.1], by linarith [hhi j hj, hp.2]⟩
  have hbT := hhi j hj
  have ha0 := hlo j
  obtain ⟨x, hxF, hpx⟩ := mem_iUnion₂.mp (hcover hpT)
  have hxI := hFsub x hxF
  have hxS : x ∈ S := by simp [hSdef, hxF]
  have hxab := hgap j hj x hxS
  rcases le_or_gt x a with hxa | hxa
  · -- the piece lies to the right of `x`
    have hmS : min (x + δ x) T ∈ S := by
      simp only [hSdef, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr (Or.inl (Or.inr ⟨x, hxF, rfl⟩)))
    have hmab := hgap j hj _ hmS
    have hma : a < min (x + δ x) T := lt_min (by linarith [hpx.2, hp.1]) (by linarith)
    have hbm : b ≤ min (x + δ x) T := le_of_not_gt fun hcon ↦ hmab ⟨hma, hcon⟩
    have hbx : b ≤ x + δ x := hbm.trans (min_le_left _ _)
    have hsub : ∀ y ∈ Ioo a b, y ∈ Ioo x (x + δ x) := fun y hy ↦
      ⟨lt_of_le_of_lt hxa hy.1, lt_of_lt_of_le hy.2 hbx⟩
    exact (hδ x hxI).1 (by linarith) t (hsub t ht) p (hsub p hp)
  · -- the piece lies to the left of `x`
    have hbx : b ≤ x := le_of_not_gt fun hcon ↦ hxab ⟨hxa, hcon⟩
    have hmS : max (x - δ x) 0 ∈ S := by
      simp only [hSdef, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr (Or.inr ⟨x, hxF, rfl⟩))
    have hmab := hgap j hj _ hmS
    have hmb : max (x - δ x) 0 < b := max_lt (by linarith [hpx.1, hp.2]) (by linarith)
    have ham : max (x - δ x) 0 ≤ a := le_of_not_gt fun hcon ↦ hmab ⟨hcon, hmb⟩
    have hax : x - δ x ≤ a := (le_max_left _ _).trans ham
    have hsub : ∀ y ∈ Ioo a b, y ∈ Ioo (x - δ x) x := fun y hy ↦
      ⟨lt_of_le_of_lt hax hy.1, lt_of_lt_of_le hy.2 hbx⟩
    exact (hδ x hxI).2 (by linarith) t (hsub t ht) p (hsub p hp)
end UnitaryProducts
