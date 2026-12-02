-- Prove2me | solution 1 for JailletLu.m_symm
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T14:32:46.593158+00:00
-- url     : https://prove2.me/submissions/e88c767d-3d60-4059-8c8c-2aa76da6409f

import Mathlib
import Definitions.hex_5c.hex_64.Def_JailletLu_LP4Feasible
import Definitions.hex_5e.hex_dc.Def_JailletLu_IsAdmissibleOrder
import Definitions.hex_dd.hex_09.Def_JailletLu_mi
import Definitions.hex_71.hex_5e.Def_JailletLu_m

open JailletLu MeasureTheory Set

private theorem rotation_pair_measure (ρ : ℝ) (P Q : Set ℝ)
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    volume {x : ℝ | x ∈ Icc 0 ρ ∧ x ∈ P ∧ rot ρ x ∈ Q} =
      volume {x : ℝ | x ∈ Icc 0 ρ ∧ x ∈ Q ∧ rot ρ x ∈ P} := by
  let L (B C : Set ℝ) := (Ico 0 (ρ/2) ∩ B) ∩ (fun x : ℝ => x+ρ/2) ⁻¹' C
  let U (B C : Set ℝ) := (Ico (ρ/2) ρ ∩ B) ∩ (fun x : ℝ => x-ρ/2) ⁻¹' C
  have hsplit (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
      volume {x : ℝ | x ∈ Icc 0 ρ ∧ x ∈ B ∧ rot ρ x ∈ C} =
        volume (L B C) + volume (U B C) := by
    let S := {x : ℝ | x ∈ Icc 0 ρ ∧ x ∈ B ∧ rot ρ x ∈ C}
    have hset : S \ {ρ} = L B C ∪ U B C := by
      ext x
      simp only [S,L,U,mem_sdiff,mem_setOf_eq,mem_singleton_iff,mem_union,
        mem_inter_iff,mem_preimage,mem_Icc,mem_Ico]
      constructor
      · rintro ⟨⟨hx,hb,hc⟩,hne⟩
        by_cases hh : x < ρ/2
        · left
          rw [rot, if_pos hh] at hc
          exact ⟨⟨⟨hx.1,hh⟩,hb⟩,hc⟩
        · right
          rw [rot, if_neg hh] at hc
          exact ⟨⟨⟨le_of_not_gt hh,lt_of_le_of_ne hx.2 hne⟩,hb⟩,hc⟩
      · rintro (⟨⟨⟨hx,hh⟩,hb⟩,hc⟩ | ⟨⟨⟨hh,hx⟩,hb⟩,hc⟩)
        · have hlt : x < ρ := by linarith
          exact ⟨⟨⟨hx,hlt.le⟩,hb,by simpa only [rot,if_pos hh] using hc⟩,hlt.ne⟩
        · have hx0 : 0 ≤ x := by linarith
          exact ⟨⟨⟨hx0,hx.le⟩,hb,by simpa only [rot,if_neg (not_lt_of_ge hh)] using hc⟩,hx.ne⟩
    have hn : volume (S ∩ {ρ}) = 0 :=
      measure_mono_null inter_subset_right (by simp)
    have hd : Disjoint (L B C) (U B C) := by
      apply Set.disjoint_left.2
      intro x hx hy
      exact (not_lt_of_ge hy.1.1.1) hx.1.1.2
    have hU : MeasurableSet (U B C) :=
      (measurableSet_Ico.inter hB).inter ((measurable_id.sub measurable_const) hC)
    change volume S = _
    rw [← measure_sdiff_null' hn, hset, measure_union hd hU]
  have htrans (B C : Set ℝ) : volume (L B C) = volume (U C B) := by
    have he : L B C = (fun x : ℝ => x+ρ/2) ⁻¹' U C B := by
      ext x
      simp only [L,U,mem_inter_iff,mem_preimage,mem_Ico,add_sub_cancel_right]
      constructor
      · rintro ⟨⟨⟨h0,hh⟩,hb⟩,hc⟩
        exact ⟨⟨⟨by linarith,by linarith⟩,hc⟩,hb⟩
      · rintro ⟨⟨⟨h0,hh⟩,hc⟩,hb⟩
        exact ⟨⟨⟨by linarith,by linarith⟩,hb⟩,hc⟩
    rw [he]
    exact measure_preimage_add_right volume (ρ/2) (U C B)
  rw [hsplit P Q hP hQ, hsplit Q P hQ hP, htrans P Q, ← htrans Q P, add_comm]

theorem solution {A I : Type*} [Fintype A] [Fintype I] [DecidableEq A]
    (E : Set (A × I)) (r : I → ℝ) (hr : ∀ i, r i ≤ 1) (n : ℕ) (f : A → I → ℝ)
    (hf : LP4Feasible E r n f) (ord : I → List (Option A)) (hord : IsAdmissibleOrder E ord) :
    (∀ i (b c : Option A), mi r f ord i b c = mi r f ord i c b) ∧
      (∀ b c : Option A, m r f ord b c = m r f ord c b) := by
  have hJ (i : I) (b : Option A) : MeasurableSet (J r f ord i b) := by
    unfold J
    split_ifs
    · exact measurableSet_Icc
    · exact MeasurableSet.empty
  have hs (i : I) (b c : Option A) : mi r f ord i b c = mi r f ord i c b := by
    unfold mi
    exact congrArg ENNReal.toReal (rotation_pair_measure (r i) _ _ (hJ i b) (hJ i c))
  refine ⟨hs, ?_⟩
  intro b c
  unfold m
  exact Finset.sum_congr rfl (fun i _ => hs i b c)
