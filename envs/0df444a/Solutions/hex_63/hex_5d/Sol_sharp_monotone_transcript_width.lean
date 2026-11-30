-- Prove2me | solution 1 for sharp_monotone_transcript_width
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:39:51.50014+00:00
-- url     : https://prove2.me/submissions/452a97f2-bc32-48de-8c02-06dc85386054

import Definitions.hex_8f.hex_ef.Def_B66S0306
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace MonotoneTranscript

private noncomputable def uniform (m : ℕ) : Mesh m where
  gap := fun _ => 1/(m+1 : ℝ)
  nonneg := fun _ => by positivity
  total := by simp; push_cast; field_simp

private theorem affineBound {m : ℕ} (x : Mesh m) : 1/(m+1 : ℝ) ≤ width x x := by
  have h := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=x.gap)
  rw [x.total] at h
  rw [div_le_iff₀ (by positivity : 0 < (m+1 : ℝ))]
  simpa [width, pow_two, mul_comm] using h

private theorem uniformBound {m : ℕ} (y : Mesh m) : width (uniform m) y = 1/(m+1 : ℝ) := by
  unfold width uniform
  rw [← Finset.mul_sum, y.total, mul_one]

private theorem areaBetween {m : ℕ} (x y : Mesh m) :
    Set.range (area x y) = Set.Icc (area x y (fun _ => ⟨0,by constructor <;> norm_num⟩))
      (area x y (fun _ => ⟨1,by constructor <;> norm_num⟩)) ∧
    area x y (fun _ => ⟨1,by constructor <;> norm_num⟩) -
      area x y (fun _ => ⟨0,by constructor <;> norm_num⟩) = width x y := by
  let z : Set.Icc (0:ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let o : Set.Icc (0:ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
  let lo := area x y (fun _ => z)
  have hconst (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : area x y (fun _ => ⟨t,ht⟩) = lo + t * width x y := by
    dsimp only [lo,area,width]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro _ _
    change _ * (_ + t * _) = _ * (_ + 0 * _) + _
    ring
  have hi : area x y (fun _ => o) = lo + width x y := by simpa [o] using hconst 1 o.property
  have hwidth : 0 ≤ width x y := Finset.sum_nonneg (fun j _ => mul_nonneg (x.nonneg j) (y.nonneg j))
  change Set.range (area x y) = Set.Icc lo (area x y (fun _ => o)) ∧ area x y (fun _ => o)-lo=width x y
  refine ⟨?_,by rw [hi]; ring⟩
  ext v
  constructor
  · rintro ⟨f,rfl⟩
    constructor <;> apply Finset.sum_le_sum <;> intro j _ <;> apply mul_le_mul_of_nonneg_left _ (x.nonneg j)
    · exact add_le_add_right (mul_le_mul_of_nonneg_right (f j).property.1 (y.nonneg j)) _
    · exact add_le_add_right (mul_le_mul_of_nonneg_right (f j).property.2 (y.nonneg j)) _
  · intro hv
    rw [hi] at hv
    have h₀ := hv.1
    have h₁ := hv.2
    by_cases e : width x y = 0
    · exact ⟨fun _ => z, by change lo=v; linarith⟩
    · have hpos := lt_of_le_of_ne hwidth (Ne.symm e)
      have ht : (v-lo)/width x y∈Set.Icc (0:ℝ) 1 := by
        exact ⟨div_nonneg (by linarith) hwidth,(div_le_iff₀ hpos).mpr (by linarith)⟩
      refine ⟨fun _ => ⟨_,ht⟩,?_⟩
      rw [hconst _ ht,div_mul_cancel₀ _ e]; ring

private theorem optimal {I : Type*} [Fintype I] (W : I → ℝ) (q : ℕ) :
    ∃ b : Budget I q,∀ b' : Budget I q, objective W b≤objective W b' := by
  classical
  let choices : Finset (I → Fin (q+1)) := Finset.univ.filter (fun a => (∑ i,(a i:ℕ))≤q)
  let funCost := fun a : I → Fin (q+1) => ∑ i,W i/((a i:ℕ)+1:ℝ)
  obtain ⟨best,hbest,hmin⟩ := Finset.exists_min_image choices funCost ⟨fun _ => 0,by simp [choices]⟩
  refine ⟨⟨best,(Finset.mem_filter.mp hbest).2⟩,fun other => ?_⟩
  exact hmin other.count (Finset.mem_filter.mpr ⟨Finset.mem_univ _,other.bound⟩)

end MonotoneTranscript

open MonotoneTranscript

theorem solution {I : Type*} [Fintype I] (W : I → ℝ) (hW : ∀ i,0≤W i) (q : ℕ) :
    (∀ (k : ℕ) (x y : Mesh k),
      Set.range (area x y) = Set.Icc (area x y (fun _ => ⟨0,by constructor <;> norm_num⟩))
        (area x y (fun _ => ⟨1,by constructor <;> norm_num⟩)) ∧
      area x y (fun _ => ⟨1,by constructor <;> norm_num⟩) -
        area x y (fun _ => ⟨0,by constructor <;> norm_num⟩) = width x y) ∧
    (∃ b : Budget I q,
      (∀ b' : Budget I q,objective W b≤objective W b') ∧
      (∀ (b' : Budget I q) (x : (i : I) → Mesh (b'.count i)),
        objective W b≤jointWidth W b' x x) ∧
      (∃ x : (i : I) → Mesh (b.count i),∀ y : (i : I) → Reply (b.count i),
        jointWidth W b x y=objective W b)) := by
  refine ⟨fun _ x y => areaBetween x y,?_⟩
  obtain ⟨b,hb⟩ := optimal W q
  refine ⟨b,hb,fun b' x => (hb b').trans ?_,⟨fun i => uniform (b.count i),?_⟩⟩
  · apply Finset.sum_le_sum
    intro i _
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (affineBound (x i)) (hW i)
  · intro y
    apply Finset.sum_congr rfl
    intro i _
    simp [uniformBound,div_eq_mul_inv]
