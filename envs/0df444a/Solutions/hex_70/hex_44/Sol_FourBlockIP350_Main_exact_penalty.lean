-- Prove2me | solution 1 for FourBlockIP350.Main.exact_penalty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:23.174294+00:00
-- url     : https://prove2.me/submissions/82d87a46-5dc8-4eff-8118-1f3bb775917c

import Mathlib
import Definitions.hex_21.hex_b7.Def_FourBlockIP350_Main_Penalty

namespace FourBlockIP350.Main.PEN1

open scoped BigOperators

/-! ### Reusable helper lemmas (PEN1) -/

variable {k n : ℕ}

theorem lower_eq_some (I : FourBlock k n) (hF : FiniteBounds I) (j : BlockCol k n) :
    I.lower j = some (lo I j) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hF.1 j)
  simp [lo, ha]

theorem upper_eq_some (I : FourBlock k n) (hF : FiniteBounds I) (j : BlockCol k n) :
    I.upper j = some (hi I j) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hF.2 j)
  simp [hi, ha]

theorem inBounds_iff (I : FourBlock k n) (hF : FiniteBounds I) (z : BlockCol k n → ℤ) :
    InBounds I.lower I.upper z ↔ ∀ j, lo I j ≤ z j ∧ z j ≤ hi I j := by
  constructor
  · rintro ⟨h1, h2⟩ j
    exact ⟨h1 j _ (lower_eq_some I hF j), h2 j _ (upper_eq_some I hF j)⟩
  · intro h
    refine ⟨fun j a ha => ?_, fun j a ha => ?_⟩
    · rw [lower_eq_some I hF j] at ha
      cases ha; exact (h j).1
    · rw [upper_eq_some I hF j] at ha
      cases ha; exact (h j).2

/-- The 4-block matrix applied to a joined point splits into global and local parts. -/
theorem program_mulVec_join (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    I.program.matrix.mulVec (joinPoint x y) = I.Z.mulVec x + I.localPart.matrix.mulVec y := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_prod_type (f := fun j : LocalCol k n =>
    I.localPart.matrix r j * y j)]
  rfl

theorem joinPoint_split (w : BlockCol k n → ℤ) :
    w = joinPoint (fun j => w (none, j)) (fun p : LocalCol k n => w (some p.1, p.2)) := by
  funext ⟨o, j⟩
  cases o <;> rfl

theorem residual_eq_zero_iff (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ) :
    residual I x y = 0 ↔ I.program.matrix.mulVec (joinPoint x y) = I.program.rhs := by
  rw [program_mulVec_join]
  show I.b - I.Z.mulVec x - I.localPart.matrix.mulVec y = 0 ↔ _ = I.b
  constructor
  · intro h; rw [sub_sub, sub_eq_zero] at h; exact h.symm
  · intro h; rw [← h]; abel

theorem penalized_of_residual_zero (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ)
    (h : residual I x y = 0) : penalized I x y = Objective I.program (joinPoint x y) := by
  simp [penalized, h]

theorem variation_nonneg (I : FourBlock k n) (hbox : GoodBox I) : 0 ≤ variation I := by
  unfold variation
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hbox.2 j))

/-- Objective values of two points of the product box differ by at most `W = variation I`. -/
theorem objective_sub_le (I : FourBlock k n) (z z' : BlockCol k n → ℤ)
    (hz : ∀ j, lo I j ≤ z j ∧ z j ≤ hi I j) (hz' : ∀ j, lo I j ≤ z' j ∧ z' j ≤ hi I j) :
    Objective I.program z' - Objective I.program z ≤ variation I := by
  unfold Objective variation
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  show I.c j * z' j - I.c j * z j ≤ |I.c j| * (hi I j - lo I j)
  have h1 : |z' j - z j| ≤ hi I j - lo I j := by
    rw [abs_sub_le_iff]; constructor <;> linarith [hz j, hz' j]
  calc I.c j * z' j - I.c j * z j = I.c j * (z' j - z j) := by ring
    _ ≤ |I.c j * (z' j - z j)| := le_abs_self _
    _ = |I.c j| * |z' j - z j| := abs_mul _ _
    _ ≤ |I.c j| * (hi I j - lo I j) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem joinPoint_box (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ)
    (hx : GlobalBox I x) (hy : LocalBox I y) :
    ∀ j, lo I j ≤ joinPoint x y j ∧ joinPoint x y j ≤ hi I j := by
  rintro ⟨o, j⟩
  cases o with
  | none => exact hx j
  | some i => exact hy (i, j)

/-- The finite local box as a finset. -/
noncomputable def localFinset (I : FourBlock k n) : Finset (LocalCol k n → ℤ) :=
  Fintype.piFinset fun j => Finset.Icc (lo I (some j.1, j.2)) (hi I (some j.1, j.2))

theorem mem_localFinset (I : FourBlock k n) (y : LocalCol k n → ℤ) :
    y ∈ localFinset I ↔ LocalBox I y := by
  simp [localFinset, Fintype.mem_piFinset, LocalBox]

theorem F_le_penalized (I : FourBlock k n) (x : ZVec k) (y : LocalCol k n → ℤ)
    (hy : LocalBox I y) : F I x ≤ ((penalized I x y : ℝ) : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

/-- Part 1 of Lemma 3.1: the inner minimum is attained (hence `F` is finite). -/
theorem exists_attains (I : FourBlock k n) (hbox : GoodBox I) (x : ZVec k) :
    ∃ y, Attains I x y := by
  have hne : (localFinset I).Nonempty :=
    ⟨fun j => lo I (some j.1, j.2), (mem_localFinset I _).2 fun j => ⟨le_rfl, hbox.2 _⟩⟩
  obtain ⟨y0, hy0, hmin⟩ := Finset.exists_min_image (localFinset I) (penalized I x) hne
  have hy0' := (mem_localFinset I y0).1 hy0
  refine ⟨y0, hy0', le_antisymm (F_le_penalized I x y0 hy0') (le_sInf ?_)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (Int.cast_le.mpr (hmin y ((mem_localFinset I y).2 hy)))

/-- `F` takes an integer value at every point (under `GoodBox`). -/
theorem F_eq_int (I : FourBlock k n) (hbox : GoodBox I) (x : ZVec k) :
    ∃ t : ℤ, F I x = ((t : ℝ) : EReal) := by
  obtain ⟨y, hy⟩ := exists_attains I hbox x
  exact ⟨_, hy.2⟩

theorem feasible_split (I : FourBlock k n) (hbox : GoodBox I) (w : BlockCol k n → ℤ)
    (hw : Feasible I.program w) :
    ∃ x y, w = joinPoint x y ∧ GlobalBox I x ∧ LocalBox I y ∧ residual I x y = 0 := by
  refine ⟨_, _, joinPoint_split w, ?_, ?_, ?_⟩
  · intro j; exact (inBounds_iff I hbox.1 w).1 hw.2 (none, j)
  · intro j; exact (inBounds_iff I hbox.1 w).1 hw.2 (some j.1, j.2)
  · rw [residual_eq_zero_iff, ← joinPoint_split w]; exact hw.1

theorem feasible_of (I : FourBlock k n) (hbox : GoodBox I) (x : ZVec k) (y : LocalCol k n → ℤ)
    (hx : GlobalBox I x) (hy : LocalBox I y) (hr : residual I x y = 0) :
    Feasible I.program (joinPoint x y) :=
  ⟨(residual_eq_zero_iff I x y).1 hr, (inBounds_iff I hbox.1 _).2 (joinPoint_box I x y hx hy)⟩

/-! ### Lemma 3.1 -/

theorem exact_penalty_main (I : FourBlock k n) (hbox : GoodBox I) :
    (∀ x : ZVec k, ∃ y : LocalCol k n → ℤ, Attains I x y) ∧
    ∀ xstar : ZVec k, GlobalBox I xstar →
      (∀ x, GlobalBox I x → F I xstar ≤ F I x) →
      ∀ ystar, Attains I xstar ystar →
        ((∃ z, Feasible I.program z) ↔
          residual I xstar ystar = 0 ∧ LocalBox I ystar) ∧
        ((∃ z, Feasible I.program z) → Optimal I.program (joinPoint xstar ystar)) := by
  refine ⟨exists_attains I hbox, ?_⟩
  intro xs hxs hmin ys hys
  -- the minimal penalized value is at most the objective of any feasible point
  have key : ∀ w, Feasible I.program w → penalized I xs ys ≤ Objective I.program w := by
    intro w hw
    obtain ⟨x, y, rfl, hx, hy, hr⟩ := feasible_split I hbox w hw
    have h1 : ((penalized I xs ys : ℝ) : EReal) ≤ ((penalized I x y : ℝ) : EReal) := by
      rw [← hys.2]; exact (hmin x hx).trans (F_le_penalized I x y hy)
    rw [← penalized_of_residual_zero I x y hr]
    exact Int.cast_le.mp (EReal.coe_le_coe_iff.mp h1)
  have hres : (∃ z, Feasible I.program z) → residual I xs ys = 0 := by
    rintro ⟨w, hw⟩
    by_contra hne
    obtain ⟨r, hr⟩ : ∃ r, residual I xs ys r ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hS : 1 ≤ ∑ r, |residual I xs ys r| :=
      le_trans (Int.one_le_abs hr)
        (Finset.single_le_sum (f := fun r => |residual I xs ys r|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ r))
    have hW := variation_nonneg I hbox
    have hK : penaltyCoefficient I ≤ penaltyCoefficient I * ∑ r, |residual I xs ys r| := by
      have : 0 ≤ penaltyCoefficient I := by unfold penaltyCoefficient; linarith
      nlinarith
    obtain ⟨x, y, rfl, hx, hy, _⟩ := feasible_split I hbox w hw
    have hv := objective_sub_le I (joinPoint xs ys) (joinPoint x y)
      (joinPoint_box I xs ys hxs hys.1) (joinPoint_box I x y hx hy)
    have hk := key _ hw
    unfold penalized at hk
    unfold penaltyCoefficient at hK hk
    linarith
  refine ⟨⟨fun h => ⟨hres h, hys.1⟩, fun h => ⟨_, feasible_of I hbox xs ys hxs h.2 h.1⟩⟩, ?_⟩
  intro h
  have h0 := hres h
  refine ⟨feasible_of I hbox xs ys hxs hys.1 h0, fun w hw => ?_⟩
  rw [← penalized_of_residual_zero I xs ys h0]
  exact key w hw

end FourBlockIP350.Main.PEN1

open FourBlockIP350.Main in
theorem solution {k n : ℕ} (_hk : 0 < k) (_hn : 0 < n)
    (I : FourBlock k n) (hbox : GoodBox I) :
    (∀ x : ZVec k, ∃ y : LocalCol k n → ℤ, Attains I x y) ∧
    ∀ xstar : ZVec k, GlobalBox I xstar →
      (∀ x, GlobalBox I x → F I xstar ≤ F I x) →
      ∀ ystar, Attains I xstar ystar →
        ((∃ z, Feasible I.program z) ↔
          residual I xstar ystar = 0 ∧ LocalBox I ystar) ∧
        ((∃ z, Feasible I.program z) → Optimal I.program (joinPoint xstar ystar)) :=
  FourBlockIP350.Main.PEN1.exact_penalty_main I hbox
