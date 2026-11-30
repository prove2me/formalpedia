-- Prove2me | solution 1 for InflMaxAdapt.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:43.651545+00:00
-- url     : https://prove2.me/submissions/35483ef5-bf66-44d3-be7f-dcd611ea364d

import Mathlib
import Definitions.hex_22.hex_72.Def_InflMaxAdapt_edgeProb
import Definitions.hex_02.hex_2e.Def_InflMaxAdapt_Conn
import Definitions.hex_da.hex_1b.Def_InflMaxAdapt_FinBern
import Theorems.hex_ba.hex_1b.Thm_InflMaxAdapt_Gladkov_prefix_bk
import Theorems.hex_fc.hex_94.Thm_InflMaxAdapt_Gladkov_dfs_exploration

namespace IMAEq2

open InflMaxAdapt InflMaxAdapt.FinBern

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Indicator as a real number. -/
noncomputable def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then (1 : ℝ) else 0 := by
  unfold ind; split_ifs <;> rfl

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  classical
  rw [ind_eq_ite, ind_eq_ite]
  by_cases hp : p
  · simp [hp, h hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  classical
  rw [ind_eq_ite, ind_eq_ite, ind_eq_ite]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ind_sq (p : Prop) : ind p * ind p = ind p := by
  classical
  rw [ind_eq_ite]; split_ifs <;> norm_num

theorem ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  classical
  rw [ind_eq_ite, ind_eq_ite, ind_eq_ite]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by
  rw [propext h]

/-- A stopping-set version of the Cauchy–Schwarz step in Gladkov's argument. -/
theorem cs_step (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (S : Finset ι → Finset ι)
    (hS : IsStopping S) (R A : Finset ι → Prop)
    (hR : ∀ C C', C ∩ S C = C' ∩ S C → (R C' ↔ R C)) :
    (∑ C, pw r C * ind (R C ∧ A C)) ^ 2 ≤
      (∑ C, pw r C * ind (R C)) *
        ∑ C, ∑ B, pw r C * pw r B * ind (R C ∧ A C ∧ A (splice (S C) C B)) := by
  -- g C = conditional probability of A given the revealed part
  set g : Finset ι → ℝ := fun C => ∑ B, pw r B * ind (A (splice (S C) C B)) with hg
  have hspl : ∀ C C' X, C ∩ S C = C' ∩ S C → splice (S C') C' X = splice (S C) C X := by
    intro C C' X h
    have hs : S C' = S C := hS C C' h
    rw [hs]
    unfold splice
    rw [← h]
  have hspl2 : ∀ C X X', X \ S C = X' \ S C → splice (S C) C X = splice (S C) C X' := by
    intro C X X' h
    unfold splice; rw [h]
  -- step 1
  have h1 : ∑ C, pw r C * ind (R C ∧ A C) = ∑ C, pw r C * (ind (R C) * g C) := by
    have := resample (r := r) hS (fun C X => ind (R C) * ind (A (splice (S C) C X)))
      (fun C C' X h => by
        show ind (R C') * ind (A (splice (S C') C' X)) = ind (R C) * ind (A (splice (S C) C X))
        rw [ind_congr (hR C C' h), hspl C C' X h])
      (fun C X X' h => by
        show ind (R C) * ind (A (splice (S C) C X)) = ind (R C) * ind (A (splice (S C) C X'))
        rw [hspl2 C X X' h])
    simp only [splice_self] at this
    simp_rw [ind_and]
    rw [this]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hg]; simp only
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    ring
  -- step 3
  have hgdet : ∀ C C', C ∩ S C = C' ∩ S C → g C' = g C := by
    intro C C' h
    simp only [hg]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hspl C C' B h]
  have h3 : ∑ C, pw r C * (ind (R C) * g C ^ 2) =
      ∑ C, ∑ B, pw r C * pw r B * ind (R C ∧ A C ∧ A (splice (S C) C B)) := by
    have := resample (r := r) hS (fun C X => ind (R C) * g C * ind (A (splice (S C) C X)))
      (fun C C' X h => by
        show ind (R C') * g C' * ind (A (splice (S C') C' X)) =
          ind (R C) * g C * ind (A (splice (S C) C X))
        rw [ind_congr (hR C C' h), hspl C C' X h, hgdet C C' h])
      (fun C X X' h => by
        show ind (R C) * g C * ind (A (splice (S C) C X)) =
          ind (R C) * g C * ind (A (splice (S C) C X'))
        rw [hspl2 C X X' h])
    simp only [splice_self] at this
    have e : ∀ C, pw r C * (ind (R C) * g C ^ 2) =
        pw r C * ∑ B, pw r B * (ind (R C) * g C * ind (A (splice (S C) C B))) := by
      intro C
      rw [hg]; simp only
      rw [sq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      ring
    simp_rw [e]
    rw [← this]
    refine Finset.sum_congr rfl fun C _ => ?_
    simp only [hg, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [ind_and, ind_and]
    ring
  rw [h1, ← h3]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun C _ => ?_) (fun C _ => ?_) (fun C _ => ?_)
  · exact mul_nonneg (pw_nonneg hr C) (ind_nonneg _)
  · exact mul_nonneg (pw_nonneg hr C) (mul_nonneg (ind_nonneg _) (sq_nonneg _))
  · apply le_of_eq
    have h2 : ind (R C) ^ 2 = ind (R C) := by rw [sq]; exact ind_sq _
    rw [← h2]; ring


theorem ite_eq_ind {p : Prop} {d : Decidable p} : @ite ℝ p d 1 0 = ind p := by
  by_cases h : p <;> simp [ind, h]

theorem conn_mono {V : Type} {X Y : Finset (Sym2 V)} (hXY : X ⊆ Y) {a b : V} (h : Conn X a b) :
    Conn Y a b :=
  h.mono (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast hXY))

theorem conn_symm {V : Type} {X : Finset (Sym2 V)} {a b : V} : Conn X a b ↔ Conn X b a :=
  ⟨fun h => h.symm, fun h => h.symm⟩

theorem conn_refl {V : Type} (X : Finset (Sym2 V)) (a : V) : Conn X a a :=
  SimpleGraph.Reachable.refl a

theorem edgeProb_eq_ind {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (ev : Finset (Sym2 V) → Prop) :
    edgeProb q ev = ∑ E, pw q E * ind (ev E) := by
  unfold edgeProb
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases h : ev E
  · simp [h, ind, edgeWeight, pw]
  · simp [h, ind]

theorem edgeProb_congr {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    {ev ev' : Finset (Sym2 V) → Prop} (h : ∀ E, ev E ↔ ev' E) :
    edgeProb q ev = edgeProb q ev' := by
  have : ev = ev' := funext fun E => propext (h E)
  rw [this]

theorem edgeProb_true {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    {ev : Finset (Sym2 V) → Prop} (h : ∀ E, ev E) : edgeProb q ev = 1 := by
  rw [edgeProb_eq_ind]
  have : ∀ E, ind (ev E) = 1 := fun E => by simp [ind, h E]
  simp only [this, mul_one]
  exact sum_pw q

theorem edgeProb_nonneg' {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (ev : Finset (Sym2 V) → Prop) : 0 ≤ edgeProb q ev := by
  rw [edgeProb_eq_ind]
  exact Finset.sum_nonneg fun E _ => mul_nonneg (pw_nonneg hq E) (ind_nonneg _)

/-- One half of Gladkov's argument: on the event that the exploration reaches `b` first, the
second moment is controlled by the decision-tree BK inequality. -/
theorem half_bound {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (a b c : V)
    (Sq : ℕ → Finset (Sym2 V) → Finset (Sym2 V)) (N : ℕ) (R : Finset (Sym2 V) → Prop)
    (h0 : ∀ C, Sq 0 C = ∅) (hmono : ∀ t C, Sq t C ⊆ Sq (t + 1) C)
    (hone : ∀ t C, (Sq (t + 1) C \ Sq t C).card ≤ 1)
    (hstop : ∀ t C C', C ∩ Sq t C = C' ∩ Sq t C → Sq (t + 1) C' = Sq (t + 1) C)
    (hdet : ∀ C C', C ∩ Sq N C = C' ∩ Sq N C → (R C' ↔ R C))
    (hRb : ∀ C, R C → Conn C a b)
    (hw : ∀ C C₂, R C → Conn C a c → Conn (splice (Sq N C) C C₂) a c →
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I a c ∧ Conn J b c) ∨
        (∃ I J : Finset (Sym2 V), I ⊆ C ∧ J ⊆ splice (Sq N C) C C₂ ∧ I ∩ J ∩ Sq N C = ∅ ∧
            Conn I b c ∧ Conn J a c)) :
    (∑ C, pw q C * ind (R C ∧ Conn C a c)) ^ 2 ≤
      edgeProb q (fun E => Conn E a b) *
        (2 * (edgeProb q (fun E => Conn E a c) * edgeProb q (fun E => Conn E b c))) := by
  classical
  have hS : IsStopping (Sq N) := by
    intro C C' h
    cases N with
    | zero => rw [h0, h0]
    | succ n =>
      apply hstop n C C'
      ext x
      constructor
      · intro hx
        have hx' : x ∈ C ∩ Sq (n + 1) C :=
          Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, hmono n C (Finset.mem_inter.1 hx).2⟩
        rw [h] at hx'
        exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx').1, (Finset.mem_inter.1 hx).2⟩
      · intro hx
        have hx' : x ∈ C' ∩ Sq (n + 1) C :=
          Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, hmono n C (Finset.mem_inter.1 hx).2⟩
        rw [← h] at hx'
        exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx').1, (Finset.mem_inter.1 hx).2⟩
  have hcs := cs_step q hq (Sq N) hS R (fun E => Conn E a c) hdet
  have bk := fun (P Q : Finset (Sym2 V) → Prop)
      (hP : ∀ X Y, X ⊆ Y → P X → P Y) (hQ : ∀ X Y, X ⊆ Y → Q X → Q Y) =>
    Gladkov.prefix_bk q hq Sq h0 hmono hone hstop P Q hP hQ N
  have bk1 := bk (fun X => Conn X a c) (fun X => Conn X b c)
    (fun X Y h hx => conn_mono h hx) (fun X Y h hx => conn_mono h hx)
  have bk2 := bk (fun X => Conn X b c) (fun X => Conn X a c)
    (fun X Y h hx => conn_mono h hx) (fun X Y h hx => conn_mono h hx)
  simp only [ite_eq_ind] at bk1 bk2
  rw [edgeProb_eq_ind, edgeProb_eq_ind, edgeProb_eq_ind]
  set E1 : Finset (Sym2 V) → Finset (Sym2 V) → Prop := fun C₁ C₂ =>
    ∃ I J : Finset (Sym2 V), I ⊆ C₁ ∧ J ⊆ splice (Sq N C₁) C₁ C₂ ∧ I ∩ J ∩ Sq N C₁ = ∅ ∧
      Conn I a c ∧ Conn J b c with hE1
  set E2 : Finset (Sym2 V) → Finset (Sym2 V) → Prop := fun C₁ C₂ =>
    ∃ I J : Finset (Sym2 V), I ⊆ C₁ ∧ J ⊆ splice (Sq N C₁) C₁ C₂ ∧ I ∩ J ∩ Sq N C₁ = ∅ ∧
      Conn I b c ∧ Conn J a c with hE2
  have hsplit : ∑ C, ∑ B, pw q C * pw q B * ind (R C ∧ Conn C a c ∧ Conn (splice (Sq N C) C B) a c)
      ≤ (∑ C, ∑ B, pw q C * pw q B * ind (E1 C B)) + ∑ C, ∑ B, pw q C * pw q B * ind (E2 C B) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun C _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun B _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pw_nonneg hq C) (pw_nonneg hq B))
    refine le_trans (ind_mono ?_) (ind_or_le (E1 C B) (E2 C B))
    rintro ⟨h1, h2, h3⟩
    exact hw C B h1 h2 h3
  have hRle : ∑ C, pw q C * ind (R C) ≤ ∑ C, pw q C * ind (Conn C a b) :=
    Finset.sum_le_sum fun C _ =>
      mul_le_mul_of_nonneg_left (ind_mono (hRb C)) (pw_nonneg hq C)
  have hR0 : 0 ≤ ∑ C, pw q C * ind (R C) :=
    Finset.sum_nonneg fun C _ => mul_nonneg (pw_nonneg hq C) (ind_nonneg _)
  have hT0 : 0 ≤ ∑ C, ∑ B, pw q C * pw q B *
      ind (R C ∧ Conn C a c ∧ Conn (splice (Sq N C) C B) a c) :=
    Finset.sum_nonneg fun C _ => Finset.sum_nonneg fun B _ =>
      mul_nonneg (mul_nonneg (pw_nonneg hq C) (pw_nonneg hq B)) (ind_nonneg _)
  have hac0 : 0 ≤ ∑ C, pw q C * ind (Conn C a c) :=
    Finset.sum_nonneg fun C _ => mul_nonneg (pw_nonneg hq C) (ind_nonneg _)
  have hbc0 : 0 ≤ ∑ C, pw q C * ind (Conn C b c) :=
    Finset.sum_nonneg fun C _ => mul_nonneg (pw_nonneg hq C) (ind_nonneg _)
  calc _ ≤ _ := hcs
    _ ≤ (∑ C, pw q C * ind (Conn C a b)) *
        (2 * ((∑ C, pw q C * ind (Conn C a c)) * ∑ C, pw q C * ind (Conn C b c))) := by
      apply mul_le_mul hRle _ hT0 (le_trans hR0 hRle)
      refine hsplit.trans ?_
      have e1 : ∑ C, ∑ B, pw q C * pw q B * ind (E1 C B) ≤
          (∑ C, pw q C * ind (Conn C a c)) * ∑ C, pw q C * ind (Conn C b c) := bk1
      have e2 : ∑ C, ∑ B, pw q C * pw q B * ind (E2 C B) ≤
          (∑ C, pw q C * ind (Conn C b c)) * ∑ C, pw q C * ind (Conn C a c) := bk2
      nlinarith

end IMAEq2

namespace IMAEq2
open InflMaxAdapt InflMaxAdapt.FinBern

/-- Gladkov's inequality for three distinct points, with `a` the common point. -/
theorem distinct_bound {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edgeProb q (fun E => Conn E a b ∧ Conn E a c) ^ 2 ≤
      8 * edgeProb q (fun E => Conn E a b) * edgeProb q (fun E => Conn E a c) *
        edgeProb q (fun E => Conn E b c) := by
  obtain ⟨Sq, N, Rb, Rc, h0, hmono, hone, hstop, hdet, hdisj, hRb, hRc, hcover, hwb, hwc⟩ :=
    Gladkov.dfs_exploration a b c hab hac hbc
  have hX := half_bound q hq a b c Sq N Rb h0 hmono hone hstop (fun C C' h => (hdet C C' h).1)
    hRb hwb
  have hY := half_bound q hq a c b Sq N Rc h0 hmono hone hstop (fun C C' h => (hdet C C' h).2)
    hRc hwc
  have hcb : edgeProb q (fun E => Conn E c b) = edgeProb q (fun E => Conn E b c) :=
    edgeProb_congr q fun E => conn_symm
  rw [hcb] at hY
  set X := ∑ C, pw q C * ind (Rb C ∧ Conn C a c)
  set Y := ∑ C, pw q C * ind (Rc C ∧ Conn C a b)
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun C _ => mul_nonneg (pw_nonneg hq C) (ind_nonneg _)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun C _ => mul_nonneg (pw_nonneg hq C) (ind_nonneg _)
  have hle : edgeProb q (fun E => Conn E a b ∧ Conn E a c) ≤ X + Y := by
    rw [edgeProb_eq_ind, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun C _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pw_nonneg hq C)
    refine le_trans (ind_mono ?_) (ind_or_le _ _)
    rintro ⟨h1, h2⟩
    rcases hcover C h1 with h | h
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h, h1⟩
  have hL0 := edgeProb_nonneg' q hq (fun E => Conn E a b ∧ Conn E a c)
  have := edgeProb_nonneg' q hq (fun E => Conn E a b)
  have := edgeProb_nonneg' q hq (fun E => Conn E a c)
  have := edgeProb_nonneg' q hq (fun E => Conn E b c)
  have hsq : edgeProb q (fun E => Conn E a b ∧ Conn E a c) ^ 2 ≤ (X + Y) ^ 2 :=
    pow_le_pow_left₀ hL0 hle 2
  nlinarith [sq_nonneg (X - Y)]

end IMAEq2

open IMAEq2 InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (u v z : V) :
    edgeProb q (fun E => Conn E u z ∧ Conn E v z) ^ 2 ≤
      8 * edgeProb q (fun E => Conn E u v) * edgeProb q (fun E => Conn E u z) *
        edgeProb q (fun E => Conn E v z) := by
  have n1 := edgeProb_nonneg' q hq (fun E => Conn E u z)
  have n2 := edgeProb_nonneg' q hq (fun E => Conn E v z)
  by_cases huv : u = v
  · subst huv
    rw [edgeProb_true q (fun E => conn_refl E u),
      edgeProb_congr q (ev' := fun E => Conn E u z) fun E => and_self_iff]
    nlinarith
  by_cases huz : u = z
  · subst huz
    rw [edgeProb_true q (fun E => conn_refl E u),
      edgeProb_congr q (ev := fun E => Conn E u u ∧ Conn E v u) (ev' := fun E => Conn E v u)
        fun E => ⟨fun h => h.2, fun h => ⟨conn_refl E u, h⟩⟩,
      edgeProb_congr q (ev := fun E => Conn E u v) (ev' := fun E => Conn E v u) fun E => conn_symm]
    nlinarith
  by_cases hvz : v = z
  · subst hvz
    rw [edgeProb_true q (fun E => conn_refl E v),
      edgeProb_congr q (ev := fun E => Conn E u v ∧ Conn E v v) (ev' := fun E => Conn E u v)
        fun E => ⟨fun h => h.1, fun h => ⟨h, conn_refl E v⟩⟩]
    have := edgeProb_nonneg' q hq (fun E => Conn E u v)
    nlinarith
  have h := distinct_bound q hq z u v (Ne.symm huz) (Ne.symm hvz) huv
  rw [edgeProb_congr q (ev := fun E => Conn E u z ∧ Conn E v z)
      (ev' := fun E => Conn E z u ∧ Conn E z v) fun E => and_congr conn_symm conn_symm,
    edgeProb_congr q (ev := fun E => Conn E u z) (ev' := fun E => Conn E z u) fun E => conn_symm,
    edgeProb_congr q (ev := fun E => Conn E v z) (ev' := fun E => Conn E z v) fun E => conn_symm]
  linarith
