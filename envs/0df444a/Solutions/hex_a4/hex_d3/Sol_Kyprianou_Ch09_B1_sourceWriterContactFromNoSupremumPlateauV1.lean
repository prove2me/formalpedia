-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceWriterContactFromNoSupremumPlateauV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:24:13.908968+00:00
-- url     : https://prove2.me/submissions/78fdfe30-a161-43fd-8cc8-36f9db5055ca

import Theorems.hex_4a.hex_43.Thm_Kyprianou_Ch09_B1_sourceFirstUpperContactWithoutDriftV1
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter Topology
open scoped NNReal Topology
set_option autoImplicit false

/-- If the running supremum has no interval of constancy at x, its first
strict upper crossing of x agrees with the first actual reflected contact.
The supremum with initial x stays at x up to and including that contact.
This is pathwise and includes the initial x = 0 case and infinite clocks. -/
theorem solution (f : ℝ≥0 → ℝ) (x d : ℝ) (hx : 0 ≤ x) (h0 : f 0 = 0)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hGrowth : ∀ s t : ℝ≥0, s ≤ t → f t ≤ f s + d * ((t : ℝ) - s))
    (hB : ∀ t : ℝ≥0, BddAbove (f '' Icc 0 t))
    (hNoFlat : ∀ a b : ℝ≥0, a < b →
      ∃ r ∈ Ioo a b, sSup (f '' Icc 0 r) ≠ x) :
    let R := fun t : ℝ≥0 => sSup (f '' Icc 0 t)
    let σ := sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ max x (R t) - f t = 0 ∧ v = (t : WithTop ℝ≥0)}
    let τ := sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ x < f t ∧ v = (t : WithTop ℝ≥0)}
    σ = τ ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ → max x (R t) = x) ∧
      ∀ t : ℝ≥0, σ = (t : WithTop ℝ≥0) → f t = max x (R t) := by
  intro R σ τ
  have hx0 : f 0 ≤ x := h0.trans_le hx
  have hτ : (∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ → f s ≤ x) ∧
      ∀ u : ℝ≥0, τ = (u : WithTop ℝ≥0) → f u = x :=
    Kyprianou.Ch09.B1.sourceFirstUpperContactWithoutDriftV1
      f x d hx0 hR hGrowth (fun y => x < y) (fun _ h => h.le) (fun _ h => h)
  have hUpper (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ τ) : R t ≤ x := by
    apply csSup_le (show (f '' Icc 0 t).Nonempty from ⟨f 0, 0, ⟨le_rfl,bot_le⟩, rfl⟩)
    rintro y ⟨s, hs, rfl⟩
    have hs' : (s : WithTop ℝ≥0) ≤ τ := (WithTop.coe_le_coe.mpr hs.2).trans ht
    exact (lt_or_eq_of_le hs').elim (hτ.1 s) (fun he => (hτ.2 s he.symm).le)
  have hστ : σ ≤ τ := by
    apply le_sInf
    rintro _ ⟨t,ht,hxt,rfl⟩
    let y := (x + f t) / 2
    have hxy : x < y := by dsimp [y]; linarith
    have hyt : y ≤ f t := by dsimp [y]; linarith
    let κ := sInf {v : WithTop ℝ≥0 | ∃ s : ℝ≥0, 0 < s ∧ y ≤ f s ∧ v = (s : WithTop ℝ≥0)}
    have hk : κ ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t,ht,hyt,rfl⟩
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hk.trans_lt (WithTop.coe_lt_top t)))
    have hκ : (∀ s : ℝ≥0, (s : WithTop ℝ≥0) < κ → f s ≤ y) ∧
        ∀ s : ℝ≥0, κ = (s : WithTop ℝ≥0) → f s = y :=
      Kyprianou.Ch09.B1.sourceFirstUpperContactWithoutDriftV1
        f y d (hx0.trans hxy.le) hR hGrowth (fun v => y ≤ v) (fun _ h => h) (fun _ h => h.le)
    have hf := hκ.2 u hu.symm
    have hup : 0 < u := by
      by_contra! h
      have he : u = 0 := le_antisymm h bot_le
      rw [he,h0] at hf
      exact (hx.trans_lt hxy).ne hf
    have hRu : R u = y := by
      apply le_antisymm
      · apply csSup_le (show (f '' Icc 0 u).Nonempty from ⟨f u, u, ⟨bot_le,le_rfl⟩, rfl⟩)
        rintro _ ⟨s,hs,rfl⟩
        rcases lt_or_eq_of_le hs.2 with hlt | he
        · exact hκ.1 s (hu ▸ WithTop.coe_lt_coe.mpr hlt)
        · simpa [he,hf]
      · rw [← hf]
        exact le_csSup (hB u) ⟨u,⟨bot_le,le_rfl⟩,rfl⟩
    have hσu : σ ≤ (u : WithTop ℝ≥0) :=
      sInf_le ⟨u,hup,by rw [hRu, max_eq_right hxy.le, hf, sub_self],rfl⟩
    exact hσu.trans (hu.symm ▸ hk)
  have hτσ : τ ≤ σ := by
    by_contra! h
    obtain ⟨_,⟨s,_,hs,rfl⟩,hsτ⟩ := sInf_lt_iff.mp h
    have hsx : f s = x := by
      have hfs := hτ.1 s hsτ
      have hm : x ≤ f s := (le_max_left _ _).trans (sub_eq_zero.mp hs).le
      exact le_antisymm hfs hm
    obtain ⟨b,hsb,hb⟩ : ∃ b : ℝ≥0, s < b ∧ (b : WithTop ℝ≥0) < τ := by
      by_cases ht : τ = ⊤
      · exact ⟨s+1, lt_add_of_pos_right _ zero_lt_one, ht.symm ▸ WithTop.coe_lt_top _⟩
      · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ht
        obtain ⟨b,hsb,hbv⟩ := exists_between (WithTop.coe_lt_coe.mp (hv.symm ▸ hsτ))
        exact ⟨b,hsb,hv ▸ WithTop.coe_lt_coe.mpr hbv⟩
    obtain ⟨r,hr,hn⟩ := hNoFlat s b hsb
    apply hn
    refine le_antisymm (hUpper r ((WithTop.coe_lt_coe.mpr hr.2).trans hb).le) ?_
    rw [← hsx]
    exact le_csSup (hB r) ⟨s,⟨bot_le,hr.1.le⟩,rfl⟩
  have hEq := le_antisymm hστ hτσ
  have hFreeze (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ σ) : max x (R t) = x :=
    max_eq_left (hUpper t (ht.trans hστ))
  refine ⟨hEq,hFreeze,?_⟩
  intro t ht
  rw [hFreeze t ht.ge]
  exact hτ.2 t (hEq.symm.trans ht)
