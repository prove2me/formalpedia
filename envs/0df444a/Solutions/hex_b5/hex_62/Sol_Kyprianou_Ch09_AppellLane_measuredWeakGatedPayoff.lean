-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.measuredWeakGatedPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T22:21:21.882007+00:00
-- url     : https://prove2.me/submissions/65834e28-e012-4f7b-8cc6-6cc5288732d3

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Theorems.hex_8e.hex_15.Thm_Kyprianou_Ch09_AppellLane_finiteGatedRestartPointwise
import Theorems.hex_e8.hex_9e.Thm_Kyprianou_Ch09_McKean_finiteStopClockNoTie
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- The survival-gated, restarted signed test is the actual upper-threshold test.
The extra a.e. identity replaces the fresh observer by the actual supremum. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (X : ℝ≥0 → Ω → ℝ)
    (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hG : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t))
    (hMtop : ∀ᵐ s ∂M, s ≠ ⊤)
    (hAtom : ∀ t : ℝ≥0, M {(t : WithTop ℝ≥0)} = 0)
    (hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t : ℝ≥0, BddAbove ((fun s => X s w) '' Iic t))
    (a x : ℝ) (g : ℝ → ℝ)
    (hτ : Measurable (firstWeakAbove X (a-x)))
    (hWeak : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      a-x ≤ pathSupAt X (t : WithTop ℝ≥0) w ↔
        firstWeakAbove X (a-x) w ≤ (t : WithTop ℝ≥0)) :
    let τ := firstWeakAbove X (a-x)
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let W := fun w r => X (T w+r) w - X (T w) w
    let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
    let L := fun p : Ω × WithTop ℝ≥0 =>
      g (x + X (T p.1) p.1 + G (W p.1,p.2-(T p.1 : WithTop ℝ≥0)))
    let S := fun p : Ω × WithTop ℝ≥0 => x + expMaximum X id p
    (C.indicator L =ᵐ[P.prod M] fun p => if a ≤ S p then g (S p) else 0) ∧
    ((fun p : Ω × WithTop ℝ≥0 => G ((fun s => X s p.1),p.2)) =ᵐ[P.prod M]
      expMaximum X id) := by
  intro τ T W C L S
  have hpoint : ∀ᵐ p : Ω × WithTop ℝ≥0 ∂(P.prod M), ∀ t : ℝ≥0,
        p.2 = (t : WithTop ℝ≥0) →
        let f := fun s => X s p.1
        f 0 = 0 ∧ (∀ t, ContinuousWithinAt f (Ici t) t) ∧
          (∀ t : ℝ≥0, BddAbove (f '' Iic t)) ∧
          τ p.1 ≠ (t : WithTop ℝ≥0) ∧
          G (f,(t : WithTop ℝ≥0)) = pathSupAt X (t : WithTop ℝ≥0) p.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hPath,
      Kyprianou.Ch09.McKean.finiteStopClockNoTie P M τ hτ hAtom] with p hp hTie t ht
    refine ⟨hp.1,hp.2.1,hp.2.2, hTie.elim
      (fun hTop => hTop.trans_ne WithTop.top_ne_coe) (fun hne => ht ▸ hne), ?_⟩
    rw [hG _ hp.1 hp.2.1 hp.2.2, pathSupAt]
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Iic t :=
      Set.ext (fun _ => WithTop.coe_le_coe)
    rw [hset]
  constructor
  · filter_upwards [hpoint, Measure.quasiMeasurePreserving_snd.ae hMtop,
      Measure.quasiMeasurePreserving_fst.ae hWeak] with p hp htop hw
    lift p.2 to ℝ≥0 using htop with t ht
    obtain ⟨h0,hR,hB,hne,hS⟩ := hp t rfl
    have hw' : a ≤ x + G ((fun s => X s p.1),(t : WithTop ℝ≥0)) ↔
        τ p.1 ≤ (t : WithTop ℝ≥0) := by
      rw [hS, ← sub_le_iff_le_add', hw t]
    have hp' := (Kyprianou.Ch09.AppellLane.finiteGatedRestartPointwise G hG
      (fun s => X s p.1) h0 hR hB (τ p.1) t x).2 g a rfl hw' hne
    have useS : S p = x + G ((fun s => X s p.1),(t : WithTop ℝ≥0)) := by
      dsimp [S, expMaximum]
      exact congrArg (fun u : ℝ => x + u)
        ((congrArg (fun u : WithTop ℝ≥0 => pathSupAt X u p.1) ht.symm).trans hS.symm)
    rw [useS]
    simpa only [C, Set.indicator, mem_setOf_eq, L,W,T,← ht] using hp'
  · filter_upwards [hpoint, Measure.quasiMeasurePreserving_snd.ae hMtop] with p hp htop
    lift p.2 to ℝ≥0 using htop with t ht
    have hs := (hp t rfl).2.2.2.2
    simpa only [expMaximum, id, ht] using hs
