-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sup_impulse_payments_restart_exact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:34:00.981686+00:00
-- url     : https://prove2.me/submissions/88f2b8d5-3a92-4b2e-a66f-e2cbcff4d80e

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_20.hex_af.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_translates_after_safe_prefix
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (x d : ℝ) (hd : 0 < d) (T s : ℝ≥0)
    (hT : tauPlus X (x + d) w = (T : WithTop ℝ≥0))
    (hAt : X T w = x + d)
    (hpre : ∀ u ≤ T, X u w ≤ x + d) :
    let Y := fun u (_ : Unit) => X (T + u) w - X T w
    let B := {v : ℝ | ∃ m : ℕ, v = (m : ℝ) * d ∧
      (m = 0 ∨ tauPlus Y v () ≤ (s : WithTop ℝ≥0))}
    BddAbove B →
    supImpulsePayments X x d (T+s) w = d + supImpulsePayments Y 0 d s () := by
  intro Y B hB
  let A := {v : ℝ | ∃ n : ℕ, v = (n : ℝ) * d ∧
    (n = 0 ∨ tauPlus X (x+v) w ≤ ((T+s : ℝ≥0) : WithTop ℝ≥0))}
  have hB0 : 0 ∈ B := ⟨0, by simp, Or.inl rfl⟩
  have hB1 : B.Nonempty := ⟨0,hB0⟩
  have htranslate (m : ℕ) (hm : 0 < m) :
      tauPlus X (x + ((m + 1 : ℕ) : ℝ) * d) w ≤ ((T+s : ℝ≥0) : WithTop ℝ≥0) ↔
      tauPlus Y ((m : ℝ) * d) () ≤ (s : WithTop ℝ≥0) := by
    let k := x + ((m + 1 : ℕ) : ℝ) * d
    have hk : x+d ≤ k := by
      have hm' : (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m+1 by omega)
      dsimp only [k]
      nlinarith [mul_le_mul_of_nonneg_right hm' hd.le]
    have he := strict_upper_clock_translates_after_safe_prefix X w T k
      (fun u hu => (hpre u hu).trans hk)
    have hY : tauPlus (fun u (_ : Unit) => X (T + u) w) k () =
        tauPlus Y ((m : ℝ) * d) () := by
      unfold tauPlus Y k
      congr 1
      ext v
      constructor <;> rintro ⟨u, hz, huv, hh⟩ <;>
        exact ⟨u, hz, huv, by rw [hAt] at *; push_cast at *; linarith⟩
    change @LE.le ℝ≥0∞ _ (tauPlus X k w) (↑(T+s)) ↔
      @LE.le ℝ≥0∞ _ (tauPlus Y ((m : ℝ) * d) ()) (↑s)
    have he' : @Eq ℝ≥0∞ (tauPlus (fun u (_ : Unit) => X (T + u) w) k ())
      (tauPlus Y ((m : ℝ) * d) ()) := hY
    rw [he, he', ENNReal.coe_add, ENNReal.add_le_add_iff_left ENNReal.coe_ne_top]
  have hA : A = insert 0 ((fun v : ℝ => d+v) '' B) := by
    ext v
    constructor
    · rintro ⟨n, rfl, hn⟩
      cases n with
      | zero => simp
      | succ m =>
        refine Or.inr ⟨(m : ℝ)*d, ⟨m,rfl,?_⟩, by push_cast; ring⟩
        by_cases hm : m = 0
        · exact Or.inl hm
        · exact Or.inr ((htranslate m (Nat.pos_of_ne_zero hm)).mp (hn.resolve_left (Nat.succ_ne_zero _)))
    · rintro (rfl | ⟨v,⟨m,rfl,hv⟩,rfl⟩)
      · exact ⟨0, by simp, Or.inl rfl⟩
      · refine ⟨m+1, by push_cast; ring, Or.inr ?_⟩
        by_cases hm : m = 0
        · subst m
          simpa [hT] using (WithTop.coe_le_coe.mpr (show T ≤ T+s from le_add_of_nonneg_right zero_le))
        · simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using
            (htranslate m (Nat.pos_of_ne_zero hm)).mpr (hv.resolve_left hm)
  have hbS : BddAbove ((fun v : ℝ => d+v) '' B) := by
    obtain ⟨z,hz⟩ := hB
    exact ⟨d+z, by rintro _ ⟨v,hv,rfl⟩; linarith [hz hv]⟩
  have hS0 : (0 : ℝ) ≤ sSup B := le_csSup hB hB0
  unfold supImpulsePayments
  simp only [zero_add]
  change sSup A = d + sSup B
  have hSup : sSup ((fun v : ℝ => d+v) '' B) = d + sSup B := by
    apply le_antisymm
    · apply csSup_le (hB1.image _)
      rintro _ ⟨v,hv,rfl⟩
      linarith [le_csSup hB hv]
    · have he : sSup B ≤ sSup ((fun v : ℝ => d+v) '' B) - d := by
        apply csSup_le hB1
        intro v hv
        linarith [le_csSup hbS (show d+v ∈ (fun v : ℝ => d+v) '' B from ⟨v,hv,rfl⟩)]
      linarith
  rw [hA, csSup_insert hbS (hB1.image _), hSup]
  exact max_eq_right (by linarith)
