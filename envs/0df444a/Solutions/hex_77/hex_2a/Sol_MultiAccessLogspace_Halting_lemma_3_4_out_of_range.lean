-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_4_out_of_range
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:02:03.846234+00:00
-- url     : https://prove2.me/submissions/87dcdeff-12a5-4d32-a00b-79a194de7ae0

import Definitions.hex_f0.hex_6f.Def_MultiAccessLogspace_Halting_HyporulerEvents
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.NormNum


open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace MultiAccessLogspace.Halting

/-- The specified geometric masses on `[d]` force the complementary mass to be `2⁻ᵈ`. -/
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ) (X : Ω → ℕ∞)
    (hmeas : Measurable X)
    (hmass : ∀ h : ℕ, 1 ≤ h → h ≤ d →
      P {ω | X ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h) :
    P {ω | ¬ InRangeENat d (X ω)} = (2 : ℝ≥0∞)⁻¹ ^ d := by
  classical
  let B (n : ℕ) : Set Ω := {ω | ¬ InRangeENat n (X ω)}
  let E (n : ℕ) : Set Ω := {ω | X ω = (n : ℕ∞)}
  have hB (n : ℕ) (hn : n ≤ d) : P (B n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
    induction n with
    | zero =>
      have he : B 0 = Set.univ := by ext ω; simp [B,InRangeENat]; omega
      simp [he]
    | succ n ih =>
      have he : B n = B (n+1) ∪ E (n+1) := by
        ext ω
        change (¬ InRangeENat n (X ω)) ↔ ((¬ InRangeENat (n+1) (X ω)) ∨ X ω = ((n+1 : ℕ):ℕ∞))
        constructor
        · intro h
          by_cases h' : InRangeENat (n+1) (X ω)
          · rcases h' with ⟨k,hk,hkn,hx⟩
            have heq : k = n+1 := by
              by_contra hne
              exact h ⟨k,hk,by omega,hx⟩
            exact Or.inr (heq ▸ hx)
          · exact Or.inl h'
        · rintro (h | h) ⟨k,hk,hkn,hx⟩
          · exact h ⟨k,hk,hkn.trans (Nat.le_succ n),hx⟩
          · have hh : k = n+1 := by exact_mod_cast hx.symm.trans h
            omega
      have hd : Disjoint (B (n+1)) (E (n+1)) := Set.disjoint_left.mpr
        (fun ω hb hE => hb ⟨n+1,by omega,le_rfl,hE⟩)
      have hm : MeasurableSet (E (n+1)) :=
        (measurableSet_singleton ((n+1 : ℕ) : ℕ∞)).preimage hmeas
      have hpow : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = ((2 : ℝ≥0∞)⁻¹ ^ n) / 2 := by rw [pow_succ,div_eq_mul_inv]
      have hfin : (2 : ℝ≥0∞)⁻¹ ^ (n+1) ≠ ⊤ :=
        ENNReal.pow_ne_top (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)
      have hprev := ih (by omega)
      have hv : P (E (n+1)) = (2:ℝ≥0∞)⁻¹^(n+1) := hmass _ (by omega) hn
      rw [he,measure_union hd hm,hv] at hprev
      apply (ENNReal.add_left_inj hfin).1
      rw [hprev,hpow,ENNReal.add_halves]
  exact hB d le_rfl

end MultiAccessLogspace.Halting
