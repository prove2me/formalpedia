-- Prove2me | solution 1 for ExPostPrivacy.lemma_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:32:25.294602+00:00
-- url     : https://prove2.me/submissions/78e41b8e-9aa2-4a05-bc51-b72bc580a788
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_17.hex_a2.Thm_ExPostPrivacy_certificate_succ
import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal
open ExPostPrivacy MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal



theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (δ : ℕ → ℝ) (m : ℕ) (hd : ∀ i < m, 0 ≤ δ i)
    (hs : ∀ n < m, ∀ h, Certified adj (P.rule n h).law (c.val n h) (δ n)) :
    Certified adj (front P A m) (bill c m) (∑ i ∈ Finset.range m, δ i) := by
  induction m with
  | zero =>
    have hf (x : X) : front P A 0 x = Measure.dirac isEmptyElim := by
      have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
      unfold front
      rw [show (fun w : Path R Y => fun i : Fin 0 => w i.val) =
        fun _ => (isEmptyElim : Hist R Y 0) from funext fun _ => funext fun i => Fin.elim0 i,
        Measure.map_const, measure_univ, one_smul]
    have hb : bill c 0 = fun _ => 0 := by funext h; simp [bill]
    rw [hb, Finset.sum_range_zero]
    refine ⟨fun x => by rw [hf]; infer_instance, measurable_const, fun _ => le_rfl, le_rfl, ?_⟩
    intro x y _
    rw [hf x, hf y]
    have ha := Measure.rnDeriv_self (Measure.dirac (isEmptyElim : Hist R Y 0))
    apply le_of_eq
    rw [ENNReal.ofReal_zero]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ha] with h hh
    simp [fails, hh]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact certificate_succ adj P A c m _ (δ m) (hd m (Nat.lt_succ_self m))
      (ih (fun i hi => hd i (Nat.lt_succ_of_lt hi)) (fun i hi => hs i (Nat.lt_succ_of_lt hi)))
      (hs m (Nat.lt_succ_self m))
