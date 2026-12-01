-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionLifeSurvivalInverseClockIffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:26:33.397161+00:00
-- url     : https://prove2.me/submissions/3026f019-89e9-4e17-9a61-47ded88230be

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal)
    (s : NNReal) (w : Omega) :
    (s : WithTop NNReal) < totalLocalTimeV2 L w ↔ excursionInverseClockV2 L s w ≠ ⊤ := by
  unfold totalLocalTimeV2 excursionInverseClockV2
  constructor
  · intro hlt htop
    have hSne : {t : NNReal | s < L t w}.Nonempty := by
      by_contra hcon
      have hle : ∀ t : NNReal, ((L t w : NNReal) : WithTop NNReal) ≤ (s : WithTop NNReal) := by
        intro t
        exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun h => hcon ⟨t, h⟩))
      have hsup_le : (⨆ t : NNReal, ((L t w : NNReal) : WithTop NNReal)) ≤ (s : WithTop NNReal) :=
        iSup_le hle
      exact (lt_irrefl _ (lt_of_lt_of_le hlt hsup_le))
    obtain ⟨t, ht⟩ := hSne
    have hmem : (t : WithTop NNReal) ∈ (fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t w} :=
      ⟨t, ht, rfl⟩
    have hsInf_le : sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t w}) ≤ (t : WithTop NNReal) :=
      sInf_le hmem
    rw [htop] at hsInf_le
    exact lt_irrefl _ (lt_of_le_of_lt hsInf_le (WithTop.coe_lt_top t))
  · intro hne
    have hTne : ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t w}).Nonempty := by
      by_contra hcon
      have hempty' : (fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | s < L t w} = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hcon ⟨x, hx⟩
      rw [hempty', sInf_empty] at hne
      exact hne rfl
    obtain ⟨_, ⟨t, ht, rfl⟩⟩ := hTne
    have hcoe : (s : WithTop NNReal) < ((L t w : NNReal) : WithTop NNReal) :=
      WithTop.coe_lt_coe.mpr ht
    exact lt_of_lt_of_le hcoe (le_iSup (fun t : NNReal => ((L t w : NNReal) : WithTop NNReal)) t)
