-- Prove2me | solution 1 for ContiguousCake597.Approximate.eol_reduces_threshold
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:52:34.289884+00:00
-- url     : https://prove2.me/submissions/af661a05-6d0c-4e3b-b136-2cb0350ec649
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5b.hex_57.Thm_HZTractability_threshold_ppad_complete
import Theorems.hex_db.hex_e8.Thm_ContiguousCake597_Approximate_eol_total
import Theorems.hex_cf.hex_ae.Thm_CookPvsNP_polyTimeComputable_pairSnd

open CardinalMatching

private def idTM : CookPvsNP.TM Bool where
  Q := Bool
  q₀ := true
  qaccept := true
  qreject := false
  accept_ne_reject := by decide
  δ := fun q s => (q, s, CookPvsNP.Move.right)

private theorem idTM_run (n : ℕ) (w : List Bool) : idTM.run n (idTM.init w) = idTM.init w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CookPvsNP.TM.run, Function.iterate_succ_apply', ← CookPvsNP.TM.run, ih]
    unfold CookPvsNP.TM.step
    rw [if_pos (show idTM.IsHalting (idTM.init w) from Or.inl rfl)]

private theorem id_poly : CookPvsNP.PolyTimeComputable (id : List Bool → List Bool) := by
  refine ⟨Bool, inferInstance, Function.Embedding.refl _, Function.Embedding.refl _, idTM, 0, ?_⟩
  intro x
  refine ⟨?_, ?_⟩
  · unfold CookPvsNP.TM.HaltsWithin
    rw [idTM_run]
    exact Or.inl rfl
  · rw [idTM_run]
    have hdw : ∀ l : List Bool, (l.map some).dropWhile Option.isNone = l.map some := by
      intro l; cases l <;> simp
    cases x with
    | nil => rfl
    | cons b t =>
      have : (some b :: t.map some).reverse = (b :: t).reverse.map some := by simp
      simp only [CookPvsNP.TM.output, CookPvsNP.TM.init, List.map_cons, List.headD_cons,
        List.tail_cons, Function.Embedding.coe_refl, Function.comp_def, id]
      rw [List.map_id, this, hdw, ← List.map_reverse, List.reverse_reverse]
      simp

theorem solution :
    CardinalMatching.SearchReduces QuasiStrictNE.EndOfLine
      (HZTractability.ThresholdDeg2 (1/12)) := by
  have h := HZTractability.threshold_ppad_complete (1/12) (by norm_num) (by norm_num)
  apply h.2
  refine ⟨fun s hs => ContiguousCake597.Approximate.eol_total s hs, ?_⟩
  obtain ⟨g, hg, hgs⟩ := CookPvsNP.polyTimeComputable_pairSnd Bool Bool
  exact ⟨id, g, id_poly, hg, fun s hs => ⟨hs, fun t ht => by rw [hgs]; exact ht⟩⟩
