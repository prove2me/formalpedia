-- Prove2me | solution 1 for ssc_d1_tile_mode_index
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:33.0805+00:00
-- url     : https://prove2.me/submissions/562b16bd-faa6-4756-bf04-324c398832f7

import Definitions.hex_20.hex_d6.Def_SscTileModes


theorem solution {Z R : Type} [Fintype Z] [AddCommMonoid R] {r : ℕ} (ends : Z → Fin r × Fin r) :
    let address := Ssc.D1.modeAddress ends
    (∀ (g : Fin r) (v : Ssc.D1.Incoming (Ssc.D1.modeCounts ends) g), ends (address ⟨g,v⟩)=(g,v.1)) ∧
    ∀ (g : Fin r) (f : Z → R), (∀ z, (ends z).1≠g → f z=0) →
      ∑ z, f z = ∑ v : Ssc.D1.Incoming (Ssc.D1.modeCounts ends) g, f (address ⟨g,v⟩) := by
  classical
  let address := Ssc.D1.modeAddress ends
  have owners (g : Fin r) (v : Ssc.D1.Incoming (Ssc.D1.modeCounts ends) g) : ends (address ⟨g,v⟩)=(g,v.1) := by
    apply Prod.ext
    · exact (Ssc.D1.incomingAt ends g v).property
    · exact ((Fintype.equivFin (Ssc.D1.ModeFiber ends g v.1)).symm v.2).property
  refine ⟨owners,?_⟩
  intro g f support
  calc
    _ = ∑ v, f (address v) := (Fintype.sum_equiv address _ _ (fun _ => rfl)).symm
    _ = ∑ t, ∑ v : Ssc.D1.Incoming (Ssc.D1.modeCounts ends) t, f (address ⟨t,v⟩) := Fintype.sum_sigma _
    _ = _ := by
      apply Finset.sum_eq_single g
      · intro t _ diff
        apply Finset.sum_eq_zero
        intro v _
        apply support
        rwa [owners]
      · simp
