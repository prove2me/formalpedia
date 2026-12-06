-- Prove2me | solution 1 for ssc_tour_levels
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.09512+00:00
-- url     : https://prove2.me/submissions/4e14a2e3-759a-45ce-9fc1-41e466cded08

import Definitions.hex_f0.hex_d3.Def_SscTours
import Mathlib.Data.Fintype.EquivFin


theorem solution {n m : ℕ} (parent : Fin m → Ssc.TourTriple (Fin n))
    (child : Fin (2*m) → Ssc.TourTriple (Fin n))
    (distinct : Function.Injective (fun i => (child i).finish))
    (appears : ∀ i, ∃ (j : Fin m) (right : Bool), (child i).ends = (parent j).half right) :
    (∃ f : Fin (2*m) ≃ Fin m × Bool, ∀ i,
      (child i).ends = (parent (f i).1).half (f i).2) ∧
      Function.Injective (fun j => (parent j).finish) := by
  classical
  choose j right hj using appears
  let atHalf := fun i => (j i, right i)
  have inj : Function.Injective atHalf := by
    intro i k eq
    apply distinct
    have eqEnds : (child i).ends = (child k).ends := by
      calc
        _ = (parent (atHalf i).1).half (atHalf i).2 := hj i
        _ = (parent (atHalf k).1).half (atHalf k).2 := by rw [eq]
        _ = _ := (hj k).symm
    exact congrArg Prod.snd eqEnds
  have card : Fintype.card (Fin (2*m)) = Fintype.card (Fin m × Bool) := by simp [Nat.mul_comm]
  let f := Equiv.ofBijective atHalf ((Fintype.bijective_iff_injective_and_card atHalf).2 ⟨inj,card⟩)
  have same (i) : (child i).ends = (parent (f i).1).half (f i).2 := hj i
  refine ⟨⟨f,same⟩, ?_⟩
  have final (j : Fin m) : (child (f.symm (j,true))).finish = (parent j).finish := by
    have eq := congrArg Prod.snd (same (f.symm (j,true)))
    simpa [Ssc.TourTriple.ends, Ssc.TourTriple.half] using eq
  intro u v huv
  have pre := distinct ((final u).trans (huv.trans (final v).symm))
  have pair : (u,true) = (v,true) := f.symm.injective pre
  exact congrArg Prod.fst pair
