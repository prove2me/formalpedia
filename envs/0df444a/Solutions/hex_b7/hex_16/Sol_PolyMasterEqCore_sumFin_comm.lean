-- Prove2me | solution 1 for PolyMasterEqCore.sumFin_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:04:32.895225+00:00
-- url     : https://prove2.me/submissions/c40c6583-fb24-44bb-bbbf-5a71684ed8ce

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA
import Theorems.hex_cb.hex_3d.Thm_PolyMasterEqCore_sumFin_add

open PolyMasterEqCore

theorem solution {m k : Nat} (M : Fin m → Fin k → Int) :
    sumFin (fun i => sumFin (fun j => M i j)) =
      sumFin (fun j => sumFin (fun i => M i j)) := by
  induction m with
  | zero =>
    have hz : ∀ {q : Nat}, sumFin (fun _ : Fin q => (0 : Int)) = 0 := by
      intro q; induction q with
      | zero => rfl
      | succ q ihq => unfold sumFin; dsimp only; rw [ihq]; omega
    change (0 : Int) = sumFin (fun _ : Fin k => (0 : Int))
    exact hz.symm
  | succ m ih =>
    change sumFin (fun i : Fin m => sumFin (fun j => M i.castSucc j)) +
           sumFin (fun j => M (Fin.last m) j) =
           sumFin (fun j => sumFin (fun i : Fin m => M i.castSucc j) + M (Fin.last m) j)
    rw [ih (fun i j => M i.castSucc j)]
    exact (sumFin_add _ _).symm
