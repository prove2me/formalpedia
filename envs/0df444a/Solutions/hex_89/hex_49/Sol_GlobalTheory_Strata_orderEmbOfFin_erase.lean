-- Prove2me | solution 1 for GlobalTheory.Strata.orderEmbOfFin_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:23.693889+00:00
-- url     : https://prove2.me/submissions/7fa711c4-8cee-47b9-a7c3-fb43dca627ea

import Mathlib
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Strata
variable {X : Scheme.{0}} {ι : Type} (I : ι → X.IdealSheafData)
variable [LinearOrder ι]
namespace GlobalTheory.Strata
theorem _root_.solution {S : Finset ι} {n : ℕ} (h : S.card = n + 1) (k : Fin (n + 1))
    (h' : (S.erase (S.orderEmbOfFin h k)).card = n) (m : Fin n) :
    (S.erase (S.orderEmbOfFin h k)).orderEmbOfFin h' m = S.orderEmbOfFin h (k.succAbove m) := by
  have := Finset.orderEmbOfFin_unique h' (f := fun m => S.orderEmbOfFin h (k.succAbove m))
    (fun m => Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne k m ((S.orderEmbOfFin h).injective e),
      Finset.orderEmbOfFin_mem _ _ _⟩)
    ((S.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove k))
  exact (congrFun this m).symm
end GlobalTheory.Strata
