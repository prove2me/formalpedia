-- Prove2me | solution 1 for Formalism.GM.M.SSD.SFree.prod
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:47:15.69048+00:00
-- url     : https://prove2.me/submissions/e488ccd7-f1c2-4e7f-b63d-dec98b55477c

import Definitions.hex_a0.hex_02.Def_Formalism_MahlerMeasure_LevelLattice
import Definitions.hex_94.hex_a8.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_SSDirect

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.M Formalism.GM.M.SSD
open MvPolynomial Finset
variable {σ ι K : Type} [CommRing K] [Nontrivial K] [DecidableEq σ] (sv : ι → σ)
omit [Nontrivial K]
namespace Formalism.GM.M.SSD
namespace SFree
theorem _root_.solution {α : Type} (u : Finset α) (f : α → MvPolynomial σ K) (h : ∀ i ∈ u, SFree sv (f i)) :
    SFree sv (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using SFree.C sv (1 : K)
  | insert i u hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul sv (ih fun k hk => h k (mem_insert_of_mem hk))
end SFree
end Formalism.GM.M.SSD
