-- Prove2me | solution 1 for GlobalTheory.cohOn.subsingleton_of_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:13.816153+00:00
-- url     : https://prove2.me/submissions/8ccdb491-2c0b-419d-9cd4-6e5dde4dc948

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Theorems.hex_0b.hex_e0.Thm_GlobalTheory_subsingleton_cohOn_of_cechAcyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}
namespace GlobalTheory
namespace cohOn
theorem _root_.solution [Fintype ι] (hc : V ≤ ⨆ i, U i)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (cechOpen V U s))
    (F : X.Modules) [F.IsQuasicoherent] {n : ℕ} (hn : Fintype.card ι ≤ n) :
    Subsingleton (cohOn F V n) :=
  subsingleton_cohOn_of_cechAcyclic hc (cechAcyclicMod_of_isAffineOpen hU F) hn
end cohOn
end GlobalTheory
