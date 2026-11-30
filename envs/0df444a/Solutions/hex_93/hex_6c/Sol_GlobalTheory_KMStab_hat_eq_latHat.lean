-- Prove2me | solution 1 for GlobalTheory.KMStab.hat_eq_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:55:03.169178+00:00
-- url     : https://prove2.me/submissions/363f6a59-ff8b-49b9-ab3f-24c46f3a4813

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
open GlobalTheory GlobalTheory.KMStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.KMStab
theorem _root_.solution (L : Set (Fin n → E)) :
    ((hat F L : AddSubgroup (Fin n → RA F E)) : Set (Fin n → RA F E)) = (latHat F E L : Set _) := by
  unfold hat latHat
  congr 2
end GlobalTheory.KMStab
