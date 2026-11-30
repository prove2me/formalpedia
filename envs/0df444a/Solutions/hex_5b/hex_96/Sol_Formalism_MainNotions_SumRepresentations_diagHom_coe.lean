-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.diagHom_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:56:15.593856+00:00
-- url     : https://prove2.me/submissions/4bdcd48d-f37e-444e-89ad-af407212a2c2

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (r n : ℕ) (u : kˣ) :
    ((diagHom k r n u : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) =
      Matrix.diagonal (fun j : Fin n => if (j : ℕ) < r then 1 else (u : k)) := by
  show Matrix.diagonal _ = _
  congr 1
  funext j
  show (((if (j : ℕ) < r then (1 : kˣ →* kˣ) else MonoidHom.id kˣ) u : kˣ) : k) = _
  split_ifs <;> rfl
end Formalism.MainNotions.SumRepresentations
