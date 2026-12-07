-- Prove2me | solution 1 for Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.unip_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:33.928491+00:00
-- url     : https://prove2.me/submissions/f54d4b93-af77-4ee0-8d2f-fb038125418e

import Definitions.hex_2c.hex_34.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_Imports
import Definitions.hex_8a.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacteristicFunctionIntegralInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel NNReal
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
namespace Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
theorem _root_.solution {u : GL (Fin 2) F} (hu : u ∈ Iwasawa.unipotent F 2) :
    (u : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 ∧ (u : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 ∧
      (u : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
  ⟨hu.2 0, hu.2 1, hu.1 (show id (0 : Fin 2) < id 1 by decide)⟩
end Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
