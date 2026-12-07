-- Prove2me | solution 1 for GlobalTheory.Per.Inhab.sameOffPeriods_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:14.273566+00:00
-- url     : https://prove2.me/submissions/83dcc99d-fe97-44d5-aa93-977e0e194470

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvarianceStatement
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrabilityStatement
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrability
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Per.Inhab
theorem _root_.solution {X : ThetaX D} {T : ThetaTied D X} (Wl : WeilTied D X T) :
    SameOffPeriods X (record Wl) :=
  ⟨_, _, _, _, _, _, (record Wl).Bper_right, (record Wl).Bper_add_left, (record Wl).Bper_smul_left,
    (record Wl).Bper_odd, _, _, rfl⟩
end GlobalTheory.Per.Inhab
