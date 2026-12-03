-- Prove2me | solution 1 for GlobalTheory.Ker.isWeak_of_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:18.20189+00:00
-- url     : https://prove2.me/submissions/615d8489-37d4-4d49-8147-8583c8887bc3

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.Ker
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.Ker
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (h : IsWeilDatumO ψ S T χS χT om) : IsWeak ψ S T om :=
  ⟨h.om_pres, h.om_heis, h.om_aut, h.om_unit⟩
end GlobalTheory.Ker
