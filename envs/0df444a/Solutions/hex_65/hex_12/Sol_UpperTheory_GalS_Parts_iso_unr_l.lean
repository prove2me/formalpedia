-- Prove2me | solution 1 for UpperTheory.GalS.Parts.iso_unr_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:40:06.293827+00:00
-- url     : https://prove2.me/submissions/969c6e19-7523-468b-9a23-21704c66eae8

import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimension
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeights
import Definitions.hex_98.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRham
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GoodRCongr
import Definitions.hex_b9.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SplitBCOfGalIso
import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_ac.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TraceOfCharpoly
import Definitions.hex_0a.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_ConstituentConditionAtDistinguishedPrime
import Theorems.hex_b0.hex_c5.Thm_UpperTheory_GalS_Parts_iso_unr
import Theorems.hex_9a.hex_eb.Thm_Formalism_MainNotions_SumRepresentations_not_over_of_ne
import Theorems.hex_d0.hex_72.Thm_GlobalTheory_StringDecomp_iso_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Parts
open UpperTheory.GalS GlobalTheory.NRows GlobalTheory.AbsIrrConstituents Pointwise
namespace UpperTheory.GalS.Parts
theorem _root_.solution (D : D7) (i : D.nd.Loc) (P : D.naut.AV i) (Pa) (w) (hB : IsBCV D.nd D.naut i P Pa)
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) (hl0 : D.nd.l i ≠ D.host.g 0) (hl1 : D.nd.l i ≠ D.host.g 1) :
    D.naut.unr (isoLoc D.nd D.naut Pa w) := by
  have hl : (D.nd.l i).Prime := Fact.out
  refine iso_unr D i P Pa w hB (fun hq => D.nd.SQ_l i w (Or.inr hq) hw) (fun k => ?_) ?_
  · have hk : D.nd.l i ≠ D.host.g k := by
      fin_cases k
      · exact hl0
      · exact hl1
    exact SumRepresentations.not_over_of_ne hl (D.host.g_prime k) hk hw
  · split_ifs with hpd
    · exact SumRepresentations.not_over_of_ne hl D.host.pde'_prime (hpd ▸ D.host.pde_ne) hw
    · exact SumRepresentations.not_over_of_ne hl D.host.pde_prime hpd hw
end UpperTheory.GalS.Parts
