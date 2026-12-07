-- Prove2me | solution 1 for GlobalTheory.TieGalAssembly.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:34.882117+00:00
-- url     : https://prove2.me/submissions/f78d4c64-d126-4189-9716-8937ac4e1eb1

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_d1.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HtCard_dc8d0288cd3c1f6b
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_a0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDescent
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_60.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqAlgebraMapOfCharpoly
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WdConjAbove
import Definitions.hex_54.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightDirectSumStatement
import Definitions.hex_80.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightTwistCharacterStatement
import Definitions.hex_12.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisCompatibilityOfJumps
import Theorems.hex_2e.hex_5c.Thm_GlobalTheory_TieGalAssembly_tieGal_of_jumpsCard
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TieGalAssembly
namespace GlobalTheory.TieGalAssembly
theorem _root_.solution : GlobalTheory.Published.DeRhamPotSemistable → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), JumpsCard D.nd D.naut → Formalism.MainNotions.SumRepresentations.At.TieGal D.nd D.naut :=
  fun hDR hL D P hJ => tieGal_of_jumpsCard hDR hL D P hJ
end GlobalTheory.TieGalAssembly
