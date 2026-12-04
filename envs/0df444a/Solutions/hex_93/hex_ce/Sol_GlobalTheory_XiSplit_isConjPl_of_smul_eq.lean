-- Prove2me | solution 1 for GlobalTheory.XiSplit.isConjPl_of_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:27:15.823169+00:00
-- url     : https://prove2.me/submissions/bd660ab2-f763-4558-a61a-298af860d5a0

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_77.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHCharN
import Definitions.hex_67.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnits
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterTrivialSubfieldKillsIdeleNorms
import Definitions.hex_ac.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedInertKillsUnits
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryOfOrderDvd
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_NormSum_AdLattice_star_eq_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_f2.hex_2e.Thm_GlobalTheory_TypePlaces_star_eq_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory.SqTop (twPl Qn modT)
noncomputable section
open GlobalTheory GlobalTheory.XiSplit
open Formalism.L2.Host
namespace GlobalTheory.XiSplit
theorem _root_.solution {D : D7} {w w' : HeightOneSpectrum (𝓞 D.host.E)}
    (h : D.host.conj • w.asIdeal = w'.asIdeal) : Formalism.IndefR.Lev.IsConjPl w w' := fun c hc =>
  ⟨D.host.conj • c, h ▸ Ideal.smul_mem_pointwise_smul _ _ _ hc, (GlobalTheory.TypePlaces.star_eq_conj D _).symm⟩
end GlobalTheory.XiSplit
