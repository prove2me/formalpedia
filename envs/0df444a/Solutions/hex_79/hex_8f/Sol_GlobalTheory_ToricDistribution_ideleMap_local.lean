-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.ideleMap_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:29:04.635836+00:00
-- url     : https://prove2.me/submissions/35d7327a-18c0-464a-a6a1-1a1f5a639004

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_ToricDistribution_mem_aboveF
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_Mem_LocTriv_ev_local_ne
import Theorems.hex_f1.hex_d2.Thm_GlobalTheory_Mem_LocTriv_ev_local_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.ToricDistribution
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.Mem.LocTriv
namespace GlobalTheory.ToricDistribution
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) :
    ideleMap F E (Neutral.B1.localIdele F v (atFin v k)) = locF (L := E) F v k := by
  refine Units.ext (Prod.ext ?_ (FiniteAdeleRing.ext _ fun w => ?_))
  · have h : finPartI E (locF (L := E) F v k) = locF (L := E) F v k := by
      rw [locF, map_prod]
      exact Finset.prod_congr rfl fun v _ => Units.ext rfl
    rw [← h]
    exact map_one (infiniteAdeleMap F E)
  · show finiteCompletionMap F E w (ev (w.under (𝓞 F))
      (Neutral.B1.localIdele F v (atFin v k) : AdeleRing (𝓞 F) F)) = ev w _
    rw [locF, Units.coe_prod, map_prod]
    by_cases hw : w.under (𝓞 F) = v
    · rw [Finset.prod_eq_single_of_mem w (mem_aboveF.2 hw) (fun P _ hP => ev_local_ne hP.symm _), ev_local_self]
      subst hw
      rw [ev_local_self]
      exact finiteCompletionMap_coe F E w k
    · rw [ev_local_ne hw, map_one]
      exact (Finset.prod_eq_one fun P hP => ev_local_ne (fun e : w = P => hw (e ▸ mem_aboveF.1 hP)) _).symm
end GlobalTheory.ToricDistribution
