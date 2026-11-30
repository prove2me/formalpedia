-- Prove2me | solution 1 for Formalism.L2.PT.labO_greenO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:39.879595+00:00
-- url     : https://prove2.me/submissions/c0bf2186-330a-4d0d-9168-02321a19708f

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
import Theorems.hex_d4.hex_8c.Thm_Formalism_L2_NG_IsLabelOf_unique
import Theorems.hex_37.hex_01.Thm_Formalism_L2_PT_hasCuspLabel_transp
import Theorems.hex_ec.hex_a9.Thm_Formalism_L2_PT_isCuspidal_transp
import Theorems.hex_71.hex_1f.Thm_Formalism_L2_PT_simple_transp
import Theorems.hex_6f.hex_17.Thm_GlobalTheory_CompanionTheory_TyFin_HCWhittaker_isCuspidal_transp
import Theorems.hex_b3.hex_fa.Thm_GlobalTheory_GoodCharsCompare_Tr_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
namespace Formalism.L2.PT
theorem _root_.solution (cv : LabelConv K) (hC : CuspParam K cv) {κ : Type} [Fintype κ] [DecidableEq κ]
    {σ : FDRep ℂ (GL κ K)} {P : K[X]} (hs : Simple σ) (hc : IsCuspidal K σ) (hP : HasCuspLabel cv σ P)
    (hd : 1 ≤ Fintype.card κ) : labO (greenO cv hC) σ = P := by
  have hs' := simple_transp (Fintype.equivFin κ) hs
  have hc' := isCuspidal_transp (Fintype.equivFin κ) hc
  have hP' := hasCuspLabel_transp cv (Fintype.equivFin κ) hP
  exact pickPoly_eq hP' fun P' h' => ((hC _ hd).1 _ hs' hc').1.unique h' hP'
end Formalism.L2.PT
