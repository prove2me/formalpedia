-- Prove2me | solution 1 for GlobalTheory.KerT.UK.moveScal_dnN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:56.463584+00:00
-- url     : https://prove2.me/submissions/227e767e-0dd8-40a6-aa3c-a6dbf182d176

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_19.hex_c4.Thm_GlobalTheory_KerT_UK_idxExp_dnN
import Theorems.hex_b5.hex_8c.Thm_GlobalTheory_KerT_UK_idxExp_of_eq
import Theorems.hex_29.hex_a2.Thm_GlobalTheory_KerT_UK_dnN_at_ne
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq
import Theorems.hex_43.hex_ef.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IndexExponentDegree_locScal_one_one
import Theorems.hex_2f.hex_4e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IndexExponentDegree_locScal_zero_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace GlobalTheory.KerT.UK
theorem _root_.solution (Ch : Chars X Pr R.m) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (u : Pr.Word) (i : ℕ)
    {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} {d : Deco X.E (R.N i) (Pr.vT u) SG} {d' : Deco X.E (R.N (i + 1)) (Pr.vT u) SG'}
    (hd : d.Ok) (hd' : d'.Ok) {P : Pr.vT u} (hP : MoveHyp (Pr.vT u) SG P) (hP' : MoveHyp (Pr.vT u) SG' P) :
    moveScal Ch mu u i d.N (d.dnN P) d'.N (d'.dnN P) = (Pr.T u : X.K) ^ ((R.t + 1) / 2) := by
  unfold moveScal
  rw [Finset.prod_eq_single_of_mem P.1 P.2 fun Q hQ hne => ?_, idxExp_dnN hd P hP.ne, idxExp_dnN hd' P hP'.ne,
    GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.locScal_one_one]
  have hne' : (⟨Q, hQ⟩ : Pr.vT u) ≠ P := fun e => hne (congrArg Subtype.val e)
  rw [idxExp_of_eq (dnN_at_ne hd hP hne'), idxExp_of_eq (dnN_at_ne hd' hP' hne'), GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.locScal_zero_zero]
end GlobalTheory.KerT.UK
