-- Prove2me | solution 1 for Formalism.L2.Col.col_dnSet_class_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:13:36.300215+00:00
-- url     : https://prove2.me/submissions/10ac4f48-74a1-492c-953d-3b88790d2624

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_86.hex_5e.Thm_Formalism_L2_Col_col_eq_one_of_N_be
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word)
    (P : {P // P ∈ Pr.vT u}) (q : 𝓞 X.E) (d d1 d2 : DecoSet X.E (R.N 0) (Pr.vT u) Pr.vGs)
    (h1 : d1 ∈ d.dnSet P q) (h2 : d2 ∈ d.dnSet P q) (hc : (colGSD W Ch u 0).cls d1 = (colGSD W Ch u 0).cls d2) :
    d1 = d2 := by
  obtain ⟨a, ha⟩ := ((colGSD W Ch u 0).cls_eq_iff _ _).mp hc
  have ha' : FormG.incl (colLev Ch 0) a • d2 = d1 := ha
  have e1 := h1.1
  have e2 := h2.1
  have hN : (FormG.incl (colLev Ch 0) a • d2).1.N = d2.1.N := by
    rw [ha', e1, e2]
    rfl
  have hbe : (FormG.incl (colLev Ch 0) a • d2).1.be = d2.1.be := by
    rw [ha', e1, e2]
    rfl
  have := col_eq_one_of_N_be Ch hX hPr hbig u a d2 hN hbe
  rw [this, map_one, one_smul] at ha'
  exact ha'.symm
end Formalism.L2.Col
