-- Prove2me | solution 1 for Formalism.L2.Col.unipotentActionForms_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:39:05.60674+00:00
-- url     : https://prove2.me/submissions/26ce8528-f418-4a5f-97c4-dcc0b7f82a07

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_01.hex_ff.Thm_Formalism_L2_Col_rowVal_eqv
import Theorems.hex_7b.hex_87.Thm_Formalism_L2_Col_trRep_ip
import Theorems.hex_68.hex_0c.Thm_Formalism_L2_Col_trRep_mem_intNab
import Theorems.hex_f8.hex_e4.Thm_Formalism_L2_Col_trRep_mem_intDel
import Theorems.hex_a5.hex_59.Thm_Formalism_L2_Col_GSD_repCSD_actGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (h : (mtildeKGSD W Ch sel mu).Ok) :
    (MtildeKCSD W Ch sel mu h).ActGood (g0Act W Ch sel mu h) :=
  GSD.repCSD_actGood _ h _ (fun a φ ψ => trRep_ip _ _ _ _ (rowVal_eqv W hX _) h _ a φ ψ)
    (fun a φ hφ => (trRep_mem_intNab _ _ _ _ (rowVal_eqv W hX _) a φ).mpr hφ)
    (fun a φ hφ => (trRep_mem_intDel _ _ _ _ (rowVal_eqv W hX _) a φ).mpr hφ)
end Formalism.L2.Col
