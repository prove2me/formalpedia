-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.ciPsi_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:10:05.961847+00:00
-- url     : https://prove2.me/submissions/f81ae504-3366-44dc-aec3-6a1db50b74c2

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_39.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConstantWeilCharacterValuesIsIntegral
import Theorems.hex_4f.hex_9f.Thm_GlobalTheory_Mem_Col2_AdT_addChar_isIntegral
import Theorems.hex_b3.hex_8d.Thm_GlobalTheory_Mem_Col2_AdT_qOf_pos
import Theorems.hex_00.hex_de.Thm_Formalism_L2_Col_ciFinite
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_f0.hex_ce.Thm_GlobalTheory_GO_ChRoot_qOf_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT
namespace GlobalTheory.Mem.Col2.AdT
theorem _root_.solution {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {SB : Finset (HeightOneSpectrum (𝓞 X.E))}
    (P : SB) (x : X.E) : IsIntegral ℤ (ciPsi Ch P x) := by
  classical
  unfold ciPsi
  split
  · have := ciFinite (X := X) (qOf_pos P.1).ne'
    exact addChar_isIntegral _ _
  · exact isIntegral_one
end GlobalTheory.Mem.Col2.AdT
