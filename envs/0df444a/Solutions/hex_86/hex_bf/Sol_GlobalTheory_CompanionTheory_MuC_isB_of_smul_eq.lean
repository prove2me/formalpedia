-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MuC.isB_of_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:39:49.284651+00:00
-- url     : https://prove2.me/submissions/cd43203c-1894-4851-9c21-a10563519ccb

import Mathlib
import Definitions.hex_9f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InCell
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_40.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellConditionsOfSmulEq
import Theorems.hex_6d.hex_aa.Thm_GlobalTheory_CompanionTheory_MuC_isIdem_mul_self_right
import Theorems.hex_06.hex_a3.Thm_GlobalTheory_CompanionTheory_MuC_cell_conditions_of_smul_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L GlobalTheory.CompanionTheory.MuC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuC
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.MuC
theorem _root_.solution {S : Finset (Pl D)} {e : AE D} (he : IsIdem S e) {g g' : G D p}
    (hc : e • lowC g' = e • lowC g) (hd : e • lowD g' = e • lowD g) (x : hermS D p e)
    (h : IsB e g x) : IsB e g' x := by
  obtain ⟨⟨y, hy⟩, hx⟩ := h
  have hxe : e • x.1.1 = x.1.1 := x.2
  obtain ⟨h1, h2⟩ := cell_conditions_of_smul_eq (isIdem_mul_self_right he) hc hd hxe hy hx
  exact ⟨⟨e • y, h1⟩, h2⟩
end GlobalTheory.CompanionTheory.MuC
