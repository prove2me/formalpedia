-- Prove2me | solution 1 for GlobalTheory.GoodTypes.labAct_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:12.701882+00:00
-- url     : https://prove2.me/submissions/1c16b4f0-1682-4396-9190-688660e24262

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_1d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesConjOfAdm
import Theorems.hex_32.hex_67.Thm_GlobalTheory_Compare_TeichmullerRoots_dual_spec
import Theorems.hex_60.hex_52.Thm_GlobalTheory_Compare_TeichmullerRoots_labAct_eq
import Theorems.hex_4f.hex_a0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_rootExp_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodTypes
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.PrimeDegreeVariant
open scoped Classical
attribute [local instance] GlobalTheory.GoodTypes.factPrime
attribute [local instance] GlobalTheory.GoodTypes.neZeroPrime
namespace GlobalTheory.GoodTypes
theorem _root_.solution (D : D7) (k : Fin 2) {f : (ZMod (D.host.g k))[X]} (hf : IsLabel D k f) :
    labAct D starRingAut k f = dualLab D k f := by
  obtain ⟨h1, h2⟩ := GlobalTheory.Compare.TeichmullerRoots.dual_spec hf.1 hf.2.2
  refine GlobalTheory.Compare.TeichmullerRoots.labAct_eq D k _ (-1) (fun ζ hζ => ?_) hf h1 h2
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ
    (GlobalTheory.IndefiniteRowSideFullHecke.FactorSeriesSupport.rootExp_ne_zero D.R.r _ (D.host.g_prime k).two_le)
  rw [zpow_neg_one, Complex.inv_eq_conj hn]
  rfl
end GlobalTheory.GoodTypes
