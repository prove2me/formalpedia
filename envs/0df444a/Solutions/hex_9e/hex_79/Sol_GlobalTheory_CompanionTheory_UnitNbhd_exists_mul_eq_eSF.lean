-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNbhd.exists_mul_eq_eSF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:44.538573+00:00
-- url     : https://prove2.me/submissions/96730d8e-216f-488a-9386-62fdad627fca

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_3e.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalVSum
import Definitions.hex_6b.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenMulEqIdem
import Theorems.hex_e5.hex_0f.Thm_GlobalTheory_CompanionTheory_RgEisUnif_EIdemP_eSF_eq
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_CompanionTheory_RgEisUnif_EIdemP_evalV_sum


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNbhd
open PositivityTheory.RgEis (eSF)
namespace GlobalTheory.CompanionTheory.UnitNbhd
theorem _root_.solution {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (n : AF F)
    (h1 : ∀ w, evInf F w n ≠ 0) (h2 : ∀ v ∈ S, evFin F v n ≠ 0) : ∃ m : AF F, n * m = eSF S := by
  classical
  refine ⟨((fun w => (evInf F w n)⁻¹ : Ainf F), ∑ v ∈ S, singleFin v (evFin F v n)⁻¹), ?_⟩
  rw [GlobalTheory.CompanionTheory.RgEisUnif.EIdemP.eSF_eq]
  refine Prod.ext ?_ (af_ext fun u => ?_)
  · funext w
    exact mul_inv_cancel₀ (h1 w)
  · change evalV F u (n.2 * ∑ v ∈ S, singleFin v (evFin F v n)⁻¹) = evalV F u (∑ v ∈ S, singleFin v 1)
    rw [map_mul, GlobalTheory.CompanionTheory.RgEisUnif.EIdemP.evalV_sum, map_sum]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem u h (fun v _ hv => evalV_singleFin_ne (Ne.symm hv) _), evalV_singleFin_self]
      exact mul_inv_cancel₀ (h2 u h)
    · rw [Finset.sum_eq_zero, mul_zero]
      intro v hv
      exact evalV_singleFin_ne (by rintro rfl; exact h hv) _
end GlobalTheory.CompanionTheory.UnitNbhd
