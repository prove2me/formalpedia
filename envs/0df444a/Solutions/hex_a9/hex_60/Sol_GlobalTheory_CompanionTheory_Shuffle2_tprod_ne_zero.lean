-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Shuffle2.tprod_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:08.748288+00:00
-- url     : https://prove2.me/submissions/401ab8fa-e83b-439b-8294-187c97c45112

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_ed.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProductStatement
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_8f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeCuspidalPairLength
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Shuffle2
variable {r c : ℕ} {X : Fin c → Type} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
namespace GlobalTheory.CompanionTheory.Shuffle2
theorem _root_.solution {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (v : ∀ i, V i) (hv : ∀ i, v i ≠ 0) : PiTensorProduct.tprod ℂ v ≠ 0 := by
  have hφ : ∀ i, ∃ φ : Module.Dual ℂ (V i), φ (v i) ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    exact hv i ((Module.forall_dual_apply_eq_zero_iff ℂ (v i)).mp hcon)
  choose φ hφ using hφ
  intro h0
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap φ)) h0
  rw [PiTensorProduct.lift.tprod, map_zero, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply] at h1
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hφ i) h1
end GlobalTheory.CompanionTheory.Shuffle2
