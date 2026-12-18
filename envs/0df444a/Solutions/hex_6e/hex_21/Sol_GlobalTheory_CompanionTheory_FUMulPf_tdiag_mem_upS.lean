-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FUMulPf.tdiag_mem_upS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:32.657973+00:00
-- url     : https://prove2.me/submissions/b10f7575-beba-432b-9e5f-6ee15c77920c

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Theorems.hex_b3.hex_2f.Thm_GlobalTheory_CompanionTheory_FUMulPf_tdiag_inv
import Theorems.hex_15.hex_10.Thm_GlobalTheory_CompanionTheory_FUMulPf_tdiag_val
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FUMulPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {w : Pl E}
namespace GlobalTheory.CompanionTheory.FUMulPf
theorem _root_.solution (ϖ : (w.adicCompletion E)ˣ) (a : Fin n → ℤ) :
    tdiag ϖ a ∈ upS (w.adicCompletion E) n := by
  refine ⟨fun i j h => ?_, fun i j h => ?_⟩
  · rw [tdiag_val, Matrix.diagonal_apply_ne _ h.ne']
  · rw [tdiag_inv, tdiag_val, Matrix.diagonal_apply_ne _ h.ne']
end GlobalTheory.CompanionTheory.FUMulPf
