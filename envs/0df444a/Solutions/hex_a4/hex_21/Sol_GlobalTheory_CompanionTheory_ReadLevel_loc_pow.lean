-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReadLevel.loc_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:29:55.307497+00:00
-- url     : https://prove2.me/submissions/6e55ba42-d13c-48ca-bd30-0c970de69fc6

import Mathlib
import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_57.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFixedNonzeroStatement
import Definitions.hex_f1.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusTrivialOnCompactParabolicStatement
import Definitions.hex_a9.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicElementBlockFormStatement
import Definitions.hex_a1.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealReadLevi
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open PositivityTheory.Rg.BcB.F.Tail
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReadLevel
namespace GlobalTheory.CompanionTheory.ReadLevel
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] (μ : HChar E) (w : Pl E) (k : ℕ)
    (x : (w.adicCompletion E)ˣ) : (μ ^ k).loc w x = μ.loc w (x ^ k) := by
  rw [map_pow]
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
end GlobalTheory.CompanionTheory.ReadLevel
