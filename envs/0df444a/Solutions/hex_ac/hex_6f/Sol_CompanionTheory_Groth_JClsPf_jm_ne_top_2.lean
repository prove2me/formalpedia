-- Prove2me | solution 2 for CompanionTheory.Groth.JClsPf.jm_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:24:47.309237+00:00
-- url     : https://prove2.me/submissions/3d03debb-61eb-4743-8854-47d15e6757e1

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_ab.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursIrreducibleSubquotient
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_ce.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLengthStatement
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Definitions.hex_97.hex_02.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_JacquetFunctionalClass
import Theorems.hex_e9.hex_b8.Thm_CompanionTheory_Groth_JClsPf_piTensor_irr
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm
import Theorems.hex_c9.hex_1e.Thm_GlobalTheory_JHMult_jhMult_ne_top
import Theorems.hex_0e.hex_0f.Thm_GlobalTheory_T_jacquet_module_finite_length


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth CompanionTheory.Groth.JClsPf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.Groth.JClsPf
theorem _root_.solution {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (hπ : IsSmooth π) (hl : HasFiniteLength π) : jm x hd π ≠ ⊤ :=
  jhMult_ne_top (piTensor_irr x)
    (GlobalTheory.T.jacquet_module_finite_length k (Fin h) (Fin N) (fun a => Fin (x a).1) (stdBlocks (fun a => (x a).1) hd) V π hπ hl)
end CompanionTheory.Groth.JClsPf
