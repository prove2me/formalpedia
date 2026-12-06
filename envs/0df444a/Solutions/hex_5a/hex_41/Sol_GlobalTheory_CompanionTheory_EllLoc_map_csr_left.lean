-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EllLoc.map_csr_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:17.24289+00:00
-- url     : https://prove2.me/submissions/a5c6eb1b-9753-4f06-a351-2aa296c188ec

import Mathlib
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryLocalPointEqMapRational
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticLocalIdentity
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllLoc
namespace GlobalTheory.CompanionTheory.EllLoc
theorem _root_.solution {K L : Type} [Field K] [Field L] (φ : K →+* L) (c : K →+* K) (c' : L →+* L)
    (h : ∀ x, φ (c x) = c' (φ x)) (P : K[X]) :
    (C (c (P.coeff 0)) * P).map φ = C (c' ((P.map φ).coeff 0)) * P.map φ := by
  rw [Polynomial.map_mul, Polynomial.map_C, h, Polynomial.coeff_map]
end GlobalTheory.CompanionTheory.EllLoc
