-- Prove2me | solution 1 for GlobalTheory.LevScalar.exists_row_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:05.263439+00:00
-- url     : https://prove2.me/submissions/4a0b7aef-3aee-4492-a4f0-7992b846ae77

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelComponentsDoubleCosetsCongruenceStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverComparisonScalarEqOne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
open GlobalTheory GlobalTheory.LevScalar
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace GlobalTheory.LevScalar
theorem _root_.solution (hr : 0 < r) (A : Matrix (Fin r) (Fin r) ℂ) :
    ∃ (lam : ℂ) (w : Fin r → ℂ), w ≠ 0 ∧ w ᵥ* A = lam • w := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨lam, hl⟩ := Module.End.exists_eigenvalue (K := ℂ) (A.vecMulLinear : Module.End ℂ (Fin r → ℂ))
  obtain ⟨w, hw⟩ := hl.exists_hasEigenvector
  exact ⟨lam, w, hw.2, hw.apply_eq_smul⟩
end GlobalTheory.LevScalar
