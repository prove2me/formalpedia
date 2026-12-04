-- Prove2me | solution 1 for GlobalTheory.ColNorms.IndPres.Sm.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:54:08.921433+00:00
-- url     : https://prove2.me/submissions/ddd7d0f3-c0ad-4f76-b80a-397d9a0cf756

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexOfLeNsmul
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPoints
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Theorems.hex_f2.hex_22.Thm_GlobalTheory_ColNorms_IndPres_sm_iff
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.IndPres
open Formalism.L2.Th1.H
namespace GlobalTheory.ColNorms.IndPres
namespace Sm
theorem _root_.solution {x y : ℂ} (hx : Sm x) (hy : Sm y) : Sm (x * y) := by
  obtain ⟨u, rfl, hu⟩ := (sm_iff _).1 hx
  obtain ⟨v, rfl, hv⟩ := (sm_iff _).1 hy
  refine (sm_iff _).2 ⟨u * v, rfl, fun ρ => ?_⟩
  rw [map_mul, norm_mul]
  exact mul_le_one₀ (hu ρ) (norm_nonneg _) (hv ρ)
end Sm
end GlobalTheory.ColNorms.IndPres
