-- Prove2me | solution 1 for GlobalTheory.PeriodOnStep.map_pairB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:28:59.098492+00:00
-- url     : https://prove2.me/submissions/c9ccc1c9-209f-41cc-916d-d7f12c5f99ae

import Mathlib
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal
import Theorems.hex_53.hex_79.Thm_Formalism_L2_DIV_pairB_apply
import Theorems.hex_b0.hex_9a.Thm_GlobalTheory_PeriodOnStep_map_fockB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodOnStep
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.PeriodClassSum GlobalTheory.Mem.Col2
open scoped Matrix ComplexOrder
variable {K : Type} [Field K] (σ : K →+* ℂ)
theorem solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (F F' : Pol K ι n) :
    σ (pairB lam F F') = pairB lam (MvPolynomial.map σ F) (MvPolynomial.map σ F') := by
  rw [pairB_apply, pairB_apply, map_mul, map_inv₀, map_fockB, extNormB, extNormB, map_prod]
  congr 2
  exact Finset.prod_congr rfl fun τ _ => by rw [map_fockB, Formalism.L2.DIV.map_extremal]
