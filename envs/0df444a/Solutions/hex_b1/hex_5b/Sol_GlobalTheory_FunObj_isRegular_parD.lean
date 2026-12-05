-- Prove2me | solution 1 for GlobalTheory.FunObj.isRegular_parD
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:07:25.059888+00:00
-- url     : https://prove2.me/submissions/811ac515-737a-4753-9516-1faddacb5b87

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_13.hex_3d.Thm_GlobalTheory_FunObj_card_entries_parD
import Theorems.hex_ad.hex_b7.Thm_GlobalTheory_FunObj_card_parD
import Theorems.hex_2b.hex_5c.Thm_GlobalTheory_SignedHC_isRegular_iff_card
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
theorem solution {i : ℕ} (hi : i ≤ D.R.m) : IsRegular ((Γ).parD i (Γ).m) := by
  exact isRegular_iff_card.2 ((card_entries_parD D C τ hi).trans (card_parD D C τ hi).symm)
