-- Prove2me | solution 1 for GlobalTheory.FunObj.v_lt_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:31:30.351257+00:00
-- url     : https://prove2.me/submissions/4fc53335-be84-435a-9b7d-f8f5749b9913

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_c1.hex_6c.Thm_GlobalTheory_FunObj_v_le_two
import Theorems.hex_54.hex_de.Thm_GlobalTheory_SignedHC_GridData_a_m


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
namespace GlobalTheory.FunObj
theorem _root_.solution {i : ℕ} (h1 : 2 ≤ i) (h2 : i ≤ D.R.k) : ((Γ).v i : ℚ) < (Γ).a (Γ).m := by
  have : (0 : ℚ) ≤ (Γ).ga := by positivity
  rw [(Γ).a_m]
  linarith [v_le_two D C τ h1 h2]
end GlobalTheory.FunObj
