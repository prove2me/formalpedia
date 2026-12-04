-- Prove2me | solution 1 for Formalism.L2.Ker.nuLast_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:24:48.689831+00:00
-- url     : https://prove2.me/submissions/a8af52b5-9fa7-4503-9802-3e0becc7c3bf

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Theorems.hex_b1.hex_53.Thm_Formalism_L2_Ker_nuW_last_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
namespace Formalism.L2.Ker
theorem _root_.solution (u : Pr.Word) (i : ℕ) (hi : i < R.m) (τ : X.Tau) : ((nuLast W u i τ : ℕ) : ℤ) = (W.nuW u (i + 1) τ).detShift :=
  Int.toNat_of_nonneg (nuW_last_nonneg W u i hi τ)
end Formalism.L2.Ker
