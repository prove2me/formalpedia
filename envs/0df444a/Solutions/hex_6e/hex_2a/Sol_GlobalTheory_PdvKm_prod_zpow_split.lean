-- Prove2me | solution 1 for GlobalTheory.PdvKm.prod_zpow_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:05:14.123257+00:00
-- url     : https://prove2.me/submissions/5a81ede3-6dc6-4022-864a-664fbd38ebb5

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
namespace GlobalTheory.PdvKm
theorem _root_.solution {ι : Type} [Fintype ι] (d : ι → ℂ) (hd : ∀ τ, d τ ≠ 0) (s : ι → ℤ) (k : ι → ℕ) :
    ∏ τ, d τ ^ ((k τ : ℤ) - s τ) = (∏ τ, d τ ^ (-(s τ))) * ∏ τ, d τ ^ k τ := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [show (k τ : ℤ) - s τ = -(s τ) + (k τ : ℤ) by ring, zpow_add₀ (hd τ), zpow_natCast]
end GlobalTheory.PdvKm
