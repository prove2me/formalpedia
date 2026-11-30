-- Prove2me | solution 1 for ReciprocityTheory.Gal.primeBelow_smul
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T20:31:40.897371+00:00
-- url     : https://prove2.me/submissions/e6e5e62f-a81d-4e79-87c3-8b80241878b1

import Definitions.hex_ab.hex_2d.Def_ReciprocityTheory_GaloisValuations_GlobalA
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Theorems.hex_63.hex_9c.Thm_ReciprocityTheory_Gal_smul_valuation_lt_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open scoped nonZeroDivisors
open ReciprocityTheory ReciprocityTheory.Gal
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
namespace ReciprocityTheory.Gal
theorem _root_.solution (g : Ω ≃ₐ[F] Ω) (A : ValuationSubring Ω) :
    primeBelow (F := F) (g • A) = g • primeBelow (F := F) A := by
  ext b
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_primeBelow, mem_primeBelow,
    smul_valuation_lt_one_iff]
  rfl
end ReciprocityTheory.Gal
