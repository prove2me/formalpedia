-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.restrictHom_mem_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:31:18.565486+00:00
-- url     : https://prove2.me/submissions/aa01a792-db00-4f3a-9ebe-98b7620763aa

import Mathlib
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
variable (K : FiniteSubfield) (r : ℕ+)
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (P : Ideal (𝓞 ℚ̄)) (g : K.1.fixingSubgroup)
    (hg : (g : Gal(ℚ̄/ℚ)) ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P) :
    restrictHom (E := cyclotomicLayer K r) g ∈ MulAction.stabilizer Gal((cyclotomicLayer K r).1/K.1)
      (P.comap (ringOfIntegersIncl (cyclotomicLayer K r).1)) := by
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap, ← map_inv]
  have hx : ringOfIntegersIncl (cyclotomicLayer K r).1 (restrictHom (E := cyclotomicLayer K r) g⁻¹ • x) =
      ((g : Gal(ℚ̄/ℚ)))⁻¹ • ringOfIntegersIncl (cyclotomicLayer K r).1 x :=
    RingOfIntegers.ext rfl
  rw [hx, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hg]
end GroundTheory.ProfCoh.CyclotomicLayer
