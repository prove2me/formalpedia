-- Prove2me | solution 1 for GlobalTheory.restrictScalars_mem_inertia_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:00:22.407217+00:00
-- url     : https://prove2.me/submissions/0fe9c41f-b62c-4e51-80a6-6542a84f0ba8

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_e7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeBaseChangeFieldAndCommStatement
import Definitions.hex_09.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionKillingFiniteTateModuleImagStatement
import Definitions.hex_19.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingOfIsAboveStatement
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePerfectAndCharStatement
import Definitions.hex_1a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisRepresentationTateModuleBaseChangeEqOneIffStatement
import Definitions.hex_94.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPotentialGoodReductionOfFiniteImageInertia
import Theorems.hex_52.hex_d9.Thm_GlobalTheory_Published_AbVarRed_mem_inertia_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L]
    [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] (V : ValuationSubring Ω) (σ : Ω ≃ₐ[L] Ω)
    (h : σ ∈ inertia L V) : σ.restrictScalars K ∈ inertia K V := by
  rw [mem_inertia_iff] at h ⊢
  refine ⟨?_, h.2⟩
  have h1 := h.1
  ext x
  conv_rhs => rw [← h1]
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  rfl
end GlobalTheory
