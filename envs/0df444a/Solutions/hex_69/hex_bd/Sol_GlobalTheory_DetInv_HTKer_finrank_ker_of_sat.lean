-- Prove2me | solution 1 for GlobalTheory.DetInv.HTKer.finrank_ker_of_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:07.620027+00:00
-- url     : https://prove2.me/submissions/e56206ed-3f36-4e92-99f3-b7298db0efa9

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwich
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.HTKer
namespace GlobalTheory.DetInv.HTKer
theorem _root_.solution {O M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
    [Module.IsTorsionFree O M] (a b : M →ₗ[O] M)
    (H : ∀ y, a y = 0 ↔ ∃ c : O, c ≠ 0 ∧ ∃ m, c • y = b m) :
    Module.finrank O (LinearMap.ker a) = Module.finrank O (M ⧸ LinearMap.ker b) := by
  have hle : LinearMap.range b ≤ LinearMap.ker a := by
    rintro _ ⟨m, rfl⟩
    exact (H _).2 ⟨1, one_ne_zero, m, one_smul _ _⟩
  have h1 := Submodule.rank_quotient_add_rank (R := O) ((LinearMap.range b).comap (LinearMap.ker a).subtype)
  have h2 : Module.rank O (LinearMap.ker a ⧸ (LinearMap.range b).comap (LinearMap.ker a).subtype) = 0 := by
    rw [rank_eq_zero_iff_isTorsion]
    intro x
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨c, hc, m, hm⟩ := (H y).1 hy
    refine ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, ?_⟩
    change c • Submodule.mkQ ((LinearMap.range b).comap (LinearMap.ker a).subtype) ⟨y, hy⟩ = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨m, hm.symm⟩
  rw [h2, zero_add, (Submodule.comapSubtypeEquivOfLe hle).rank_eq, ← (LinearMap.quotKerEquivRange b).rank_eq] at h1
  unfold Module.finrank
  rw [h1]
end GlobalTheory.DetInv.HTKer
