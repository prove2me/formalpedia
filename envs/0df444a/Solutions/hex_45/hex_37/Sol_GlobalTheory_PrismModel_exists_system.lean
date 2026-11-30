-- Prove2me | solution 1 for GlobalTheory.PrismModel.exists_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:25:59.511163+00:00
-- url     : https://prove2.me/submissions/7b91957b-84cc-49fe-9132-0ffb14b46d29

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_eb.hex_a8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCobOneOfIntegral_e8a0983066bf6169
import Theorems.hex_cd.hex_bd.Thm_GlobalTheory_PrismModel_isPrimitiveSystem_of_one
import Theorems.hex_eb.hex_c4.Thm_ReciprocityTheory_PGsh_exists_eps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismModel
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
namespace GlobalTheory.PrismModel
theorem _root_.solution (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C]
    [NormedAlgebra ℚ_[p] C] [IsAlgClosed C] (O : Type) [CommRing O] [Algebra O C]
    (H : IsIntegers O C) [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O] :
    ∃ ε : PreTilt O p, IsPrimitiveSystem ε := by
  have : IsUltrametricDist C := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : CharZero C := (RingHom.charZero_iff (algebraMap ℚ_[p] C).injective).mp inferInstance
  have hv : (NormedField.valuation (K := C)).Integers O :=
    { hom_inj := H.inj
      map_le_one := fun a => by
        rw [NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnnorm]
        exact (H.mem_iff _).1 ⟨a, rfl⟩
      exists_of_le_one := fun r hr => by
        rw [NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnnorm] at hr
        exact (H.mem_iff r).2 hr }
  obtain ⟨ε, hε⟩ := ReciprocityTheory.PGsh.exists_eps (p := p) C NormedField.valuation O hv
  exact ⟨ε, isPrimitiveSystem_of_one hε⟩
end GlobalTheory.PrismModel
