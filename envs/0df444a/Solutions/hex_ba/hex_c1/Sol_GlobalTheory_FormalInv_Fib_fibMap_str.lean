-- Prove2me | solution 1 for GlobalTheory.FormalInv.Fib.fibMap_str
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:57:56.145005+00:00
-- url     : https://prove2.me/submissions/7658f0dd-4bde-4da8-8643-b20d1fa6c992

import Mathlib
import Definitions.hex_40.hex_e2.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HenselianLocalRingOfIsAdicComplete
import Definitions.hex_51.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__SmoothNearbyCycles_7e48bc9f21529255
import Definitions.hex_18.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpBijectiveIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.FormalInv GlobalTheory.FormalInv.Fib
variable {O : Type} [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω]
namespace GlobalTheory.FormalInv.Fib
theorem _root_.solution {A : Type} [CommRing A] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of O)) {C B : Type}
    [CommRing C] [Algebra A C] [CommRing B] [Algebra A B] (u : C →ₐ[A] B) :
    fibMap Ω g u ≫ fibStr Ω g C = fibStr Ω g B := by
  apply pullback.hom_ext
  · simp only [fibMap, fibStr, Category.assoc, GlobalTheory.NCyc.gfibMap_fst, GlobalTheory.NCyc.gfibMap_fst_assoc]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
  · simp only [fibMap, fibStr, Category.assoc, GlobalTheory.NCyc.gfibMap_snd]
end GlobalTheory.FormalInv.Fib
