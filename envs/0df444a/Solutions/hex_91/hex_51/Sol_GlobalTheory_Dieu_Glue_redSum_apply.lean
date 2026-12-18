-- Prove2me | solution 1 for GlobalTheory.Dieu.Glue.redSum_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:39:59.590634+00:00
-- url     : https://prove2.me/submissions/82ada2c2-34db-4370-97f0-a0e1238c09d1

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzEtDualOfIso
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplitting
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Definitions.hex_0e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulId
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomConnectedFactorThroughPartStatement
import Definitions.hex_14.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomEtaleFactorThroughPartStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDieudonneFunctorGluedConnectedEtale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.Glue
variable {p : ℕ}
variable [Fact p.Prime] {P : ∀ (k : Type) [CommRing k], PDivGroup p k → Prop} (B : Base p P)
  {k : Type} [Field k] [CharP k p] [PerfectRing k p]
namespace GlobalTheory.Dieu.Glue
theorem _root_.solution {W : Type} [CommRing W] (τ : W →+* k) {M₀ M₁ : Type} [AddCommGroup M₀] [Module W M₀]
    [AddCommGroup M₁] [Module W M₁] {G G₀ G₁ : PDivGroup p k} (q₀ : G ⟶ G₀) (q₁ : G ⟶ G₁)
    (r₀ : M₀ →ₛₗ[τ] G₀.RigExt) (r₁ : M₁ →ₛₗ[τ] G₁.RigExt) (m : M₀ × M₁) :
    redSum τ q₀ q₁ r₀ r₁ m = rigExtMap q₀ (r₀ m.1) + rigExtMap q₁ (r₁ m.2) := rfl
end GlobalTheory.Dieu.Glue
