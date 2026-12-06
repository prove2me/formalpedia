-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.Local.inOpen_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:09.265189+00:00
-- url     : https://prove2.me/submissions/979c4c44-d14d-419e-a263-1c6de60ad6b6

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteDualNumber
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_52.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingIntegral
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral GlobalTheory.WeilIntegral.Local
namespace GlobalTheory.WeilIntegral.Local
theorem _root_.solution {O : Type} [CommRing O] [IsLocalRing O] {B : Type} [CommRing B] [Algebra O B]
    [IsLocalRing B] (ψ : B →ₐ[O] O) {X : Over (Sp O)} {U : X.left.Opens} {w : specO O B ⟶ X}
    (h : InOpen U (ptMap ψ ≫ w)) : InOpen U w := by
  have hs : Function.Surjective ψ.toRingHom := fun a => ⟨algebraMap O B a, ψ.commutes a⟩
  haveI : IsLocalHom ψ.toRingHom := IsLocalHom.of_surjective _ hs
  unfold InOpen at h ⊢
  rw [Over.comp_left, Scheme.Hom.comp_preimage] at h
  refine (IsLocalRing.closedPoint_mem_iff (R := B) _).1 ?_
  have h1 : IsLocalRing.closedPoint O ∈ (ptMap ψ).left ⁻¹ᵁ (w.left ⁻¹ᵁ U) := by
    rw [h]; trivial
  have h2 : (ptMap ψ).left (IsLocalRing.closedPoint O) = IsLocalRing.closedPoint B :=
    IsLocalRing.comap_closedPoint ψ.toRingHom
  rw [← h2]
  exact h1
end GlobalTheory.WeilIntegral.Local
