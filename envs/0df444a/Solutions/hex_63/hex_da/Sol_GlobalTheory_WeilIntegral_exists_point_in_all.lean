-- Prove2me | solution 1 for GlobalTheory.WeilIntegral.exists_point_in_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:11.586684+00:00
-- url     : https://prove2.me/submissions/35cf8e56-460c-4cb3-a8d1-9bb71ecbe22e

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatesIntoHolds
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open GlobalTheory.ChTor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral
namespace GlobalTheory.WeilIntegral
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}} (π : X ⟶ Y)
    [LocallyOfFiniteType π] [GeometricallyIntegral π] (x : Sp K ⟶ Y) {J : Type} [Finite J]
    (U : J → X.Opens) (hU : ∀ i, ∃ q : X, q ∈ U i ∧ π q = x (IsLocalRing.closedPoint K)) :
    ∃ g : Sp K ⟶ X, g ≫ π = x ∧ ∀ i, g (IsLocalRing.closedPoint K) ∈ U i := by
  have : IsIntegral (pullback π x) :=
    GeometricallyIntegral.geometrically_isIntegral x _ _ (IsPullback.of_hasPullback π x)
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd π x)
  have hgen : ∀ i, pullback.fst π x (genericPoint (pullback π x :)) ∈ U i := fun i => by
    obtain ⟨q, hq, hx⟩ := hU i
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := x) q
      (IsLocalRing.closedPoint K) hx
    exact ((genericPoint_specializes z).map (pullback.fst π x).continuous).mem_open (U i).isOpen (hz ▸ hq)
  obtain ⟨c, hcO, hc'⟩ := nonempty_inter_closedPoints
    (Z := ⋂ i, ((pullback.fst π x ⁻¹ᵁ U i : (pullback π x).Opens) : Set (pullback π x :))) ⟨_, Set.mem_iInter.2 hgen⟩
    (isOpen_iInter_of_finite fun i => (pullback.fst π x ⁻¹ᵁ U i).isOpen).isLocallyClosed
  have hc : IsClosed {c} := hc'
  refine ⟨pointOfClosedPoint (pullback.snd π x) c hc ≫ pullback.fst π x, ?_, fun i => ?_⟩
  · rw [Category.assoc, pullback.condition, pointOfClosedPoint_comp_assoc]
  · show pullback.fst π x (pointOfClosedPoint (pullback.snd π x) c hc _) ∈ U i
    exact (congrArg (fun t => pullback.fst π x t ∈ U i)
      (pointOfClosedPoint_apply (pullback.snd π x) c hc _)).mpr (Set.mem_iInter.1 hcO i)
end GlobalTheory.WeilIntegral
