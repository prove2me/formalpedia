-- Prove2me | solution 1 for GlobalTheory.TuplePoint.range_valMap_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:27:52.637859+00:00
-- url     : https://prove2.me/submissions/3eefb79c-99c9-4f8e-aefd-0f18cad6f49d

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_3b.hex_70.Thm_GlobalTheory_TuplePoint_valMap_baseRingHom
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_TuplePoint_point_str
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_TuplePoint_le_point_preimage_iff
import Theorems.hex_01.hex_61.Thm_GlobalTheory_TuplePoint_valR_point_ratio
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.TuplePoint.point_str

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}
namespace GlobalTheory.TuplePoint
theorem _root_.solution {i : Fin (r + 1)} (h : ⊤ ≤ point o t ht ⁻¹ᵁ chart o r i) :
    Set.range (valMap (point o t ht) _ h).hom =
      Algebra.adjoin o (Set.range fun k => t k / t i) := by
  have hi : t i ≠ 0 := (le_point_preimage_iff i).mp h
  have hc : ∀ a : o, (valMap (point o t ht) _ h).hom (algebraMap o Γ(PSpace o r, chart o r i) a) =
      algebraMap o L a :=
    valMap_baseRingHom point_str h
  have hr : ∀ k, (valMap (point o t ht) _ h).hom (ratio o r i k) = t k / t i := fun k => by
    rw [← valR_eq, valR_point_ratio hi]
  ext y
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨p, rfl⟩ := (chartAlgEquiv o r i).surjective f
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, hc]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add, map_add]
      exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, map_mul, chartAlgEquiv_X, hr]
      exact mul_mem hp (Algebra.subset_adjoin ⟨j.1, rfl⟩)
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨ratio o r i k, hr k⟩
    | algebraMap a => exact ⟨_, hc a⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := hy
      exact ⟨f + g, map_add _ f g⟩
    | mul x y _ _ hx hy =>
      obtain ⟨f, rfl⟩ := hx
      obtain ⟨g, rfl⟩ := hy
      exact ⟨f * g, map_mul _ f g⟩
end GlobalTheory.TuplePoint
