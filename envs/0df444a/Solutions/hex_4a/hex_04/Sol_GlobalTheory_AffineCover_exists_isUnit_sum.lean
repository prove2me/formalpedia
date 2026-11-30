-- Prove2me | solution 1 for GlobalTheory.AffineCover.exists_isUnit_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:33:40.136143+00:00
-- url     : https://prove2.me/submissions/e33df307-a7fd-4bfd-8878-9a91e1f66b42

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AffineCover
variable {Y : Scheme.{0}} {M : LB Y}
namespace GlobalTheory.AffineCover
theorem _root_.solution {K : Type} [Field K] [Infinite K] {I J : Type} [Fintype I] [Finite J]
    (R : J → Type) [∀ j, CommRing (R j)] [∀ j, IsLocalRing (R j)] (ψ : ∀ j, K →+* R j) (a : ∀ j, I → R j)
    (h : ∀ j, ∃ i, IsUnit (a j i)) : ∃ c : I → K, ∀ j, IsUnit (∑ i, ψ j (c i) * a j i) := by
  classical
  let p : J → Submodule K (I → K) := fun j =>
    { carrier := {c | ∑ i, ψ j (c i) * a j i ∈ IsLocalRing.maximalIdeal (R j)}
      add_mem' := fun {c d} hc hd => by
        have := (IsLocalRing.maximalIdeal (R j)).add_mem hc hd
        simpa [add_mul, Finset.sum_add_distrib] using this
      zero_mem' := by simp
      smul_mem' := fun e c hc => by
        have := (IsLocalRing.maximalIdeal (R j)).mul_mem_left (ψ j e) hc
        simpa [Finset.mul_sum, _root_.mul_assoc] using this }
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p fun j hj => by
    obtain ⟨i, hi⟩ := h j
    have : ∑ l, ψ j ((Pi.single i 1 : I → K) l) * a j l ∈ IsLocalRing.maximalIdeal (R j) :=
      (hj.ge Submodule.mem_top : (Pi.single i 1 : I → K) ∈ p j)
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)] at this
    simp only [Pi.single_eq_same, map_one, _root_.one_mul] at this
    exact this hi
  exact ⟨c, fun j => not_not.1 (hc j)⟩
end GlobalTheory.AffineCover
