-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.exists_pairing_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:05:48.006796+00:00
-- url     : https://prove2.me/submissions/e60dc52d-ff19-4a92-9b0b-b316cb00b8a3

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Theorems.hex_35.hex_c4.Thm_GlobalTheory_ZH_RatModel_pairing_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
variable {J : Type} [Fintype J]
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {I : Type} [Fintype I] (s : J → Ω') {S : Subalgebra o Ω} {a : I → J → Ω} {v : J → Ω}
    (hv : v ∈ Submodule.span S (Set.range a)) :
    ∃ c : I → Ω, (∀ i, c i ∈ S) ∧ pairing φ s v = ∑ i, φ (c i) * pairing φ s (a i) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
  exact ⟨fun i => c i, fun i => (c i).2, pairing_sum s (fun i => (c i : Ω)) a⟩
end GlobalTheory.ZH.RatModel
