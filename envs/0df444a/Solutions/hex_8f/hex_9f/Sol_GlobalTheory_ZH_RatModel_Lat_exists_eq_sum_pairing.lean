-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.Lat.exists_eq_sum_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:15:41.127261+00:00
-- url     : https://prove2.me/submissions/a45306bc-b94f-4a86-8d38-a88bb1ebf15d

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Theorems.hex_35.hex_c4.Thm_GlobalTheory_ZH_RatModel_pairing_sum
import Theorems.hex_90.hex_31.Thm_GlobalTheory_ZH_RatModel_exists_pairing_eq
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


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
namespace Lat
theorem _root_.solution [DecidableEq J] (EE : M.Lat J) (s : J → Ω') {I : Type} [Fintype I]
    {a : I → J → Ω} {z : M.Z} (h : EE.E z = Submodule.span (M.O z) (Set.range a)) (j : J) :
    ∃ c : I → Ω, s j = ∑ i, φ (c i) * pairing φ s (a i) := by
  obtain ⟨U, b, hz, hb, H⟩ := EE.loc z
  have h1 : ∀ l, b l ∈ Submodule.span (M.O z) (Set.range a) := fun l =>
    h ▸ H z hz ▸ Submodule.subset_span ⟨l, rfl⟩
  choose c _ hc using fun l => exists_pairing_eq (φ := φ) s (h1 l)
  have e : (Pi.single j 1 : J → Ω) = ∑ l, b⁻¹ j l • b l := by
    ext j'
    have := congrFun (congrFun (Matrix.nonsing_inv_mul b (isUnit_iff_ne_zero.2 hb)) j) j'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp [Finset.sum_apply, this, Pi.single_apply, eq_comm]
  have e2 : pairing φ s (Pi.single j 1) = s j := by
    simp [pairing, Pi.single_apply, apply_ite φ]
  refine ⟨fun i => ∑ l, b⁻¹ j l * c l i, ?_⟩
  rw [← e2, e]
  refine (pairing_sum s (fun l => b⁻¹ j l) fun l => b l).trans ?_
  simp only [hc, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
  exact Finset.sum_comm
end Lat
end GlobalTheory.ZH.RatModel
