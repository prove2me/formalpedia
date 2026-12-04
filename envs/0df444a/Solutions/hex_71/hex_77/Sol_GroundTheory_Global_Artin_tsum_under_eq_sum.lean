-- Prove2me | solution 1 for GroundTheory.Global.Artin.tsum_under_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:24.660588+00:00
-- url     : https://prove2.me/submissions/75969f93-bbb7-43b5-ab7d-81a7f9181c52

import Mathlib
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Theorems.hex_82.hex_58.Thm_GroundTheory_Global_Artin_under_eq_iff_liesOver
import Theorems.hex_e4.hex_b9.Thm_GroundTheory_Global_Artin_subfieldPlaceEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.Artin.subfieldPlaceEquiv_mk



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
open Classical
namespace GroundTheory.Global.Artin
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (g : HeightOneSpectrum (𝓞 (fixedField H)) → ℂ) :
    ∑' c : {u : HeightOneSpectrum (𝓞 (fixedField H)) // u.under (𝓞 K) = v}, g c =
      ∑ q : DoubleCoset.Quotient (H : Set Gal(L/K))
          (MulAction.stabilizer Gal(L/K) (placeAbove (L := L) v).asIdeal),
        g (subfieldPlace H (placeAbove (L := L) v) q.out) := by
  set w := placeAbove (L := L) v
  let E := (subfieldPlaceEquiv H v w).trans
    (Equiv.subtypeEquivRight (under_eq_iff_liesOver H v)).symm
  rw [← E.tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  change ((subfieldPlaceEquiv H v w q : HeightOneSpectrum (𝓞 (fixedField H)))) = _
  have h := subfieldPlaceEquiv_mk H v w q.out
  rw [DoubleCoset.out_eq'] at h
  exact h
end GroundTheory.Global.Artin
