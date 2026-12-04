-- Prove2me | solution 1 for GlobalTheory.FieldPair.Model.simple_pole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:21:26.918278+00:00
-- url     : https://prove2.me/submissions/b0575216-204b-4a95-b718-ed82213d31ad

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_00.hex_6b.Thm_GlobalTheory_Discrepancy_DivOver_ord_inv
import Theorems.hex_03.hex_74.Thm_GlobalTheory_FieldPair_Place_IsFormOrd_ne_zero
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_FieldPair_Place_ext
import Theorems.hex_c9.hex_cd.Thm_GlobalTheory_FieldPair_Place_formOrd_smul_toRat
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_FieldPair_Place_ord_inv
import Theorems.hex_88.hex_6f.Thm_GlobalTheory_FieldPair_Place_ord_irreducible
import Theorems.hex_ab.hex_1e.Thm_GlobalTheory_FieldPair_Place_toRat_ne_zero
import Theorems.hex_98.hex_37.Thm_GlobalTheory_FieldPair_effAt_ring_iff
import Theorems.hex_c1.hex_9d.Thm_GlobalTheory_FieldPair_klt_ring_iff
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
namespace GlobalTheory.FieldPair.Model
theorem _root_.solution (E : Place c) {ω : Forms E.const n} (hω : IsFreeGen E.ring ω)
    {t : E.ring} (ht : Irreducible t) :
    ¬ Klt c n E.ring.toSubring ((t : K)⁻¹ • E.toRat n ω) 0 ∧
      EffAt c n E.ring.toSubring ((t : K)⁻¹ • E.toRat n ω) 0 := by
  have h0 : (t : K)⁻¹ ≠ 0 := inv_ne_zero fun h => ht.ne_zero (Subtype.ext h)
  have h1 := smul_ne_zero h0 (E.toRat_ne_zero hω)
  rw [klt_ring_iff E h1 rfl, effAt_ring_iff E h1 rfl, Place.disc, E.formOrd_smul_toRat hω h0,
    E.ord_inv, E.ord_irreducible ht]
  norm_num
end GlobalTheory.FieldPair.Model
