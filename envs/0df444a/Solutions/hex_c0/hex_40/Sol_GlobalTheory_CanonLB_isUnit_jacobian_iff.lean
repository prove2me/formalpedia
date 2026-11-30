-- Prove2me | solution 1 for GlobalTheory.CanonLB.isUnit_jacobian_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:05.655862+00:00
-- url     : https://prove2.me/submissions/3edaa670-2344-4ac3-87d7-9f3721eb3cad

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_3e.hex_dc.Thm_GlobalTheory_CanonLB_jacobian_smul_om
import Theorems.hex_77.hex_f5.Thm_GlobalTheory_TopForm_IsFreeGen_smul_iff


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory
open TopForm LB CechPic TangentOrigin
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p]
variable (K K' : CanonLB p D) {V W : Y.Opens}
namespace GlobalTheory.CanonLB
theorem _root_.solution (i : K.bundle.ι) (hV : IsAffineOpen V) (h : V ≤ K.bundle.U i)
    (x : Fin D → Γ(Y, V)) : IsUnit (K.jacobian i h x) ↔ IsFrame (dOn p x) := by
  rw [← K.jacobian_smul_om i hV h x]
  constructor
  · intro hu
    exact ⟨hV, ((K.isFrame i).res hV h).gen.smul_iff.2 hu⟩
  · intro hf
    exact ((K.isFrame i).res hV h).gen.smul_iff.1 hf.gen
end GlobalTheory.CanonLB
