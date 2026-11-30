-- Prove2me | solution 1 for GlobalTheory.AffineCover.exists_sec_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:47:06.765557+00:00
-- url     : https://prove2.me/submissions/1eb04e9b-205b-46af-b6d2-afcccda3a598

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat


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
theorem _root_.solution {I : Type} [Fintype I] (c : I → Γ(Y, ⊤)) (s : I → M.Sec) :
    ∃ t : M.Sec, ∀ k, t.f k = ∑ i, resG Y le_top (c i) * (s i).f k :=
  ⟨⟨fun k => ∑ i, resG Y le_top (c i) * (s i).f k, fun j j' => by
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (DVR.SecOps.secScale (c i) (s i)).compat j j'⟩, fun _ => rfl⟩
end GlobalTheory.AffineCover
