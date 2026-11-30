-- Prove2me | solution 1 for GlobalTheory.EigenGerm.isSer1_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:42:57.949885+00:00
-- url     : https://prove2.me/submissions/6c21cb11-c152-4481-97ce-d7c1861c0869

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_e0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SubstMapAlgebraMap
import Definitions.hex_1d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InvariantDerivAlongEndo
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGoodConst
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Theorems.hex_c3.hex_6f.Thm_GlobalTheory_EigenGerm_exists_evHom
import Theorems.hex_49.hex_dc.Thm_GlobalTheory_JetSer_fnVal_eq_fnValHom
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_5e.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_single_point_zero_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.JetSer
open ReciprocityTheory.ChartRestriction.G.Out (scal resTop)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
variable {A R : Type} [CommRing A] [CommRing R] {X : Scheme.{0}}
variable {G : Over (Spec (CommRingCat.of R))} {d : ℕ} {x : Fam G (Fin d)} {U : G.left.Opens}
namespace GlobalTheory.EigenGerm
theorem _root_.solution (hJ : JetAlgSt) {f f' : Γ(G.left, U)} {g g' : PS R 1 d} (h : IsSer1 x U f g)
    (h' : IsSer1 x U f' g') : IsSer1 x U (f * f') (g * g') := by
  intro n a y hy m
  obtain ⟨τ, hτ, -⟩ := (hJ R (Fin n × Fin d)).1 m
  obtain ⟨Ψ, hΨ⟩ := exists_evHom (a := ![a]) (single_point_zero_constant hy.1)
  obtain ⟨h₁, h₂⟩ := h n a y hy m
  obtain ⟨-, h₃⟩ := h' n a y hy m
  refine ⟨h₁, ?_⟩
  rw [fnVal_eq_fnValHom _ _ h₁] at h₂ h₃ ⊢
  rw [map_mul, h₂, h₃, hΨ, hΨ, hΨ, map_mul, ← hτ, ← hτ, ← hτ, map_mul]
end GlobalTheory.EigenGerm
