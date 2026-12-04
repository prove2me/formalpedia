-- Prove2me | solution 1 for GlobalTheory.ArcQBC.thNZ_of_thBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:28:54.128258+00:00
-- url     : https://prove2.me/submissions/06c49237-3424-47e1-a17d-2b27216aac3a

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Theorems.hex_ac.hex_4f.Thm_GlobalTheory_ArcQBC_through_iff
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcQBC
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {f : A →+* A'} {D₀ : DegPre A}
  {D₁ : DegPre A'} (p : IsPullDeg f D₀ D₁)
namespace GlobalTheory.ArcQBC
theorem _root_.solution {th : D₀.P.L.Sec} {th' : D₁.P.L.Sec} (h : ThBC p th th') (hn : ThNZ th) : ThNZ th' := by
  intro y
  obtain ⟨x₀, hx₀, hm⟩ := hn (spMap f y)
  obtain ⟨x, hx₁, hx₂⟩ := Scheme.exists_preimage_of_isPullback (pull_grp p).1 x₀ y hx₀
  obtain rfl : prj p x = x₀ := hx₁
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hm
  have hj' : prj p x ∈ D₀.P.L.U j := D₀.P.A.left.basicOpen_le _ hj
  obtain ⟨k, hk⟩ := exists_chart D₁.P.isLB x
  have u₀ : IsUnit (gs (𝟙 _) (prj p x) _ (th.f j)) := by
    rw [gs_eq (𝟙 _) (prj p x) _ hj']; exact (D₀.P.A.left.mem_basicOpen _ _ hj').1 hj
  have u₁ : IsUnit (gs (prj p) x _ (th.f j)) := by rw [gs_stalkMap (prj p) x _ hj']; exact u₀.map _
  have e := (through_iff _ _).1 h x j k hj' hk
  rw [Category.id_comp] at e
  have u₂ := isUnit_of_mul_isUnit_right (e ▸ u₁)
  refine ⟨x, hx₂, TopologicalSpace.Opens.mem_iSup.2 ⟨k, (D₁.P.A.left.mem_basicOpen _ _ hk).2 ?_⟩⟩
  rwa [gs_eq _ _ _ hk] at u₂
end GlobalTheory.ArcQBC
