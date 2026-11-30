-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.KG.loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:01:58.022167+00:00
-- url     : https://prove2.me/submissions/86a3f170-1c3c-42ab-b4b5-da43286ed9b0

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_cb.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_locW_smul
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) (w : D.what₂.places.Pl)
namespace Formalism.MainNotions.OrbitPlaces
namespace KG
theorem _root_.solution {i : ℕ} {s : ℝ} (h : KG M w i s) (z : (M.lat i).V) (hz : z ∈ locW D.what₂.places w (M.lat i).L) :
    ∃ y, M.emb (i + 1) y = C.K i (M.emb i z) ∧ VGe D w (M.lat (i + 1)).L y s := by
  unfold locW at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, by rw [map_zero, map_zero]; exact ((C.Klin i).map_zero).symm, VGe.zero s⟩
  | add x y _ _ hx hy =>
    obtain ⟨y1, e1, v1⟩ := hx
    obtain ⟨y2, e2, v2⟩ := hy
    exact ⟨y1 + y2, by rw [map_add, map_add, e1, e2]; exact ((C.Klin i).map_add _ _).symm, VGe.add v1 v2⟩
  | smul r x _ hx =>
    obtain ⟨y1, e1, v1⟩ := hx
    refine ⟨(r : D.what₂.LL) • y1, ?_, ?_⟩
    · rw [Subring.smul_def, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, e1]
      exact ((C.Klin i).map_smul _ _).symm
    · obtain ⟨a, z, hz, rfl, ha⟩ := v1
      exact ⟨a, (r : D.what₂.LL) • z, locW_smul hz r.2, by rw [smul_comm], ha⟩
end KG
end Formalism.MainNotions.OrbitPlaces
