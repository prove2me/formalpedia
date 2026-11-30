-- Prove2me | solution 1 for GlobalTheory.FamGerm.Pt1.exists_frameSer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:21:49.599176+00:00
-- url     : https://prove2.me/submissions/0f54a475-2acf-46fa-a762-82f2322397ea

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosIdSt
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_5c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIndexOfLocal
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_a6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPowMulEqOne
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Theorems.hex_a5.hex_21.Thm_GlobalTheory_JetRoad_jetRoad
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS FB ev Dof)
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FamGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type} [CommRing V] [IsDomain V]
  [IsDiscreteValuationRing V] {F : Type} [Field F] [Algebra (FractionRing V) F] (y : Pt1 E H V F)
namespace GlobalTheory.FamGerm
namespace Pt1
theorem _root_.solution : ∃ r : PS V 1 y.d, JetSer.IsSer1 y.x _ (y.ρ.s (fun _ => y.j)).val r := by
  refine ((JetRoad.jetRoad.2.2.2.2.2.2.2.2.1 V y.t.G y.d y.x y.hx).1 _ ?_ _).exists
  have := y.t.act.hom H.w0
  intro z hz
  have hj := y.hj hz
  refine Set.mem_iInter.2 fun i => ?_
  have key : ∀ i, η[y.t.G].left ≫ JetSer.primφ (y.t.act.act H.w0) i = η[y.t.G].left := by
    intro i
    fin_cases i
    · exact Category.comp_id _
    · show η[y.t.G].left ≫ (𝟙 y.t.G * y.t.act.act H.w0 : y.t.G ⟶ y.t.G).left = _
      rw [← Over.comp_left, MonObj.comp_mul, Category.comp_id, IsMonHom.one_hom]
      have e : η[y.t.G] = (1 : 𝟙_ _ ⟶ y.t.G) := by simp [Hom.one_def]
      rw [e, _root_.mul_one]
    · exact Category.comp_id _
    · show η[y.t.G].left ≫ (y.t.act.act H.w0).left = _
      rw [← Over.comp_left, IsMonHom.one_hom]
    · show η[y.t.G].left ≫ (1 : y.t.G ⟶ y.t.G).left = _
      rw [← Over.comp_left, MonObj.comp_one]
      simp [Hom.one_def]
  have : (η[y.t.G].left ≫ JetSer.primφ (y.t.act.act H.w0) i) z ∈ y.P.U.LG.L.U y.j := by rw [key]; exact hj
  exact this
end Pt1
end GlobalTheory.FamGerm
