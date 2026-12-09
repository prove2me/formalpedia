-- Prove2me | solution 1 for GlobalTheory.LocM.Inhab.exists_flagAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:42:12.927615+00:00
-- url     : https://prove2.me/submissions/8ee44a35-0250-457d-8c4d-b7dbb5bef227

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_ae.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_03.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsTransitionUnique
import Definitions.hex_3f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsDiscreteValuationRingPlace
import Definitions.hex_6b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenImmersionGeneric
import Theorems.hex_d3.hex_72.Thm_GlobalTheory_LocM_Inhab_isOpenImmersion_generic
import Theorems.hex_28.hex_10.Thm_GlobalTheory_LocM_Inhab_frame_bc
import Theorems.hex_70.hex_0d.Thm_GlobalTheory_LocM_Inhab_sameFlag_refl
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3d.hex_33.Thm_GlobalTheory_ArcValuationSetting_isDiscreteValuationRing_place
import Theorems.hex_9b.hex_cd.Thm_GlobalTheory_DvrModel_isOpenImmersion_generic
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Inhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
variable {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ}
open GlobalTheory.Frames.EigenBaseChange
variable {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.LocM.Inhab
theorem _root_.solution (hp : p ≠ 0) (hW : (p : ℂ) ∈ W.nonunits) (Z : Mdl Y i₀) {k : Type} [Field k] (w : Sp k ⟶ Z.X)
    (hw : Set.range w ⊆ Z.opn) : ∃ u, Z.FlagAt w u := by
  have := GlobalTheory.ArcValuationSetting.isDiscreteValuationRing_place Z.i.c W hp hW
  have := isOpenImmersion_generic (Z.i.c.V W)
  have := (Y Z.i).jQ_open
  have hj : IsOpenImmersion (Y Z.i).j := by unfold Model.j; infer_instance
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (Z.cover.ge (hw ⟨default, rfl⟩))
  have hc : IsOpenImmersion (Z.chart a) := (Z.U a).2.isOpenImmersion_fromSpec
  have hr : Set.range (Z.chart a) = (Z.U a).1 := (Z.U a).2.range_fromSpec
  let v := IsOpenImmersion.lift (Z.chart a) w (by
    rw [hr]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default]
    exact ha)
  have hv : v ≫ Z.chart a = w := IsOpenImmersion.lift_fac _ _ _
  let φ : Γ(Z.X, (Z.U a).1) →+* k := (Spec.preimage v).hom
  have hφ : spMap φ = v := Spec.map_preimage v
  let q := IsOpenImmersion.lift (Y Z.i).j (Z.chart a ≫ Z.π) (by
    rintro _ ⟨x, rfl⟩
    have : Z.chart a x ∈ Z.opn := Z.cover.le (Set.mem_iUnion.2 ⟨a, hr.le ⟨x, rfl⟩⟩)
    rw [Scheme.Hom.comp_apply]
    exact this)
  have hq : q ≫ (Y Z.i).j = Z.chart a ≫ Z.π := IsOpenImmersion.lift_fac _ _ _
  have h := frame_bc (Y Z.i) (Z.alg a) φ q (Z.fr a) (by rw [hq]; exact Z.frame a)
  rw [hq, hφ, ← Category.assoc, hv] at h
  exact ⟨_, a, φ, by rw [hφ, hv], h, sameFlag_refl _ _ _ _ fun τ i => (h.1 τ i).1⟩
end GlobalTheory.LocM.Inhab
