-- Prove2me | solution 1 for GlobalTheory.ArcCompare.existsUnique_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:17.210198+00:00
-- url     : https://prove2.me/submissions/f119dd0f-0750-47f3-a407-a1d9988ba1b6

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_cf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIffStatement
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullbackStatement
import Definitions.hex_cd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMapStatement
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentPointStatement
import Definitions.hex_ba.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamilyStatement
import Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints hiding Wit WitBC
open GlobalTheory.ConstTan GlobalTheory.FormalPoint ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj MonObj
namespace GlobalTheory.ArcCompare
theorem _root_.solution {X : Scheme.{0}} {L : LB X} (σ : Out.H0 L 1) : ∃! θ : L.Sec, SectionOfLineBundleOne σ θ := by
  have le : ∀ j, L.U j ≤ LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => j) := fun j y hy => Set.mem_iInter.2 fun _ => hy
  have g : ∀ (y : X) j j', y ∈ L.U j → y ∈ L.U j' → gm (𝟙 X) y _
      ((LB.LinComb L (K := Fin 1) (fun _ => 𝟙 X) (fun _ => ((1 : ℕ) : ℤ))).g (fun _ => j) (fun _ => j')) =
      gm (𝟙 X) y (L.U j ⊓ L.U j') (L.g j j') := fun y j j' h h' =>
    (gm_linComb L _ _ (𝟙 X) y _ _ (le j h) (le j' h')).trans (by
      rw [Fin.prod_univ_one, Nat.cast_one, zpow_one, Category.id_comp])
  refine ⟨⟨fun j => resG X (le j) (σ.f fun _ => j), fun j j' => fn_ext fun y hy => ?_⟩, ?_, fun θ h => ?_⟩
  · exact (gs_res (𝟙 X) y _ hy _).trans ((gs_res (𝟙 X) y (le j) hy.1 _).trans ((gs_compat σ (𝟙 X) y (le j hy.1) (le j' hy.2)).trans
      (Eq.symm ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·)
        ((gs_unit _ y _ hy _).trans (congrArg Units.val (g y j j' hy.1 hy.2).symm))
        ((gs_res (𝟙 X) y _ hy _).trans (gs_res (𝟙 X) y (le j') hy.2 _)))))))
  · intro (j : Fin 1 → L.ι) h
    obtain ⟨i, rfl⟩ : ∃ i, j = fun _ => i := ⟨j 0, funext fun k => congrArg j (Subsingleton.elim k 0)⟩
    exact fn_ext fun y hy => ((gs_res (𝟙 X) y h hy _).trans (gs_res (𝟙 X) y (le i) (h hy) _)).symm
  · obtain ⟨f, hf⟩ := θ
    congr 1
    funext j
    have l' : LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => j) ≤ L.U j := LB.wchart_le L _ _ 0
    refine fn_ext fun y hy => Eq.symm ((gs_res (𝟙 X) y (le j) hy _).trans ?_)
    exact (congrArg (gs (𝟙 X) y _) (h (fun _ => j) l')).trans (gs_res (𝟙 X) y l' (le j hy) _)
end GlobalTheory.ArcCompare
