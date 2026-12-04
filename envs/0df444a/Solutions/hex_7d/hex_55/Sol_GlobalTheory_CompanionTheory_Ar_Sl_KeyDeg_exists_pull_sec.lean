-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg.exists_pull_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:13:45.594864+00:00
-- url     : https://prove2.me/submissions/c6733c87-a44b-4aa7-83eb-28762e509aac

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LeWchartOne
import Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_b6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtension
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_4a.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionModuleFieldExtMap
import Theorems.hex_c5.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDeg_PullSec_IsMoved_mem_nonzeroLocus
import Theorems.hex_2f.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDeg_PullSec_IsMoved_smul
import Theorems.hex_2e.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDeg_PullSec_exists_moved
import Theorems.hex_fe.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_Sl_KeyDeg_PullSec_exists_lift
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_5b.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Sl_ExtTrans_pGen_powIso
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_25.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isPullCubical_iff
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
open GlobalTheory.CompanionTheory.Ar.Sl.ExtTrans
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
open PullSec
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (D' : PPData H L') (_ : D.Ext D'), ∃ P : SecMod D.t.G.hom (LB.LinComb D.t.PP.L (K := Fin 1) (fun _ => 𝟙 _) (fun _ => ((1 : ℕ) : ℤ))) → SecMod D'.t.G.hom (LB.LinComb D'.t.PP.L (K := Fin 1) (fun _ => 𝟙 _) (fun _ => ((1 : ℕ) : ℤ))), (∀ (a : 𝓞 L) s, P (a • s) = algebraMap (𝓞 L) (𝓞 L') a • P s) ∧ ∀ (s : SecMod D.t.G.hom (LB.LinComb D.t.PP.L (K := Fin 1) (fun _ => 𝟙 _) (fun _ => ((1 : ℕ) : ℤ)))) (b' : Sp (𝓞 L')) (y : D.t.G.left), D.t.G.hom y = spMap (algebraMap (𝓞 L) (𝓞 L')) b' → y ∈ Out.nonzeroLocus (M := (LB.LinComb D.t.PP.L (K := Fin 1) (fun _ => 𝟙 _) (fun _ => ((1 : ℕ) : ℤ)))) s → ∃ y' : D'.t.G.left, D'.t.G.hom y' = b' ∧ y' ∈ Out.nonzeroLocus (M := (LB.LinComb D'.t.PP.L (K := Fin 1) (fun _ => 𝟙 _) (fun _ => ((1 : ℕ) : ℤ)))) (P s) := by
  intro E _ _ _ H L _ _ D L' _ _ _ D' m
  obtain ⟨w, gw, -, -⟩ := (isPullCubical_iff m.cm D.t.cub D'.t.cub).1 m.lin
  have hM : (PowB D.t.PP.L 1).IsLB := ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB D.t.PP.L D.t.PP.isLB _ _
  have hM' : (PowB D'.t.PP.L 1).IsLB := ReciprocityTheory.ChartRestriction.G.DVR.linComb_isLB D'.t.PP.L D'.t.PP.isLB _ _
  have hex := fun s : (PowB D.t.PP.L 1).Sec => exists_moved (pGen_powIso gw 1) hM hM' s
  choose P hP using hex
  refine ⟨P, fun a s => ?_, fun s b' y e hy => ?_⟩
  · exact IsMoved.smul (p := D.t.G.hom) (p' := D'.t.G.hom) hM (algebraMap (𝓞 L) (𝓞 L')) m.cart.1.w a (hP s) (hP (a • s))
  · obtain ⟨y', h₁, h₂⟩ := exists_lift m.cart.1 b' y e
    exact ⟨y', h₁, (hP s).mem_nonzeroLocus hM hM' (by rw [h₂]; exact hy)⟩
end GlobalTheory.CompanionTheory.Ar.Sl.KeyDeg
