-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.span_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:26:07.670382+00:00
-- url     : https://prove2.me/submissions/389836cb-fe2a-40ab-ad40-b09ccc691894

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
import Theorems.hex_df.hex_2b.Thm_GlobalTheory_ArcBaseChange_fib_snd
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_ArcBaseChange_hasVal_pullFib
import Theorems.hex_3d.hex_c6.Thm_GlobalTheory_ArcBaseChange_isExtension_pullFib
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_b0.hex_0c.Thm_GlobalTheory_FieldBaseChange_IsExtension_exists_sum
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
variable {K F : Type} [Field K] [Field F] [Algebra K F] {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp K ⟶ S}
  {L : LB G.left}
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution (hG : IsSemiAbelian G) (hL : L.IsLB) {m : ℕ} {V I : Type} (x : V → (Over.mk y ⟶ G))
    (τ : V → L.ι → K) (φ : I → V → K)
    (h : ∀ s : SecP L (pullback.fst G.hom y) m, ∃ (n : ℕ) (r : Fin n → K) (i : Fin n → I),
      ∀ v, HasVal s (fib (x v)) (τ v) (∑ a, r a * φ (i a) v))
    (s : SecP L (pullback.fst G.hom (spMap (algebraMap K F) ≫ y)) m) :
    ∃ (n : ℕ) (r : Fin n → F) (i : Fin n → I), ∀ v, HasVal s (fib (toSmall y (algebraMap K F) ≫ x v))
      (fun j => algebraMap K F (τ v j)) (∑ a, r a * algebraMap K F (φ (i a) v)) := by
  obtain ⟨N, c, t, e⟩ := (isExtension_pullFib (F := F) (y := y) hG hL m).exists_sum s
  choose n r i hr using fun b => h (t b)
  let ρ := (Fintype.equivFin (Σ b, Fin (n b))).symm
  refine ⟨_, fun a => c (ρ a).1 * algebraMap K F (r _ (ρ a).2), fun a => i _ (ρ a).2, fun v j hj => ?_⟩
  rw [ρ.sum_comp (fun a => c a.1 * algebraMap K F (r _ a.2) * algebraMap K F (φ (i _ a.2) v)), Fintype.sum_sigma,
    Finset.sum_mul]
  refine (congrArg (evalAt _ m _ (fib_snd _) j hj) e).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
  refine (congrArg (c b * ·) (hasVal_pullFib _ (hr b v) j hj)).trans ?_
  simp only [map_sum, map_mul, ← _root_.mul_assoc, Finset.mul_sum]
end GlobalTheory.ArcBaseChange
