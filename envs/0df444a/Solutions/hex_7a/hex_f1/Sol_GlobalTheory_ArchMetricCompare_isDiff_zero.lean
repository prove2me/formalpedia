-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.isDiff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:01:31.875727+00:00
-- url     : https://prove2.me/submissions/a3c88d9e-93b2-4c17-9c31-a49b1a6638cd

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_ArchMetricCompare_isTangent_zero
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_TangentOrigin_ex_zero_left
import Theorems.hex_67.hex_89.Thm_GlobalTheory_TangentOrigin_isDiff_iff
import Theorems.hex_fb.hex_92.Thm_GlobalTheory_TangentOrigin_jet_snd
import Theorems.hex_a7.hex_ae.Thm_GlobalTheory_TangentOrigin_tangent_fst
import Theorems.hex_80.hex_39.Thm_GlobalTheory_TangentOrigin_tangent_mem_iff
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution : u.IsDiff 0 (toUnit (epsR ℂ) ≫ η[A]) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.left)
    (x := (u.ex 0).left (default : PrimeSpectrum ℂ)) (U := ⊤) trivial
  have h0 : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U := (top_le_preimage_iff_mem _ _).2 hx
  have ht := isTangent_zero A
  have h₁ := (TangentOrigin.tangent_mem_iff (u := u) ht U).2 h0
  refine (TangentOrigin.isDiff_iff ht hU h₁ h0 0).2 (RingHom.ext fun f => TrivSqZeroExt.ext
    (TangentOrigin.tangent_fst ht h₁ h0 f) ?_)
  rw [TangentOrigin.jet_snd, map_zero]
  have k : ∀ (y : Sp (DualNumber ℂ) ⟶ A.left) (hy : ⊤ ≤ y ⁻¹ᵁ U),
      y = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ (show Sp ℂ ⟶ A.left from (u.ex 0).left) →
      (TangentOrigin.evalPt (R := DualNumber ℂ) y U hy f).snd = 0 := by
    rintro _ hy rfl
    rw [TangentOrigin.evalPt_spMap_comp _ _ _ h0]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  refine k _ h₁ ?_
  rw [TangentOrigin.ex_zero_left, Over.comp_left]
  congr 1
end GlobalTheory.ArchMetricCompare
