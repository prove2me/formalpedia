-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.isGen_of_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:54:36.195171+00:00
-- url     : https://prove2.me/submissions/06e6ffa9-8ae8-4be3-8c15-4cb132892b11

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_a3.hex_3b.Thm_GlobalTheory_ArchMetricCompare_val_rig
import Theorems.hex_aa.hex_2f.Thm_GlobalTheory_ArchMetricCompare_fn_ext_spMap
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {K₁ : Type} [Field K₁]
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution {P : Out.PolAV (Sp K₁)} {rig : LB.Gen (P.L.pull (eSec P.A))} {σ : K₁ →+* ℂ}
    {P' : Out.PolAV (Sp ℂ)} {rig' : LB.Gen (P'.L.pull (eSec P'.A))} {φ : P'.A.left ⟶ P.A.left}
    (he : eSec P'.A ≫ φ = spMap σ ≫ eSec P.A) {w : LB.Iso P'.L (P.L.pull φ)} (hw : w.IsGen)
    (hm : LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec P'.A) (fun _ => 1)) rig'
      (rigPullOf φ (spMap σ) he P.L rig)) : rig.IsGen := by
  intro i j
  refine Units.ext (fn_ext_spMap σ _ _ _ fun hV => ?_)
  have hV' := (le_spMap_iff σ _).2 hV
  obtain ⟨hi, hj⟩ := (top_le_preimage_inf _ _ _).1 hV'
  obtain ⟨k, hk⟩ := exists_chart_at P'.isLB (show Sp ℂ ⟶ _ from eSec P'.A)
  have c : ∀ i : (P.L.pull (eSec P.A)).ι, ⊤ ≤ spMap σ ⁻¹ᵁ (P.L.pull (eSec P.A)).U i →
      ⊤ ≤ (show Sp ℂ ⟶ _ from eSec P'.A) ⁻¹ᵁ (P.L.pull φ).U fun _ => i PUnit.unit := fun i hi =>
    (le_pull_iff _ _ _ _).2 (he ▸ (le_pull_iff _ _ _ _).1 hi)
  have ei := val_rig he w rig' rig hm (i PUnit.unit) k ((top_le_preimage_inf _ _ _).2 ⟨c i hi, hk⟩)
  have ej := val_rig he w rig' rig hm (j PUnit.unit) k ((top_le_preimage_inf _ _ _).2 ⟨c j hj, hk⟩)
  rw [val_iso hw _ _ (fun _ => j PUnit.unit) k k (c i hi) (c j hj) hk hk, val_g_self P'.isLB _ k hk, inv_one,
    _root_.mul_one, _root_.mul_assoc, ← ej,
    val_pull_g _ _ _ _ _ ((top_le_preimage_inf _ _ _).2 ⟨c i hi, c j hj⟩)] at ei
  refine (valAt'_res _ inf_le_left _ hV').trans (ei.trans (Eq.trans ?_ (valAt'_mul _ _ _ _).symm))
  refine congrArg₂ (· * ·) ?_ (valAt'_res _ inf_le_right _ hV').symm
  exact (congrArg (fun x => valAt' x _ _) he).trans (val_pull_g P.L (eSec P.A) (spMap σ) i j hV').symm
end GlobalTheory.ArchMetricCompare
