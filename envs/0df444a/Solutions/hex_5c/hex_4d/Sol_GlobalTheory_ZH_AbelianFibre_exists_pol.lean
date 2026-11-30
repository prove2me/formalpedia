-- Prove2me | solution 1 for GlobalTheory.ZH.AbelianFibre.exists_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:16.901174+00:00
-- url     : https://prove2.me/submissions/e2ac1d54-7fbc-4f24-8129-bb72639b13b5

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
import Theorems.hex_15.hex_14.Thm_GlobalTheory_ZH_AbelianFibre_ofBundle_iso
import Theorems.hex_89.hex_e4.Thm_GlobalTheory_ZH_AbelianFibre_lbIso_of_gens
import Theorems.hex_2f.hex_4c.Thm_GlobalTheory_ZH_AbelianFibre_exists_gen_self
import Theorems.hex_db.hex_5e.Thm_GlobalTheory_UU_exists_gtDatum_prod
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.AbelianFibre
variable {k : Type} [Field k]
namespace GlobalTheory.ZH.AbelianFibre
theorem _root_.solution (P : Out.PolAV (Sp k)) (N : ℕ) : ∃ (Φ : FibPre k) (π : Φ.Pol N), π.PB = P := by
  obtain ⟨O, h₁, h₂, h₃, D, -⟩ := GlobalTheory.UU.exists_gtDatum_prod (X := PUnit) P.A P.isAb
  let E : SplitExt (Sp k) := SplitExt.mk P.A P.isAb PUnit O h₁ h₂ h₃
  have := P.isAb.comm
  have hL : ((lbPow P.L N).pull (Iso.refl P.A).hom.left).IsLB := LB.isLB_pull (LB.isLB_linComb P.isLB _ _) _
  refine ⟨ofBundle E _ D hL, ⟨P, Iso.refl _, ?_, fun _ => 1, ofBundle_iso E _ D hL, fun α => ?_⟩, rfl⟩
  · show IsMonHom (𝟙 P.A); infer_instance
  · obtain ⟨s, hs⟩ := h₂
    obtain ⟨t, ht⟩ := exists_gen_self P.isLB (𝟙 P.A : P.A ⟶ P.A).left
      ((𝟙 P.A : P.A ⟶ P.A) * (Over.homMk P.A.hom (Category.comp_id _) ≫
        (1 : Out.baseOver (Sp k) ⟶ P.A))).left (by rw [MonObj.comp_one, _root_.mul_one])
    exact lbIso_of_gens s hs t ht
end GlobalTheory.ZH.AbelianFibre
