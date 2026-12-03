-- Prove2me | solution 1 for GlobalTheory.BetaAdd.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:13.995235+00:00
-- url     : https://prove2.me/submissions/c50115f7-236c-4453-8f66-5c1f875dbdf4

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Theorems.hex_b2.hex_2f.Thm_GlobalTheory_BetaAdd_toOpen_bij
import Theorems.hex_f7.hex_2e.Thm_GlobalTheory_PsiZero_main
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BetaAdd
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.BetaAdd
theorem _root_.solution [IsLocalRing R] (Dg : DegData R (maximalIdeal R)) (χ : Dg.toPre.X) :
    ∃ r, PsiCoord Dg.toPre χ r := by
  have hin : Dg.toPre.PsiIn χ ⊤ := by
    by_cases h : χ = 0
    · subst h; exact (GlobalTheory.PsiZero.main R Dg.toPre).1 Dg.tau_bimult
    · exact (GlobalTheory.PsiZero.main R Dg.toPre).2 χ _ _ le_top (Dg.psi_pos χ h)
  obtain ⟨i, hi⟩ := exists_chart Dg.toPre.P.isLB ((Dg.toPre.c χ).left (closedPoint R))
  have htop : ⊤ ≤ (Dg.toPre.c χ).left ⁻¹ᵁ Dg.toPre.P.L.U i := (DVR.eq_top_of_closedPoint_mem _ hi).ge
  have hx : Dg.toPre.xK χ = jK R ≫ (Dg.toPre.c χ).left := by simp [ptK]
  have h : jK R ⁻¹ᵁ ⊤ ≤ (LB.LinComb Dg.toPre.P.L (K := PUnit) (fun _ => Dg.toPre.xK χ) (fun _ => -1)).U (fun _ => i) :=
    fun y _ => Set.mem_iInter.2 fun _ => by
      rw [hx]; exact htop (show jK R y ∈ (⊤ : (Spec (CommRingCat.of R)).Opens) from trivial)
  obtain ⟨s, -, hs⟩ := hin (fun _ => i) ⊤ (isAffineOpen_top _) htop h
  obtain ⟨r, rfl⟩ := toOpen_bij.2 s
  exact ⟨r, fun _ => i, htop, h, hs⟩
end GlobalTheory.BetaAdd
