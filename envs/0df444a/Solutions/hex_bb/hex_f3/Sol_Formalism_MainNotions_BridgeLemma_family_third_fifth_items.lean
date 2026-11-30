-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_third_fifth_items
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:06:19.905127+00:00
-- url     : https://prove2.me/submissions/5fe94b8b-2354-4222-a8ef-c6c32e1e51e3

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_b0.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_heightStatement_of_bounds
import Theorems.hex_a5.hex_8a.Thm_Formalism_MainNotions_BridgeLemma_product_clause_at_record
import Theorems.hex_2f.hex_62.Thm_Formalism_MainNotions_BridgeLemma_ev_m
import Theorems.hex_cc.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_ownEv_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Finset
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Cg cb Cu cT CT C0 A C C2 Ch : ℝ) (hC : 0 ≤ C) (hCh : 0 ≤ Ch) (h62 : 6 * C ≤ C2)
    (h22 : C ^ 2 + C * Ch ≤ C2) :
    OwnEv Fm fun C' Cl x i =>
      VanishingOnXAndXPlusBranching.PointsLemma (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C C2 Ch ∧
        VanishingOnXAndXPlusBranching.Conclusion5 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C C2 Ch := by
  obtain ⟨x0, _, h⟩ := ev_m Fm ((C + 6 * C * Ch) / Fm.CGam)
  refine ownEv_intro Fm x0 (fun x hx _ i => ?_)
  have hG : (Fm.L x i).CGam = Fm.CGam := Fm.CGam_eq x i
  have hpos : 0 < Fm.CGam := hG ▸ (Fm.L x i).CGam_pos
  refine ⟨heightStatement_of_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hCh h62 ?_,
    product_clause_at_record _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hCh (by linarith) h22⟩
  have h1 := (div_le_iff₀ hpos).1 (h x hx i)
  rw [hG]
  linarith
end Formalism.MainNotions.BridgeLemma
