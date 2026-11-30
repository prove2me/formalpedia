-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.lattice_indices_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:11:28.001973+00:00
-- url     : https://prove2.me/submissions/d0c22b5c-1e65-46e7-9293-26a9d0f16df1

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_e4.hex_9d.Thm_Formalism_MainNotions_KappaEndpoints_nf_Xa
import Theorems.hex_1c.hex_07.Thm_Formalism_MainNotions_KappaEndpoints_nf_X
import Theorems.hex_06.hex_d6.Thm_Formalism_MainNotions_KappaEndpoints_nf_II
import Theorems.hex_9f.hex_63.Thm_Formalism_MainNotions_KappaEndpoints_nf_gen
import Theorems.hex_cd.hex_4c.Thm_Formalism_MainNotions_KappaEndpoints_nf_core
import Theorems.hex_e7.hex_a6.Thm_Formalism_MainNotions_KappaEndpoints_lattice_index_chain
import Theorems.hex_b6.hex_a2.Thm_Formalism_MainNotions_KappaEndpoints_intersection_index_le_card_B
import Theorems.hex_51.hex_4b.Thm_Formalism_MainNotions_KappaEndpoints_index_B_finite
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_KappaEndpoints_Q_inf_X_le_I
import Theorems.hex_18.hex_bc.Thm_Formalism_MainNotions_KappaEndpoints_orth_X_le_Q_sup_X
import Theorems.hex_96.hex_da.Thm_Formalism_MainNotions_KappaEndpoints_lattice_index_L_finite
import Theorems.hex_77.hex_ef.Thm_Formalism_MainNotions_KappaEndpoints_b_one_index_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {u : D.what₂.Word} (t : D.s.Term u u) (h : LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t) :
    0 < LatticeIndexAndWeightTheory.b1T X t ∧ 0 < LatticeIndexAndWeightTheory.gT X t ∧ 0 < LatticeIndexAndWeightTheory.iT X t ∧
      (LatticeIndexAndWeightTheory.gT X t : ℝ) * (LatticeIndexAndWeightTheory.iT X t : ℝ) ^ 2 ≤
        (idx (hS D) (t3L (X.abelian₂ t) (X.fl t) (X.fl' t)) (lamOneLattice (X.abelian₂ t) (X.fl t) (X.fl' t)) : ℝ) *
          (idx (hS D) (t3BN (X.abelian₂ t) (X.fl t) (X.fl' t)) (t3BD (X.abelian₂ t) (X.fl t) (X.fl' t)) : ℝ) := by
  have hΛ := (X.fixed t).1
  have hz := (X.fixed t).2.2.1.2
  have hz' := (X.lift' t).2
  obtain ⟨j, hj, c, hN⟩ := nf_core X t h.1 h.2.1
  obtain ⟨-, -, g3, -, g5, -⟩ := nf_gen _ _ _ _ j hj c hN
  have hfin := hN.1.2.1
  rw [nf_II] at hfin
  have hjo : LatticeIndexAndWeightTheory.jOf X t = j := by
    unfold LatticeIndexAndWeightTheory.jOf LatticeIndexAndWeightTheory.Iof
    rw [hfin]; omega
  have hXj := hN.1.2.2.2.2.2.2.1
  rw [nf_X, nf_Xa, nf_II] at hXj
  have h0 := lattice_index_L_finite (X.abelian₂ t) hΛ (X.fl t) (X.fl' t) (Q_inf_X_le_I (X.fl t) (X.fl' t) c g3.1 g5.1)
    (orth_X_le_Q_sup_X (X.fl t) (X.fl' t) (nf_T_ne D u) c hN.1.1 g3.1 g5.2)
  obtain ⟨c1, c2, c3, -, c5⟩ := lattice_index_chain (X.abelian₂ t) hΛ (X.fl t) (X.fl' t) hz hz' (gS D) h0
  have hB := intersection_index_le_card_B (X.abelian₂ t) (X.fl t) (X.fl' t) (index_B_finite (X.abelian₂ t) hΛ (X.fl t) (X.fl' t))
  refine ⟨?_, c1, c2, ?_⟩
  · unfold LatticeIndexAndWeightTheory.b1T
    rw [hjo]
    exact b_one_index_pos (X.abelian₂ t) hΛ (X.fl t) _ j hXj.le
  · have e1 : (LatticeIndexAndWeightTheory.gT X t : ℝ) * (LatticeIndexAndWeightTheory.iT X t : ℝ) ^ 2 = ((LatticeIndexAndWeightTheory.gT X t * LatticeIndexAndWeightTheory.iT X t : ℕ) : ℝ) * (LatticeIndexAndWeightTheory.iT X t : ℝ) := by
      push_cast; ring
    rw [e1]
    exact mul_le_mul (by exact_mod_cast c3) (by exact_mod_cast c5.trans hB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
end Formalism.MainNotions.KappaEndpoints
