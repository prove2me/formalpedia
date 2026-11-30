-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.fifth_statement_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:43:06.77426+00:00
-- url     : https://prove2.me/submissions/6def70f4-bb99-4d65-92ab-d768a03d172b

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
import Theorems.hex_b0.hex_46.Thm_Formalism_MainNotions_KappaEndpoints_split_identity_cell_pairs
import Theorems.hex_96.hex_85.Thm_Formalism_MainNotions_KappaEndpoints_coset_amplitude_of_norm_form
import Theorems.hex_3a.hex_73.Thm_Formalism_MainNotions_KappaEndpoints_mass_rows_nonneg
import Theorems.hex_52.hex_0e.Thm_Formalism_MainNotions_KappaEndpoints_pair_bound_of_steps_family
import Theorems.hex_22.hex_b6.Thm_Formalism_MainNotions_KappaEndpoints_line_inequality_of_admissible
import Theorems.hex_89.hex_da.Thm_Formalism_MainNotions_KappaEndpoints_pair_statement_of_line_bounds
import Theorems.hex_ad.hex_82.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_pairs_with_finite_group_of_parameters_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (C' Cl Cg cb Cu cT CT C0 CH Cs ComplexParameterFamilyContinuity C4 Ch Cp Cc : ℝ) (hC : 0 ≤ ComplexParameterFamilyContinuity) (hCh : 0 ≤ Ch) (hCc : 0 ≤ Cc)
    (hCs : Cp + 4 ≤ Cs)
    (hk : k2C0 (k2Cf ComplexParameterFamilyContinuity Ch Cc) * (D.R.m : ℝ) ^ 6 * large₂.sc.L ≤ (D.R.k : ℝ) * Real.log D.R.k)
    (hL : LatticeIndexAndWeightTheory.Hyp D large₂ C' Cl Cg cb Cu cT CT C0 → SingleTermRemainder large₂ X C' Cl Cg cb Cu cT CT C0 CH Cs ComplexParameterFamilyContinuity C4 Ch Cp Cc) :
    LatticeIndexAndWeightTheory.GGFromIrreducibility D large₂ X C' Cl Cg cb Cu cT CT C0 CH Cs ComplexParameterFamilyContinuity C4 := by
  rintro ⟨a1, a3, a5, a11, a12⟩ hT p1 p23 p4
  refine ⟨?_, LatticeIndexAndWeightTheory.pairs_with_finite_group_of_parameters_bounds a11 p1⟩
  refine pair_statement_of_line_bounds D large₂ C' Cl Cg cb Cu cT CT C0 (fun h u => line_inequality_of_admissible a1 h u) (fun h => (a3 h).1) a11 (fun hH u => ?_)
  obtain ⟨hc, hrows⟩ := hL hH
  obtain ⟨F0, what₂, he, hz, hR, hp⟩ := hrows u
  obtain ⟨om, hom, t2, t3a, t3b⟩ := p23 hH
  obtain ⟨n1, -, -⟩ := p1 hH
  exact pair_bound_of_steps_family large₂ X hH hC hCh hCc hCs (mass_rows_nonneg F0 what₂) hom u (k2G0 D u) hk
    (a12 hH u F0 he hz what₂ hR) (fun t ht => n1 u u t ht) (coset_amplitude_of_norm_form large₂ X t2 (hT u)) (split_identity_cell_pairs X u) t2 t3a (hT u)
    (hp om hom (hT u) t2 t3a t3b p4 a5) (hc u)
end Formalism.MainNotions.KappaEndpoints
