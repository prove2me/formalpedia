-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.fourth_statement_of_loops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:39:40.125138+00:00
-- url     : https://prove2.me/submissions/461f2bf0-3b06-4fa8-80d5-e2752c27c779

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
import Theorems.hex_8a.hex_fe.Thm_Formalism_MainNotions_KappaEndpoints_chk_SC_mono
import Theorems.hex_36.hex_f6.Thm_Formalism_MainNotions_KappaEndpoints_chk_SC_top
import Theorems.hex_e7.hex_6e.Thm_Formalism_MainNotions_KappaEndpoints_first_loop_bound_use
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_7a.hex_da.Thm_Formalism_MainNotions_sc_one_lt_b
import Theorems.hex_e6.hex_6a.Thm_Formalism_MainNotions_two_le_fR
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Aa C CX c A : ℝ)
    (hS5 : LatticeIndexAndWeightTheory.Hyp D large₂ C' Cl Cg cb Cu cT CT C0 → ∀ u, Cnt.Hyp D large₂ u u C' Cl Cg cb Cu cT CT C0 Aa)
    (h1 : ∀ u, UnitaryVolumeMass.congruence_at_split_frobenius_holds D large₂ u u C' Cl Cg cb Cu cT CT C0 Aa C)
    (hX : ∀ u, UnitaryVolumeMass.stX D large₂ u u C' Cl Cg cb Cu cT CT C0 Aa CX c)
    (hC : 0 ≤ C) (hCA : 3 * C ≤ A) (hCX : 0 ≤ CX) (hCXA : CX ≤ A) (hc0 : 0 ≤ c) (hc : c ≤ D.R.k * D.host.v) (hkv : 0 < (D.R.k : ℝ) * D.host.v)
    (hbig : C * D.R.k * large₂.sc.b ^ (C ^ 2 * (D.R.m : ℝ) ^ 2) ≤ A ^ (D.R.k - 1))
    (hM : ∀ u, chk_MassSum D u)
    (hone : LatticeIndexAndWeightTheory.Hyp D large₂ C' Cl Cg cb Cu cT CT C0 → ∀ u, chk_SCone D large₂ u A) :
    LatticeIndexAndWeightTheory.Conclusion4 D large₂ C' Cl Cg cb Cu cT CT C0 A := by
  intro hH u F0 he hz Λ hΛ reps hr s hs1 hsk de hde
  have hb : 1 ≤ large₂.sc.b := (sc_one_lt_b large₂).le
  have hb0 : 0 ≤ large₂.sc.b := by linarith
  have hT1 : (1 : ℝ) ≤ ((D.mem u).A.T : ℝ) := by exact_mod_cast (D.mem u).A.T_prime.one_lt.le
  have hNT : 1 ≤ NT D u := by unfold NT; exact one_le_pow₀ hT1
  have hde' : (1 : ℝ) ≤ de := by exact_mod_cast hde
  have hf : 1 ≤ D.R.f := by have := two_le_fR D; exact_mod_cast (by linarith : (1 : ℝ) ≤ D.R.f)
  have hX0 : 0 ≤ ((de : ℝ) / NT D u) ^ D.R.k := pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hCA' : C ≤ A := by linarith
  rcases Nat.lt_or_ge s 2 with h2 | h2
  · have hs : s = 1 := by omega
    subst hs
    exact hone hH u F0 he hz Λ hΛ reps hr de hde
  refine first_loop_bound_use D large₂ u C' Cl Cg cb Cu cT CT C0 Aa C (hS5 hH u) (h1 u) F0 he hz Λ hΛ reps hr
    (hM u F0 he hz Λ hΛ reps hr) s h2 hsk.le de hde _ ?_
  rcases Nat.lt_or_ge (D.R.k - 2) s with h3 | h3
  ·
    have hs : s = D.R.k - 1 := by omega
    subst hs
    have hXi : XiS D u (Hb large₂.sc.b C D.R.m D.R.f) C (D.R.k - 1) =
        (C * D.R.k) ^ (D.R.k * D.R.f) * (Hb large₂.sc.b C D.R.m D.R.f * NT D u) ^ (C * D.R.k) := by
      unfold XiS Xi
      rw [if_neg (by omega), if_pos (Or.inl rfl)]
    rw [hXi]
    exact chk_SC_top C A large₂.sc.b (NT D u) de _ D.R.m D.R.f D.R.k hC hCA hb hde' hNT (by omega) hf hX0 hbig
  ·
    have k2 := (hX u (hS5 hH u)).2 s h2 h3 (Hb large₂.sc.b C D.R.m D.R.f)
    have hXi : XiS D u (Hb large₂.sc.b C D.R.m D.R.f) C s = XiS D u (Hb large₂.sc.b C D.R.m D.R.f) CX s := by
      unfold XiS Xi
      rw [if_pos ⟨h2, h3⟩, if_pos ⟨h2, h3⟩]
    have hHb : 0 ≤ Hb large₂.sc.b CX D.R.m D.R.f := Real.rpow_nonneg hb0 _
    have hq : (c / (D.R.k * D.host.v)) ^ (D.R.k * D.R.f) ≤ 1 :=
      pow_le_one₀ (div_nonneg hc0 hkv.le) ((div_le_one hkv).2 hc)
    have hP : 0 ≤ Hb large₂.sc.b CX D.R.m D.R.f ^ CX * CX ^ (s * D.R.k * D.R.f) :=
      mul_nonneg (Real.rpow_nonneg hHb _) (pow_nonneg hCX _)
    have k3 : XiS D u (Hb large₂.sc.b C D.R.m D.R.f) C s ≤ Hb large₂.sc.b CX D.R.m D.R.f ^ CX * CX ^ (s * D.R.k * D.R.f) := by
      rw [hXi]; exact le_trans k2 (mul_le_of_le_one_right hP hq)
    have hQ : 0 ≤ ((de : ℝ) / NT D u) ^ D.R.k * ((de : ℝ) * NT D u) ^ (C * s + C * Real.log D.R.f) :=
      mul_nonneg hX0 (Real.rpow_nonneg (by nlinarith) _)
    calc ((de : ℝ) / NT D u) ^ D.R.k * ((de : ℝ) * NT D u) ^ (C * s + C * Real.log D.R.f) *
          XiS D u (Hb large₂.sc.b C D.R.m D.R.f) C s
        ≤ ((de : ℝ) / NT D u) ^ D.R.k * ((de : ℝ) * NT D u) ^ (C * s + C * Real.log D.R.f) *
          (Hb large₂.sc.b CX D.R.m D.R.f ^ CX * CX ^ (s * D.R.k * D.R.f)) := mul_le_mul_of_nonneg_left k3 hQ
      _ = CX ^ (s * D.R.k * D.R.f) * Hb large₂.sc.b CX D.R.m D.R.f ^ CX * ((de : ℝ) / NT D u) ^ D.R.k *
          ((de : ℝ) * NT D u) ^ (C * s + C * Real.log D.R.f) := by ring
      _ ≤ _ := chk_SC_mono CX C A large₂.sc.b (NT D u) de _ D.R.m D.R.f D.R.k s hCX hCXA hCA' hb (by nlinarith) hf hX0
end Formalism.MainNotions.KappaEndpoints
