-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.valuation_decomposition_frobenius_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:28.772291+00:00
-- url     : https://prove2.me/submissions/f1910240-f57a-421d-8e9d-98831436e418

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_49.hex_8e.Thm_Formalism_MainNotions_LiftingTheory_tr_trunc_int
import Theorems.hex_38.hex_95.Thm_Formalism_MainNotions_LiftingTheory_tr_toLL_ppow
import Theorems.hex_a8.hex_ea.Thm_Formalism_MainNotions_LiftingTheory_tr_v_pow
import Theorems.hex_74.hex_25.Thm_Formalism_MainNotions_LiftingTheory_tr_pLL_ne
import Theorems.hex_95.hex_cd.Thm_Formalism_MainNotions_LiftingTheory_mem_valuation_ring_smul_invariant
import Theorems.hex_b5.hex_ec.Thm_Formalism_MainNotions_LiftingTheory_tr_sig_le
import Theorems.hex_88.hex_d8.Thm_Formalism_MainNotions_LiftingTheory_tr_ceil_ge
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [IsDomain O] (W : LocWach PD LL O v n) (h9 : UniformizerRingClause W)
    (hO : ∀ x : LL, 0 ≤ v x → ∃ o : O, algebraMap O LL o = x) (h2 : PD.p ≠ 2)
    (j y M' r : ℕ) (hj : 1 ≤ j) (c : LL)
    (hc : v c = (((-((r : ℚ) * PD.p / ((PD.p : ℚ) - 1))) : ℚ) : WithTop ℚ)) :
    ∃ x₁ x₂, InLA0 W (sigT PD.p j y M') x₁ ∧ InWachLocalised W x₂ ∧
      c • toLL (((W.φA ^ j) W.π₀) ^ r) = x₁ + toLL (JJ W j y M') * x₂ := by
  obtain ⟨a, ha, b, hb, hab⟩ := tr_trunc_int W h9 h2 j y M' r hj
  set σ := Formalism.NOK.sigNOK PD.p y M' j with hσ
  set e := ⌈(r : ℝ) * PD.p / ((PD.p : ℝ) - 1)⌉₊ with he
  have hp0 := tr_pLL_ne W
  rw [mul_comm a] at hab
  have hab' := congrArg (toLL (LL := LL)) hab
  rw [tr_toLL_ppow, map_add, tr_toLL_ppow, map_mul] at hab'
  have hcσ : v (c * ((PD.p : LL) ^ σ)⁻¹) + ((σ : ℚ) : WithTop ℚ) =
      (((-((r : ℚ) * PD.p / ((PD.p : ℚ) - 1))) : ℚ) : WithTop ℚ) := by
    rw [← tr_v_pow W, ← AddValuation.map_mul, ← hc]
    congr 1
    field_simp
  refine ⟨(c * ((PD.p : LL) ^ σ)⁻¹ * (PD.p : LL) ^ e) • toLL a, (c * ((PD.p : LL) ^ σ)⁻¹) • toLL b,
    ⟨_, a, ha, ?_, rfl⟩, ?_, ?_⟩
  · rw [AddValuation.map_mul, tr_v_pow W]
    rcases hx : v (c * ((PD.p : LL) ^ σ)⁻¹) with _ | x
    · exact le_top
    · rw [hx] at hcσ
      have h1 : x + (σ : ℚ) = -((r : ℚ) * PD.p / ((PD.p : ℚ) - 1)) := by
        have : ((x + (σ : ℚ) : ℚ) : WithTop ℚ) =
            (((-((r : ℚ) * PD.p / ((PD.p : ℚ) - 1))) : ℚ) : WithTop ℚ) := by
          rw [WithTop.coe_add]; exact hcσ
        exact WithTop.coe_injective this
      have h3 := tr_sig_le PD.p j y M' PD.hp.two_le
      have h4 := tr_ceil_ge PD.p r
      change ((-(sigT PD.p j y M') : ℚ) : WithTop ℚ) ≤ ((x : ℚ) : WithTop ℚ) + ((e : ℚ) : WithTop ℚ)
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · rcases hx : v (c * ((PD.p : LL) ^ σ)⁻¹) with _ | x
    · rw [hx] at hcσ
      have h6 : (⊤ : WithTop ℚ) + ((σ : ℚ) : WithTop ℚ) = ⊤ := top_add _
      exact absurd (h6.symm.trans hcσ) WithTop.top_ne_coe
    · exact mem_valuation_ring_smul_invariant W hO _ x hx hb
  · have h5 : c • (toLL (((W.φA ^ j) W.π₀) ^ r) : ZMod n → PowerSeries LL) =
        (c * ((PD.p : LL) ^ σ)⁻¹) • (((PD.p : LL) ^ σ) • toLL (((W.φA ^ j) W.π₀) ^ r)) := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [h5, hab', smul_add, smul_smul, mul_smul_comm, mul_comm (toLL b)]
end Formalism.MainNotions.LiftingTheory
