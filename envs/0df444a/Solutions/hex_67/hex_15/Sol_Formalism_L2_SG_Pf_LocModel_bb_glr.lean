-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.bb_glr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:37.754752+00:00
-- url     : https://prove2.me/submissions/3037d43b-b817-4aeb-9e67-77a0175a7ce5

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_90.hex_ad.Thm_Formalism_L2_SG_Pf_LocModel_sub_iff_triv
import Theorems.hex_c1.hex_22.Thm_Formalism_DoubleCosetMeasures_Final_bbNorm
import Theorems.hex_bf.hex_66.Thm_Formalism_DoubleCosetMeasures_Final_suppCompact
import Theorems.hex_ad.hex_af.Thm_Formalism_DoubleCosetMeasures_P_suppCompact
import Theorems.hex_a1.hex_69.Thm_Formalism_FourierDecayAlt_P_A5x7_coker_subsingleton
import Theorems.hex_ed.hex_10.Thm_Formalism_FourierDecayAlt_P_A5x7_cos_eq_iff
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_5e.hex_af.Thm_Formalism_FourierDecayAlt_P_A5x7_lamLin_zero
import Theorems.hex_f9.hex_fb.Thm_Formalism_FourierDecayAlt_P_A5x7_orb_of_int
import Theorems.hex_6a.hex_38.Thm_Formalism_FourierDecayAlt_P_A5x7_phase_one
import Theorems.hex_2f.hex_52.Thm_Formalism_FrobeniusOrbits_Group_cast_eq_one
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_9f.hex_4c.Thm_Formalism_MainNotions_LocalModelPeriodLattices_datum_of_OK
import Theorems.hex_cd.hex_6e.Thm_Formalism_MainNotions_LocalModelPeriodLattices_inGLR_tr
import Theorems.hex_cd.hex_4c.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_BB_eq
import Theorems.hex_d9.hex_90.Thm_Formalism_MainNotions_LocalOrbitGerms_ctAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory
open Classical
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.Pf.LocModel
theorem _root_.solution (M : Loc.Model F E) (hOK : M.OK) (hψ : ∀ x ∈ M.R, M.psiR x = 1) {m : ℕ} (a : Loc.Pt E (m + 1))
    (ha : M.InGLR a) (c : M.Cls m) : M.BB a c = if c = trivCls M m then 1 else 0 := by
  haveI := Formalism.MainNotions.LocalModelPeriodLattices.top_of_OK M hOK
  obtain ⟨μ₁, μ₂, hi1, hi2, hs1, hs2, hv1, hv2, hint⟩ := Formalism.MainNotions.LocalOrbitGerms.ctAll F E M hOK (m + 1) a
  rw [Formalism.MainNotions.LocalOrbitGerms.Cls.BB_eq M a μ₁ μ₂ hint c]
  have hD := Formalism.MainNotions.LocalModelPeriodLattices.datum_of_OK M hOK
  haveI := hD.t2
  haveI := hi1
  haveI := hi2
  haveI := hs1
  haveI := hs2
  rw [Formalism.DoubleCosetMeasures.Final.bbNorm E M.R hD.isOpen _ _ M.psiR hψ μ₁ μ₂ hv1 hv2 _ _ _
    (Formalism.DoubleCosetMeasures.Final.suppCompact E M.R hD.isOpen hD.isCompact _ _ _ _ _ _)]
  have hg := Formalism.MainNotions.LocalModelPeriodLattices.inGLR_tr a ha
  rw [finsum_eq_single _ (Formalism.FourierDecayAlt.P.A5x7.cos1 M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a))]
  · have c1 := (Formalism.FourierDecayAlt.P.A5x7.cos_eq_iff M.R _ (Formalism.FourierDecayAlt.P.A5x7.cos1 M.R (Formalism.MainNotions.LocalModelPeriodLattices.tr a))).mp rfl
    obtain ⟨i1, j1, k1⟩ := Formalism.FourierDecayAlt.P.A5x7.orb_of_int M.R _ hg _ c1.1 c1.2
    have hph := Formalism.FourierDecayAlt.P.A5x7.phase_one M.R M.psiR hψ _ _ c1.1 c1.2
    unfold Formalism.FourierDecayAlt.A5.orbZ Formalism.FourierDecayAlt.A5.rep at i1 j1 k1
    unfold Formalism.FourierDecayAlt.A5.phase Formalism.FourierDecayAlt.A5.rep at hph
    unfold Formalism.DoubleCosetMeasures.phi
    rw [if_pos i1, hph, mul_one]
    haveI hsub := Formalism.FourierDecayAlt.P.A5x7.coker_subsingleton M.R j1 k1
    by_cases hc : c = trivCls M m
    · rw [if_pos hc, Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
      haveI hC : Subsingleton (M.Cok (Quotient.out c)) :=
        (sub_iff_triv M _).2 ((Quotient.out_eq (s := M.isoSetoid m) c).trans hc)
      refine ⟨⟨fun x y => Subtype.ext (LinearEquiv.ext fun v => Subsingleton.elim _ _)⟩,
        ⟨⟨LinearEquiv.ofSubsingleton _ _, Subsingleton.elim _ _, fun v => ?_⟩⟩⟩
      rw [Formalism.FourierDecayAlt.P.A5x7.lamLin_zero M.R j1 v, Subsingleton.elim (LinearEquiv.ofSubsingleton _ _ _) 0, map_zero]
    · rw [if_neg hc, Nat.cast_eq_zero, Nat.card_eq_zero]
      refine Or.inl ⟨fun x => hc ?_⟩
      haveI : Subsingleton (M.Cok (Quotient.out c)) := x.1.symm.injective.subsingleton
      exact (Quotient.out_eq (s := M.isoSetoid m) c).symm.trans ((sub_iff_triv M (Quotient.out c)).1 this)
  · intro q hq
    unfold Formalism.DoubleCosetMeasures.phi
    rw [if_neg, zero_mul]
    intro hI
    exact hq ((Formalism.FourierDecayAlt.P.A5x7.int_iff M.R _ hg q).mp hI)
end Formalism.L2.SG.Pf.LocModel
