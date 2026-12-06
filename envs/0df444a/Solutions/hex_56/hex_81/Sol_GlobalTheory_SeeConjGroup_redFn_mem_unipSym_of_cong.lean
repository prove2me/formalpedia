-- Prove2me | solution 1 for GlobalTheory.SeeConjGroup.redFn_mem_unipSym_of_cong
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:21:01.123483+00:00
-- url     : https://prove2.me/submissions/ca95cdc1-f1b5-4cd4-8230-97afeb122619

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueCoordinatesInFrameLinearStabiliserStatement
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_7b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionMemUnipSymOfFlagCongruences
import Theorems.hex_0d.hex_07.Thm_GlobalTheory_SeeConjGroup_flagV_of_eq
import Theorems.hex_51.hex_c9.Thm_GlobalTheory_SeeConjGroup_flagV_of_gt
import Theorems.hex_a6.hex_32.Thm_GlobalTheory_SeeConjGroup_flagV_of_lt
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_SeeConjGroup_flagV_of_mid
import Theorems.hex_90.hex_b4.Thm_GlobalTheory_SeeConjGroup_mem_hatL_of_Lf
import Theorems.hex_0d.hex_c6.Thm_GlobalTheory_SeeConjGroup_redFn_col_of_Mo
import Theorems.hex_bb.hex_3b.Thm_GlobalTheory_SeeConjGroup_restrictedBlock_mem_unipSym_of_columns
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
attribute [local instance] HMod.nH HMod.iH HMod.fH
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
attribute [local instance] CoefA.nW CoefA.iW CoefA.fW
section Spaces
open Formalism.IndefR.Lev
end Spaces
end Formalism.IndefR.Links
end
end
section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped Matrix
namespace Formalism.L2.SG.InstExistsPf
variable (D : D7)
end Formalism.L2.SG.InstExistsPf
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeeConjGroup
open Classical
set_option maxHeartbeats 2000000
theorem solution : ∀ {D : D7} (g : ℕ) (e0 f0 : Fin D.R.rS → VA (II D)) (z0 : VA (II D)) (bb cc : Fin D.R.k → VA (II D)) (β : GL (Fin (Yc D 0).rank) (EAf D)) (PP : Pl D.host.E), IsFrame β (II D).L → ((g : 𝓞 D.host.E) ∈ PP.asIdeal) → RedIs β PP (flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 bb z0) → (∀ i, cc i ∈ (II D).Lf ∧ redV β PP (cc i) = 0) → ∀ M : GL (Fin (Yc D 0).rank) (EAf D), M ∈ St β → (∀ a, (M.val - 1) *ᵥ e0 a ∈ Formalism.L2.SG.Pf.unitaryCongruence.Mo (II D) g (e0 '' {b | b.1 < a.1})) → ((M.val - 1) *ᵥ z0 ∈ Formalism.L2.SG.Pf.unitaryCongruence.Mo (II D) g (Set.range e0)) → (∀ i, (M.val - 1) *ᵥ bb i ∈ Formalism.L2.SG.Pf.unitaryCongruence.Mo (II D) g (Set.range e0 ∪ Set.range cc ∪ bb '' {j | j.1 < i.1})) → (∀ b, (M.val - 1) *ᵥ f0 b ∈ Formalism.L2.SG.Pf.unitaryCongruence.Mo (II D) g (Set.range e0 ∪ {z0} ∪ Set.range bb ∪ Set.range cc ∪ f0 '' {c | b < c})) → upperLeftBlock (r_le_Y (D := D) 0) (redFn β PP M) ∈ unipSym (kP PP) D.R.r D.R.rS D.R.k := by
  intro D g e0 f0 z0 bb cc β PP hβ hg hRed hcc M hM he0 hz0 hbb hf0
  have hn : (Yc D 0).rank = 2 * D.R.rS + D.R.k + 1 := by
    have h1 : (Yc D 0).rank = D.R.r := Formalism.L2.SG.InstExistsPf.rank_eq D
    rw [h1]
    obtain ⟨j, hj⟩ := D.R.m_even
    have := D.R.two_le_m
    simp only [Formalism.BasicNotions.Ranks.r, Formalism.BasicNotions.Ranks.rS]
    omega
  have hw : ∀ j, flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 bb z0 j ∈
      Formalism.L2.Herm.hatL (F := D.host.F) (E := D.host.E) (n := (Yc D 0).rank) (II D).L ∧
      redV β PP (flagV D.R.rS D.R.k (Yc D 0).rank e0 f0 bb z0 j) = Pi.single j 1 := by
    intro j
    refine ⟨(hβ _).2 (fun i => (hRed i j).1), ?_⟩
    funext i
    obtain ⟨hm, he⟩ := hRed i j
    unfold redV
    rw [dif_pos hm, Pi.single_apply]
    exact he
  have hcol : ∀ j q : Fin (Yc D 0).rank, ¬ ((j.1 = D.R.rS + D.R.k ∧ q.1 < D.R.rS) ∨ (j.1 ≠ D.R.rS + D.R.k ∧ q.1 < j.1)) →
      ((redFn β PP M : GL (Fin (Yc D 0).rank) (kP PP)) : Matrix (Fin (Yc D 0).rank) (Fin (Yc D 0).rank) (kP PP)) q j =
        if q = j then 1 else 0 := by
    intro j q hq
    have hj2 := j.2
    by_cases h1 : j.1 < D.R.rS
    · refine redFn_col_of_Mo D g β PP hβ hg _ hw M hM j (e0 ⟨j.1, h1⟩) (flagV_of_lt _ _ _ _ _ _ _ j h1) _ {q | q.1 < j.1}
        (he0 ⟨j.1, h1⟩) ?_ q (by simp only [Set.mem_setOf_eq]; omega)
      rintro s ⟨b, hb, rfl⟩
      have hb' : b.1 < j.1 := hb
      exact Or.inl ⟨⟨b.1, by omega⟩, hb', (flagV_of_lt _ _ _ _ _ _ _ ⟨b.1, by omega⟩ b.2).symm⟩
    by_cases h2 : j.1 < D.R.rS + D.R.k
    · refine redFn_col_of_Mo D g β PP hβ hg _ hw M hM j (bb ⟨j.1 - D.R.rS, by omega⟩)
        (flagV_of_mid _ _ _ _ _ _ _ j (by omega) h2) _ {q | q.1 < j.1}
        (hbb _) ?_ q (by simp only [Set.mem_setOf_eq]; omega)
      rintro s ((⟨b, rfl⟩ | ⟨c, rfl⟩) | ⟨l, hl, rfl⟩)
      · have := b.2
        exact Or.inl ⟨⟨b.1, by omega⟩, (show b.1 < j.1 by omega), (flagV_of_lt _ _ _ _ _ _ _ ⟨b.1, by omega⟩ b.2).symm⟩
      · exact Or.inr ⟨mem_hatL_of_Lf D _ (hcc c).1, (hcc c).2⟩
      · have hl' : l.1 < j.1 - D.R.rS := hl
        have := l.2
        refine Or.inl ⟨⟨D.R.rS + l.1, by omega⟩, (show D.R.rS + l.1 < j.1 by omega), ?_⟩
        rw [flagV_of_mid _ _ _ _ _ _ _ _ (by show D.R.rS ≤ D.R.rS + l.1; omega)
          (by show D.R.rS + l.1 < D.R.rS + D.R.k; omega)]
        congr 1
        ext
        simp
    by_cases h3 : j.1 = D.R.rS + D.R.k
    · refine redFn_col_of_Mo D g β PP hβ hg _ hw M hM j z0 (flagV_of_eq _ _ _ _ _ _ _ j h3) _ {q | q.1 < D.R.rS}
        hz0 ?_ q (by simp only [Set.mem_setOf_eq]; omega)
      rintro s ⟨b, rfl⟩
      exact Or.inl ⟨⟨b.1, by omega⟩, b.2, (flagV_of_lt _ _ _ _ _ _ _ ⟨b.1, by omega⟩ b.2).symm⟩
    · refine redFn_col_of_Mo D g β PP hβ hg _ hw M hM j (f0 ⟨2 * D.R.rS + D.R.k - j.1, by omega⟩)
        (flagV_of_gt _ _ _ _ _ _ _ j (by omega) (by omega)) _ {q | q.1 < j.1}
        (hf0 _) ?_ q (by simp only [Set.mem_setOf_eq]; omega)
      rintro s ((((⟨a, rfl⟩ | rfl) | ⟨l, rfl⟩) | ⟨c, rfl⟩) | ⟨c, hc, rfl⟩)
      · have := a.2
        exact Or.inl ⟨⟨a.1, by omega⟩, (show a.1 < j.1 by omega), (flagV_of_lt _ _ _ _ _ _ _ ⟨a.1, by omega⟩ a.2).symm⟩
      · exact Or.inl ⟨⟨D.R.rS + D.R.k, by omega⟩, (show D.R.rS + D.R.k < j.1 by omega),
          (flagV_of_eq _ _ _ _ _ _ _ _ rfl).symm⟩
      · have := l.2
        refine Or.inl ⟨⟨D.R.rS + l.1, by omega⟩, (show D.R.rS + l.1 < j.1 by omega), ?_⟩
        rw [flagV_of_mid _ _ _ _ _ _ _ _ (by show D.R.rS ≤ D.R.rS + l.1; omega)
          (by show D.R.rS + l.1 < D.R.rS + D.R.k; omega)]
        congr 1
        ext
        simp
      · exact Or.inr ⟨mem_hatL_of_Lf D _ (hcc c).1, (hcc c).2⟩
      · have hc' : 2 * D.R.rS + D.R.k - j.1 < c.1 := hc
        have := c.2
        refine Or.inl ⟨⟨2 * D.R.rS + D.R.k - c.1, by omega⟩, (show 2 * D.R.rS + D.R.k - c.1 < j.1 by omega), ?_⟩
        rw [flagV_of_gt _ _ _ _ _ _ _ _ (by show D.R.rS + D.R.k < 2 * D.R.rS + D.R.k - c.1; omega)
          (by show 2 * D.R.rS + D.R.k - c.1 < 2 * D.R.rS + D.R.k + 1; omega)]
        congr 1
        ext
        simp only
        omega
  exact restrictedBlock_mem_unipSym_of_columns D.R.rS D.R.k (Formalism.L2.SG.InstExistsPf.rank_eq D).symm _ _ hcol
