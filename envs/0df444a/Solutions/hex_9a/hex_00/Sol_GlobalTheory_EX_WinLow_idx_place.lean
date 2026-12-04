-- Prove2me | solution 1 for GlobalTheory.EX.WinLow.idx_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:15:25.146637+00:00
-- url     : https://prove2.me/submissions/9bc88cac-a04d-4638-a681-cfa7d13551ce

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_c6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostBoundsTwoMulRpowLogSqLe
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTopCountLeConstMulLog
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DimVRowPos
import Theorems.hex_53.hex_a2.Thm_Formalism_HermitianLattices_GenusMassVolumes_local_index_formula
import Theorems.hex_b0.hex_c8.Thm_Formalism_LogVandermondeBounds_StandardLattice_cardUnitriangular
import Theorems.hex_e1.hex_8b.Thm_Formalism_MainNotions_StandardLattice_card_GL_subtype_eq_card_matrix
import Theorems.hex_17.hex_10.Thm_Formalism_MainNotions_StandardLattice_det_eq_one_of_unitriangular
import Theorems.hex_34.hex_50.Thm_Formalism_MainNotions_StandardLattice_rowLevCard_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.WinLow
open Formalism.MainNotions.StandardLattice Finset
namespace GlobalTheory.EX.WinLow
theorem _root_.solution (R : Ranks) (g : ℕ) (hp : g.Prime) (hg : 3 ≤ g) :
    (g : ℝ) ^ (R.k * (R.k + 1) / 2) / 2 ≤ idxColLoc g R.k ∧
    idxColLoc g R.k ≤ (g : ℝ) ^ (R.k * (R.k + 1) / 2) ∧
    (g : ℝ) ^ ((R.r ^ 2 + 3 * R.k + 1 + 2 * R.rS) / 2) / 2 ≤ idxRowLoc g R.k R.m ∧
    idxRowLoc g R.k R.m ≤ (g : ℝ) ^ ((R.r ^ 2 + 3 * R.k + 1 + 2 * R.rS) / 2) := by
  have : Fact g.Prime := ⟨hp⟩
  have hc : Fintype.card (ZMod g) = g := ZMod.card _
  obtain ⟨⟨θ, hθ1, hθ2, h1⟩, ⟨θ', hθ1', hθ2', h2⟩⟩ :=
    Formalism.HermitianLattices.GenusMassVolumes.local_index_formula (ZMod g) R.k R.m R.two_le_m R.m_even (by rw [hc]; exact hg)
  rw [hc] at h1 h2
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hp.pos
  have e1 : idxColLoc g R.k = (g : ℝ) ^ (R.k * (R.k + 1) / 2) * θ := by
    rw [← h1]
    unfold idxColLoc idxLoc
    rw [card_GL_subtype_eq_card_matrix _ det_eq_one_of_unitriangular]
    have := Formalism.LogVandermondeBounds.StandardLattice.cardUnitriangular (ZMod g) R.k
    rw [hc] at this
    have h3 : Nat.card {A : Matrix (Fin R.k) (Fin R.k) (ZMod g) // IsUnitri A} =
        g ^ (R.k * (R.k - 1) / 2) := this
    rw [h3, Nat.card_eq_fintype_card]
    push_cast
    rfl
  have e2 : idxRowLoc g R.k R.m = (g : ℝ) ^ ((R.r ^ 2 + 3 * R.k + 1 + 2 * R.rS) / 2) * θ' := by
    have h2' : _ = (g : ℝ) ^ ((R.r ^ 2 + 3 * R.k + 1 + 2 * R.rS) / 2) * θ' := h2
    rw [← h2']
    unfold idxRowLoc idxLoc
    rw [rowLevCard_holds _ _ _ hp R.two_le_m R.m_even, Nat.card_eq_fintype_card]
    push_cast
    rfl
  have p1 : (0 : ℝ) < (g : ℝ) ^ (R.k * (R.k + 1) / 2) := pow_pos hgpos _
  have p2 : (0 : ℝ) < (g : ℝ) ^ ((R.r ^ 2 + 3 * R.k + 1 + 2 * R.rS) / 2) := pow_pos hgpos _
  rw [e1, e2]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
end GlobalTheory.EX.WinLow
