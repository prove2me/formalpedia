-- Prove2me | solution 1 for GlobalTheory.ConjDegree.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:47:41.502523+00:00
-- url     : https://prove2.me/submissions/7dc9e053-9a38-409d-b230-b8fe25cb1be4

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePeriodMemFiltrationZero
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDegreeOfNotMemFilTwo
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisors
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedTensorInj
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqZeroOfStable
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEigenFilOneIsUnitExactDegree
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_1d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConjugateNotMemFiltrationOne
import Theorems.hex_9e.hex_94.Thm_GlobalTheory_ConjDegree_exists_period
import Theorems.hex_9c.hex_a9.Thm_GlobalTheory_ConjDegree_conj_zero_mem
import Theorems.hex_9e.hex_eb.Thm_GlobalTheory_ConjDegree_conj_not_mem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3e.hex_14.Thm_GlobalTheory_ConjPeriod_conj_mem_Fil_zero
import Theorems.hex_a2.hex_c2.Thm_GlobalTheory_MemLoc_InvCris_exists_period
import Theorems.hex_90.hex_df.Thm_GlobalTheory_PZ_ColmezVec_exists_period


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open GlobalTheory.MemLoc GlobalTheory.ConjNorm Formalism.BasicNotions.Examples₂.LB GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ConjDegree
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied l P AI) (K : FinExt l)
namespace GlobalTheory.ConjDegree
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ) (π : ↥(OL K)) (z : ℕ → Om l), LTData K χ π z →
    ∃ t : BK K, (∀ g : ↥(GK K), galB g t = inK K (χ g : ↥K.1) * t) ∧
      ∀ (j : ℕ) (s : ↥K.1 →ₐ[ℚ_[l]] Om l) (h : Compat T K j s), s ≠ K.1.val →
        conj T K j s h t ∉ (P.PD K).Fil 1 := by
  intro l _ P AI T K χ π z hD
  obtain ⟨ω, t, u, hω, ht, h0, hφ, hg⟩ := exists_period K χ π z hD
  refine ⟨t, hg, conj_not_mem T K hD.1 t h0 hφ ?_⟩
  rw [ht, map_mul, mul_comm]
  exact mul_mem_left K (conj_mem_Fil_zero l P AI T K 0 _ _ u) (conj_zero_mem T K ω hω)
end GlobalTheory.ConjDegree
