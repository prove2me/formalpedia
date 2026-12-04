-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Onto.exists_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:36:02.200483+00:00
-- url     : https://prove2.me/submissions/fadd9788-9552-49a3-8d80-749d060244cb

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_c6.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInducedStatement
import Definitions.hex_6f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulMemBall
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_5d.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothSubrepCompactInductionSpanStatement
import Definitions.hex_92.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupOpenCompactStatement
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupsBasisNhdsStatement
import Definitions.hex_09.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftedEmbeddingMemCongruenceIffStatement
import Definitions.hex_e5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCongruenceFactorizationStatement
import Definitions.hex_fe.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentBallMemCongruenceStatement
import Definitions.hex_8b.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpSectionValueLocalIntegralStatement
import Definitions.hex_0c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedNearIdentityStatement
import Definitions.hex_1b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationSurjective
import Theorems.hex_b5.hex_d4.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_exists_small
import Theorems.hex_d5.hex_5b.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_exists_lt_one
import Theorems.hex_82.hex_db.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_mem_ball_mono
import Theorems.hex_1b.hex_5b.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_dpowM_nhds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_5e.hex_d8.Thm_GlobalTheory_SplitWeil_exists_cball_addChar_eq_one
import Theorems.hex_1d.hex_bc.Thm_GlobalTheory_T_congruence_subgroups_basis_nhds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Onto
open ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Onto
theorem _root_.solution {i t : ℕ} (ψ : AddChar k Circle) (hψ : Continuous ψ) (O : Set (Mir k ((i + 1) + t)))
    (hO : O ∈ 𝓝 (1 : Mir k ((i + 1) + t))) (O₁ : Set (Mir k ((i + 1) + t + 1))) (hO₁ : O₁ ∈ 𝓝 (1 : Mir k ((i + 1) + t + 1))) :
    ∃ (s : kˣ) (hs : valuation k (s : k) ≤ 1), valuation k (s : k) < 1 ∧ (∀ y ∈ GlobalTheory.SplitWeil.cball s, ψ y = 1) ∧
      (∀ x ∈ congM k s hs ((i + 1) + t), x ∈ O ∧ dpowM ((i + 1) + t) (-1 / 2) x = 1) ∧
      (congM k s hs ((i + 1) + t + 1) : Set (Mir k ((i + 1) + t + 1))) ⊆ O₁ := by
  obtain ⟨s₁, hs₁⟩ := GlobalTheory.T.congruence_subgroups_basis_nhds k _ O₁ hO₁
  obtain ⟨s₂, hs₂⟩ := GlobalTheory.SplitWeil.exists_cball_addChar_eq_one ψ hψ
  obtain ⟨s₃, hs₃⟩ := GlobalTheory.T.congruence_subgroups_basis_nhds k _ _ (Filter.inter_mem hO (dpowM_nhds ((i + 1) + t) (-1 / 2)))
  obtain ⟨s₄, hs₄⟩ := exists_lt_one (k := k)
  obtain ⟨a₁, ha₁, ha₂⟩ := exists_small s₁ s₂
  obtain ⟨a₂, ha₃, ha₄⟩ := exists_small s₃ s₄
  obtain ⟨s, h12, h34⟩ := exists_small a₁ a₂
  have hs1 : valuation k (s : k) < 1 := lt_of_le_of_lt (h34.trans ha₄) hs₄
  exact ⟨s, hs1.le, hs1, fun y hy => hs₂ y (mem_ball_mono (h12.trans ha₂) hy),
    fun x hx => hs₃ s hs1.le (h34.trans ha₃) hx, hs₁ s hs1.le (h12.trans ha₁)⟩
end GlobalTheory.CompanionTheory.BZPhiPG.Onto
