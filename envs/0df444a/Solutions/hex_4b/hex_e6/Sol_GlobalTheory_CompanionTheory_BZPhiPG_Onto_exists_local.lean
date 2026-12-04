-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Onto.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:36:08.432479+00:00
-- url     : https://prove2.me/submissions/4e01566a-d80d-48ff-9ec8-bdf68e97d6d5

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
import Theorems.hex_d0.hex_ba.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_local_core
import Theorems.hex_9d.hex_60.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_exists_radius
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_bump
import Theorems.hex_b8.hex_5e.Thm_GlobalTheory_T_congruence_subgroup_open_compact
import Theorems.hex_76.hex_e8.Thm_GlobalTheory_T_smooth_vector_fixed_near_identity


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
theorem _root_.solution {i t : ℕ} (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1))
    (hτ : IsSmooth τ.ρ) (hσ : IsSmooth σ.ρ) (v : (psiN τ).V ⊗[ℂ] σ.V) (O : Set (Mir k ((i + 1) + t)))
    (hO : O ∈ 𝓝 (1 : Mir k ((i + 1) + t))) : LocB ψ hψ τ σ hτ hσ v O := by
  have hsurj : ∃ w, qC τ σ w = v :=
    LinearMap.rTensor_surjective σ.V (Submodule.mkQ_surjective _) v
  obtain ⟨w, hw⟩ := hsurj
  subst hw
  have hfx := GlobalTheory.T.smooth_vector_fixed_near_identity k i t τ σ hτ hσ w
  obtain ⟨O₁, hO₁, hfix⟩ := hfx
  obtain ⟨s, hs, hs1, hψ1, hsO, hsO₁⟩ := exists_radius ψ hψ O hO O₁ hO₁
  obtain ⟨hKo, hKc⟩ := GlobalTheory.T.congruence_subgroup_open_compact k ((i + 1) + t + 1) s hs
  have hb := GlobalTheory.CompanionTheory.BZMirOnto.exists_bump (HPG k (i + 1) (t + 1)) (sigX τ σ)
    (congM k s hs ((i + 1) + t + 1)) hKo hKc 1 w (fun a x hx e => hfix a (by
      have e' : (a : Mir k ((i + 1) + (t + 1))) = x := by rw [e]; group
      rw [e']
      exact hsO₁ hx))
  obtain ⟨F, hF1, hF0⟩ := hb
  have hbump : IsBump s hs w F := ⟨hF1, hF0⟩
  have hc := local_core ψ hψ τ σ hτ hσ w s hs hs1 hψ1 (fun x hx => (hsO x hx).2) F hbump
  exact ⟨congM k s hs ((i + 1) + t), (GlobalTheory.T.congruence_subgroup_open_compact k _ s hs).1, fun x hx => (hsO x hx).1, hc⟩
end GlobalTheory.CompanionTheory.BZPhiPG.Onto
