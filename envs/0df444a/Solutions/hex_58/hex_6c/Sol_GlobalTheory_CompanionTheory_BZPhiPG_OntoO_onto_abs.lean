-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.OntoO.onto_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:44:32.683418+00:00
-- url     : https://prove2.me/submissions/1c11afad-1cb7-4c7a-86f1-ad3847931e4f

import Mathlib
import Definitions.hex_5d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBump
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_a6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureDataStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_08.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInducedStatement
import Definitions.hex_d4.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSubmoduleOfBumpsStatement
import Definitions.hex_81.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BumpTranslateMemSubmoduleStatement
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmallCompactOpenBetweenStatement
import Definitions.hex_2b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowUpdateNhdsGenerationStatement
import Definitions.hex_52.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOpenCellRetractionStatement
import Definitions.hex_fa.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellParabolicNearIdentityStatement
import Definitions.hex_68.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylNotMemClosedCellStatement
import Definitions.hex_af.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellRightStableStatement
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousShiftedOrbitMapStatement
import Definitions.hex_fc.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorFixedParabolicNearOneStatement
import Definitions.hex_16.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureOpenNonemptyNeZeroStatement
import Definitions.hex_22.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationSurjective
import Theorems.hex_f5.hex_eb.Thm_GlobalTheory_CompanionTheory_BZPhiPG_OntoO_top_of_bumps
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.OntoO
variable {G M Z A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
namespace GlobalTheory.CompanionTheory.BZPhiPG.OntoO
theorem _root_.solution (H : Subgroup G) (σ : Representation ℂ H Z) (H' : Subgroup M) (ρ' : Representation ℂ H' A)
    (hbase : ∀ O ∈ 𝓝 (1 : M), ∃ K : Subgroup M, IsOpen (K : Set M) ∧ IsCompact (K : Set M) ∧ (K : Set M) ⊆ O)
    (C : Set G) (s : M →* G) (hC : ∀ x ∈ C, ∀ g, x * s g ∈ C)
    (e : cIndSpace H σ → M → A) (e_add : ∀ f g, e (f + g) = e f + e g) (e_smul : ∀ (c : ℂ) f, e (c • f) = c • e f)
    (χ : M →* ℂˣ) (e_tr : ∀ f g m, e (cInd H σ (s g) f) m = (((χ g)⁻¹ : ℂˣ) : ℂ) • e f (m * g))
    (hb : ∀ v : A, v ≠ 0 → ∀ O : Subgroup M, IsOpen (O : Set M) → ∃ K₂ : Subgroup M, K₂ ≤ O ∧ IsOpen (K₂ : Set M) ∧
      IsCompact (K₂ : Set M) ∧ ∃ f : cIndSpace H σ, (∀ x ∈ C, f.1.1.1 x = 0) ∧ ∃ b : cIndSpace H' ρ', e f = b.1.1.1 ∧
      ∃ α : ℂ, α ≠ 0 ∧ IsBump H' ρ' K₂ 1 (α • v) b)
    (y : cIndSpace H' ρ') : ∃ f : cIndSpace H σ, (∀ x ∈ C, f.1.1.1 x = 0) ∧ e f = y.1.1.1 := by
  refine top_of_bumps H' ρ' hbase (imgS H σ H' ρ' C e e_add e_smul) (fun g b hbS => ?_) (fun v O hO => ?_) y
  · obtain ⟨f, hf, ef⟩ := hbS
    refine ⟨((χ g : ℂˣ) : ℂ) • cInd H σ (s g) f, fun x hx => ?_, ?_⟩
    · show ((χ g : ℂˣ) : ℂ) • f.1.1.1 (x * s g) = 0
      rw [hf _ (hC x hx g), smul_zero]
    · rw [e_smul]
      funext m
      show ((χ g : ℂˣ) : ℂ) • e _ m = b.1.1.1 (m * g)
      rw [e_tr, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, ef]
  · by_cases hv : v = 0
    · subst hv
      obtain ⟨K₂, hK₂o, hK₂c, hK₂⟩ := hbase _ (hO.mem_nhds O.one_mem)
      refine ⟨K₂, hK₂, hK₂o, hK₂c, 0, Submodule.zero_mem _, fun a x _ => ?_, fun g _ => rfl⟩
      rw [map_zero]
      rfl
    · obtain ⟨K₂, h₂, hK₂o, hK₂c, f, hf, b, hb', α, hα, hbump⟩ := hb v hv O hO
      refine ⟨K₂, h₂, hK₂o, hK₂c, α⁻¹ • b, Submodule.smul_mem _ _ ⟨f, hf, hb'⟩, fun a x hx => ?_, fun g hg => ?_⟩
      · show α⁻¹ • b.1.1.1 _ = _
        rw [hbump.1 a x hx, map_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]
      · show α⁻¹ • b.1.1.1 _ = 0
        rw [hbump.2 g hg, smul_zero]
end GlobalTheory.CompanionTheory.BZPhiPG.OntoO
