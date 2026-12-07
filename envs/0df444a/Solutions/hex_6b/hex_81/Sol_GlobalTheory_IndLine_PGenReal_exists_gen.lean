-- Prove2me | solution 1 for GlobalTheory.IndLine.PGenReal.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:37:58.728149+00:00
-- url     : https://prove2.me/submissions/10f584c8-a9d3-47d7-be45-b1aee0274051

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_61.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDecompositionUnipotentStatement
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilLineCommutatorActionStatement
import Definitions.hex_ba.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCompactLineActionStatement
import Definitions.hex_18.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaUnfolding
import Theorems.hex_27.hex_72.Thm_GlobalTheory_IndLine_PGenReal_steps_mono
import Theorems.hex_1e.hex_50.Thm_GlobalTheory_IndLine_PGenReal_steps_le
import Theorems.hex_96.hex_a4.Thm_GlobalTheory_IndLine_PGenReal_gen_stable
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_b2.Thm_GlobalTheory_IndLine_Iwasawa_Grading_dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IndLine GlobalTheory.IndLine.PGenReal
variable {P ι κ : Type} [AddCommGroup P] [Module ℂ P] (ρ : ι → Module.End ℂ P) (IsP : ι → Prop) (V : Submodule ℂ P)
variable {ρ IsP V}
namespace GlobalTheory.IndLine.PGenReal
theorem _root_.solution {IsK : ι → Prop} (τ : κ → Module.End ℂ P)
    (dec : ∀ i, ∃ a b c, IsP a ∧ IsP b ∧ IsK c ∧ ρ i = ρ a + ρ b + ρ c)
    (br : ∀ i j, IsK i → ∃ e, ρ i * ρ j - ρ j * ρ i = ρ e)
    (ad : ∀ k i, ∃ e, τ k * ρ i = ρ e * τ k)
    (hVK : ∀ i, IsK i → ∀ x ∈ V, ρ i x ∈ V) (hVk : ∀ k, ∀ x ∈ V, τ k x ∈ V) :
    ∃ N' : Submodule ℂ P, V ≤ N' ∧ (∀ N : Submodule ℂ P, V ≤ N → (∀ i, IsP i → ∀ x ∈ N, ρ i x ∈ N) → N' ≤ N) ∧
      (∀ i, ∀ x ∈ N', ρ i x ∈ N') ∧ ∀ k, ∀ x ∈ N', τ k x ∈ N' := by
  obtain ⟨h1, h2⟩ := gen_stable (V := V) (IsP := IsP) τ dec br ad hVK hVk
  have hdir : Directed (· ≤ ·) (steps ρ IsP V) := steps_mono.directed_le
  refine ⟨⨆ m, steps ρ IsP V m, le_iSup (steps ρ IsP V) 0, fun N hV hN => iSup_le (steps_le hV hN), ?_, ?_⟩
  · intro i x hx
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hx
    exact le_iSup (steps ρ IsP V) (m + 1) (h1 m i x hm)
  · intro k x hx
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hx
    exact le_iSup (steps ρ IsP V) m (h2 m k x hm)
end GlobalTheory.IndLine.PGenReal
