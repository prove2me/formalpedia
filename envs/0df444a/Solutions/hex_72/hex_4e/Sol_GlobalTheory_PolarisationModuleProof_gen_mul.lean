-- Prove2me | solution 1 for GlobalTheory.PolarisationModuleProof.gen_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:49:19.376194+00:00
-- url     : https://prove2.me/submissions/7c8786d0-4b4c-4f27-afeb-90df2254d5a0

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_87.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLatticeStatement
import Definitions.hex_1d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndexStatement
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationModuleUnitDualStatement
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImaginaryGeneratorCmTypeStatement
import Definitions.hex_45.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCoprimeOfTorsionStatement
import Definitions.hex_8d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationLatticeFgStatement
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscriminantMulTraceDualIntegralStatement
import Definitions.hex_f0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeIntegerInIdealStatement
import Definitions.hex_45.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationModuleStatement
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_6d.hex_78.Thm_GlobalTheory_CMVal_Euler_LocIn_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex
open GlobalTheory GlobalTheory.PolarisationModuleProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PolarisationModuleProof
theorem _root_.solution {L : Submodule (OF E) E} {l : ℕ} {ξ : E} (h : GenAt l (polMod L) ξ) :
    ∀ z ∈ polMod L * L, ∃ n : ℕ, n.Coprime l ∧ (n : E) * z ∈ mulLat ξ L := by
  intro z hz
  induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem η hη x hx =>
    obtain ⟨n, hn, a, ha⟩ := h.2 η hη
    refine ⟨n, hn, Submodule.mem_map.2 ⟨a • x, L.smul_mem a hx, ?_⟩⟩
    rw [LinearMap.mulLeft_apply, Algebra.smul_def, ← mul_assoc, mul_comm ξ, ← ha]; ring
  | add z1 _ z2 _ h1 h2 =>
    obtain ⟨n1, hn1, h1⟩ := h1
    obtain ⟨n2, hn2, h2⟩ := h2
    refine ⟨n1 * n2, Nat.Coprime.mul hn1 hn2, ?_⟩
    have e : ((n1 * n2 : ℕ) : E) * (z1 + z2) = (n2 : OF E) • ((n1 : E) * z1) + (n1 : OF E) • ((n2 : E) * z2) := by
      rw [Algebra.smul_def, Algebra.smul_def]; push_cast; ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
end GlobalTheory.PolarisationModuleProof
