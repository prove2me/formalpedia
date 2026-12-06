-- Prove2me | solution 1 for GlobalTheory.EisMidParam.rat_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:15:01.183928+00:00
-- url     : https://prove2.me/submissions/563ff04d-5b64-42c5-a501-ecd27c7c1d26

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_da.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExist
import Theorems.hex_da.hex_24.Thm_GlobalTheory_AdelicU_matHom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.EisMidParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.EisMidParam
theorem _root_.solution {p : GAd σ J} (hr : p ∈ ratPts σ J) :
    ∃ q : GL (Fin n) E, cT (σ : E →+* E) q.1 * J * q.1 = J ∧ (matHom _ σ J p).1 = adMat F q.1 := by
  obtain ⟨q, hqU, hq⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hr)
  refine ⟨q, hqU, ?_⟩
  first
    | (change ((show HR (AF F) σ J from p) : GL (Fin n) (AF F ⊗[F] E)).1 = _; rw [← hq]; rfl)
    | (rw [matHom_apply]; unfold HA.mat; rw [← hq]; rfl)
end GlobalTheory.EisMidParam
