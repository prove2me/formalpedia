-- Prove2me | solution 1 for GlobalTheory.EisUnfold.smul_mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:50.102735+00:00
-- url     : https://prove2.me/submissions/417d78bc-fd53-4d69-a53c-bdadf2fa30ad

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegion
import Definitions.hex_e2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightInvariantUnderStabilizer
import Definitions.hex_4c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSettingHeightContinuous
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_c1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecLineOneLeVecLine
import Theorems.hex_fa.hex_c6.Thm_GlobalTheory_EisUnfold_conj_mem_vecStab_iff
import Theorems.hex_72.hex_9b.Thm_GlobalTheory_EisUnfold_mem_lineStab_iff
import Theorems.hex_c8.hex_72.Thm_Formalism_DivisionValues_ReductionFirst_smul_coe
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_3f.hex_d0.Thm_Reformulated_AutPerF_CK_smul_coe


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
noncomputable section
open GlobalTheory GlobalTheory.EisUnfold
open GlobalTheory.EisMidHt (adVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace GlobalTheory.EisUnfold
theorem _root_.solution {r : ℕ} {X : Matrix (Fin n) (Fin (r + 1)) E} {γ δ : ratPts σ J} {w : Fin n → AF F ⊗[F] E}
    {c : (AF F ⊗[F] E)ˣ} (e : (matHom _ σ J γ.1).1 *ᵥ adVec F (Xᵀ 0) = c.1 • w) :
    δ • (γ : Lines σ J X) = γ ↔ δ.1 ∈ vecLine σ J w := by
  rw [eq_comm, MulAction.Quotient.smul_coe, QuotientGroup.eq, mem_lineStab_iff, smul_eq_mul, ← mul_assoc]
  exact conj_mem_vecStab_iff e
end GlobalTheory.EisUnfold
