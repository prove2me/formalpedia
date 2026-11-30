-- Prove2me | solution 1 for GlobalTheory.UTrans.StrongApprox.emb_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:14.828006+00:00
-- url     : https://prove2.me/submissions/2729b404-9bfa-4263-b5b2-3f47ec58a3a0

import Mathlib
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAnisotropicOrthogonalBasisHermitian
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_13.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidAdjustIntegralAwayStatement
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitaryStatement
import Definitions.hex_0a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryEqQuasiReflectionMulTransvectionsStatement
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidNormalDetOneStatement
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
import Theorems.hex_37.hex_be.Thm_GlobalTheory_UTrans_StrongApprox_emb_mulVec
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_AdLat_Translate_fv_mem_hat
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_Translate_mem_pre
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_AdLat_Translate_mulVec_mem_hat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UTrans GlobalTheory.AdLat
open scoped TensorProduct
open GlobalTheory GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
namespace GlobalTheory.UTrans.StrongApprox
theorem _root_.solution {L : Submodule (𝓞 E) (Fin n → E)} {γ : Matrix (Fin n) (Fin n) E}
    (h : ∀ v ∈ L, γ *ᵥ v ∈ L) : (emb F).mapMatrix γ ∈ stab (hat F (L : Set (Fin n → E))) := by
  intro z hz
  refine Translate.mulVec_mem_hat (fun v hv => ?_) hz
  rw [SetLike.mem_coe, Translate.mem_pre, emb_mulVec]
  exact Translate.fv_mem_hat (h v hv)
end GlobalTheory.UTrans.StrongApprox
