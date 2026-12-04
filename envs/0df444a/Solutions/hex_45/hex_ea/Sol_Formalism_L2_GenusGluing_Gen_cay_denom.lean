-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.cay_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:49:06.461481+00:00
-- url     : https://prove2.me/submissions/8d1599f3-2245-4a72-ac73-263c3a5adf7f

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cd.hex_88.Thm_Formalism_L2_GenusGluing_Gen_iA_algebraMap
import Theorems.hex_b2.hex_44.Thm_Formalism_L2_GenusGluing_Gen_iA_algebraMap_mem
import Theorems.hex_d7.hex_7e.Thm_Formalism_UG_P_levelaf_denom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution {n : ℕ} (Y : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ IntM (Formalism.L2.Herm.intAf F E) (iA F E (algebraMap (𝓞 F) E d) • Y) := by
  classical
  have h := fun p : Fin n × Fin n => Formalism.UG.P.levelaf_denom (F := F) (E := E) (Y p.1 p.2)
  choose d hd0 hd using h
  refine ⟨∏ p, d p, Finset.prod_ne_zero_iff.2 (fun p _ => hd0 p), fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ (i, j)),
    map_mul, map_mul, mul_comm (iA F E (algebraMap (𝓞 F) E (d (i, j)))), mul_assoc]
  refine Subring.mul_mem _ (iA_algebraMap_mem _) ?_
  rw [iA_algebraMap]
  exact hd (i, j)
end Formalism.L2.GenusGluing.Gen
