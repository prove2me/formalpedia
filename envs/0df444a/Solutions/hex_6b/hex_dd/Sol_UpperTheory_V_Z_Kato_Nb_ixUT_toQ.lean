-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Nb.ixUT_toQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:12:20.166466+00:00
-- url     : https://prove2.me/submissions/9fada3f0-9f6a-4ad1-a7a7-5bef8b7d1db9

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_9c.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_NatCastNeOfCop
import Theorems.hex_5b.hex_6a.Thm_UpperTheory_V_Z_Kato_Nb_rz_toQ
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb
namespace UpperTheory.V.Z.Kato.Nb
theorem _root_.solution {M l L N p : ℕ} [NeZero M] (hM : M = N * l ^ L * p) (x : ZMod N) (i : Fin 2) :
    ∃ j : ℤ, ixUT l L N p x i = toQ M (rz M (aUT l L N p x)) i + j := by
  subst hM
  obtain ⟨j, hj⟩ := rz_toQ (N * l ^ L * p) (aUT l L N p x) i
  refine ⟨j, ?_⟩
  rw [← hj]
  fin_cases i <;> rfl
end UpperTheory.V.Z.Kato.Nb
