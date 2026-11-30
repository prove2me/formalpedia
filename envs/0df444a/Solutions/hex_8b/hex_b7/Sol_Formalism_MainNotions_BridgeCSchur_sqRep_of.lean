-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.sqRep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:21:40.216815+00:00
-- url     : https://prove2.me/submissions/efc18de3-4a30-49e1-999d-9f01e63e0e26

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Theorems.hex_6a.hex_26.Thm_Formalism_MainNotions_BridgeCSchur_continuous_umat
import Theorems.hex_3f.hex_e0.Thm_Formalism_MainNotions_BridgeCSchur_umat_mem
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε) σ) (hS : IsSqIntOn ε σ) :
    SqRep (Formalism.REAL.muG ε) (fun g : Formalism.REAL.UJ ε => σ (umat g)) where
  one := hU.1.1
  mul a b := hU.1.2 _ (umat_mem a) _ (umat_mem b)
  iso g v := hU.2.1 _ (umat_mem g) v
  cont v := (hU.2.2 v).comp_continuous continuous_umat umat_mem
  sq v w := hS v w
end Formalism.MainNotions.BridgeCSchur
