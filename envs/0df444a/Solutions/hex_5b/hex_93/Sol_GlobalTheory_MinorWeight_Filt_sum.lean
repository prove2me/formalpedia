-- Prove2me | solution 1 for GlobalTheory.MinorWeight.Filt.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:00:29.740233+00:00
-- url     : https://prove2.me/submissions/f83305b7-8f80-4a55-b529-4bd684341389

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_0c.hex_9a.Thm_GlobalTheory_MinorWeight_Filt_zero
import Theorems.hex_18.hex_3f.Thm_GlobalTheory_MinorWeight_Filt_add
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
namespace GlobalTheory.MinorWeight
namespace Filt
theorem _root_.solution {τ : D.what₂.Tau} {N : ℕ} {ι : Type} (S : Finset ι) (P : ι → MvPolynomial (FVar D m n) ℂ)
    (h : ∀ i ∈ S, Filt τ N (P i)) : Filt τ N (∑ i ∈ S, P i) :=
  Finset.sum_induction _ (Filt τ N) (fun _ _ => Filt.add) (Filt.zero τ N) h
end Filt
end GlobalTheory.MinorWeight
