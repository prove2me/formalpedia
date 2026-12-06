-- Prove2me | solution 2 for GlobalTheory.MinorWeight.good_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:42.314039+00:00
-- url     : https://prove2.me/submissions/e7cca7c8-2301-42c0-a527-a38c2b95ea2c

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_aa.hex_46.Thm_GlobalTheory_MinorWeight_good_one
import Theorems.hex_fb.hex_54.Thm_GlobalTheory_MinorWeight_good_mul
import Theorems.hex_37.hex_c0.Thm_Formalism_BasicNotions_Loc_GoodCoef_good_one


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
theorem _root_.solution {τ : D.what₂.Tau} {p : ℕ} {ι : Type} (S : Finset ι) (P : ι → MvPolynomial (FVar D m n) ℂ)
    (h : ∀ i ∈ S, ∃ e, Good τ p (P i) e) : ∃ e, Good τ p (∏ i ∈ S, P i) e :=
  Finset.prod_induction _ (fun P => ∃ e, Good τ p P e) (fun _ _ => good_mul) (good_one τ p) h
end GlobalTheory.MinorWeight
