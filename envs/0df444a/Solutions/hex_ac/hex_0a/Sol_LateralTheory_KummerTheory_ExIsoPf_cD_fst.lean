-- Prove2me | solution 1 for LateralTheory.KummerTheory.ExIsoPf.cD_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:40.701718+00:00
-- url     : https://prove2.me/submissions/df95e59c-5c6a-4c36-99a3-7cd60be225fd

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_a4.hex_29.Def_Development_EtaleCohomology_KummerTheory_ExIsoPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExIsoPf
variable {Λ : Type} [CommRing Λ]
variable {I J K : Cx Λ} {X S : Scheme.{0}} {r : ℕ → ℕ} {M : ℕ} (μ : Pair I J K) (p : X ⟶ S)
  (γ : ∀ a : ℕ, Fin (r a) → Sec (I.X (a : ℤ)) X)
namespace LateralTheory.KummerTheory.ExIsoPf
theorem _root_.solution (j j' : ℤ) (h : j + 1 = j') (U : Over S) (x : Cone J K p r M j U) :
    (cD μ p γ j j' h U x).1 = dS (j + 1) (j' + 1) x.1 := rfl
end LateralTheory.KummerTheory.ExIsoPf
