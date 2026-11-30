-- Prove2me | solution 1 for Formalism.L2.Theta.col_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:29:01.213982+00:00
-- url     : https://prove2.me/submissions/aadae7d8-6bcf-4d86-9ee5-77d514841c27

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Theorems.hex_68.hex_09.Thm_Formalism_L2_Theta_resEta_parity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {χ χ' : (AE D)ˣ →* Circle} {n m : ℕ}
variable {X : ThetaX D}
namespace Formalism.L2.Theta
theorem _root_.solution (T : ThetaTied D X) (μ : D.what₂.Tup) (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ D.R.m) (n : ℕ) (hn : Even n) :
    ResEta D (T.eChr (X.chrOf μ s)) n :=
  resEta_parity (T.chrOf_res μ s h1 h2) (by rw [Nat.even_iff.1 hn])
end Formalism.L2.Theta
