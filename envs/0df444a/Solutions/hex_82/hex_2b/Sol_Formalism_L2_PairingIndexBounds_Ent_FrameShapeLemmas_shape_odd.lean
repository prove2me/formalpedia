-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas.shape_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:12:29.173556+00:00
-- url     : https://prove2.me/submissions/93d77da4-78c8-4fb7-aecd-f898d9a1ca38

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_8a.hex_0d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_XShape

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
namespace Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
theorem _root_.solution (m₀ n : ℕ) (hm : m₀ + 1 = n) (lam : Fin (m₀ + 1) → ℤ) (hanti : Antitone lam) (ν : ℕ → ℤ) (w : ℤ)
    (hlam : ∀ i : Fin (m₀ + 1), ν (i.val + 1) = lam i + w) (hnn : ∀ i, 0 ≤ ν i) (t : Fin n) :
    nuOf (fun i => -lam i.rev) (Fin.cast hm.symm t) = (ν 1).toNat - (ν (t.rev.val + 1)).toNat := by
  subst hm
  have h1 := hlam t.rev
  have h2 := hlam 0
  have h3 : lam t.rev ≤ lam 0 := hanti (Fin.zero_le _)
  have h4 := hnn (t.rev.val + 1)
  have h5 := hnn 1
  rw [Fin.val_zero, zero_add] at h2
  unfold nuOf
  rw [Fin.cast_eq_self]
  beta_reduce
  rw [Fin.rev_last]
  omega
end Formalism.L2.PairingIndexBounds.Ent.FrameShapeLemmas
