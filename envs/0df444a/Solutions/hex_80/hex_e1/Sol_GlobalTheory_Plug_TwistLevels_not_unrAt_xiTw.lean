-- Prove2me | solution 1 for GlobalTheory.Plug.TwistLevels.not_unrAt_xiTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:40:33.513187+00:00
-- url     : https://prove2.me/submissions/5eaa4463-cf5b-4163-b9e8-73d758fdbd0d

import Mathlib
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CardKPNeZero
import Theorems.hex_af.hex_26.Thm_GlobalTheory_Plug_TwistLevels_not_unrAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Plug GlobalTheory.Plug.TwistLevels
open Formalism.L2.Host
namespace GlobalTheory.Plug.TwistLevels
theorem _root_.solution (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : B.places.Pl) (Q : HeightOneSpectrum (𝓞 B.host.E))
    (hQ : Q ∈ T.Q w) (hn : ((B.host.pde * B.host.pde' : ℕ) : 𝓞 B.host.E) ∉ Q.asIdeal) : ¬ (T.xiTw f w).UnrAt Q := by
  have h1 : ((B.host.pde : ℕ) : 𝓞 B.host.E) ∉ Q.asIdeal := fun h =>
    hn (by rw [Nat.cast_mul]; exact Q.asIdeal.mul_mem_right _ h)
  have h2 : ((B.host.pde' : ℕ) : 𝓞 B.host.E) ∉ Q.asIdeal := fun h =>
    hn (by rw [Nat.cast_mul]; exact Q.asIdeal.mul_mem_left _ h)
  have hψ : ¬ (T.psi w).UnrAt Q := fun h => ((T.psi_is w).ram Q).1 h hQ
  unfold TwDat.xiTw
  split_ifs
  · exact not_unrAt_mul (f.isDel'.unr Q h2) hψ
  · exact not_unrAt_mul (f.isDel.unr Q h1) hψ
end GlobalTheory.Plug.TwistLevels
