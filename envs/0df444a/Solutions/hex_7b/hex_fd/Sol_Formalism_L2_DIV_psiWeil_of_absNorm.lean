-- Prove2me | solution 1 for Formalism.L2.DIV.psiWeil_of_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:37:46.725435+00:00
-- url     : https://prove2.me/submissions/685a55c0-406f-4e59-a635-fb2934ab49d3

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Theorems.hex_71.hex_5b.Thm_Formalism_L2_DIV_absNorm_eq_of_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7)
namespace Formalism.L2.DIV
theorem _root_.solution {Pg : Finset (Pl D.host.E)} (pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg)
    (res : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1))
    {ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL}
    (h : ∀ (kv : Σ k : Fin 2, D.nd.PlG k) (c : kP (pl kv).1) (b : ℤ), xiBar D (pl kv).1 * c = (b : kP (pl kv).1) →
      D.what₂.embLL (ψ (pl kv).1 c) =
        Complex.exp (2 * Real.pi * Complex.I * b / ((Ideal.absNorm (pl kv).1.asIdeal : ℕ) : ℂ))) :
    PsiWeil D Pg pl ψ := by
  intro kv c b hb
  rw [h kv c b hb, absNorm_eq_of_res D (res kv)]
end Formalism.L2.DIV
