-- Prove2me | solution 1 for Formalism.L2.DIV.du_mem_dualFr_tl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:53:36.084302+00:00
-- url     : https://prove2.me/submissions/54100255-51ef-4c52-8cd4-9eddcb9860e6

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_b4.hex_9d.Thm_Formalism_L2_DIV_du_f_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.DIV
theorem _root_.solution (φ : E →+* K) (L : Submodule (𝓞 E) (Fin n → E)) (ψ : Fin n → K) :
    ψ ∈ dualFr (du_tl φ L) ↔ ∀ x ∈ L, ψ ⬝ᵥ du_f φ x ∈ (1 : Submodule (𝓞 K) K) := by
  constructor
  · intro h x hx
    exact h _ (du_f_mem φ hx)
  · intro h z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨x, hx, rfl⟩ := hz; exact h x hx
    | zero => rw [dotProduct_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [dotProduct_add]; exact add_mem hx hy
    | smul c x _ hx => rw [dotProduct_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.L2.DIV
