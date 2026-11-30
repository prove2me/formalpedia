-- Prove2me | solution 1 for Formalism.L2.Pj.chiTriv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:03.806168+00:00
-- url     : https://prove2.me/submissions/3ac12983-fcfe-46b9-8aca-93380404427d

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Theorems.hex_e3.hex_29.Thm_Formalism_L2_Pj_laU_add_even
import Theorems.hex_2a.hex_e2.Thm_P2M_Formalism_L2_Pj_Dom_add__59f54a89440b
import Theorems.hex_32.hex_05.Thm_Formalism_L2_Pj_chi_eq_one_of_read

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable (U : Unf Xo c σ r)
namespace Formalism.L2.Pj
theorem _root_.solution (hU : IsUnf U) (hR : RdInvG U) (hS : SecGen U) :
    ∀ a n, Dom a n → ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (laU U a n k) γ = 1 := by
  intro a n hdn k γ hγ
  obtain ⟨b, m, hbm, ⟨f1, hf1, x1, hx1, h1⟩, ⟨f2, hf2, x2, hx2, h2⟩⟩ := hS a n hdn k
  have e1 := chi_eq_one_of_read U hU hR hbm hf1 hγ hx1 h1
  have e2 := chi_eq_one_of_read U hU hR (Dom.add' hdn hbm) hf2 hγ hx2 h2
  rw [laU_add_even U a b n m hdn.2 hbm.2 k, (U.X k).χ_add _ _ γ hγ, e1, mul_one] at e2
  exact e2
end Formalism.L2.Pj
