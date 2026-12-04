-- Prove2me | solution 1 for Formalism.IndefR.Bridge.ClassPres.coef_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:02:07.014322+00:00
-- url     : https://prove2.me/submissions/2fe70ba8-879c-446b-b519-b0712f71c82b

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
open Formalism.L2.DIV
open Formalism.IndefR.Bridge.ClassPres
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
  (P : ClassPres ι S σ ρ J χ)
namespace Formalism.IndefR.Bridge.ClassPres
theorem _root_.solution (f : S.Forms) (c : S.Cl) (δ : stab ι J (P.y c)) :
    (χ (stabK ι δ) : ℂ) • ρ (δ : Γ) (P.coef ((f : S.Cl → S.V) c)) = P.coef ((f : S.Cl → S.V) c) := by
  have hf : ∀ c (g : S.Gam c), S.ρ c g ((f : S.Cl → S.V) c) = (f : S.Cl → S.V) c := f.2
  have h1 := P.coef_act c ((P.stabI c).symm δ) ((f : S.Cl → S.V) c)
  rw [MulEquiv.apply_symm_apply, hf c] at h1
  exact h1.symm
end Formalism.IndefR.Bridge.ClassPres
