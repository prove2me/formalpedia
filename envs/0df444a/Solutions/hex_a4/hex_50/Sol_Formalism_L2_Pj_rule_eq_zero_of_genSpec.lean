-- Prove2me | solution 1 for Formalism.L2.Pj.rule_eq_zero_of_genSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:53:26.955136+00:00
-- url     : https://prove2.me/submissions/74fcade0-eaa7-4ce0-a8e6-204c6b456cb7

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_bf.hex_e0.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartWD
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_d5.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAddIntNonneg
import Definitions.hex_ad.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenValInjPf
import Theorems.hex_90.hex_fa.Thm_Formalism_L2_Pj_evR_of_frMap
import Theorems.hex_aa.hex_51.Thm_Formalism_L2_Pj_eq_of_locM
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace Formalism.L2.Pj
theorem _root_.solution (hW : EvalWD (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z))
    (hG : GenFrEx Xo c) (hA : AllTest Xo c) (hS : GenSpecSt Xo c hG) {e : Ix Dw → ℕ} {f : Rul Xo c}
    (hf : IsNatural (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) f)
    (hw : IsWeight (K := c.F) (fun S _ _ => FrPt Xo c S) (fun t y y' => FrBor t y y') e f)
    (h0 : ∀ Z : Comp Xo c, evC hG Z f = 0) : f = 0 := by
  funext p y
  show f p y = 0
  apply eq_of_locM (K := c.F)
  intro m hm
  obtain ⟨Z, q, yq, ⟨p', lam, a, μ, y', h1, h2, h3⟩, hgen⟩ := hS p y m
  have hq : f q yq = 0 := by
    obtain ⟨p₀, φ₀, y₀, h₀⟩ := hA (Om Z) (genFr hG Z)
    obtain ⟨B, β, β₀, yB, y₀B, tB, Ω, _, _, κ, γ, hβ, hβ₀, hb, hc, hinj⟩ := hgen p₀ φ₀ y₀ h₀
    have hz : φ₀ (f p₀ y₀) = 0 := by
      rw [← evR_of_frMap hW hf h₀]
      exact h0 Z
    apply hinj
    rw [map_zero, AlgHom.comp_apply, ← hf q B β yq yB hβ, hw B tB y₀B yB hb, map_mul,
      hf p₀ B β₀ y₀ y₀B hβ₀, ← AlgHom.comp_apply γ β₀, hc, AlgHom.comp_apply, hz, map_zero, mul_zero]
  have e1 : locM c.F m (f p y) = μ (lam (f p y)) := by
    rw [← AlgHom.comp_apply μ lam, h3]
  rw [e1, ← hf p p' lam y y' h1, hf q p' a yq y' h2, hq, map_zero, map_zero, map_zero]
end Formalism.L2.Pj
