-- Prove2me | solution 1 for Formalism.L2.Col.tam_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:06:55.48683+00:00
-- url     : https://prove2.me/submissions/0b30ffce-a2e0-49fb-9fd5-b28eaabce489

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_44.hex_d4.Thm_Formalism_L2_Col_tud_ufGL_ratHom
import Theorems.hex_ba.hex_b5.Thm_Formalism_L2_Col_updn_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) (v : HeightOneSpectrum (𝓞 F)) (d d₁ d' : DecoSet E n ST SG)
    (h : Deco.SameOff ST SG v d.1 d₁.1) (g₀ : UF E n × H) (hg₀ : g₀ • d' = d₁) :
    Formalism.L2.Herm.AdStep hc.sig (1 : Matrix (Fin n) (Fin n) E) (levU hc n ST SG H)
      (ptOfD hc n ST SG c₀ d : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
      (ptOfD hc n ST SG c₀ d' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (ufGL E n g₀.1) v := by
  obtain ⟨γ, η, κ, hγ, -, hη, e⟩ := updn_move hc n ST SG H hS c₀ v d d₁ d' h g₀ hg₀
  rw [← hγ, tud_ufGL_ratHom]
  exact ⟨κ.1, κ.2, η.1, η.2, hη, e⟩
end Formalism.L2.Col
