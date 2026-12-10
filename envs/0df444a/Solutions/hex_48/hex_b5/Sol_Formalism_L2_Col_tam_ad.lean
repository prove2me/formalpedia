-- Prove2me | solution 1 for Formalism.L2.Col.tam_ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:13:00.828488+00:00
-- url     : https://prove2.me/submissions/52c29c74-7eab-4fe3-a276-802797427d3d

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Theorems.hex_8b.hex_a5.Thm_Formalism_L2_Col_tam_move
import Theorems.hex_87.hex_5f.Thm_Formalism_L2_Forms_reGL_rfl
import Theorems.hex_d7.hex_4c.Thm_Formalism_L2_Forms_reL_rfl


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
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
    (hK : LocalLevelIsKOneAtT hc u Λ) (H : HCrd Pr n fun c => (s c).1.L) (v : HeightOneSpectrum (𝓞 X.F))
    (c c' : DecoCl n (Pr.vT u) Pr.vGs Λ.grp) (d₁ : DecoSet X.E n (Pr.vT u) Pr.vGs)
    (h : Deco.SameOff (Pr.vT u) Pr.vGs v (s c).1 d₁.1) (g₀ : UF X.E n × Λ.grp) (hg₀ : g₀ • s c' = d₁) :
    Formalism.L2.Herm.AdStep hc.sig H.J (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.U
      ((levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).cls.y c).1 ((levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).cls.y c').1
      (Formalism.L2.Forms.reGL H.hn.symm _ (ufGL X.E n g₀.1)) v := by
  obtain ⟨n', hn, J, rfl, f, rfl, bad, rfl, lat, hlat⟩ := H
  subst hn
  obtain rfl : lat = fun c => (s c).1.L := funext fun c => (hlat c).trans (Formalism.L2.Forms.reL_rfl _)
  rw [Formalism.L2.Forms.reGL_rfl]
  exact tam_move hc _ (Pr.vT u) Pr.vGs Λ.grp hS c₀ v (s c) d₁ (s c') h g₀ hg₀
end Formalism.L2.Col
