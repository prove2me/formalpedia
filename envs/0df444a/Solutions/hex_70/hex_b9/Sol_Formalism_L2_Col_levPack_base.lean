-- Prove2me | solution 1 for Formalism.L2.Col.levPack_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:41:23.341167+00:00
-- url     : https://prove2.me/submissions/71fb40d7-2d6c-41ed-b96d-0470c16e4a79

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Col_basePi_of_ok
import Theorems.hex_63.hex_1f.Thm_Formalism_L2_Col_th_base_companion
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
variable (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
    (hK : LocalLevelIsKOneAtT hc u Λ) (H : HCrd Pr n fun c => (s c).1.L) (pb : 𝓞 X.E)
    (hpb : algebraMap (𝓞 X.E) X.E pb = star (algebraMap (𝓞 X.E) X.E (Pr.piT u))) :
    (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.Lb ⊔ Ideal.span {pb} • Submodule.span (𝓞 X.E)
      (dualSet (hc.sig : X.E →+* X.E) H.J (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.Lb) = stdLat X.E H.n' := by
  obtain ⟨n', hn, J, rfl, f, rfl, bad, rfl, lat, hlat⟩ := H
  subst hn
  obtain rfl : lat = fun c => (s c).1.L := funext fun c => (hlat c).trans (Formalism.L2.Forms.reL_rfl _)
  exact th_base_companion hc _ (basePi_of_ok hX hPr u) pb hpb
end Formalism.L2.Col
