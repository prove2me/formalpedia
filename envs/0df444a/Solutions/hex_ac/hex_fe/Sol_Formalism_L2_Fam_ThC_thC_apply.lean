-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.thC_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:42.246586+00:00
-- url     : https://prove2.me/submissions/d0248937-6348-491a-8e56-df0df64bc334

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Theorems.hex_05.hex_91.Thm_Formalism_L2_Fam_ThC_kerC_left
import Theorems.hex_c7.hex_86.Thm_Formalism_L2_Fam_ThC_intC_eq
import Theorems.hex_92.hex_a1.Thm_Formalism_L2_Fam_ThC_mem_afC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (G : FormGaps D) (Om : WeilC ψ) (petF : HSp D → ℝ) {V W : HSp D} {χ χ' : chrA D} (h : admitted V W χ χ')
    (hV : V.SigOK) {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} (hp : IsVolPair D V μ 𝓕) (Φ : schC ψ V W) (F : cuspC D V)
    (x : GA D W) : (thC G Om petF V W χ χ' Φ F).1 x =
      (petCOf D petF (petRC D) V : ℂ) * ∫ g in 𝓕, (Om.om V W χ χ' (g, x) Φ).1 0 * F.1.1 g ∂μ := by
  unfold thC
  rw [dif_pos h, LinearMap.mk₂_apply, thFun_apply, intC_eq G.volEx G.volU hV hp]
  · rfl
  · intro γ hγ g
    rw [kerC_left (Om.weil V W χ χ' h) Φ hγ, ((mem_afC G.add).1 F.1.2).left γ hγ]
end Formalism.L2.Fam.ThC
