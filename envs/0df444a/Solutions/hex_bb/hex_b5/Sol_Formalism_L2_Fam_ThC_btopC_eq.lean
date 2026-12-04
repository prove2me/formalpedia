-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.btopC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:24:09.859713+00:00
-- url     : https://prove2.me/submissions/77e4672b-5773-48db-9c98-36e01e2168b0

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Theorems.hex_e7.hex_68.Thm_Formalism_L2_Fam_ThC_embC_spec
import Theorems.hex_37.hex_09.Thm_Formalism_L2_Fam_ThC_embC_left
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
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (G : FormGaps D) (hU : EmbU D) (hR : EmbRat D) (petF : HSp D → ℝ) (A B : HSp D)
    (ι : B.V →ₗ[D.host.E] A.V) (hB : B.SigOK) (hι : HSpace.IsIsomEmb B A ι) (μ : Measure (GA D B)) (𝓕 : Set (GA D B))
    (hp : IsVolPair D B μ 𝓕) (s : GA D B → GA D A) (hs : ∀ h, EmbRel A B ι (s h) h) (φ : afC D A) (F : cuspC D B) :
    btopC petF A B ι φ F = (petCOf D petF (petRC D) B : ℂ) * ∫ h in 𝓕, star (φ.1 (s h)) * F.1.1 h ∂μ := by
  have h : EmbCond A B ι := ⟨hι, s, hs⟩
  have e : s = embC h := funext fun x => hU A B ι hι _ _ _ (hs x) (embC_spec h x)
  unfold btopC
  rw [dif_pos h, e, intC_eq G.volEx G.volU hB hp]
  intro γ hγ x
  obtain ⟨γ', a, -, b⟩ := embC_left hU hR h hγ
  rw [b, ((mem_afC G.add).1 φ.2).left γ' a, ((mem_afC G.add).1 F.1.2).left γ hγ]
end Formalism.L2.Fam.ThC
