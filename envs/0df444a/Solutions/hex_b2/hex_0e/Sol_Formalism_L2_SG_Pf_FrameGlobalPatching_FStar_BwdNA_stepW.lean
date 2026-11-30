-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA.stepW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:38:37.702116+00:00
-- url     : https://prove2.me/submissions/dce74f38-33b8-4ecd-9865-14fd6297cb29

import Mathlib
import Definitions.hex_9f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNB
import Definitions.hex_83.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNC
import Theorems.hex_98.hex_9f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_orth_X
import Theorems.hex_2d.hex_57.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_orth_X__e3ece739d372
import Theorems.hex_0e.hex_d2.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_hsw
import Theorems.hex_f9.hex_43.Thm_witt_extension_theorem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
theorem _root_.solution (X : Submodule E S.V) (hXiso : ∀ x ∈ X, ∀ y ∈ X, S.hT x y = 0) (A : orth S X →ₗ[E] S.V)
    (hA : ∀ u, A u ∈ X) (hA0 : ∀ u : orth S X, (u : S.V) ∈ X → A u = 0) :
    ∃ g : S.V ≃ₗ[E] S.V, (∀ a b, S.hT (g a) (g b) = S.hT a b) ∧ ∀ u : orth S X, g u = u + A u := by
  let f : orth S X →ₗ[E] S.V := (orth S X).subtype + A
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h1 : (u : S.V) = -A u := eq_neg_of_add_eq_zero_left hu
    have h2 : (u : S.V) ∈ X := by rw [h1]; exact X.neg_mem (hA u)
    have h3 := hA0 u h2
    rw [h3, neg_zero] at h1
    exact (Submodule.mem_bot E).2 (Subtype.ext h1)
  have hiso : ∀ u v : orth S X, S.hT (f u) (f v) = S.hT u v := fun u v => by
    show S.hT ((u : S.V) + A u) ((v : S.V) + A v) = S.hT u v
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, orth_X' S u.2 (hA v), orth_X S v.2 (hA u),
      hXiso _ (hA u) _ (hA v)]
    ring
  obtain ⟨g, hg, hgf⟩ := witt_extension_theorem E S.V S.hT (fun x y => by rw [hsw S x y])
    (fun x hx => S.nondeg.1 x hx) (orth S X) f hinj hiso
  exact ⟨g, hg, fun u => hgf u⟩
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
