-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.regTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:58:23.27835+00:00
-- url     : https://prove2.me/submissions/dd884a03-186d-4ce7-b815-18a8989f427c

import Definitions.hex_0f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTie
import Definitions.hex_90.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTieAsm
import Theorems.hex_dd.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_pow_of_killedBy
import Theorems.hex_40.hex_af.Thm_Formalism_FrobeniusOrbits_Galois_exists_restrict
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_8c.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_exists_restrict
import Theorems.hex_b0.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gsec_snd
import Theorems.hex_ef.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isUnit_natCast_of_overLa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hU : UnifAtIntLaSt) (hR : RegUnifSt) (hV : VtMoveSt) (hT : ThetaTieSt) : RegTieSt := by
  intro D T h j hj _ _ Tc io yI e la ho hy hM I hsplit x F hVt
  let _ := io.toAlgebra
  obtain ⟨P, hP⟩ := hU D T h j hj Tc io yI e la ho hy hM I hsplit
  obtain ⟨θ, hθ, θK, hθ1, hθ2⟩ := hT _ _ _ _ _ _ Tc io yI.1 I
  obtain ⟨ttK, FK, hVK, hFK⟩ := hV _ _ _ _ _ yI.1.x I.t' I.m1 I.w1 I.rig1 T.Q.l.M _ yI.1.s _ F hVt
    (fun u hu => pow_of_killedBy _ u hu) θK hθ1
  obtain ⟨σ, hσ⟩ := hR _ _ Tc.V I.G P hP θ hθ T.Q.l.M (isUnit_natCast_of_overLa Tc ho hM) I.t' I.m2 I.w2 I.rig2
    θK hθ2 ttK FK hVK
  obtain ⟨σt, hσt⟩ := exists_restrict I.t' _ (zCast I.t'.G (natCast_sq T.Q.l.M) FK)
  have hg : ∀ {Z : Scheme.{0}} (r : Z ⟶ I.t'.G.left),
      (r ≫ gsec I.t'.G) ≫ (snd (𝟙_ (Over (Sp Tc.Fr))) I.t'.G).left = r := fun r => by
    rw [Category.assoc, gsec_snd, Category.comp_id]
  refine ⟨σ, σt, fun Z r zp h1 h2 z J J' hJ hJ' => ?_, fun Z r z J J' hJ hJ' => ?_⟩
  · rw [hσt Z r z J' hJ']
    exact hFK Z r zp (r ≫ gsec I.t'.G) h1 h2 (hg r) z J J' hJ hJ'
  · rw [hσt Z r z J' hJ']
    exact hσ Z r (r ≫ gsec I.t'.G) (hg r) z J J' hJ hJ'
end ReciprocityTheory.ChartRestriction.G.PullbackSections
