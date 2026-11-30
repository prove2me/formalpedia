-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundDnN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:36.258129+00:00
-- url     : https://prove2.me/submissions/f4d3ad84-0521-474b-a1a3-7315b2f8ae15

import Definitions.hex_a6.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RndLinkAdmTOf
import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Theorems.hex_a4.hex_d9.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_natCore
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_c8.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_forms_from_adelic_function
import Theorems.hex_87.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (hU : UpNat Tf) (hD : DnNat Tf) (hL : RDnLocM Tf) :
    Formalism.MainNotions.product_first_zeroth_parts.RoundDn D u := by
  intro i hi v c g hg
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, LinearMap.zero_apply] at hg; exact zero_ne_one hg
  obtain ⟨γ', η', κ', hsup', hrel', hl1', hfun', htr'⟩ := hD i hi v c g hg0
  obtain ⟨e, he1, he2⟩ := hL i hi v c g hg γ' η' κ' hsup' hrel' hl1' hfun'
  obtain ⟨z, hz⟩ := (Tf.lv i hi).pr_surj v ((D.fm u).dn i v c g) (e.symm ((D.fm u).te i v c))
  have hfz : (D.fm u).fv i v ((D.fm u).dn i v c g) ((Tf.lv i hi).pr v _ z) = 1 := by
    rw [hz, he1, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hg]
  obtain ⟨γ, η, κ, hsup, hrel, hl1, hl2, hfun, htr⟩ := hU i hi v _ z hfz
  have hk := he2 z hz γ η κ hsup hrel hl1 hl2 hfun
  have hcls : (D.fm u).up i v ((D.fm u).dn i v c g) ((Tf.lv i hi).pr v _ z) = c := by
    apply (Tf.cls i hi).y_bij.1
    apply rnd_cls _ (γ'.1 * γ.1) ((UJ _ _).mul_mem γ'.2 γ.2) _ _ ⟨_, hk⟩
    rw [map_mul, mul_assoc, hrel, ← mul_assoc, ← mul_assoc, hrel']
    group
  refine ⟨e, he1, ?_, fun φ hφ => ?_⟩
  · rw [← hz]; exact hcls
  rw [← hz]
  obtain ⟨f0, hf0, hgφ⟩ := forms_from_adelic_function Tf i hi φ hφ
  have hgA := (Submodule.mem_inf.1 hf0).1
  rw [htr, htr', hgφ, hgφ c]
  exact rnd_natCore Tf i hi v hgA _ _ _ η' η γ' γ κ' κ hsup' hsup hrel' hrel hk
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
