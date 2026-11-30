-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.stmtLK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:31:11.444433+00:00
-- url     : https://prove2.me/submissions/33c8540c-1b52-4a41-b824-c5ed6a184dcc

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_3c.hex_76.Thm_Formalism_MainNotions_ThetaNormsAndLinks_vAdd_nonneg_int
import Theorems.hex_c1.hex_23.Thm_Formalism_MainNotions_ThetaNormsAndLinks_SI_int
import Theorems.hex_80.hex_98.Thm_Formalism_MainNotions_ThetaNormsAndLinks_emb_HomI
import Theorems.hex_22.hex_d0.Thm_Formalism_MainNotions_ThetaNormsAndLinks_pow_mul_SI
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) : LinkLatticesFromInputs D X := by
  rintro ⟨hM, hG, hS⟩ w j h1 h2 b
  refine ⟨?_, ?_, ?_⟩
  ·
    rw [X.toFm_sup w j b h1 h2]
    obtain ⟨S, hS'⟩ := (hM j h1 h2 (X.run j).ka).fg
    have : Submodule.span (D.ntw.O (nch.twI w)) (X.toFm w j b '' (X.B.Mlat j (X.run j).ka : Set _)) =
        Submodule.span (D.ntw.O (nch.twI w)) (X.toFm w j b '' (S : Set _)) := by
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨F, hF, rfl⟩
        rw [SetLike.mem_coe, ← hS'] at hF
        induction hF using Submodule.span_induction with
        | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
        | zero => rw [map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul a x _ hx =>
          obtain ⟨o, ho⟩ := (X.embK_int w b (a : X.B.KO)).1 (vAdd_nonneg_int _ a)
          have : X.toFm w j b (a • x) = o • X.toFm w j b x := by
            rw [← algebraMap_smul X.B.KO a x, map_smulₛₗ, ← algebraMap_smul (FractionRing (D.ntw.O (nch.twI w))) o, ho]
          rw [SetLike.mem_coe, this]; exact Submodule.smul_mem _ _ hx
      · refine Submodule.span_mono (Set.image_mono ?_)
        rw [← hS']; exact Submodule.subset_span
    rw [this]
    exact Submodule.fg_span (S.finite_toSet.image _)
  · intro g x hx
    exact hG _ j (Finset.mem_Icc.2 ⟨h1, h2⟩) b g ⟨x, hx, rfl⟩
  · rw [X.toFm_sup w j b h1 h2]
    refine Submodule.span_mono (Set.image_mono ?_)
    intro F hF
    obtain ⟨s1, s2, s3, s4⟩ := hS j h1 h2
    refine ((X.W j h1 h2).Mlat_eq _ F).2 (SI_int (X.W j h1 h2) ?_)
    obtain ⟨pq, hpq, r, hr, e⟩ := Submodule.mem_sup.1 hF
    obtain ⟨p, hp, q, hq, e'⟩ := Submodule.mem_sup.1 hpq
    rw [← e, ← e']
    exact add_mem (add_mem (pow_mul_SI _ s1 s2 _ p hp) (pow_mul_SI _ s1 s3 _ q hq))
      (AddSubmonoid.subset_closure (emb_HomI _ s4 hr))
end Formalism.MainNotions.ThetaNormsAndLinks
