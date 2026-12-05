-- Prove2me | solution 1 for WeilConjectures.Etale.CohColim.extCommutes_succ
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:53.740368+00:00
-- url     : https://prove2.me/submissions/19abeb1d-de7b-4ecb-a802-20bf8809105f

import Mathlib
import Definitions.hex_a5.hex_34.Def_WeilConjectures_Etale_ExtFilteredColimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CohColim.extCommutes_succ`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe w v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

variable {K : Type u'} [Category.{v'} K]

section Induction

variable [EnoughInjectives C] [IsFiltered K] [HasColimitsOfShape K C]
  [HasExactColimitsOfShape K C] [∀ (D : K ⥤ C) (j : K), HasProduct (injFam D j)]

variable (A : C)

/-- Inductive step for Ext commuting with filtered colimits -/
theorem _root_.solution (q : ℕ)
    (ih : ∀ D : K ⥤ C, ExtCommutes A D (colimit.cocone D) q)
    (hac : ∀ I : K ⥤ C, (∀ k, Injective (I.obj k)) → Subsingleton (Ext A (colimit I) (q + 1)))
    (D : K ⥤ C) : ExtCommutes A D (colimit.cocone D) (q + 1) := by
  have hSc := colimSeq_shortExact D
  have hIc : Subsingleton (Ext A (colimit (injDiag D)) (q + 1)) :=
    hac _ fun k ↦ inferInstance
  have hQ := ih (cokernel (injEmb D))
  have hI := ih (injDiag D)
  constructor
  · intro z
    obtain ⟨w, hw⟩ : ∃ w : Ext A (colimit (cokernel (injEmb D))) q, delta hSc w = z :=
      Ext.covariant_sequence_exact₁ A hSc z (@Subsingleton.elim _ hIc _ _) rfl
    obtain ⟨k, wk, hwk⟩ := hQ.surj w
    refine ⟨k, delta (stageSeq_shortExact D k) wk, ?_⟩
    have h1 : push (colimit.ι D k) (delta (stageSeq_shortExact D k) wk) =
        delta hSc (push (colimit.ι (cokernel (injEmb D)) k) wk) :=
      push_delta _ hSc (stageToColim D k) wk
    have h2 : push (colimit.ι (cokernel (injEmb D)) k) wk = w := hwk
    exact h1.trans ((congrArg (delta hSc) h2).trans hw)
  · intro k x hx
    have hSk := stageSeq_shortExact D k
    have : Injective (stageSeq D k).X₂ := injective_injDiag D k
    obtain ⟨wk, hwk⟩ : ∃ wk : Ext A ((cokernel (injEmb D)).obj k) q, delta hSk wk = x :=
      Ext.covariant_sequence_exact₁ A hSk x (Ext.eq_zero_of_injective _) rfl
    subst hwk
    have hδ : delta hSc (push (colimit.ι (cokernel (injEmb D)) k) wk) = 0 :=
      (push_delta hSk hSc (stageToColim D k) wk).symm.trans hx
    obtain ⟨v, hv⟩ : ∃ v : Ext A (colimit (injDiag D)) q,
        push (colim.map (cokernel.π (injEmb D))) v =
          push (colimit.ι (cokernel (injEmb D)) k) wk :=
      Ext.covariant_sequence_exact₃ A hSc _ rfl hδ
    obtain ⟨m, vm, hvm⟩ := hI.surj v
    have hvm' : push (colimit.ι (injDiag D) m) vm = v := hvm
    have heq : push (colimit.ι (cokernel (injEmb D)) m)
        (push ((cokernel.π (injEmb D)).app m) vm) =
          push (colimit.ι (cokernel (injEmb D)) k) wk :=
      (((push_comp_eq (colimit.ι_map (cokernel.π (injEmb D)) m).symm vm).trans
        (push_push _ _ vm).symm).trans (congrArg _ hvm')).trans hv
    obtain ⟨n, a, b, hab⟩ := hQ.exists_eq _ _ heq.symm
    refine ⟨n, a, ?_⟩
    have h1 : push (D.map a) (delta hSk wk) = delta (stageSeq_shortExact D n)
        (push ((cokernel (injEmb D)).map a) wk) :=
      push_delta hSk (stageSeq_shortExact D n) (stageMap D a) wk
    have h2 : push ((cokernel (injEmb D)).map a) wk =
        push ((cokernel.π (injEmb D)).app n) (push ((injDiag D).map b) vm) :=
      hab.trans ((push_comp_eq ((cokernel.π (injEmb D)).naturality b).symm vm).trans
        (push_push _ _ vm).symm)
    exact h1.trans ((congrArg (delta _) h2).trans (delta_push_g (stageSeq_shortExact D n) _))

end Induction

end WeilConjectures.Etale.CohColim
end

end
