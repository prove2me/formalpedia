-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Sp.stalk_sp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:09.683078+00:00
-- url     : https://prove2.me/submissions/b3048fea-4291-4b37-ab91-a65bdd17a0e2

import Mathlib
import Definitions.hex_d0.hex_6f.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy2
import Theorems.hex_60.hex_4a.Thm_WeilConjectures_Etale_ProLim_mu_surjective
import Theorems.hex_9f.hex_3a.Thm_WeilConjectures_Etale_ShStalk_stalkEquiv_germ

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Sp.stalk_sp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.Etale.CohPb

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

set_option maxHeartbeats 1000000 in

/-- The specialization map of $R^qf_*$ is `PhiSp` -/
theorem _root_.solution (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj G))) :
    WeilConjectures.Etale.ShStalk.stalkEquiv t f q G (sp α ((higherDirectImage f q).obj G) z) =
      PhiSp α f q G (WeilConjectures.Etale.ShStalk.stalkEquiv s f q G z) := by
  obtain ⟨j, x, hx⟩ := ProLim.mu_surjective (hcY s f) (psh s f) (hpY s f) q G
    (WeilConjectures.Etale.ShStalk.stalkEquiv s f q G z)
  have hz := (WeilConjectures.Etale.ShStalk.stalkEquiv s f q G).injective ((stalkEquiv_germ s f q G j x).trans hx)
  rw [← hz, stalkEquiv_germ s f q G j x]
  obtain ⟨k, ⟨b⟩⟩ := exists_I₀_hom t (nbhdOf α j)

  rw [sp_germ_apply]
  have hw := ConcreteCategory.congr_hom ((Scheme.pointSmallEtale t).toPresheafFiber_w b.1
    ((J₀ t).obj k).2 ((higherDirectImage f q).obj G).obj)
    ((toHigherDirectImage f q G).app (op ((D₀ s).obj j)) x)
  have hn := ConcreteCategory.congr_hom ((toHigherDirectImage f q G).naturality b.1.op) x
  rw [b.2] at hw
  have hg := stalkEquiv_germ t f q G k
    ((Ext.mk₀ ((freeSheafFunctor _).map ((smallEtaleBaseChange f).map b.1))).comp x (zero_add q))
  have e : (Scheme.pointSmallEtale t).toPresheafFiber ((D₀ s).obj j)
      (α.hom.app ((D₀ s).obj j) ((J₀ s).obj j).2) ((higherDirectImage f q).obj G).obj
        ((toHigherDirectImage f q G).app (op ((D₀ s).obj j)) x) =
      (Scheme.pointSmallEtale t).toPresheafFiber ((D₀ t).obj k) ((J₀ t).obj k).2
        ((higherDirectImage f q).obj G).obj ((toHigherDirectImage f q G).app (op ((D₀ t).obj k))
          ((Ext.mk₀ ((freeSheafFunctor _).map ((smallEtaleBaseChange f).map b.1))).comp x
            (zero_add q))) :=
    hw.symm.trans (congrArg (fun y ↦ (Scheme.pointSmallEtale t).toPresheafFiber ((D₀ t).obj k)
      ((J₀ t).obj k).2 ((higherDirectImage f q).obj G).obj y) hn.symm)
  rw [e, hg]
  exact mu_sp α f q G j k b x

end WeilConjectures.HigherDirectImage.Sp
end

end
