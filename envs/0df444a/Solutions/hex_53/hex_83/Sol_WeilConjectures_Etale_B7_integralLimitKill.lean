-- Prove2me | solution 1 for WeilConjectures.Etale.B7.integralLimitKill
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:31:50.111157+00:00
-- url     : https://prove2.me/submissions/0ab7a9ae-69c9-4d55-ba13-9bb83916ffac

import Mathlib
import Definitions.hex_70.hex_56.Def_WeilConjectures_Etale_IntegralLimit
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.integralLimitKill`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

open IntLim

set_option maxHeartbeats 1600000 in

/-- Classes on $\operatorname{Spec}B/J$ die on the absolute integral closure -/
theorem _root_.solution : IntegralLimitKill.{u} := by
  intro B _ _ J M _ n η h0
  let R := absIntClosure B
  let Z := Torsor.SpecR (B ⧸ J)
  let e := LocConstU.constIsoLC (X := Z) M
  let ηL := η.comp (Ext.mk₀ e.hom) (add_zero _)

  have hL0 : ηL.mapExactFunctor (smallEtalePullback (tgc B J R)) = 0 :=
    (mapExactFunctor_comp_iso_eq_zero_iff _ η e).2 h0
  have hx : ηL.comp (Ext.mk₀ (HenselPair.lcRestr (tgc B J R) M)) (add_zero _) = 0 := by
    apply (extAdj_bijective (smallEtalePullbackPushforwardAdjunction (tgc B J R)) _ _ _).1
    rw [map_zero]
    exact TorsionKilling.extAdj_comp_mk₀_eq_zero _ ηL hL0 _

  let k₀ : KI R := ⟨∅⟩
  have hx' : CohColim.push ((CS B J R M).ι.app k₀)
      (ηL.comp (Ext.mk₀ (HenselPair.lcRestr (tg B J R (ix R k₀)) M)) (add_zero _)) = 0 := by
    rw [CohColim.push_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    change ηL.comp (Ext.mk₀ (HenselPair.lcRestr (tg B J R (ix R k₀)) M ≫ CSι B J R M k₀)) _ = 0
    rw [lcRestr_comp_CSι]
    exact hx
  obtain ⟨m, f, hf⟩ := (CohColim.extCommutes_topL (n + 1) (isColimitCS B J R M)).inj k₀ _ hx'
  have hm : ηL.comp (Ext.mk₀ (HenselPair.lcRestr (tg B J R (ix R m)) M)) (add_zero _) = 0 := by
    rw [CohColim.push_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      lcRestr_comp_DSmap] at hf
    exact hf

  have key := mapExactFunctor_eq_zero_of_comp_lcRestr (tg B J R (ix R m)) M ηL hm
  exact ⟨stg B m.down, inferInstance, (mapExactFunctor_comp_iso_eq_zero_iff _ η e).1 key⟩

end WeilConjectures.Etale.B7
end

end
