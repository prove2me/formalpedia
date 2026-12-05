-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.extQEquiv_level
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:15:17.215827+00:00
-- url     : https://prove2.me/submissions/7fc51bbb-9f00-4a66-98b8-e2d7c3ddd6fb

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_df.hex_14.Def_WeilConjectures_Etale_ExtTorsDuality
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_89.hex_51.Def_WeilConjectures_Etale_TorsionInjectiveAcyclic
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_68.hex_11.Def_WeilConjectures_PoincareDuality_CurveTraceExtDualAux
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_82.hex_8d.Def_WeilConjectures_PoincareDuality_PadicPairing
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.extQEquiv_level`

Milne, Lectures on Étale Cohomology, 14.20; SGA 4, Exp. XVIII, 3.2.6. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.ExtQ

open WeilConjectures.Etale WeilConjectures.Etale.ExtTors
open WeilConjectures.TraceFormula.Assembly (iotaLam mulEll mulEll_intCast)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

variable (X : Scheme.{0})

lemma jIso_hom_ι (ν : ℕ) :
    (jIso ℓ X ν).hom ≫ kernel.ι ((ℓ ^ (ν + 1)) • 𝟙 (qSh ℓ X)) = (F X).map (iotaQ ℓ ν) := by
  have := SQ_mono ℓ ν
  rw [jIso, Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι]
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

lemma hm (ν : ℕ) : ℓ * ℓ ^ (ν + 1) = ℓ ^ (ν + 1 + 1) := (pow_succ' ℓ (ν + 1)).symm

lemma piAb_iotaLam (ν : ℕ) : piAb ℓ ν ≫ iotaLam.{0} ℓ ν = ℓ • piAb ℓ (ν + 1) := by
  ext ⟨k⟩
  apply ULift.ext
  rw [ConcreteCategory.comp_apply, AddCommGrpCat.hom_nsmul]
  change mulEll ℓ ν (k : ZMod (ℓ ^ (ν + 1))) = ℓ • (k : ZMod (ℓ ^ (ν + 1 + 1)))
  rw [mulEll_intCast, nsmul_eq_mul]

lemma piSh_iotaLam (ν : ℕ) :
    piSh ℓ X ν ≫ (F X).map (iotaLam.{0} ℓ ν) = ℓ • piSh ℓ X (ν + 1) := by
  rw [← Functor.map_comp, piAb_iotaLam, Functor.map_nsmul]

lemma redLam_iotaQ (ν : ℕ) :
    redLam.{0} ℓ ν ≫ iotaQ ℓ ν = iotaQ ℓ (ν + 1) ≫ (ℓ • 𝟙 (qAb ℓ)) := by
  ext ⟨a⟩
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply,
    AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply, AddCommGrpCat.hom_id,
    AddMonoidHom.id_apply]
  change iotaQ0 ℓ ν (ZMod.castHom (pow_dvd_pow ℓ (by omega : ν + 1 ≤ ν + 1 + 1))
    (ZMod (ℓ ^ (ν + 1))) a) = ℓ • iotaQ0 ℓ (ν + 1) a
  rw [iotaQ0_eq ℓ (ν + 1) a (a.val : ℤ_[ℓ]) (by rw [map_natCast, ZMod.natCast_zmod_val]),
    Padic.ell_smul_phi]
  refine iotaQ0_eq ℓ ν _ _ ?_
  rw [map_natCast, ZMod.natCast_val, ZMod.castHom_apply]

/-- **Multiplication by `ℓ` on `Q[ℓ^{ν+2}]` is the reduction `Λ_{ν+1} → Λ_ν`.** -/
lemma key_red (ν : ℕ) :
    torsMul (hm ℓ ν) (qSh ℓ X) ≫ (jIso ℓ X ν).inv =
      (jIso ℓ X (ν + 1)).inv ≫ (F X).map (redLam.{0} ℓ ν) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  rw [← cancel_mono (kernel.ι ((ℓ ^ (ν + 1)) • 𝟙 (qSh ℓ X))), Category.assoc, Category.assoc,
    torsMul_ι, jIso_hom_ι, reassoc_of% (jIso_hom_ι ℓ X (ν + 1)), ← Functor.map_comp,
    redLam_iotaQ, Functor.map_comp, F_map_nsmul]

end WeilConjectures.PoincareDuality.ExtQ

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Assembly (iotaLam)

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Pullback

variable {X Y : Scheme.{0}} (g : Y ⟶ X)

end Pullback

section ExtQEquiv

open WeilConjectures.Etale.ExtTors WeilConjectures.PoincareDuality.ExtQ

variable (X : Scheme.{0})

/-- Compatibility with the levels (`iotaLam` on the left, `redH` on the right): `ExtTors.stage_level`
(`π_ν ≫ ι = ℓ π_{ν+1}`) and `key_red` (`ℓ : Q[ℓ^{ν+2}] → Q[ℓ^{ν+1}]` is the reduction). -/
theorem _root_.solution (ν s : ℕ) (y : Ext (const X (Lam.{0} ℓ (ν + 1))) (qSh ℓ X) s) :
    extQEquiv ℓ X ν s ((Ext.mk₀ ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map
      (iotaLam.{0} ℓ ν))).comp y (zero_add s)) = redH ℓ X ν s (extQEquiv ℓ X (ν + 1) s y) := by
  show ((stg ℓ X ν s).e (qSh ℓ X) (epi_q ℓ X ν) ((Ext.mk₀ ((constantSheaf
      (smallEtaleSiteTopology X) Ab.{1}).map (iotaLam.{0} ℓ ν))).comp y (zero_add s))).comp
      (Ext.mk₀ (jIso ℓ X ν).inv) (add_zero s) =
    (((stg ℓ X (ν + 1) s).e (qSh ℓ X) (epi_q ℓ X (ν + 1)) y).comp
      (Ext.mk₀ (jIso ℓ X (ν + 1)).inv) (add_zero s)).comp
      (Ext.mk₀ ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (redLam.{0} ℓ ν)))
      (add_zero s)
  rw [stage_level ((constantSheaf (smallEtaleSiteTopology X) Ab.{1}).map (iotaLam.{0} ℓ ν))
      (piSh ℓ X ν) (piSh_zero ℓ X ν) (piSh_shortExact ℓ X ν) (inj_epi ℓ X ν)
      (piSh ℓ X (ν + 1)) (piSh_zero ℓ X (ν + 1)) (piSh_shortExact ℓ X (ν + 1))
      (inj_epi ℓ X (ν + 1)) (hm ℓ ν) (piSh_iotaLam ℓ X ν) s (qSh ℓ X) (epi_q ℓ X ν)
      (epi_q ℓ X (ν + 1)) y,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, key_red]

end ExtQEquiv

end WeilConjectures.PoincareDuality
