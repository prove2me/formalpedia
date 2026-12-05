-- Prove2me | solution 1 for WeilConjectures.Etale.sq10Exchange_openFiniteTrace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:11.823792+00:00
-- url     : https://prove2.me/submissions/6b165e25-799a-4151-80ce-d1c00a85d799

import Mathlib
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict
import Definitions.hex_05.hex_5d.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPushforward
import Theorems.hex_6f.hex_ff.Thm_WeilConjectures_PoincareDuality_TraceFK_curve_openFiniteConstTrace_baseChange
import Theorems.hex_f6.hex_ca.Thm_WeilConjectures_PoincareDuality_TraceFK_qfTraceConst_openFiniteModel_zero
import Theorems.hex_a5.hex_f9.Thm_WeilConjectures_Etale_supportTransport_comp_eq_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sq10Exchange_openFiniteTrace`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)
open WeilConjectures.Etale.TraceFlat (restrCartesianPushforward_eq_bcMap)

namespace WeilConjectures.Etale

/-- The ordinary exchange and the trace of a finite model -/
theorem _root_.solution {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k)
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    [Flat ((i ≫ t) ≫ p)] [LocallyOfFinitePresentation ((i ≫ t) ≫ p)] (B : Ab.{1}) :
    (sq10Exchange i t r p k H).app (const U B) ≫ openFiniteConstTrace (i ≫ t) p B =
      (shriek k).map ((qfTraceConst (openFiniteModel i r)).app B) ≫ etaleAug k B := by
  have hJ : IsPullback (𝟙 U) i (i ≫ t) t := by
    simpa using (IsPullback.id_horiz i).paste_vert ((mono_iff_isPullback t).mp inferInstance)
  have hsq : (sq10Restrict i t r p k H).hom.app (const U B) =
      (higherDirectImageZeroIso r).hom.app ((shriek i).obj (const U B)) ≫
        (smallEtalePushforward r).map ((shriekAdj t).unit.app ((shriek i).obj (const U B))) ≫
        (smallEtalePushforward r).map ((restr t).map ((shriekCompIso i t).inv.app (const U B))) ≫
        (restrCartesianPushforwardIso k p r t H.flip).inv.app ((shriek (i ≫ t)).obj (const U B)) := by
    simp [sq10Restrict]
  have hθ : (sq10Exchange i t r p k H).app (const U B) =
      (shriek k).map ((sq10Restrict i t r p k H).hom.app (const U B)) ≫
        (shriekAdj k).counit.app ((smallEtalePushforward p).obj ((shriek (i ≫ t)).obj (const U B))) := by
    simp [sq10Exchange]
  have h2 := (shriekAdj k).counit_naturality (openFiniteConstTrace (i ≫ t) p B)
  have h3 := (restrIsoPullback k).hom.naturality (openFiniteConstTrace (i ≫ t) p B)
  have h4 := curve_openFiniteConstTrace_baseChange (i ≫ t) p i r hJ H B
  have h5 := qfTraceConst_openFiniteModel_zero i r B
  have h7 := restrCartesianPushforward_eq_bcMap k p r t H.flip ((shriek (i ≫ t)).obj (const U B))
  have h8 := supportTransport_comp_eq_id i t hJ B
  rw [hθ, Category.assoc]
  erw [← h2]
  unfold etaleAug
  rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
  congr 2
  dsimp only at h4
  rw [Iso.eq_comp_inv, Iso.trans_hom, Iso.app_hom, Category.assoc, reassoc_of% h3, h4, h5, hsq]
  have h7' : (restrCartesianPushforwardIso k p r t H.flip).inv.app ((shriek (i ≫ t)).obj (const U B)) ≫
      (restrIsoPullback k).hom.app ((smallEtalePushforward p).obj ((shriek (i ≫ t)).obj (const U B))) ≫
        (bcMap H).app ((shriek (i ≫ t)).obj (const U B)) =
      (smallEtalePushforward r).map ((restrIsoPullback t).hom.app ((shriek (i ≫ t)).obj (const U B))) := by
    exact ((restrCartesianPushforwardIso k p r t H.flip).app _).inv_comp_eq.mpr h7.symm
  have h9 := congrArg (smallEtalePushforward r).map h8
  simp only [Functor.map_comp] at h9
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% h7']
  rw [reassoc_of% h9]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
end Etale
end WeilConjectures
end

end
