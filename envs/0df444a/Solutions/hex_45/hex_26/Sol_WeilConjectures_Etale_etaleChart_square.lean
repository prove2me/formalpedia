-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChart_square
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:46:05.791062+00:00
-- url     : https://prove2.me/submissions/b5a360bd-efec-4f57-aa90-5c9d05e6c034

import Mathlib
import Theorems.hex_33.hex_31.Thm_WeilConjectures_Etale_eq_of_pullback_rationalPoints
import Theorems.hex_57.hex_32.Thm_WeilConjectures_Etale_etaleChartAt_baseChange
import Theorems.hex_f7.hex_b8.Thm_WeilConjectures_Etale_etaleChartData_fibre
import Theorems.hex_93.hex_45.Thm_WeilConjectures_Etale_etaleChart_square_field
import Theorems.hex_1e.hex_2e.Thm_WeilConjectures_Etale_exists_algHom_of_section
import Theorems.hex_f2.hex_28.Thm_WeilConjectures_Etale_relativeChartAt_baseChange

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChart_square`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- The square (2.9.3) for an étale map of bases -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (ψ : A →ₐ[K] A') (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) = u)
    (hue : Etale u) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (u' : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of (MvPolynomial (Fin e) A)))
    (hψ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) ψ.toRingHom)) = u')
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) A')))]
    (m' : Model u') [IsFinite m'.p] (hm' : LocallyProjective K m'.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin e) A)))))
    (hC : LocallyProjective K C.p)
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {vPC : C'.P ⟶ C.P} (hJC : IsPullback u' C'.j C.j vPC) (hPC : IsPullback vPC C'.p C.p u)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin e) A))) = f)
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ A e u' m' hm' C hC hf c hc = etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf' c hc := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine NatTrans.ext (funext fun ν ↦ ?_)
  apply eq_of_pullback_rationalPoints (Spec.map (CommRingCat.ofHom (algebraMap K A)))
  intro x hx
  obtain ⟨φ, rfl⟩ := exists_algHom_of_section x hx
  obtain ⟨B', _, _, _, φ', ψB, uB, u'B, m'B, CB, mB, C'B, fB, cB, vPCB, vPa, vPC0, vQ, vPC', vPc,
    huB, hueB, i1, i2, i3, hu'B, i4, i5, i6, i7, hfa, hpa, hpC0, hfm, hpm, hpC', hpc, hJCB, hPCB, hfB, hfB',
    hJa, hPa, hJC0, hPC0, hK, hQ, hJC', hPC', hJc, hPc⟩ :=
    etaleChartData_fibre ψ e u hψ hue u' hψ' m' C hC m C' hC' hJC hPC hf hf' c hc φ
  have hL := relativeChartAt_baseChange ℓ hℓ φ e u' m' hm' C hC hf c hc u'B m'B hpa CB hpC0 hfB cB hpc
    hJa hPa hJC0 hPC0 hJc hPc ν
  have hR := etaleChartAt_baseChange ℓ hℓ φ φ' e u m hm C' hC' hf' c hc uB mB hpm C'B hpC' hfB' cB hpc
    hK hQ hJC' hPC' hJc hPc ν
  have hF := etaleChart_square_field ℓ hℓ ψB e uB huB hueB u'B hu'B m'B hpa CB hpC0 mB hpm C'B hpC'
    hJCB hPCB hfB hfB' cB hpc
  rw [hF] at hL
  exact (cancel_mono _).mp (hL.trans hR.symm)

end WeilConjectures.Etale
end

end
