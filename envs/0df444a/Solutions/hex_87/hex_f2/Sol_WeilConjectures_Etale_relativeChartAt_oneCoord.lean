-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_oneCoord
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T00:06:31.816343+00:00
-- url     : https://prove2.me/submissions/6c01717d-5327-4ba7-be51-d93e518388b8

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Theorems.hex_a1.hex_d7.Thm_WeilConjectures_Etale_cycleRange_line_eq_rename
import Theorems.hex_0a.hex_10.Thm_WeilConjectures_Etale_linearSubstIso_perm_hom
import Theorems.hex_b9.hex_40.Thm_WeilConjectures_Etale_relativeChartAt_autTransport
import Theorems.hex_30.hex_6e.Thm_WeilConjectures_Etale_relativeChartAt_firstCoord
import Theorems.hex_fc.hex_cd.Thm_WeilConjectures_Etale_traceDefect_linearSubst_eq_id_rel

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_oneCoord`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The chart trace does not change when a single coordinate of the chart changes -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (n : ℕ)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    (i : Fin (n + 1)) (huv : u ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succAbove i)).toRingHom) = v ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succAbove i)).toRingHom))
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))))) (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    {f : X ⟶ Spec (.of A)} (hfu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f) (hfv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ A (n + 1) u au hau C hC hfu c hc = relativeChartAt ℓ hℓ A (n + 1) v av hav C' hC' hfv c hc := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hD := relativePolynomialModel_locallyProjective K A (n + 1)
  have he := linearSubstIso_hom_comp_structure A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))
  have hδ := traceDefect_linearSubst_eq_id_rel ℓ hℓ A (n + 1) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹)

  have lpfin : ∀ {Z : Scheme.{0}} (p : Z ⟶ Spec (.of (MvPolynomial (Fin (n + 1)) A))) [IsFinite p], LocallyProjective K p := by
    intro Z p _
    have : IsNoetherianRing (MvPolynomial (Fin (n + 1)) A) := inferInstance
    have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (MvPolynomial (Fin (n + 1)) A) 0) := by
      rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
    let e := inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (MvPolynomial (Fin (n + 1)) A) 0)
    have : IsProper (p ≫ 𝟙 _) := by rw [Category.comp_id]; infer_instance
    obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
      (𝟙 (Spec (.of (MvPolynomial (Fin (n + 1)) A)))) p 0 e (by simp [e])
    have : IsClosedImmersion ιZ := hZ
    exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (MvPolynomial (Fin (n + 1)) A)
      p m ιZ (by rw [hZπ, Category.comp_id])
  have ha'u : LocallyProjective K (au.p ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom) := lpfin _
  have ha'v : LocallyProjective K (av.p ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom) := lpfin _

  have hline : (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom ≫ (relativePolynomialSuccIso A n).inv ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) = Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succAbove i)).toRingHom) := by
    rw [linearSubstIso_perm_hom, cycleRange_line_eq_rename]
  have hux : ((u ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom) ≫ (relativePolynomialSuccIso A n).inv) ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) = u ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succAbove i)).toRingHom) := by
    simp only [Category.assoc]; rw [hline]
  have hvx : ((v ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom) ≫ (relativePolynomialSuccIso A n).inv) ≫ (P1.ιU (MvPolynomial (Fin n) A) ≫ P1.π (MvPolynomial (Fin n) A)) = u ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := A) (Fin.succAbove i)).toRingHom) := by
    simp only [Category.assoc]; rw [hline, huv]
  have hfu' : (u ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f := by rw [Category.assoc, he, hfu]
  have hfv' : (v ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom) ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (n + 1)) A))) = f := by rw [Category.assoc, he, hfv]
  have h1 := relativeChartAt_autTransport ℓ hℓ A (n + 1) u au hau (relativePolynomialModel K A (n + 1)) hD (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))) he hδ ha'u hfu c hc
  have h2 := relativeChartAt_autTransport ℓ hℓ A (n + 1) v av hav (relativePolynomialModel K A (n + 1)) hD (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))) he hδ ha'v hfv c hc
  have h3 := relativeChartAt_firstCoord ℓ hℓ A n (u ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom) (v ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom) hux hvx
    (⟨au.P, au.j, au.p ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom, by rw [← Category.assoc, au.fac]⟩ : Model (u ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom)) ha'u (⟨av.P, av.j, av.p ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom, by rw [← Category.assoc, av.fac]⟩ : Model (v ≫ (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))).hom)) ha'v (relativePolynomialModel K A (n + 1)) (relativePolynomialModel K A (n + 1)) hD hD hfu' hfv' c hc
  have h4 := relativeChartAt_firstCoord ℓ hℓ A n u u rfl rfl au hau au hau C (modelPrecomp (relativePolynomialModel K A (n + 1)) (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))) he) hC hD
    hfu hfu c hc
  have h5 := relativeChartAt_firstCoord ℓ hℓ A n v v rfl rfl av hav av hav C' (modelPrecomp (relativePolynomialModel K A (n + 1)) (linearSubstIso A (n + 1) (Matrix.GeneralLinearGroup.map (algebraMap K A) ((Matrix.permMatrixHom (n := Fin (n + 1)) (R := K)).toHomUnits ((Fin.cycleRange i).symm)⁻¹))) he) hC' hD
    hfv hfv c hc
  exact h4.trans (h1.symm.trans (h3.trans (h2.trans h5.symm)))

end WeilConjectures.Etale
end

end
