-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_eq_of_dominating
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:59.513784+00:00
-- url     : https://prove2.me/submissions/3d87588f-d317-4757-b7af-d335cd252518

import Mathlib
import Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
import Theorems.hex_57.hex_a0.Thm_WeilConjectures_Etale_dominated_closure_data
import Theorems.hex_d5.hex_6c.Thm_WeilConjectures_Etale_dominating_model_factor_graph
import Theorems.hex_55.hex_78.Thm_WeilConjectures_Etale_lerayDominatedNatIso_cocycle

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_eq_of_dominating`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayDominatedNatIso LerayLevelDiagram lerayIndependentNatIso lerayCompactificationGraph)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

open private WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id from Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

namespace BC_L1a

private theorem assemble {𝒞 : Type*} [Category* 𝒞]
    {J K A1 B1 M N GA GB R1 R2 A2 B2 A3 B3 : 𝒞}
    (dA : A1 ≅ J) (dB : B1 ≅ K) (cA : M ≅ A1) (cB : N ≅ B1) (gA : GA ≅ J) (gB : GB ≅ K)
    (sA : R1 ≅ GA) (sB : R2 ≅ GB) (xA : A2 ≅ J) (xB : B2 ≅ K) (yA : A3 ≅ J) (yB : B3 ≅ K)
    (e1 : A2 = M) (e2 : B2 = N) (e3 : A3 = R1) (e4 : B3 = R2) (e5 : A2 = A3) (e6 : B2 = B3)
    (eMN : M = N) (eR : R1 = R2) (eG : GA = GB) (eAB : A1 = B1)
    (c₁ : xA = eqToIso e1 ≪≫ cA ≪≫ dA) (c₂ : xB = eqToIso e2 ≪≫ cB ≪≫ dB)
    (c₃ : yA = eqToIso e3 ≪≫ sA ≪≫ gA) (c₄ : yB = eqToIso e4 ≪≫ sB ≪≫ gB)
    (kA : xA = eqToIso e5 ≪≫ yA) (kB : xB = eqToIso e6 ≪≫ yB)
    (hc : cA = eqToIso eMN ≪≫ cB ≪≫ eqToIso eAB.symm)
    (hs : sA = eqToIso eR ≪≫ sB ≪≫ eqToIso eG.symm) :
    gA.symm ≪≫ eqToIso eG ≪≫ gB = dA.symm ≪≫ eqToIso eAB ≪≫ dB := by
  subst e1 e2 e3 e4 e5 e6 eG eAB eMN
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl] at c₁ c₂ c₃ c₄ kA kB hc hs ⊢
  have eA : cA ≪≫ dA = sA ≪≫ gA := c₁.symm.trans (kA.trans c₃)
  have eB : cB ≪≫ dB = sB ≪≫ gB := c₂.symm.trans (kB.trans c₄)
  rw [hc, hs] at eA
  have hA := congrArg Iso.hom eA
  have hB := congrArg Iso.hom eB
  simp only [Iso.trans_hom] at hA hB
  have fA : dA.hom = cB.inv ≫ sB.hom ≫ gA.hom := by rw [← hA]; simp
  have fB : dB.hom = cB.inv ≫ sB.hom ≫ gB.hom := by rw [← hB]; simp
  ext
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [eq_comm, Iso.inv_comp_eq, fA, fB]
  simp

private theorem dom_congr_a {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (a₁ a₂ : T ⟶ P) (h : a₁ = a₂) [IsProper a₁]
    [IsProper a₂] (ha₁ : LocallyProjective K a₁) (ha₂ : LocallyProjective K a₂)
    (u : X ⟶ T) [IsOpenImmersion u] (H₁ : IsPullback u (𝟙 X) a₁ j) (H₂ : IsPullback u (𝟙 X) a₂ j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayDominatedNatIso j p a₁ ha₁ u H₁ E hE =
      eqToIso (by rw [h]) ≪≫ lerayDominatedNatIso j p a₂ ha₂ u H₂ E hE := by
  subst h
  simp

private theorem dom_congr_p {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j) (p₁ p₂ : P ⟶ S) (h : p₁ = p₂)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayDominatedNatIso j p₁ a ha u H E hE =
      eqToIso (by rw [h]) ≪≫ lerayDominatedNatIso j p₂ a ha u H E hE ≪≫ eqToIso (by rw [h]) := by
  subst h
  simp

end BC_L1a

open BC_L1a

/-- The model-independence isomorphism is computed through any common dominating model -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X P Q S T : Scheme.{0}} (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsProper p] (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    (u : X ⟶ T) [IsOpenImmersion u] [QuasiCompact u] (a : T ⟶ P) [IsProper a] (b : T ⟶ Q) [IsProper b]
    (ha : LocallyProjective K a) (hb : LocallyProjective K b) (hab : a ≫ p = b ≫ q)
    (Ha : IsPullback u (𝟙 X) a j) (Hb : IsPullback u (𝟙 X) b k)
    (gT : T ⟶ Spec (.of K)) [LocallyOfFiniteType gT] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayIndependentNatIso w j p k q hp hq h E hE =
      (lerayDominatedNatIso j p a ha u Ha E hE).symm ≪≫
        eqToIso (by rw [hab]) ≪≫ lerayDominatedNatIso k q b hb u Hb E hE := by

  obtain ⟨H₁, H₂a, hι, hιa⟩ := dominated_closure_data j u a ha (by simpa using Ha.w) gT
  obtain ⟨-, H₂b, -, hιb⟩ := dominated_closure_data k u b hb (by simpa using Hb.w) gT
  have h' : j ≫ p = (𝟙 X ≫ k) ≫ q := by simpa only [Category.id_comp] using h

  obtain ⟨r, hrP, hrL, hr2, hra, hrb, hsq⟩ := dominating_model_factor_graph w j p k q hp hq h' u a b ha hab
    (by simpa using Ha.w) (by simpa using Hb.w)
  have hGr := WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j p k q hp hq h'
  have hrGa : LocallyProjective K (r ≫ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').a) := by
    rw [hra]; exact hιa
  have hrGb : LocallyProjective K (r ≫ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').b) := by
    rw [hrb]; exact hιb
  have HrGa : IsPullback u.toImage (𝟙 X) (r ≫ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').a) j := by
    rw [hra]; exact H₂a
  have HrGb : IsPullback u.toImage (𝟙 X) (r ≫ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').b) k := by
    rw [hrb]; exact H₂b

  have c₁ := lerayDominatedNatIso_cocycle j p a ha u Ha u.imageι hι u.toImage H₁ hιa H₂a E hE
  have c₂ := lerayDominatedNatIso_cocycle k q b hb u Hb u.imageι hι u.toImage H₁ hιb H₂b E hE
  have c₃ := lerayDominatedNatIso_cocycle j p _ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').leftProjective
    _ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').leftSquare r hrL u.toImage hsq hrGa HrGa E hE
  have c₄ := lerayDominatedNatIso_cocycle k q _ (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').rightProjective
    _ hGr r hrL u.toImage hsq hrGb HrGb E hE

  have kA := dom_congr_a j p (u.imageι ≫ a) _ hra.symm hιa hrGa u.toImage H₂a HrGa E hE
  have kB := dom_congr_a k q (u.imageι ≫ b) _ hrb.symm hιb hrGb u.toImage H₂b HrGb E hE
  have hc := dom_congr_p u u.imageι hι u.toImage H₁ (a ≫ p) (b ≫ q) hab E hE
  have hs := dom_congr_p (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').u r hrL u.toImage hsq _ _
    (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h').overBase E hE
  unfold lerayIndependentNatIso
  exact assemble _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c₁ c₂ c₃ c₄ kA kB hc hs

end WeilConjectures.Etale
end

end
