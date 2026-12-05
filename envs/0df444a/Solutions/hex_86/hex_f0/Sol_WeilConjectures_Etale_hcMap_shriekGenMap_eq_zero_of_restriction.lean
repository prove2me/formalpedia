-- Prove2me | solution 1 for WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:02:03.839844+00:00
-- url     : https://prove2.me/submissions/3fd6cba2-58f2-4452-8be9-76c02d24ede6

import Mathlib
import Theorems.hex_d4.hex_8a.Thm_WeilConjectures_Etale_CurveCd_clopen_induction
import Theorems.hex_06.hex_5d.Thm_WeilConjectures_Etale_hcMap_shriekGenMap_eq_zero_of_components
import Theorems.hex_d8.hex_40.Thm_WeilConjectures_Etale_hcMap_shriekGenMap_eq_zero_of_restriction_integral

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_restriction`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale.RSE3

lemma mem_range_homOfLE {X : Scheme.{0}} {U U' : X.Opens} (e : U ≤ U') (x : U'.toScheme) :
    x ∈ Set.range (X.homOfLE e) ↔ x.1 ∈ U := by
  constructor
  · rintro ⟨y, rfl⟩
    convert y.2 using 1
    exact Scheme.homOfLE_apply e y
  · intro hx
    exact ⟨⟨x.1, hx⟩, Subtype.ext (Scheme.homOfLE_apply e ⟨x.1, hx⟩)⟩

theorem exists_retraction {K : Type} [Field K] [IsAlgClosed K] {Z A B : Scheme.{0}}
    (c : Z ⟶ Spec (.of K)) [LocallyOfFiniteType c] (iA : A ⟶ Z) (iB : B ⟶ Z) [IsOpenImmersion iA]
    [IsOpenImmersion iB] (hc : IsCompl iA.opensRange iB.opensRange) [CompactSpace A] [Nonempty A] :
    ∃ r : Z ⟶ A, iA ≫ r = 𝟙 A := by
  obtain ⟨a, -, ha⟩ := (isClosed_univ (X := A)).exists_closed_singleton Set.univ_nonempty
  let pt := pointOfClosedPoint (iA ≫ c) a ha
  let e := (nonempty_isColimit_binaryCofanMk_of_isCompl iA iB hc).some
  let d := BinaryCofan.IsColimit.desc' e (𝟙 A) (iB ≫ c ≫ pt)
  exact ⟨d.1, d.2.1⟩

end WeilConjectures.Etale.RSE3

open WeilConjectures.Etale.RSE3 WeilConjectures.Etale.CurveCd in
open WeilConjectures WeilConjectures.Etale in

/-- Vanishing of compactly supported generator maps in degrees below two -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g] (i : Zc ⟶ Xb) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 (jCompl i ≫ g)] {V W : Scheme.{0}} [IsAffine V]
    (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (h : W ⟶ V)
    [AlgebraicGeometry.Etale h] (ν : ℕ)
    (hE : ∀ s, 1 ≤ s → s ≤ 2 → ∀ z : Hfin ℓ V ν s, pullbackFin ℓ h ν s z = 0) :
    ∀ q < 2, hcMap i (shriekGenMap ℓ j h ν) q = 0 := by
  classical
  let S : Set ℕ := {s | 1 ≤ s ∧ s ≤ 2}
  have hsm : Smooth (jCompl i ≫ g) := SmoothOfRelativeDimension.smooth 1 _
  have hlft : LocallyOfFiniteType (j ≫ jCompl i ≫ g) := inferInstance
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (j ≫ jCompl i ≫ g)
  have : IsNoetherian V := {}
  have hst : ∀ x : V, IsDomain (V.presheaf.stalk x) := by
    let e : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
    have : IsDomain Γ(Spec (.of K), ⊤) := MulEquiv.isDomain K e.toMulEquiv
    have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv e.symm
    exact fun x ↦ (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk
      (j ≫ jCompl i ≫ g) x).1
  have hcpt : ∀ O : V.Opens, CompactSpace O.toScheme := fun O ↦ by
    have : TopologicalSpace.NoetherianSpace O.toScheme := by
      change TopologicalSpace.NoetherianSpace (O : Set V)
      infer_instance
    infer_instance

  let P : V.Opens → Prop := fun O ↦ ∀ (j' : O.toScheme ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j'], j' = O.ι ≫ j →
    (∀ s ∈ S, ∀ z : Hfin ℓ O.toScheme ν s, pullbackFin ℓ (h ∣_ O) ν s z = 0) →
    ∀ q < 2, hcMap i (shriekGenMap ℓ j' (h ∣_ O) ν) q = 0

  have h0 : P ⊥ := by
    intro j' _ hj hE0 q _
    subst hj
    let Vk0 : Fin 0 → Scheme.{0} := fun k ↦ k.elim0
    let o0 : ∀ k, Vk0 k ⟶ (⊥ : V.Opens).toScheme := fun k ↦ k.elim0
    have : ∀ k, IsOpenImmersion (o0 k) := fun k ↦ k.elim0
    let Wk0 : Fin 0 → Scheme.{0} := fun k ↦ k.elim0
    let w0 : ∀ k, Wk0 k ⟶ (h ⁻¹ᵁ ⊥).toScheme := fun k ↦ k.elim0
    have : ∀ k, IsOpenImmersion (w0 k) := fun k ↦ k.elim0
    let hk0 : ∀ k, Wk0 k ⟶ Vk0 k := fun k ↦ k.elim0
    have : ∀ k, AlgebraicGeometry.Etale (hk0 k) := fun k ↦ k.elim0
    exact WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_components ℓ i
      ((⊥ : V.Opens).ι ≫ j) (h ∣_ ⊥) ν q Vk0 o0
      (fun k ↦ k.elim0) (fun k ↦ k.elim0) Wk0 w0
      (by
        rw [Set.iUnion_of_empty]
        exact (Set.univ_eq_empty_iff.2 ⟨fun x ↦ x.2⟩).symm)
      (fun k ↦ k.elim0) hk0 (fun k ↦ k.elim0) S hE0 (fun k ↦ k.elim0)

  have hc : ∀ O : V.Opens, IsClopen (O : Set V) → _root_.IsConnected (O : Set V) → P O := by
    intro O hO hconn j' _ hj hEO q hq
    subst hj
    have : IsIntegral O.toScheme := isIntegral_of_isConnected hst O hconn
    have : IsClosedImmersion O.ι := IsClosedImmersion.of_isPreimmersion O.ι (by
      rw [Scheme.Opens.range_ι]
      exact hO.isClosed)
    have : IsAffine O.toScheme := isAffine_of_isAffineHom O.ι
    exact WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_restriction_integral ℓ hℓ g i
      (O.ι ≫ j) (h ∣_ O) ν (fun s h1 h2 z ↦ hEO s ⟨h1, h2⟩ z) q hq

  have hs : ∀ A B : V.Opens, IsClopen (A : Set V) → IsClopen (B : Set V) → Disjoint A B →
      P A → P B → P (A ⊔ B) := by
    intro A B _ _ hAB PA PB
    rcases (A : Set V).eq_empty_or_nonempty with hA | hA
    · have : A = ⊥ := TopologicalSpace.Opens.ext (hA.trans TopologicalSpace.Opens.coe_bot.symm)
      rw [this, bot_sup_eq]
      exact PB
    rcases (B : Set V).eq_empty_or_nonempty with hB | hB
    · have : B = ⊥ := TopologicalSpace.Opens.ext (hB.trans TopologicalSpace.Opens.coe_bot.symm)
      rw [this, sup_bot_eq]
      exact PA
    intro j' _ hj hEZ q hq
    subst hj
    have : Nonempty A.toScheme := ⟨⟨hA.some, hA.some_mem⟩⟩
    have : Nonempty B.toScheme := ⟨⟨hB.some, hB.some_mem⟩⟩
    let iA := V.homOfLE (le_sup_left : A ≤ A ⊔ B)
    let iB := V.homOfLE (le_sup_right : B ≤ A ⊔ B)
    have hcAB : IsCompl iA.opensRange iB.opensRange := by
      constructor
      · rw [disjoint_iff]
        refine TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
        have ha := (mem_range_homOfLE _ x).1 hx.1
        have hb := (mem_range_homOfLE _ x).1 hx.2
        have : x.1 ∈ A ⊓ B := ⟨ha, hb⟩
        rw [hAB.eq_bot] at this
        exact this
      · rw [codisjoint_iff]
        refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x ↦ ?_)
        rcases TopologicalSpace.Opens.mem_sup.1 x.2 with ha | hb
        · exact Or.inl ((mem_range_homOfLE _ x).2 ha)
        · exact Or.inr ((mem_range_homOfLE _ x).2 hb)
    let cZ : (A ⊔ B).toScheme ⟶ Spec (.of K) := (A ⊔ B).ι ≫ j ≫ jCompl i ≫ g
    obtain ⟨rA, hrA⟩ := exists_retraction cZ iA iB hcAB
    obtain ⟨rB, hrB⟩ := exists_retraction cZ iB iA hcAB.symm
    let U : Fin 2 → V.Opens := ![A, B]
    have hU : ∀ k, U k ≤ A ⊔ B := by
      intro k
      fin_cases k
      exacts [le_sup_left, le_sup_right]
    have PU : ∀ k, P (U k) := by
      intro k
      fin_cases k
      exacts [PA, PB]
    let r : ∀ k, (A ⊔ B).toScheme ⟶ (U k).toScheme :=
      Fin.cases (motive := fun k ↦ (A ⊔ B).toScheme ⟶ (U k).toScheme) rA
        (Fin.cases (motive := fun k ↦ (A ⊔ B).toScheme ⟶ (U k.succ).toScheme) rB
          (fun k ↦ k.elim0))
    have hr : ∀ k, V.homOfLE (hU k) ≫ r k = 𝟙 _ := by
      intro k
      fin_cases k
      exacts [hrA, hrB]
    have hw : ∀ k, h ⁻¹ᵁ U k ≤ h ⁻¹ᵁ (A ⊔ B) := fun k ↦ Scheme.Hom.preimage_mono h (hU k)
    have hsq : ∀ k, W.homOfLE (hw k) ≫ h ∣_ (A ⊔ B) = h ∣_ (U k) ≫ V.homOfLE (hU k) := by
      intro k
      rw [← cancel_mono (A ⊔ B).ι]
      simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc]
    have hcov : ⋃ k, Set.range (W.homOfLE (hw k)) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      rcases TopologicalSpace.Opens.mem_sup.1 x.2 with ha | hb
      · exact Set.mem_iUnion.2 ⟨0, (mem_range_homOfLE _ x).2 ha⟩
      · exact Set.mem_iUnion.2 ⟨1, (mem_range_homOfLE _ x).2 hb⟩
    have hdisj : ∀ k l, k ≠ l →
        Disjoint (Set.range (W.homOfLE (hw k))) (Set.range (W.homOfLE (hw l))) := by
      have key : ∀ x : (h ⁻¹ᵁ (A ⊔ B)).toScheme, x.1 ∈ h ⁻¹ᵁ A → x.1 ∈ h ⁻¹ᵁ B → False := by
        intro x ha hb
        have : h x.1 ∈ A ⊓ B := ⟨ha, hb⟩
        rw [hAB.eq_bot] at this
        exact this
      intro k l hkl
      refine Set.disjoint_left.2 fun x hx hy ↦ ?_
      have hx' := (mem_range_homOfLE _ x).1 hx
      have hy' := (mem_range_homOfLE _ x).1 hy
      fin_cases k <;> fin_cases l
      · exact hkl rfl
      · exact key x hx' hy'
      · exact key x hy' hx'
      · exact hkl rfl
    exact WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_components ℓ i
      ((A ⊔ B).ι ≫ j) (h ∣_ (A ⊔ B)) ν q (fun k ↦ (U k).toScheme) (fun k ↦ V.homOfLE (hU k))
      r hr (fun k ↦ (h ⁻¹ᵁ U k).toScheme) (fun k ↦ W.homOfLE (hw k)) hcov hdisj
      (fun k ↦ h ∣_ (U k)) hsq S hEZ
      (fun k hEk ↦ PU k (V.homOfLE (hU k) ≫ (A ⊔ B).ι ≫ j)
        (by rw [Scheme.homOfLE_ι_assoc]) hEk q hq)

  have hT := clopen_induction P h0 hc hs ⊤ (by
    rw [TopologicalSpace.Opens.coe_top]
    exact isClopen_univ)
  intro q hq
  exact WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_components ℓ i j h ν q (n := 1)
    (fun _ ↦ (⊤ : V.Opens).toScheme) (fun _ ↦ (⊤ : V.Opens).ι) (fun _ ↦ V.topIso.inv)
    (fun _ ↦ V.ι_toIso_inv) (fun _ ↦ (h ⁻¹ᵁ ⊤).toScheme) (fun _ ↦ (h ⁻¹ᵁ ⊤).ι)
    (by
      refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨0, ?_⟩
      rw [Scheme.Opens.range_ι]
      simp)
    (fun k l hkl ↦ absurd (Subsingleton.elim k l) hkl) (fun _ ↦ h ∣_ ⊤)
    (fun _ ↦ (morphismRestrict_ι h ⊤).symm) S (fun s hs z ↦ hE s hs.1 hs.2 z)
    (fun _ hE' ↦ hT ((⊤ : V.Opens).ι ≫ j) rfl hE' q hq)
end

end
