-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:57:27.11402+00:00
-- url     : https://prove2.me/submissions/b38e924c-178d-42eb-ab70-0d2ebe6a5267

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93


universe u

namespace QAlgorithms.Papers.Independent.Intakethird100.P93

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

theorem lemma_2_3 {X : Type u} [TopologicalSpace X] (B : Bispace C X) :
    IsInducedGBispace C B := by
  -- key: (alpha h)⁻¹ as a function is alpha h⁻¹
  have hsymm : ∀ (h : H) (g : G), ((C.alpha h).symm) g = C.alpha h⁻¹ g := by
    intro h g
    have hinv : (C.alpha h) * (C.alpha h⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    have h2 : (C.alpha h) (C.alpha h⁻¹ g) = g := by
      have := congrFun (congrArg DFunLike.coe hinv) g
      simpa [MulAut.mul_apply] using this
    have hinj := (C.alpha h).injective
    apply hinj
    rw [MulEquiv.apply_symm_apply]
    exact h2.symm
  -- commutation identity, proved directly
  have hcomm : ∀ (g : G) (x : X) (k : G),
      inducedLeft C B g (B.right.act x k) = B.right.act (inducedLeft C B g x) k := by
    intro g x k
    have hpsi : B.psi (B.right.act x k) = B.psi x * C.t k := B.equivariant x k
    -- the element w with alpha(psi x * t k) w = g
    set a := C.alpha (B.psi x) with ha
    set u := a.symm g with hu
    have hau : a u = g := MulEquiv.apply_symm_apply a g
    have hb : C.alpha (B.psi x * C.t k) (k⁻¹ * u * k) = g := by
      have hpeif : C.alpha (C.t k) (k⁻¹ * u * k) = u := by
        rw [C.peiffer k (k⁻¹ * u * k)]; group
      have hmul : C.alpha (B.psi x * C.t k) = C.alpha (B.psi x) * C.alpha (C.t k) :=
        map_mul (C.alpha) _ _
      rw [hmul]
      show (C.alpha (B.psi x) * C.alpha (C.t k)) (k⁻¹ * u * k) = g
      rw [MulAut.mul_apply, hpeif]
      exact hau
    have hw : (C.alpha (B.psi (B.right.act x k))).symm g = k⁻¹ * u * k := by
      rw [hpsi, ← hb, MulEquiv.symm_apply_apply]
    unfold inducedLeft
    rw [hw]
    rw [B.right.act_mul, B.right.act_mul]
    rw [hu, ha]
    group
  refine ⟨B.torsor, ?_, ?_, ?_, ?_, hcomm, ?_⟩
  · -- continuity of inducedLeft
    have hcont_alpha : Continuous (fun z : G × X => C.alpha ((B.psi z.2)⁻¹) z.1) := by
      have h1 : Continuous (fun z : G × X => ((B.psi z.2)⁻¹, z.1)) := by
        exact (continuous_inv.comp (B.psi.continuous.comp continuous_snd)).prodMk continuous_fst
      exact C.continuous_alpha.comp h1
    have hfun : (fun z : G × X => inducedLeft C B z.1 z.2)
        = (fun z : G × X => B.right.act z.2 (C.alpha ((B.psi z.2)⁻¹) z.1)) := by
      funext ⟨g, x⟩
      unfold inducedLeft
      rw [hsymm]
    rw [hfun]
    exact B.right.continuous_act.comp (continuous_snd.prodMk hcont_alpha)
  · -- inducedLeft 1 x = x
    intro x
    unfold inducedLeft
    simp [B.right.act_one]
  · -- mul
    intro g k x
    have h1 : inducedLeft C B g (inducedLeft C B k x)
        = B.right.act (inducedLeft C B g x) ((C.alpha (B.psi x)).symm k) := hcomm g x _
    rw [h1]
    unfold inducedLeft
    rw [map_mul, B.right.act_mul]
  · -- torsor for inducedLeft
    intro x
    obtain ⟨e, he⟩ := B.torsor.2 x
    have hcont_a : Continuous (⇑(C.alpha (B.psi x))) := by
      have := C.continuous_alpha.comp ((continuous_const (y := B.psi x)).prodMk continuous_id)
      exact this
    have hcont_symm : Continuous (⇑((C.alpha (B.psi x)).symm)) := by
      have hfun : ⇑((C.alpha (B.psi x)).symm) = ⇑(C.alpha ((B.psi x)⁻¹)) := funext (hsymm (B.psi x))
      rw [hfun]
      have := C.continuous_alpha.comp ((continuous_const (y := (B.psi x)⁻¹)).prodMk continuous_id)
      exact this
    let eG : G ≃ₜ G :=
      { toEquiv := (C.alpha (B.psi x)).symm.toEquiv
        continuous_toFun := hcont_symm
        continuous_invFun := by
          have hfun2 : ((C.alpha (B.psi x)).symm.toEquiv.symm : G → G) = ⇑(C.alpha (B.psi x)) := by
            funext g
            simp
          convert hcont_a using 2
          funext g
          simp }
    refine ⟨eG.trans e, ?_⟩
    intro g
    show e (eG g) = inducedLeft C B g x
    have h1 : eG g = (C.alpha (B.psi x)).symm g := rfl
    rw [h1, he]
    rfl
  · -- clause 7
    intro x g
    unfold inducedLeft
    rw [MulEquiv.symm_apply_apply]

theorem solution {X : Type u} [TopologicalSpace X] (B : Bispace C X) :
    IsInducedGBispace C B :=
  lemma_2_3 C B

end QAlgorithms.Papers.Independent.Intakethird100.P93

open QAlgorithms.Papers.Independent.Intakethird100.P93 in
theorem solution {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C : CrossedModule G H) {X : Type u} [TopologicalSpace X] (B : Bispace C X) :
    IsInducedGBispace C B :=
  QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_3 C B
