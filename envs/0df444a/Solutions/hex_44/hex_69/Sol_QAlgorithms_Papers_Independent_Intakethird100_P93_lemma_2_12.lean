-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:16:08.375628+00:00
-- url     : https://prove2.me/submissions/fce447b2-8c62-44a2-bae1-166094e6d37f

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

universe u

namespace QAlgorithms.Papers.Independent.Intakethird100.P93

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

/-- Adapted lane-58 lemma_2_11 proof (generic K,L,S). -/
theorem lemma_2_11_aux {X : Type u} [TopologicalSpace X] (B : Bispace C X)
    (K : Subgroup G) (L : Subgroup H) (S : Set X)
    (hred : IsReduction C B K L S) :
    ∃ e : ExtensionSpace B.right K S ≃ₜ X,
      (∀ x g, e (extensionClass B.right K S x g) = B.right.act x.val g) ∧
      (∀ x g k, e (extensionClass B.right K S x (g * k)) =
        B.right.act (e (extensionClass B.right K S x g)) k) ∧
      (∀ x g, B.psi (e (extensionClass B.right K S x g)) =
        B.psi x.val * C.t g) := by
  obtain ⟨x0, hS⟩ := hred.1
  have hx0S : x0 ∈ S := by rw [hS]; exact ⟨1, by simp [B.right.act_one]⟩
  set F : S × G → X := fun z => B.right.act z.1.val z.2 with hF
  have hFrespect : ∀ a b : S × G,
      (∃ k : K, b.1.val = B.right.act a.1.val k.val ∧ b.2 = k.val⁻¹ * a.2) →
      F a = F b := by
    rintro ⟨⟨xa, hxa⟩, ga⟩ ⟨⟨xb, hxb⟩, gb⟩ ⟨k, hk1, hk2⟩
    simp only [hF]
    dsimp only at hk1 hk2
    simp [hk1, hk2, B.right.act_mul]
  obtain ⟨eAct, heAct⟩ := B.torsor.2 x0
  set Ginv : X → ExtensionSpace B.right K S :=
    fun y => extensionClass B.right K S ⟨x0, hx0S⟩ (eAct.symm y) with hGinv
  have hGcont : Continuous Ginv := by
    apply Continuous.comp (continuous_quot_mk (r := fun a b : S × G => ∃ k : K,
      b.1.val = B.right.act a.1.val k.val ∧ b.2 = k.val⁻¹ * a.2))
    exact continuous_const.prodMk eAct.symm.continuous
  set Fq : ExtensionSpace B.right K S → X := Quot.lift F hFrespect with hFq
  have hFq_class : ∀ x g, Fq (extensionClass B.right K S x g) = B.right.act x.val g := fun x g => rfl
  have hFcont : Continuous Fq := by
    have hcontF : Continuous F := by
      exact B.right.continuous_act.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact continuous_quot_lift hFrespect hcontF
  refine ⟨{ toFun := Fq, invFun := Ginv,
            left_inv := ?_, right_inv := ?_, continuous_toFun := hFcont, continuous_invFun := hGcont },
          ?_, ?_, ?_⟩
  · intro q
    induction q using Quot.inductionOn with
    | _ a =>
      obtain ⟨⟨xa, hxa⟩, ga⟩ := a
      show Ginv (Fq (extensionClass B.right K S ⟨xa, hxa⟩ ga)) =
        extensionClass B.right K S ⟨xa, hxa⟩ ga
      rw [hFq_class]
      set u : G := eAct.symm xa with hu
      have hxa_eq : xa = B.right.act x0 u := by
        rw [← heAct]; exact (Homeomorph.apply_symm_apply eAct xa).symm
      have hsymm : eAct.symm (B.right.act xa ga) = u * ga := by
        have harg : B.right.act xa ga = B.right.act x0 (u * ga) := by
          conv_lhs => rw [hxa_eq]
          rw [B.right.act_mul]
        have := congrArg eAct.symm harg
        rw [← heAct] at this
        simpa using this
      rw [hGinv]
      obtain ⟨k0, hk0⟩ : ∃ k : K, B.right.act x0 k.val = xa := by
        have : xa ∈ S := hxa
        rw [hS] at this
        exact this
      have hu_eq : u = k0.val := by
        have h1 : eAct u = xa := by rw [heAct, ← hxa_eq]
        have h2 : eAct k0.val = xa := by rw [heAct]; exact hk0
        exact eAct.injective (h1.trans h2.symm)
      apply Quot.sound
      refine ⟨k0, ?_, ?_⟩
      · exact hk0.symm
      · dsimp only
        rw [hsymm, hu_eq]; group
  · intro y
    show Fq (extensionClass B.right K S ⟨x0, hx0S⟩ (eAct.symm y)) = y
    rw [hFq_class, ← heAct]
    exact Homeomorph.apply_symm_apply eAct y
  · intro x g; exact hFq_class x g
  · intro x g k
    show Fq (extensionClass B.right K S x (g * k)) =
      B.right.act (Fq (extensionClass B.right K S x g)) k
    rw [hFq_class, hFq_class, B.right.act_mul]
  · intro x g
    show B.psi (Fq (extensionClass B.right K S x g)) = B.psi x.val * C.t g
    rw [hFq_class, B.equivariant]

theorem lemma_2_12_aux {X : Type u} [TopologicalSpace X] (B : Bispace C X)
    (htype : bispaceType C B = unitType C) :
    ∃ e : ExtensionSpace B.right C.t.ker (unitLevel C B) ≃ₜ X,
      (∀ x g, e (extensionClass B.right C.t.ker (unitLevel C B) x g) =
        B.right.act x.val g) ∧
      (∀ x g k, e (extensionClass B.right C.t.ker (unitLevel C B) x (g * k)) =
        B.right.act (e (extensionClass B.right C.t.ker (unitLevel C B) x g)) k) ∧
      (∀ x g, B.psi (e (extensionClass B.right C.t.ker (unitLevel C B) x g)) =
        C.t g) := by
  -- extract a point whose psi lies in range t from htype
  set y0 : X := Classical.choice B.torsor.1 with hy0
  have htype' : typeProjection C (B.psi y0) = typeProjection C 1 := htype
  -- QuotientGroup.mk equality gives psi y0 ∈ range (up to inverse)
  have hmem : (B.psi y0)⁻¹ * 1 ∈ C.t.range := (QuotientGroup.eq).mp htype'
  obtain ⟨u, hu⟩ : ∃ u : G, C.t u = B.psi y0 := by
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g⁻¹, by rw [map_inv, hg]; group⟩
  set x0 : X := B.right.act y0 u⁻¹ with hx0def
  have hpsi_x0 : B.psi x0 = 1 := by
    rw [hx0def, B.equivariant, ← hu]
    simp [map_inv]
  -- unitLevel is the ker-orbit of x0, and psi = 1 ∈ ⊥ there
  have hred : IsReduction C B C.t.ker (⊥ : Subgroup H) (unitLevel C B) := by
    refine ⟨⟨x0, ?_⟩, ?_⟩
    · ext y
      constructor
      · intro hy
        -- hy : y ∈ unitLevel, i.e. psi y = 1
        have hypsi : B.psi y = 1 := hy
        obtain ⟨eAct, heAct⟩ := B.torsor.2 x0
        set g : G := eAct.symm y with hgdef
        have hact : B.right.act x0 g = y := by
          rw [← heAct, hgdef]
          exact Homeomorph.apply_symm_apply eAct y
        have ht : C.t g = 1 := by
          have h := B.equivariant x0 g
          rw [hpsi_x0, hact, hypsi, one_mul] at h
          exact h.symm
        exact ⟨⟨g, ht⟩, hact⟩
      · rintro ⟨k, hk⟩
        rw [← hk]
        show B.psi (B.right.act x0 k.val) = 1
        rw [B.equivariant, hpsi_x0, one_mul]
        exact k.property
    · intro x hx
      have : B.psi x = 1 := hx
      rw [this]
      exact Subgroup.one_mem _
  obtain ⟨e, he1, he2, he3⟩ := lemma_2_11_aux C B C.t.ker ⊥ (unitLevel C B) hred
  refine ⟨e, he1, he2, ?_⟩
  intro x g
  rw [he3]
  have hxpsi : B.psi x.val = 1 := x.property
  rw [hxpsi, one_mul]

end QAlgorithms.Papers.Independent.Intakethird100.P93

theorem solution {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C : QAlgorithms.Papers.Independent.Intakethird100.P93.CrossedModule G H) {X : Type u} [TopologicalSpace X] (B : QAlgorithms.Papers.Independent.Intakethird100.P93.Bispace C X)
    (htype : QAlgorithms.Papers.Independent.Intakethird100.P93.bispaceType C B = QAlgorithms.Papers.Independent.Intakethird100.P93.unitType C) :
    ∃ e : QAlgorithms.Papers.Independent.Intakethird100.P93.ExtensionSpace B.right C.t.ker (QAlgorithms.Papers.Independent.Intakethird100.P93.unitLevel C B) ≃ₜ X,
      (∀ x g, e (QAlgorithms.Papers.Independent.Intakethird100.P93.extensionClass B.right C.t.ker (QAlgorithms.Papers.Independent.Intakethird100.P93.unitLevel C B) x g) =
        B.right.act x.val g) ∧
      (∀ x g k, e (QAlgorithms.Papers.Independent.Intakethird100.P93.extensionClass B.right C.t.ker (QAlgorithms.Papers.Independent.Intakethird100.P93.unitLevel C B) x (g * k)) =
        B.right.act (e (QAlgorithms.Papers.Independent.Intakethird100.P93.extensionClass B.right C.t.ker (QAlgorithms.Papers.Independent.Intakethird100.P93.unitLevel C B) x g)) k) ∧
      (∀ x g, B.psi (e (QAlgorithms.Papers.Independent.Intakethird100.P93.extensionClass B.right C.t.ker (QAlgorithms.Papers.Independent.Intakethird100.P93.unitLevel C B) x g)) =
        C.t g) :=
  QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_12_aux C B htype
