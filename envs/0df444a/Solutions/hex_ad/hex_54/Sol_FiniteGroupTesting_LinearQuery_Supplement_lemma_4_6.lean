-- Prove2me | solution 1 for FiniteGroupTesting.LinearQuery.Supplement.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:24:40.709988+00:00
-- url     : https://prove2.me/submissions/ef1b963b-3319-48cb-94c7-28b71cc2c352

import Definitions.hex_c7.hex_6d.Def_FiniteGroupTesting_LinearQuery_Supplement_PartialMaps

set_option autoImplicit false

open FiniteGroupTesting FiniteGroupTesting.LinearQuery FiniteGroupTesting.LinearQuery.Supplement

theorem solution {G H : Type} [Fintype G] [Fintype H] [Nonempty G]
    [Group H] (hcard : Fintype.card G = Fintype.card H) (op : G → G → G)
    (ψ : PartialMap G H) (δ : ℝ) (hδ : defect ψ ≤ δ) :
    ∃ law : G → G → G, IsGroupLaw law ∧ operationDistance op law ≤ eta op ψ + 3 * δ := by
  classical
  let rep : H → G := fun h =>
    if hh : ∃ x, ψ x = some h then hh.choose else Classical.arbitrary G
  have hrep : ∀ h ∈ imageSet ψ, ψ (rep h) = some h := by
    intro h hh
    simp only [imageSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [rep, dif_pos hh]
    exact hh.choose_spec
  let D : Finset G := (imageSet ψ).image rep
  let f : G → H := fun x => (ψ x).getD 1
  have hfD : ∀ x ∈ D, ψ x = some (f x) := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    simp [f, hrep h hh]
  have hinj : Set.InjOn f (D : Set G) := by
    intro x hx y hy hxy
    obtain ⟨h1, hh1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h2, hh2, rfl⟩ := Finset.mem_image.mp hy
    have e1 : f (rep h1) = h1 := by simp [f, hrep h1 hh1]
    have e2 : f (rep h2) = h2 := by simp [f, hrep h2 hh2]
    have : h1 = h2 := by rw [← e1, ← e2]; exact hxy
    rw [this]
  have hDcard : D.card = (imageSet ψ).card := by
    apply Finset.card_image_of_injOn
    intro h1 hh1 h2 hh2 he
    have := (hrep h1 hh1).symm.trans ((congrArg ψ he).trans (hrep h2 hh2))
    exact Option.some_injective _ this
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset H))
    (by simp [hcard]) (s := D) (f := f) (by simp) hinj
  let π : G ≃ H := g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))
  have hπ : ∀ x ∈ D, π x = f x := fun x hx => hg x hx
  refine ⟨transport π, ?_, ?_⟩
  · refine ⟨π.symm 1, ?_, ?_, ?_, ?_⟩
    · intro x y z; simp [transport, mul_assoc]
    · intro x; simp [transport]
    · intro x; simp [transport]
    · intro x; exact ⟨π.symm (π x)⁻¹, by simp [transport], by simp [transport]⟩
  · -- counting
    set N := Fintype.card G with hN
    have hNpos : 0 < N := Fintype.card_pos
    have hDle : D.card ≤ N := Finset.card_le_univ D
    let B := (Finset.univ : Finset (G × G)).filter
      (fun xy => op xy.1 xy.2 ≠ transport π xy.1 xy.2)
    let NPG := (Finset.univ : Finset (G × G)).filter
      (fun xy => ¬productGood op ψ xy.1 xy.2)
    let E := (Finset.univ : Finset (G × G)).filter
      (fun xy => productGood op ψ xy.1 xy.2 ∧ xy.2 ∈ D ∧ op xy.1 xy.2 ∉ D)
    have hsub : B ⊆ NPG ∪ (Dᶜ ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ Dᶜ) ∪ E := by
      intro xy hxy
      obtain ⟨x, y⟩ := xy
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      simp only [NPG, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_compl, and_true, true_and]
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨⟨hpg, hxD⟩, hyD⟩, hE⟩ := hcon
      have hzD : op x y ∈ D := hE hpg hyD
      obtain ⟨a, b, ha, hb, hab⟩ := hpg
      apply hxy
      have hfx : f x = a := by
        have := hfD x hxD; rw [ha] at this; exact (Option.some_injective _ this).symm
      have hfy : f y = b := by
        have := hfD y hyD; rw [hb] at this; exact (Option.some_injective _ this).symm
      have hfz : f (op x y) = a * b := by
        have := hfD _ hzD; rw [hab] at this; exact (Option.some_injective _ this).symm
      simp only [transport]
      rw [hπ x hxD, hπ y hyD, hfx, hfy, ← hfz, ← hπ _ hzD, Equiv.symm_apply_apply]
    have hE : E.card ≤ (Finset.univ ×ˢ Dᶜ : Finset (G × G)).card := by
      apply Finset.card_le_card_of_injOn (fun xy => (xy.1, op xy.1 xy.2))
      · intro xy hxy
        simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hxy
        simp [hxy.2.2]
      · intro p hp q hq hpq
        obtain ⟨x1, y1⟩ := p
        obtain ⟨x2, y2⟩ := q
        simp only [E, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
        simp only [Prod.mk.injEq] at hpq
        obtain ⟨rfl, hop⟩ := hpq
        obtain ⟨⟨a1, b1, ha1, hb1, hab1⟩, hy1, -⟩ := hp
        obtain ⟨⟨a2, b2, ha2, hb2, hab2⟩, hy2, -⟩ := hq
        have ha : a1 = a2 := Option.some_injective _ (ha1.symm.trans ha2)
        have hab : a1 * b1 = a2 * b2 := by
          rw [hop] at hab1; exact Option.some_injective _ (hab1.symm.trans hab2)
        rw [ha] at hab
        have hb : b1 = b2 := mul_left_cancel hab
        have hf1 : f y1 = b1 := by
          have := hfD y1 hy1; rw [hb1] at this; exact (Option.some_injective _ this).symm
        have hf2 : f y2 = b2 := by
          have := hfD y2 hy2; rw [hb2] at this; exact (Option.some_injective _ this).symm
        have : y1 = y2 := hinj hy1 hy2 (by rw [hf1, hf2, hb])
        rw [this]
    have hcardB : (B.card : ℝ) ≤ NPG.card + 3 * ((N - D.card : ℕ) : ℝ) * N := by
      have h1 := Finset.card_le_card hsub
      have h2 : (NPG ∪ (Dᶜ ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ Dᶜ) ∪ E).card ≤
          NPG.card + (Dᶜ ×ˢ (Finset.univ : Finset G)).card +
            ((Finset.univ : Finset G) ×ˢ Dᶜ).card + E.card := by
        calc _ ≤ (NPG ∪ (Dᶜ ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ Dᶜ)).card + E.card :=
              Finset.card_union_le _ _
          _ ≤ (NPG ∪ (Dᶜ ×ˢ Finset.univ)).card + ((Finset.univ : Finset G) ×ˢ Dᶜ).card
                + E.card := by gcongr; exact Finset.card_union_le _ _
          _ ≤ _ := by gcongr; exact Finset.card_union_le _ _
      have hc1 : (Dᶜ ×ˢ Finset.univ : Finset (G × G)).card = (N - D.card) * N := by
        rw [Finset.card_product, Finset.card_compl, Finset.card_univ]
      have hc2 : (Finset.univ ×ˢ Dᶜ : Finset (G × G)).card = N * (N - D.card) := by
        rw [Finset.card_product, Finset.card_compl, Finset.card_univ]
      have hfin : B.card ≤ NPG.card + 3 * ((N - D.card) * N) := by
        have := h1.trans h2
        rw [hc1, hc2] at this
        rw [hc2] at hE
        nlinarith [this, hE]
      have : ((B.card : ℕ) : ℝ) ≤ ((NPG.card + 3 * ((N - D.card) * N) : ℕ) : ℝ) := by
        exact_mod_cast hfin
      push_cast at this
      linarith
    have hdef : defect ψ = ((N - D.card : ℕ) : ℝ) / N := by
      simp only [defect]
      rw [Nat.cast_sub hDle, ← hDcard, ← hN]
      field_simp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hop : operationDistance op (transport π) = (B.card : ℝ) / (N * N) := by
      simp only [operationDistance, uniformProbability, B, Fintype.card_prod, ← hN]
      push_cast; congr
    have het : eta op ψ = (NPG.card : ℝ) / (N * N) := by
      simp only [eta, uniformProbability, NPG, Fintype.card_prod, ← hN]
      push_cast; congr
    rw [hop, het]
    have hδ' : ((N - D.card : ℕ) : ℝ) / N ≤ δ := hdef ▸ hδ
    have key : (B.card : ℝ) / (N * N) ≤ NPG.card / (N * N) + 3 * (((N - D.card : ℕ) : ℝ) / N) := by
      rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
      · have : 3 * (((N - D.card : ℕ) : ℝ) / N) * (N * N) = 3 * ((N - D.card : ℕ) : ℝ) * N := by
          field_simp
        nlinarith [hcardB, this]
    linarith
