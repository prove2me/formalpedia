-- Prove2me | solution 1 for TolProdTest.fact_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:26:30.757836+00:00
-- url     : https://prove2.me/submissions/b809ca51-8a1c-485e-8335-a86c08ba2b56

import Mathlib
import Definitions.hex_d4.hex_07.Def_TolProdTest_fC
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open TolProdTest

namespace Fact31Aux

/-- The quadratic form `u ↦ Re ⟨u|ρ|u⟩`. -/
noncomputable def qf {X : Type} [Fintype X] (ρ : Matrix X X ℂ) (u : X → ℂ) : ℝ :=
  (star u ⬝ᵥ (ρ *ᵥ u)).re

lemma unit_norm_le_one {Y : Type} [Fintype Y] (v : Y → ℂ) (hv : IsUnitVec v) (y : Y) :
    ‖v y‖ ≤ 1 := by
  have h : ‖v y‖ ^ 2 ≤ ∑ z, ‖v z‖ ^ 2 :=
    Finset.single_le_sum (f := fun z => ‖v z‖ ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ y)
  rw [hv] at h
  nlinarith [norm_nonneg (v y)]

lemma qf_le {X : Type} [Fintype X] (ρ : Matrix X X ℂ) (u : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    qf ρ u ≤ ∑ x, ∑ y, ‖ρ x y‖ := by
  unfold qf
  refine (Complex.re_le_norm _).trans ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [norm_mul, norm_star]
  calc ‖u x‖ * ‖∑ y, ρ x y * u y‖ ≤ 1 * ∑ y, ‖ρ x y‖ := by
        apply mul_le_mul (hu x) _ (norm_nonneg _) zero_le_one
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => ?_))
        rw [norm_mul]
        calc ‖ρ x y‖ * ‖u y‖ ≤ ‖ρ x y‖ * 1 := mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _)
          _ = ‖ρ x y‖ := mul_one _
    _ = ∑ y, ‖ρ x y‖ := one_mul _

lemma qf_nonneg {X : Type} [Fintype X] (ρ : Matrix X X ℂ) (hρ : ρ.PosSemidef) (u : X → ℂ) :
    0 ≤ qf ρ u := by
  unfold qf
  have := hρ.dotProduct_mulVec_nonneg u
  have h2 := (Complex.le_def.mp this).1
  simpa using h2

lemma qf_smul {X : Type} [Fintype X] (ρ : Matrix X X ℂ) (z : ℂ) (u : X → ℂ) :
    qf ρ (z • u) = ‖z‖ ^ 2 * qf ρ u := by
  unfold qf
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul]
  rw [smul_eq_mul]
  have : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [this, Complex.re_ofReal_mul]

lemma blockProd_norm_le_one {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    [DecidableEq ι] {d : ℕ} (C : S → ι)
    (v : ∀ c : ι, ({i // C i = c} → Fin d) → ℂ) (hv : ∀ c, IsUnitVec (v c))
    (x : S → Fin d) : ‖blockProd C v x‖ ≤ 1 := by
  unfold blockProd
  rw [norm_prod]
  exact Finset.prod_le_one (fun c _ => norm_nonneg _) (fun c _ => unit_norm_le_one _ (hv c) _)

/-- A unit vector in the space of a block. -/
lemma exists_unit (Y : Type) [Fintype Y] [Nonempty Y] [DecidableEq Y] :
    ∃ v : Y → ℂ, IsUnitVec v := by
  obtain ⟨y0⟩ := ‹Nonempty Y›
  refine ⟨fun y => if y = y0 then 1 else 0, ?_⟩
  unfold IsUnitVec
  rw [Finset.sum_eq_single y0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ y0) h

variable {n d : ℕ}

lemma fC_set_bdd {ι : Type} [Fintype ι] [DecidableEq ι] (C : Fin n → ι)
    (ρ : Matrix (Config n d) (Config n d) ℂ) :
    BddAbove {r : ℝ | ∃ v : ∀ c : ι, ({i // C i = c} → Fin d) → ℂ, (∀ c, IsUnitVec (v c)) ∧
      r = (star (blockProd C v) ⬝ᵥ (ρ *ᵥ blockProd C v)).re} := by
  refine ⟨∑ x, ∑ y, ‖ρ x y‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  exact qf_le ρ _ (blockProd_norm_le_one C v hv)

lemma fC_set_nonempty {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 0 < d) (C : Fin n → ι)
    (ρ : Matrix (Config n d) (Config n d) ℂ) :
    {r : ℝ | ∃ v : ∀ c : ι, ({i // C i = c} → Fin d) → ℂ, (∀ c, IsUnitVec (v c)) ∧
      r = (star (blockProd C v) ⬝ᵥ (ρ *ᵥ blockProd C v)).re}.Nonempty := by
  haveI : ∀ c : ι, Nonempty ({i // C i = c} → Fin d) := fun c => ⟨fun _ => ⟨0, hd⟩⟩
  choose v hv using fun c : ι => exists_unit ({i // C i = c} → Fin d)
  exact ⟨_, v, hv, rfl⟩

lemma fC_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 0 < d) (C : Fin n → ι)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : ρ.PosSemidef) : 0 ≤ fC C ρ := by
  obtain ⟨r, v, hv, rfl⟩ := fC_set_nonempty hd C ρ
  unfold fC
  exact le_csSup_of_le (fC_set_bdd C ρ) ⟨v, hv, rfl⟩ (qf_nonneg ρ hρ _)

/-- Product states are block-product states: `F_prod ≤ F_C`. -/
lemma fprod_le_fC {ι : Type} [Fintype ι] [DecidableEq ι] (hd : 0 < d) (C : Fin n → ι)
    (ρ : Matrix (Config n d) (Config n d) ℂ) : fprod ρ ≤ fC C ρ := by
  unfold fprod fC
  apply csSup_le_csSup (fC_set_bdd C ρ)
  · obtain ⟨π, hπ⟩ : ∃ π : Fin n → Fin d → ℂ, ∀ i, IsUnitVec (π i) := by
      haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      choose π hπ using fun _ : Fin n => exists_unit (Fin d)
      exact ⟨π, hπ⟩
    exact ⟨_, π, hπ, rfl⟩
  · rintro r ⟨π, hπ, rfl⟩
    refine ⟨fun c y => ∏ i : {i // C i = c}, π i.1 (y i), ?_, ?_⟩
    · intro c
      unfold IsUnitVec
      have : ∀ y : {i // C i = c} → Fin d,
          ‖∏ i : {i // C i = c}, π i.1 (y i)‖ ^ 2 = ∏ i : {i // C i = c}, ‖π i.1 (y i)‖ ^ 2 := by
        intro y; rw [norm_prod, Finset.prod_pow]
      simp_rw [this]
      rw [← Fintype.prod_sum (fun (i : {i // C i = c}) (a : Fin d) => ‖π i.1 a‖ ^ 2)]
      exact Finset.prod_eq_one (fun i _ => hπ i.1)
    · have hbp : blockProd C (fun c y => ∏ i : {i // C i = c}, π i.1 (y i)) = prodVec π := by
        funext x
        unfold blockProd prodVec
        exact Fintype.prod_fiberwise C (fun i => π i (x i))
      rw [hbp]

/-- Relabelling the colours injectively on the used colours does not increase `F_C`. -/
lemma fC_relabel_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hd : 0 < d) (C : Fin n → ι) (e : ι → κ)
    (he : ∀ a ∈ Finset.univ.image C, ∀ b ∈ Finset.univ.image C, e a = e b → a = b)
    (ρ : Matrix (Config n d) (Config n d) ℂ) :
    fC (fun i => e (C i)) ρ ≤ fC C ρ := by
  set s : Finset ι := Finset.univ.image C with hs
  have hCs : ∀ i, C i ∈ s := fun i => Finset.mem_image_of_mem C (Finset.mem_univ i)
  unfold fC
  apply csSup_le (fC_set_nonempty hd _ ρ)
  rintro r ⟨v', hv', rfl⟩
  -- transport along `{i // C i = c} ≃ {i // e (C i) = e c}` for used colours `c`
  have hiff : ∀ c ∈ s, ∀ i, e (C i) = e c ↔ C i = c := by
    intro c hc i
    exact ⟨fun h => he _ (hCs i) _ hc h, fun h => by rw [h]⟩
  let v : ∀ c : ι, ({i // C i = c} → Fin d) → ℂ := fun c y =>
    if hc : c ∈ s then v' (e c) (fun j => y ⟨j.1, (hiff c hc j.1).mp j.2⟩) else 1
  have hv : ∀ c, IsUnitVec (v c) := by
    intro c
    by_cases hc : c ∈ s
    · let E : {i // C i = c} ≃ {i // e (C i) = e c} :=
        Equiv.subtypeEquivRight (fun i => (hiff c hc i).symm)
      have hmap : ∀ y : {i // C i = c} → Fin d,
          (fun j : {i // e (C i) = e c} => y ⟨j.1, (hiff c hc j.1).mp j.2⟩) =
            (E.arrowCongr (Equiv.refl (Fin d))) y := by
        intro y; funext j; rfl
      unfold IsUnitVec
      have : ∀ y : {i // C i = c} → Fin d,
          ‖v c y‖ ^ 2 = ‖v' (e c) ((E.arrowCongr (Equiv.refl (Fin d))) y)‖ ^ 2 := by
        intro y
        simp only [v, dif_pos hc]
        rw [hmap y]
      simp_rw [this]
      rw [Equiv.sum_comp (E.arrowCongr (Equiv.refl (Fin d)))
        (fun y' => ‖v' (e c) y'‖ ^ 2)]
      exact hv' (e c)
    · haveI : IsEmpty {i // C i = c} := ⟨fun i => hc (i.2 ▸ hCs i.1)⟩
      unfold IsUnitVec
      rw [Fintype.sum_unique]
      simp [v, dif_neg hc]
  -- the phase coming from the empty blocks of the relabelled colouring
  set x0 : Config n d := fun _ => ⟨0, hd⟩ with hx0
  set Z : ℂ := ∏ c' ∈ Finset.univ \ s.image e, v' c' (fun j => x0 j.1) with hZ
  have hempty : ∀ c' ∈ Finset.univ \ s.image e, IsEmpty {i // e (C i) = c'} := by
    intro c' hc'
    refine ⟨fun j => ?_⟩
    rw [Finset.mem_sdiff] at hc'
    exact hc'.2 (Finset.mem_image.mpr ⟨C j.1, hCs j.1, j.2⟩)
  have hZnorm : ‖Z‖ = 1 := by
    rw [hZ, norm_prod]
    refine Finset.prod_eq_one (fun c' hc' => ?_)
    haveI := hempty c' hc'
    have h1 := hv' c'
    unfold IsUnitVec at h1
    rw [Fintype.sum_unique] at h1
    have h2 : (fun j : {i // e (C i) = c'} => x0 j.1) = default := Subsingleton.elim _ _
    rw [h2]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp h1
  have hphase : blockProd (fun i => e (C i)) v' = Z • blockProd C v := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, blockProd]
    rw [← Finset.prod_sdiff (Finset.subset_univ (s.image e))]
    have hrest : ∏ c' ∈ Finset.univ \ s.image e, v' c' (fun j => x j.1) = Z := by
      rw [hZ]
      refine Finset.prod_congr rfl (fun c' hc' => ?_)
      haveI := hempty c' hc'
      congr 1
      exact Subsingleton.elim _ _
    rw [hrest]
    have himg : ∏ c' ∈ s.image e, v' c' (fun j => x j.1) =
        ∏ c ∈ s, v' (e c) (fun j => x j.1) := by
      rw [Finset.prod_image]
      intro a ha b hb hab
      exact he a ha b hb hab
    rw [himg]
    have hfull : ∏ c, v c (fun i => x i.1) = ∏ c ∈ s, v' (e c) (fun j => x j.1) := by
      rw [← Finset.prod_subset (Finset.subset_univ s)]
      · refine Finset.prod_congr rfl (fun c hc => ?_)
        simp only [v, dif_pos hc]
      · intro c _ hc
        simp only [v, dif_neg hc]
    rw [hfull, mul_comm]
  have hval : (star (blockProd (fun i => e (C i)) v') ⬝ᵥ
      (ρ *ᵥ blockProd (fun i => e (C i)) v')).re = qf ρ (blockProd C v) := by
    change qf ρ (blockProd (fun i => e (C i)) v') = _
    rw [hphase, qf_smul, hZnorm, one_pow, one_mul]
  rw [hval]
  exact le_csSup (fC_set_bdd C ρ) ⟨v, hv, rfl⟩

end Fact31Aux

open Fact31Aux in
/-- **Fact 3.1**, Bao, Helsen, Nguyen, *Fully tolerant product state testing and closest product state learning*, arXiv:2610.01979 (version of October 1st 2026, sha256 9e43ab25…), p.9: "For every coloring C with at most q nonempty blocks, F_prod(ρ) ≤ F_q(ρ) ≤ F_C(ρ)."

**Formalization Note** A coloring is any map `C : Fin n → ι` into a finite colour type; "at most `q` nonempty
blocks" is `#(image C) ≤ q`. `F_q` minimizes over `C : Fin n → Fin q` (23). Standing assumptions (§1, p.2):
`n ≥ 1`, `d ≥ 2`, `ρ` a density operator. -/
theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (q : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Fin n → ι) (hC : (Finset.univ.image C).card ≤ q)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    fprod ρ ≤ fq q ρ ∧ fq q ρ ≤ fC C ρ := by
  have hd0 : 0 < d := by omega
  set s : Finset ι := Finset.univ.image C with hs
  have hspos : 0 < s.card := by
    apply Finset.card_pos.mpr
    exact ⟨C ⟨0, hn⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩
  have hq : 0 < q := lt_of_lt_of_le hspos hC
  haveI : Nonempty (Fin n → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  constructor
  · unfold fq
    exact le_ciInf (fun C' => fprod_le_fC hd0 C' ρ)
  · -- relabel the used colours injectively into `Fin q`
    let e : ι → Fin q := fun c =>
      if h : c ∈ s then Fin.castLE hC (s.equivFin ⟨c, h⟩) else ⟨0, hq⟩
    have he : ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b := by
      intro a ha b hb hab
      simp only [e, dif_pos ha, dif_pos hb] at hab
      have h1 := Fin.castLE_injective hC hab
      have h2 := s.equivFin.injective h1
      exact congrArg Subtype.val h2
    have hbdd : BddBelow (Set.range fun C' : Fin n → Fin q => fC C' ρ) := by
      refine ⟨0, ?_⟩
      rintro r ⟨C', rfl⟩
      exact fC_nonneg hd0 C' ρ hρ.1
    unfold fq
    exact (ciInf_le hbdd (fun i => e (C i))).trans (fC_relabel_le hd0 C e he ρ)
