-- Prove2me | solution 1 for StochGameMemory.discValue_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:27:13.33951+00:00
-- url     : https://prove2.me/submissions/17aa38dd-98e7-4e02-9e0b-2f5cc6e03fb6

import Mathlib
import Definitions.hex_78.hex_10.Def_StochGameMemory_Game
import Theorems.hex_63.hex_84.Thm_ShapleySnowSG_Kernel_shapley_fixed_point

open Finset
namespace StochGameMemory
namespace SpecPf
set_option linter.unusedSectionVars false
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]
noncomputable def bg (Γ : StochasticGame Z I J) : ∀ _k : Fin (Fintype.card Z), I → J → ℝ :=
  fun k i j => Γ.r ((Fintype.equivFin Z).symm k) i j
noncomputable def bq (Γ : StochasticGame Z I J) :
    ∀ _k : Fin (Fintype.card Z), I → J → Fin (Fintype.card Z) → ℝ :=
  fun k i j l => (Γ.p ((Fintype.equivFin Z).symm k) i j ((Fintype.equivFin Z).symm l)).toReal
theorem bq_nonneg (Γ : StochasticGame Z I J) : ∀ k i j l, 0 ≤ bq Γ k i j l :=
  fun _ _ _ _ => ENNReal.toReal_nonneg
theorem pmf_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
  rw [← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe]; simp
theorem bq_sum (Γ : StochasticGame Z I J) : ∀ k i j, ∑ l, bq Γ k i j l = 1 := by
  intro k i j
  unfold bq
  rw [Equiv.sum_comp (Fintype.equivFin Z).symm
    (fun z => (Γ.p ((Fintype.equivFin Z).symm k) i j z).toReal)]
  exact pmf_sum_toReal _
theorem localGame_bridge (Γ : StochasticGame Z I J) (lam : ℝ) (w : Z → ℝ)
    (k : Fin (Fintype.card Z)) :
    ShapleySnowSG.Kernel.localGame (bg Γ) (bq Γ) lam (w ∘ (Fintype.equivFin Z).symm) k =
      Γ.localGame lam w ((Fintype.equivFin Z).symm k) := by
  ext i j
  simp only [ShapleySnowSG.Kernel.localGame, StochasticGame.localGame, Matrix.of_apply, bg, bq,
    Function.comp]
  congr 2
  exact Equiv.sum_comp (Fintype.equivFin Z).symm
    (fun z => (Γ.p ((Fintype.equivFin Z).symm k) i j z).toReal * w z)
theorem isShapleyFixed_iff (Γ : StochasticGame Z I J) (lam : ℝ) (w : Z → ℝ) :
    Γ.IsShapleyFixed lam w ↔
      ShapleySnowSG.Kernel.IsShapleyFixed (bg Γ) (bq Γ) lam (w ∘ (Fintype.equivFin Z).symm) := by
  constructor
  · intro h k
    rw [localGame_bridge]
    exact h _
  · intro h z
    have := h ((Fintype.equivFin Z) z)
    rw [localGame_bridge] at this
    simpa using this
theorem exists_unique_fixed [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∃! w : Z → ℝ, Γ.IsShapleyFixed lam w := by
  have hn : 0 < Fintype.card Z := Fintype.card_pos
  obtain ⟨v, hv, hvu⟩ := (ShapleySnowSG.Kernel.shapley_fixed_point (I := fun _ => I)
    (J := fun _ => J) hn (bg Γ) (bq Γ) (bq_nonneg Γ) (bq_sum Γ) lam h0 h1).2.1
  refine ⟨v ∘ (Fintype.equivFin Z), ?_, ?_⟩
  · show Γ.IsShapleyFixed lam (v ∘ (Fintype.equivFin Z))
    rw [isShapleyFixed_iff]
    have : (v ∘ (Fintype.equivFin Z)) ∘ (Fintype.equivFin Z).symm = v := by
      funext k; simp
    rw [this]; exact hv
  · intro w hw
    rw [isShapleyFixed_iff] at hw
    have := hvu _ hw
    funext z
    have h2 := congrFun this ((Fintype.equivFin Z) z)
    simpa using h2
theorem discValue_fixed [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    Γ.IsShapleyFixed lam (Γ.discValue lam) := by
  have hex : ∃ w, Γ.IsShapleyFixed lam w := (exists_unique_fixed Γ lam h0 h1).exists
  unfold StochasticGame.discValue
  rw [dif_pos hex]
  exact hex.choose_spec
theorem weighted_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : x ∈ stdSimplex ℝ ι) (a : ι → ℝ)
    (B : ℝ) (ha : ∀ i, a i ≤ B) : ∑ i, x i * a i ≤ B := by
  calc ∑ i, x i * a i ≤ ∑ i, x i * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hx.1 i)
    _ = B := by rw [← Finset.sum_mul, hx.2, one_mul]
theorem le_weighted {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : x ∈ stdSimplex ℝ ι) (a : ι → ℝ)
    (B : ℝ) (ha : ∀ i, B ≤ a i) : B ≤ ∑ i, x i * a i := by
  calc B = ∑ i, x i * B := by rw [← Finset.sum_mul, hx.2, one_mul]
    _ ≤ ∑ i, x i * a i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hx.1 i)
noncomputable def toPMF {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : x ∈ stdSimplex ℝ ι) : PMF ι :=
  PMF.ofFintype (fun i => ENNReal.ofReal (x i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hx.1 i), hx.2, ENNReal.ofReal_one])
theorem toPMF_toReal {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : x ∈ stdSimplex ℝ ι) (i : ι) :
    (toPMF x hx i).toReal = x i := by
  simp [toPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hx.1 i)]
end SpecPf
open SpecPf in
theorem SpecPf.discValue_spec_pf
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    Γ.IsShapleyFixed lam (Γ.discValue lam) ∧
      (∀ w : Z → ℝ, Γ.IsShapleyFixed lam w → w = Γ.discValue lam) ∧
      (∃ x : Z → PMF I, Γ.IsDiscOptimalStationary lam x) ∧
      (∀ c : ℝ, (∀ z a b, c ≤ Γ.r z a b) → ∀ z, c ≤ Γ.discValue lam z) ∧
      (∀ c : ℝ, (∀ z a b, Γ.r z a b ≤ c) → ∀ z, Γ.discValue lam z ≤ c) := by
  have hfix := discValue_fixed Γ lam h0 h1
  have huniq : ∀ w : Z → ℝ, Γ.IsShapleyFixed lam w → w = Γ.discValue lam :=
    fun w hw => (exists_unique_fixed Γ lam h0 h1).unique hw hfix
  set v := Γ.discValue lam with hvdef
  refine ⟨hfix, huniq, ?_, ?_, ?_⟩
  · have hx : ∀ z, ∃ x ∈ stdSimplex ℝ I, ∀ j, v z ≤ ∑ i, x i * Γ.localGame lam v z i j := by
      intro z
      obtain ⟨x, hx, y, hy, h1, h2⟩ := hfix z
      exact ⟨x, hx, h1⟩
    choose x hxs hxo using hx
    refine ⟨fun z => toPMF (x z) (hxs z), ?_⟩
    intro z j
    simp only [toPMF_toReal]
    exact hxo z j
  · intro c hc
    obtain ⟨z0, -, hz0⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
    have key : c ≤ v z0 := by
      obtain ⟨x, hx, y, hy, hr1, hr2⟩ := hfix z0
      have i0 : I := Classical.arbitrary I
      have h := hr2 i0
      have hlow : lam * c + (1 - lam) * v z0 ≤ ∑ j, Γ.localGame lam v z0 i0 j * y j := by
        rw [show (∑ j, Γ.localGame lam v z0 i0 j * y j) = ∑ j, y j * Γ.localGame lam v z0 i0 j
          from Finset.sum_congr rfl fun j _ => mul_comm _ _]
        apply le_weighted y hy
        intro j
        simp only [StochasticGame.localGame, Matrix.of_apply]
        have h1' : (1 - lam) * v z0 ≤ (1 - lam) * ∑ z', (Γ.p z0 i0 j z').toReal * v z' := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have := le_weighted (fun z' => (Γ.p z0 i0 j z').toReal)
            ⟨fun _ => ENNReal.toReal_nonneg, pmf_sum_toReal _⟩ v (v z0) (fun z' => hz0 z' (mem_univ _))
          exact this
        nlinarith [hc z0 i0 j]
      nlinarith
    exact fun z => le_trans key (hz0 z (mem_univ _))
  · intro c hc
    obtain ⟨z0, -, hz0⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have key : v z0 ≤ c := by
      obtain ⟨x, hx, y, hy, hr1, hr2⟩ := hfix z0
      have j0 : J := Classical.arbitrary J
      have h := hr1 j0
      have hup : ∑ i, x i * Γ.localGame lam v z0 i j0 ≤ lam * c + (1 - lam) * v z0 := by
        apply weighted_le x hx
        intro i
        simp only [StochasticGame.localGame, Matrix.of_apply]
        have h1' : (1 - lam) * ∑ z', (Γ.p z0 i j0 z').toReal * v z' ≤ (1 - lam) * v z0 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact weighted_le (fun z' => (Γ.p z0 i j0 z').toReal)
            ⟨fun _ => ENNReal.toReal_nonneg, pmf_sum_toReal _⟩ v (v z0) (fun z' => hz0 z' (mem_univ _))
        nlinarith [hc z0 i j0]
      nlinarith
    exact fun z => le_trans (hz0 z (mem_univ _)) key
end StochGameMemory


open StochGameMemory
theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    Γ.IsShapleyFixed lam (Γ.discValue lam) ∧
      (∀ w : Z → ℝ, Γ.IsShapleyFixed lam w → w = Γ.discValue lam) ∧
      (∃ x : Z → PMF I, Γ.IsDiscOptimalStationary lam x) ∧
      (∀ c : ℝ, (∀ z a b, c ≤ Γ.r z a b) → ∀ z, c ≤ Γ.discValue lam z) ∧
      (∀ c : ℝ, (∀ z a b, Γ.r z a b ≤ c) → ∀ z, Γ.discValue lam z ≤ c) :=
  SpecPf.discValue_spec_pf Γ lam h0 h1
