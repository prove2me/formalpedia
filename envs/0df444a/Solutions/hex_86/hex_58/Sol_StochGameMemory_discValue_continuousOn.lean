-- Prove2me | solution 1 for StochGameMemory.discValue_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:31:18.38645+00:00
-- url     : https://prove2.me/submissions/1b79a0ab-5f57-4304-9493-b6c5a8199b1e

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


open Finset
namespace StochGameMemory
namespace SpecPf
set_option linter.unusedSectionVars false
theorem matVal_mono {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) (w w' c : ℝ)
    (hA : ShapleySnowSG.Kernel.IsMatVal A w) (hB : ShapleySnowSG.Kernel.IsMatVal B w')
    (hAB : ∀ i j, A i j ≤ B i j + c) : w ≤ w' + c := by
  obtain ⟨x, hx, -, -, hxA, -⟩ := hA
  obtain ⟨-, -, y, hy, -, hyB⟩ := hB
  have h1 : w ≤ ∑ j, y j * ∑ i, x i * A i j := le_weighted y hy _ w hxA
  have h2 : ∑ j, y j * ∑ i, x i * A i j = ∑ i, x i * ∑ j, A i j * y j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∀ i, ∑ j, A i j * y j ≤ w' + c := by
    intro i
    calc ∑ j, A i j * y j ≤ ∑ j, (B i j + c) * y j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (hy.1 j)
      _ = ∑ j, B i j * y j + c := by
          simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hy.2, mul_one]
      _ ≤ w' + c := by linarith [hyB i]
  have h4 := weighted_le x hx _ _ h3
  linarith
theorem disc_lipschitz {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z]
    [Nonempty I] [Nonempty J] (Γ : StochasticGame Z I J) (R : ℝ) (hR : ∀ z a b, |Γ.r z a b| ≤ R)
    (lam mu : ℝ) (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hm0 : 0 < mu) (hm1 : mu ≤ 1) (z : Z) :
    |Γ.discValue lam z - Γ.discValue mu z| ≤ 2 * R * |lam - mu| / lam := by
  obtain ⟨hfl, -, -, hlowl, hupl⟩ := discValue_spec_pf Γ lam hl0 hl1
  obtain ⟨hfm, -, -, hlowm, hupm⟩ := discValue_spec_pf Γ mu hm0 hm1
  set vl := Γ.discValue lam
  set vm := Γ.discValue mu
  have hvm : ∀ z, |vm z| ≤ R := by
    intro z
    rw [abs_le]
    exact ⟨hlowm (-R) (fun z a b => (abs_le.1 (hR z a b)).1) z,
      hupm R (fun z a b => (abs_le.1 (hR z a b)).2) z⟩
  obtain ⟨z0, -, hz0⟩ := Finset.exists_max_image Finset.univ (fun z => |vl z - vm z|)
    Finset.univ_nonempty
  set D := |vl z0 - vm z0|
  have hent : ∀ z i j, |Γ.localGame lam vl z i j - Γ.localGame mu vm z i j| ≤
      2 * R * |lam - mu| + (1 - lam) * D := by
    intro z i j
    simp only [StochasticGame.localGame, Matrix.of_apply]
    set S1 := ∑ z', (Γ.p z i j z').toReal * vl z'
    set S2 := ∑ z', (Γ.p z i j z').toReal * vm z'
    have hpx : (fun z' => (Γ.p z i j z').toReal) ∈ stdSimplex ℝ Z :=
      ⟨fun _ => ENNReal.toReal_nonneg, pmf_sum_toReal _⟩
    have hS2 : |S2| ≤ R := by
      rw [abs_le]; constructor
      · exact le_weighted _ hpx vm (-R) (fun z' => (abs_le.1 (hvm z')).1)
      · exact weighted_le _ hpx vm R (fun z' => (abs_le.1 (hvm z')).2)
    have hS12 : |S1 - S2| ≤ D := by
      have : S1 - S2 = ∑ z', (Γ.p z i j z').toReal * (vl z' - vm z') := by
        simp only [S1, S2, ← Finset.sum_sub_distrib, mul_sub]
      rw [this, abs_le]; constructor
      · exact le_weighted _ hpx _ (-D) (fun z' => (abs_le.1 (hz0 z' (mem_univ _))).1)
      · exact weighted_le _ hpx _ D (fun z' => (abs_le.1 (hz0 z' (mem_univ _))).2)
    have e : lam * Γ.r z i j + (1 - lam) * S1 - (mu * Γ.r z i j + (1 - mu) * S2) =
        (lam - mu) * (Γ.r z i j - S2) + (1 - lam) * (S1 - S2) := by ring
    rw [e]
    have hr := hR z i j
    calc |(lam - mu) * (Γ.r z i j - S2) + (1 - lam) * (S1 - S2)|
        ≤ |(lam - mu) * (Γ.r z i j - S2)| + |(1 - lam) * (S1 - S2)| := abs_add_le _ _
      _ = |lam - mu| * |Γ.r z i j - S2| + (1 - lam) * |S1 - S2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - lam)]
      _ ≤ |lam - mu| * (2 * R) + (1 - lam) * D := by
          have h1 : |Γ.r z i j - S2| ≤ 2 * R := by linarith [abs_sub (Γ.r z i j) S2]
          have h2 : 0 ≤ 1 - lam := by linarith
          have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (lam - mu))
          have h4 := mul_le_mul_of_nonneg_left hS12 h2
          linarith
      _ = 2 * R * |lam - mu| + (1 - lam) * D := by ring
  have hpt : ∀ z, |vl z - vm z| ≤ 2 * R * |lam - mu| + (1 - lam) * D := by
    intro z
    rw [abs_le]; constructor
    · have := matVal_mono _ _ _ _ (2 * R * |lam - mu| + (1 - lam) * D) (hfm z) (hfl z) (fun i j => by
        have := hent z i j; rw [abs_le] at this; linarith [this.1])
      linarith
    · have := matVal_mono _ _ _ _ (2 * R * |lam - mu| + (1 - lam) * D) (hfl z) (hfm z) (fun i j => by
        have := hent z i j; rw [abs_le] at this; linarith [this.2])
      linarith
  have hD : lam * D ≤ 2 * R * |lam - mu| := by have := hpt z0; linarith
  have hz : |vl z - vm z| ≤ D := hz0 z (mem_univ _)
  rw [le_div_iff₀ hl0]
  nlinarith
theorem continuousOn_pf {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z]
    [Nonempty I] [Nonempty J] (Γ : StochasticGame Z I J) (z : Z) :
    ContinuousOn (fun lam : ℝ => Γ.discValue lam z) (Set.Ioc 0 1) := by
  obtain ⟨R0, hR0⟩ : ∃ R, ∀ z a b, |Γ.r z a b| ≤ R := by
    refine ⟨∑ z, ∑ a, ∑ b, |Γ.r z a b|, fun z a b => ?_⟩
    calc |Γ.r z a b| ≤ ∑ b, |Γ.r z a b| :=
          Finset.single_le_sum (f := fun b => |Γ.r z a b|) (fun _ _ => abs_nonneg _) (mem_univ b)
      _ ≤ ∑ a, ∑ b, |Γ.r z a b| :=
          Finset.single_le_sum (f := fun a => ∑ b, |Γ.r z a b|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
      _ ≤ ∑ z, ∑ a, ∑ b, |Γ.r z a b| :=
          Finset.single_le_sum (f := fun z => ∑ a, ∑ b, |Γ.r z a b|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (mem_univ z)
  set R := max R0 1
  have hR : ∀ z a b, |Γ.r z a b| ≤ R := fun z a b => le_trans (hR0 z a b) (le_max_left _ _)
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  intro l0 hl0
  rw [Metric.continuousWithinAt_iff]
  intro e he
  refine ⟨e * l0 / (2 * R + 1), by
    have := hl0.1; positivity, fun {mu} hmu hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h := disc_lipschitz Γ R hR l0 mu hl0.1 hl0.2 hmu.1 hmu.2 z
  rw [abs_sub_comm] at h
  rw [abs_sub_comm l0 mu] at h
  have hl := hl0.1
  calc |Γ.discValue mu z - Γ.discValue l0 z| ≤ 2 * R * |mu - l0| / l0 := h
    _ ≤ 2 * R * (e * l0 / (2 * R + 1)) / l0 := by gcongr
    _ = e * (2 * R / (2 * R + 1)) := by field_simp
    _ < e := by
        have : 2 * R / (2 * R + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith
end SpecPf
end StochGameMemory


open StochGameMemory
theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (z : Z) :
    ContinuousOn (fun lam : ℝ => Γ.discValue lam z) (Set.Ioc 0 1) :=
  SpecPf.continuousOn_pf Γ z
