-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_1_potential_pareto_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:00:21.402482+00:00
-- url     : https://prove2.me/submissions/3e66f37b-e165-4104-86a7-c21b1cdcf032

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le


/-- `Φ + t Ψ` is a convex potential of `τ + t g` for `t ≥ 0`. -/
theorem pot_add (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * Ψ x)
      (Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t)) := by
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  obtain ⟨⟨hdΨ, hgΨ⟩, hcΨ⟩ := hΨ
  refine ⟨⟨hdΦ.add (hdΨ.const_mul t), fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * Ψ x)
        (fderivWithin ℝ Φ (Ici 0) x + t • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
      (hdΦ x hx0).hasFDerivWithinAt.add ((hdΨ x hx0).hasFDerivWithinAt.const_mul t)
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hgΦ x hx a, hgΨ x hx a, smul_eq_mul]
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
  · exact hcΦ.add (hcΨ.smul ht)


/-- A nonnegative combination of convex potentials is a convex potential of the combination. -/
theorem pot_sum (N : Inst) {J : Type} [Fintype J] (g : J → N.Flow → N.Flow)
    (Ψ : J → N.Flow → ℝ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    IsConvexPotential N.feasible (fun x => ∑ j, w j * Ψ j x)
      (fun x ip => ∑ j, w j * g j x ip) := by
  have hd : ∀ j, DifferentiableOn ℝ (Ψ j) (Ici 0) := fun j => (hΨ j).1.1
  refine ⟨⟨?_, fun x hx a => ?_⟩, ?_⟩
  · exact DifferentiableOn.fun_sum fun j _ => (hd j).const_mul (w j)
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => ∑ j, w j * Ψ j x)
        (∑ j, w j • fderivWithin ℝ (Ψ j) (Ici 0) x) (Ici 0) x :=
      HasFDerivWithinAt.fun_sum fun j _ => ((hd j x hx0).hasFDerivWithinAt.const_mul (w j))
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.smul_apply, (hΨ j).1.2 x hx a, smul_eq_mul]
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have : ∀ j, w j * Ψ j (a • x + b • y) ≤ a * (w j * Ψ j x) + b * (w j * Ψ j y) := by
      intro j
      have := (hΨ j).2.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left this (hw j)]
    calc ∑ j, w j * Ψ j (a • x + b • y)
        ≤ ∑ j, (a * (w j * Ψ j x) + b * (w j * Ψ j y)) := Finset.sum_le_sum fun j _ => this j
      _ = a • ∑ j, w j * Ψ j x + b • ∑ j, w j * Ψ j y := by
        simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]


/-- `Φ + ∑_j w_j Ψ_j` is a convex potential of the priced cost `c^w` for `w ≥ 0`. -/
theorem pot_multi (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : J → N.Flow → N.Flow) (Ψ : J → N.Flow → ℝ)
    (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    IsConvexPotential N.feasible (fun x => Φ x + ∑ j, w j * Ψ j x) (Inst.pricedCost τ g w) := by
  obtain ⟨⟨hdS, hgS⟩, hcS⟩ := pot_sum N g Ψ hΨ w hw
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  refine ⟨⟨hdΦ.add hdS, fun x hx a => ?_⟩, hcΦ.add hcS⟩
  have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
  have h1 : HasFDerivWithinAt (fun x => Φ x + ∑ j, w j * Ψ j x)
      (fderivWithin ℝ Φ (Ici 0) x + fderivWithin ℝ (fun x => ∑ j, w j * Ψ j x) (Ici 0) x)
      (Ici 0) x :=
    (hdΦ x hx0).hasFDerivWithinAt.add (hdS x hx0).hasFDerivWithinAt
  rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply, hgΦ x hx a,
    hgS x hx a]
  rfl

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Flow → N.Flow) (Ψ : J → N.Flow → ℝ)
    (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j)) (u : N.Flow) (hu : u ∈ N.feasible) :
    (¬ ∃ y ∈ N.feasible, Φ y < Φ u ∧ ∀ j, Ψ j y < Ψ j u) ↔
      ((∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ u ∈ N.WE τ g price) ∨
        ∃ β : J → ℝ, (∀ j, 0 ≤ β j) ∧ (∃ j, 0 < β j) ∧
          ∀ y ∈ N.feasible, ∑ j, β j * Ψ j u ≤ ∑ j, β j * Ψ j y) := by
  have hWE : ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → ∀ z ∈ N.feasible,
      (z ∈ N.WE τ g w ↔ ∀ y ∈ N.feasible,
        Φ z + ∑ j, w j * Ψ j z ≤ Φ y + ∑ j, w j * Ψ j y) := fun w hw z hz =>
    (proposition_4_1 N _ _ (pot_multi N τ Φ hΦ g Ψ hΨ w hw)).1 z hz
  constructor
  · intro hpar
    have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) :=
      fun z hz => (fun ip => hz.1 ip : (0 : N.Flow) ≤ z)
    have hFc := CarbonPricingTraffic.Aux.feasible_convex N
    set A : Set (ℝ × (J → ℝ)) := {p | ∃ y ∈ N.feasible, Φ y ≤ p.1 ∧ ∀ j, Ψ j y ≤ p.2 j} with hA
    set U : Set (ℝ × (J → ℝ)) := {p | p.1 < Φ u ∧ ∀ j, p.2 j < Ψ j u} with hU
    have hAc : Convex ℝ A := by
      rintro p ⟨y, hy, hy1, hy2⟩ q ⟨z, hz, hz1, hz2⟩ a b ha hb hab
      refine ⟨a • y + b • z, hFc hy hz ha hb hab, ?_, fun j => ?_⟩
      · have := hΦ.2.2 (hsub hy) (hsub hz) ha hb hab
        simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst] at this ⊢
        nlinarith [mul_le_mul_of_nonneg_left hy1 ha, mul_le_mul_of_nonneg_left hz1 hb]
      · have := (hΨ j).2.2 (hsub hy) (hsub hz) ha hb hab
        simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply] at this ⊢
        nlinarith [mul_le_mul_of_nonneg_left (hy2 j) ha, mul_le_mul_of_nonneg_left (hz2 j) hb]
    have hlt : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ p q c : ℝ, p < c → q < c →
        a * p + b * q < c := by
      intro a b ha hb hab p q c hp hq
      rcases ha.lt_or_eq with ha' | ha'
      · have h1 : a * p < a * c := mul_lt_mul_of_pos_left hp ha'
        have h2 : b * q ≤ b * c := mul_le_mul_of_nonneg_left hq.le hb
        have : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        linarith
      · have hb1 : b = 1 := by rw [← ha'] at hab; linarith
        rw [← ha', hb1]; simpa using hq
    have hUc : Convex ℝ U := by
      rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
      refine ⟨?_, fun j => ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        exact hlt a b ha hb hab _ _ _ hp1 hq1
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hlt a b ha hb hab _ _ _ (hp2 j) (hq2 j)
    have hUo : IsOpen U := by
      have : U = {p : ℝ × (J → ℝ) | p.1 < Φ u} ∩ ⋂ j, {p | p.2 j < Ψ j u} := by
        ext p; simp [hU]
      rw [this]
      exact (isOpen_lt continuous_fst continuous_const).inter
        (isOpen_iInter_of_finite fun j =>
          isOpen_lt ((continuous_apply j).comp continuous_snd) continuous_const)
    have hdisj : Disjoint U A := by
      rw [Set.disjoint_left]
      rintro p ⟨hp1, hp2⟩ ⟨y, hy, hy1, hy2⟩
      exact hpar ⟨y, hy, lt_of_le_of_lt hy1 hp1, fun j => lt_of_le_of_lt (hy2 j) (hp2 j)⟩
    obtain ⟨f, s, hfU, hfA⟩ := geometric_hahn_banach_open hUc hUo hAc hdisj
    classical
    set α := f (1, 0) with hα
    set β : J → ℝ := fun j => f (0, Pi.single j 1) with hβ
    have hf : ∀ (a : ℝ) (b : J → ℝ), f (a, b) = α * a + ∑ j, β j * b j := by
      intro a b
      have : ((a, b) : ℝ × (J → ℝ)) =
          a • ((1 : ℝ), (0 : J → ℝ)) + ∑ j, b j • ((0 : ℝ), (Pi.single j (1 : ℝ) : J → ℝ)) := by
        ext
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [this, map_add, map_sum, map_smul, smul_eq_mul, hα]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, hβ]; ring
    have hpA : ∀ y ∈ N.feasible, s ≤ α * Φ y + ∑ j, β j * Ψ j y := by
      intro y hy
      have := hfA (Φ y, fun j => Ψ j y) ⟨y, hy, le_rfl, fun j => le_rfl⟩
      rwa [hf] at this
    have hsum_sub : ∀ c : ℝ, ∑ j, β j * (Ψ j u - c) = ∑ j, β j * Ψ j u - c * ∑ j, β j := by
      intro c
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have hU1 : α * (Φ u - 1) + (∑ j, β j * Ψ j u - 1 * ∑ j, β j) < s := by
      have := hfU (Φ u - 1, fun j => Ψ j u - 1) ⟨by simp, fun j => by simp⟩
      rw [hf, hsum_sub] at this
      exact this
    have hsu := hpA u hu
    set Sβ := ∑ j, β j with hSβ
    have hαβ : 0 < α + Sβ := by linarith
    have hα0 : 0 ≤ α := by
      by_contra hneg
      push Not at hneg
      set K := α * Φ u + ∑ j, β j * Ψ j u - s
      have hK : 0 ≤ K := by simp only [K]; linarith
      have hKα : 0 ≤ (K + 1) / (-α) := div_nonneg (by linarith) (by linarith)
      have hmem : (Φ u + (K + 1) / (-α), fun j => Ψ j u) ∈ A :=
        ⟨u, hu, by simp only; linarith, fun j => le_rfl⟩
      have := hfA _ hmem
      rw [hf] at this
      have hne : α ≠ 0 := hneg.ne
      have e0 : α * ((K + 1) / (-α)) = -(K + 1) := by field_simp
      have e : α * (Φ u + (K + 1) / (-α)) = α * Φ u - (K + 1) := by rw [mul_add, e0]; ring
      simp only [K] at e
      linarith
    have hβ0 : ∀ j, 0 ≤ β j := by
      intro j
      by_contra hneg
      push Not at hneg
      set K := α * Φ u + ∑ j, β j * Ψ j u - s
      have hK : 0 ≤ K := by simp only [K]; linarith
      set T := (K + 1) / (-β j)
      have hT : 0 ≤ T := div_nonneg (by linarith) (by linarith)
      have hmem : (Φ u, fun i => Ψ i u + T * (Pi.single j (1 : ℝ) : J → ℝ) i) ∈ A := by
        refine ⟨u, hu, le_rfl, fun i => ?_⟩
        simp only
        have : 0 ≤ T * (Pi.single j (1 : ℝ) : J → ℝ) i := by
          rw [Pi.single_apply]; split_ifs <;> simp [hT]
        linarith
      have := hfA _ hmem
      rw [hf] at this
      have hsplit : ∑ i, β i * (Ψ i u + T * (Pi.single j (1 : ℝ) : J → ℝ) i) =
          ∑ i, β i * Ψ i u + T * β j := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        simp [Pi.single_apply, mul_comm]
      rw [hsplit] at this
      have hne : β j ≠ 0 := hneg.ne
      have e0 : T * β j = -(K + 1) := by simp only [T]; field_simp
      simp only [K] at e0
      linarith
    have hps : α * Φ u + ∑ j, β j * Ψ j u ≤ s := by
      by_contra hgt
      push Not at hgt
      set ε := (α * Φ u + ∑ j, β j * Ψ j u - s) / (α + Sβ)
      have hε : 0 < ε := div_pos (by linarith) hαβ
      have := hfU (Φ u - ε, fun j => Ψ j u - ε) ⟨by simp [hε], fun j => by simp [hε]⟩
      rw [hf, hsum_sub] at this
      have e : ε * (α + Sβ) = α * Φ u + ∑ j, β j * Ψ j u - s := div_mul_cancel₀ _ hαβ.ne'
      nlinarith
    have hmin : ∀ y ∈ N.feasible, α * Φ u + ∑ j, β j * Ψ j u ≤ α * Φ y + ∑ j, β j * Ψ j y :=
      fun y hy => hps.trans (hpA y hy)
    rcases hα0.lt_or_eq with hαp | hαz
    · left
      refine ⟨fun j => β j / α, fun j => div_nonneg (hβ0 j) hαp.le,
        (hWE _ (fun j => div_nonneg (hβ0 j) hαp.le) u hu).2 fun y hy => ?_⟩
      have := hmin y hy
      have e1 : ∀ z, Φ z + ∑ j, β j / α * Ψ j z = (α * Φ z + ∑ j, β j * Ψ j z) / α := by
        intro z
        rw [add_div, Finset.sum_div]
        congr 1
        · field_simp
        · exact Finset.sum_congr rfl fun j _ => by field_simp
      rw [e1, e1]
      exact div_le_div_of_nonneg_right this hαp.le
    · right
      have hSpos : 0 < Sβ := by rw [← hαz] at hαβ; linarith
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < β j := by
        by_contra hcon
        push Not at hcon
        have : Sβ ≤ 0 := Finset.sum_nonpos fun j hj => hcon j hj
        linarith
      refine ⟨β, hβ0, ⟨j, hj⟩, fun y hy => ?_⟩
      have := hmin y hy
      rw [← hαz] at this
      simpa using this
  · rintro (⟨w, hw, hut⟩ | ⟨β, hβ0, ⟨j, hj⟩, hmin⟩) ⟨y, hy, h1, h2⟩
    · have := (hWE w hw u hu).1 hut y hy
      have hs : ∑ j, w j * Ψ j y ≤ ∑ j, w j * Ψ j u :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h2 j).le (hw j)
      linarith
    · have hs : ∑ i, β i * Ψ i y < ∑ i, β i * Ψ i u :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h2 i).le (hβ0 i))
          ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (h2 j) hj⟩
      linarith [hmin y hy]
