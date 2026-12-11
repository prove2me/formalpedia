-- Prove2me | solution 1 for MFInterchange.lemma_D8_superlevel_chain
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:13:30.391935+00:00
-- url     : https://prove2.me/submissions/4e7fd660-2f08-4bb3-bd7a-13815c1c84e6

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace D8ChainAux
open MFInterchange

theorem Fβ_continuous (d : ℕ) (β : ℝ) : Continuous (Fβ (d := d) β) := by
  unfold Fβ entropy
  have : Continuous fun x : Fin d → ℝ => ∑ i, Real.negMulLog (x i) :=
    continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i)
  fun_prop

theorem oS_closed (d : ℕ) : IsClosed (orderedSimplex d) := by
  have h1 : IsClosed {x : Fin d → ℝ | Antitone x} := by
    have : {x : Fin d → ℝ | Antitone x} = ⋂ i : Fin d, ⋂ j : Fin d, ⋂ (_ : i ≤ j),
        {x : Fin d → ℝ | x j ≤ x i} := by
      ext x; simp [Antitone]
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply j) (continuous_apply i)
  have h2 : IsClosed {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := by
    have : {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h3 : IsClosed {x : Fin d → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact h1.inter (h2.inter h3)

theorem oS_compact (d : ℕ) : IsCompact (orderedSimplex d) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hK.of_isClosed_subset (oS_closed d) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro i
  refine ⟨hx.2.1 i, ?_⟩
  rw [← hx.2.2]
  exact Finset.single_le_sum (fun j _ => hx.2.1 j) (Finset.mem_univ i)

theorem oS_convex (d : ℕ) : Convex ℝ (orderedSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 hij; have := hy.1 hij
    nlinarith [mul_le_mul_of_nonneg_left (hx.1 hij) ha, mul_le_mul_of_nonneg_left (hy.1 hij) hb]
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.2.1 i; have := hy.2.1 i
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.2, hy.2.2]
    linarith

theorem local_ball {d : ℕ} (β c : ℝ) (p : Fin d → ℝ) (hp : c < Fβ β p) :
    ∃ r > 0, Metric.ball p r ⊆ {z | c < Fβ β z} := by
  have ho : IsOpen {z : Fin d → ℝ | c < Fβ β z} := isOpen_lt continuous_const (Fβ_continuous d β)
  exact Metric.isOpen_iff.mp ho p hp

/-- The superlevel set. -/
def S (d : ℕ) (β c : ℝ) : Set (Fin d → ℝ) := {z | z ∈ orderedSimplex d ∧ c < Fβ β z}

theorem ball_sub_U {d : ℕ} (β c : ℝ) (y : Fin d → ℝ) (p : Fin d → ℝ)
    (hpc : p ∈ closure (connectedComponentIn (S d β c) y)) (hp : c < Fβ β p) :
    ∃ r > 0, Metric.ball p r ∩ orderedSimplex d ⊆ connectedComponentIn (S d β c) y := by
  obtain ⟨r, hr, hball⟩ := local_ball β c p hp
  refine ⟨r, hr, ?_⟩
  set U := connectedComponentIn (S d β c) y
  set B := Metric.ball p r ∩ orderedSimplex d
  obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.mp hpc (Metric.ball p r) Metric.isOpen_ball
    (Metric.mem_ball_self hr)
  have huS : u ∈ S d β c := connectedComponentIn_subset _ _ hu2
  have hBS : B ⊆ S d β c := fun z hz => ⟨hz.2, hball hz.1⟩
  have hB : IsPreconnected B := ((convex_ball p r).inter (oS_convex d)).isPreconnected
  have hUB : IsPreconnected (U ∪ B) :=
    IsPreconnected.union u hu2 ⟨hu1, huS.1⟩ isPreconnected_connectedComponentIn hB
  have hyU : y ∈ U := by
    by_contra hy
    have h0 : U = ∅ := connectedComponentIn_eq_empty (fun h => hy (mem_connectedComponentIn h))
    rw [h0] at hu2
    exact hu2
  have := hUB.subset_connectedComponentIn (Set.mem_union_left _ hyU)
    (Set.union_subset (connectedComponentIn_subset _ _) hBS)
  exact fun z hz => this (Set.mem_union_right _ hz)

theorem m_mem_U {d : ℕ} (β : ℝ) (m : Fin d → ℝ) (huniq : ∀ p ∈ localMaxSet d β, p = m)
    (y : Fin d → ℝ) (hy : y ∈ orderedSimplex d) (c : ℝ) (hc : c < Fβ β y) :
    m ∈ connectedComponentIn (S d β c) y := by
  set U := connectedComponentIn (S d β c) y
  have hyU : y ∈ U := mem_connectedComponentIn ⟨hy, hc⟩
  have hclX : closure U ⊆ orderedSimplex d :=
    closure_minimal (fun z hz => (connectedComponentIn_subset _ _ hz).1) (oS_closed d)
  have hK : IsCompact (closure U) := (oS_compact d).of_isClosed_subset isClosed_closure hclX
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨y, subset_closure hyU⟩
    (Fβ_continuous d β).continuousOn
  have hFp : c < Fβ β p := lt_of_lt_of_le hc (hmax (subset_closure hyU))
  obtain ⟨r, hr, hsub⟩ := ball_sub_U β c y p hp hFp
  have hpX := hclX hp
  have hpU : p ∈ U := hsub ⟨Metric.mem_ball_self hr, hpX⟩
  have hloc : IsLocalMaxOn (Fβ β) (orderedSimplex d) p := by
    have : Metric.ball p r ∩ orderedSimplex d ∈ 𝓝[orderedSimplex d] p :=
      Set.inter_comm _ _ ▸ inter_mem_nhdsWithin _ (Metric.ball_mem_nhds p hr)
    filter_upwards [this] with z hz
    exact hmax (subset_closure (hsub hz))
  have := huniq p ⟨hpX, hloc⟩
  rw [← this]; exact hpU

theorem near_nhds {d : ℕ} (x : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    {z : Fin d → ℝ | ∑ j, |x j - z j| < δ} ∈ 𝓝 x := by
  have hc : Continuous fun z : Fin d → ℝ => ∑ j, |x j - z j| := by fun_prop
  have ho : IsOpen {z : Fin d → ℝ | ∑ j, |x j - z j| < δ} := isOpen_lt hc continuous_const
  exact ho.mem_nhds (by simp [hδ])

theorem rtg_symm {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

end D8ChainAux

open MFInterchange D8ChainAux

theorem solution (d : ℕ) (β : ℝ) (m : Fin d → ℝ)
    (huniq : ∀ p ∈ localMaxSet d β, p = m) (y : Fin d → ℝ) (hy : y ∈ orderedSimplex d)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Relation.ReflTransGen (fun a b : Fin d → ℝ => a ∈ orderedSimplex d ∧ b ∈ orderedSimplex d ∧
      Fβ β y - ε < Fβ β a ∧ Fβ β y - ε < Fβ β b ∧ ∑ j, |a j - b j| < δ) y m := by
  set c := Fβ β y - ε
  have hc : c < Fβ β y := by simp only [c]; linarith
  set U := connectedComponentIn (S d β c) y
  have hyU : y ∈ U := mem_connectedComponentIn ⟨hy, hc⟩
  have hmU : m ∈ U := m_mem_U β m huniq y hy c hc
  have hUS : ∀ z ∈ U, z ∈ S d β c := fun z hz => connectedComponentIn_subset _ _ hz
  refine isPreconnected_connectedComponentIn.induction₂ _ ?_ ?_ ?_ hyU hmU
  · intro x hx
    filter_upwards [nhdsWithin_le_nhds (near_nhds x δ hδ), self_mem_nhdsWithin] with z hz hzU
    exact Relation.ReflTransGen.single
      ⟨(hUS x hx).1, (hUS z hzU).1, (hUS x hx).2, (hUS z hzU).2, hz⟩
  · intro a b c _ _ _ h1 h2
    exact h1.trans h2
  · intro a b _ _ h
    refine rtg_symm ?_ h
    intro u v huv
    obtain ⟨h1, h2, h3, h4, h5⟩ := huv
    refine ⟨h2, h1, h4, h3, ?_⟩
    simpa only [abs_sub_comm] using h5
