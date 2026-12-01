-- Prove2me | solution 1 for SmallGainISS.OmegaPath.proposition_8_10
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:14:59.835439+00:00
-- url     : https://prove2.me/submissions/5b88e67f-7b1f-43b0-8611-15025f59711e

import Definitions.hex_50.hex_c4.Def_SmallGainISS_OmegaPath_GainOperator
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point


open scoped NNReal
open Filter Topology
namespace SmallGainISS.OmegaPath

/-- Proposition 8.10 (p. 23), with the hypothesis read as (SGC): `T(s) ≱ s` for all `s ≠ 0`
(the printed "for all `s ∈ ℝⁿ₊`" fails at `s = 0`). For `T` monotone and continuous on
`ℝⁿ₊`, `n ≥ 1`, the set `Ω(T) ∩ S_r` is nonempty for every `r > 0`. -/
theorem _root_.solution {n : ℕ} (hn : 0 < n) (T : (Fin n → ℝ≥0) → (Fin n → ℝ≥0))
    (hmono : Monotone T) (hcont : Continuous T) (hsgc : SGC T) :
    ∀ r : ℝ≥0, 0 < r → (SmallGainISS.Lyapunov.Omega T ∩ sphereOne n r).Nonempty := by
  classical
  intro r hr
  let e : Fin n := ⟨0,hn⟩
  let I : Finset (Fin n) := Finset.univ
  have hnI : I.Nonempty := ⟨e,Finset.mem_univ _⟩
  let Q := stdSimplex ℝ (Fin n)
  have hQ : Q.Nonempty := ⟨_,single_mem_stdSimplex ℝ e⟩
  let X (u : Fin n → ℝ) (i : Fin n) : ℝ≥0 := Real.toNNReal ((r:ℝ) * u i)
  have hX : Continuous X := continuous_pi fun i =>
    continuous_real_toNNReal.comp (continuous_const.mul (continuous_apply i))
  have hco (u : Fin n → ℝ) (hu : u ∈ Q) (i : Fin n) : (X u i : ℝ) = (r : ℝ) * u i :=
    Real.coe_toNNReal _ (mul_nonneg r.2 (hu.1 i))
  have hTx (i : Fin n) : Continuous (fun u => (T (X u) i : ℝ)) :=
    NNReal.continuous_coe.comp ((continuous_apply i).comp (hcont.comp hX))
  have hsum (u : Fin n → ℝ) (hu : u ∈ Q) : oneNorm (X u) = r := by
    apply NNReal.coe_injective
    simp only [oneNorm,NNReal.coe_sum,hco u hu,← Finset.mul_sum,hu.2,mul_one]
  let g (u : Fin n → ℝ) (i : Fin n) := (X u i : ℝ) - (T (X u) i : ℝ)
  let gap (u : Fin n → ℝ) := I.sup' hnI (g u)
  have hgap : Continuous gap := Continuous.finset_sup'_apply hnI (fun i _ =>
    (NNReal.continuous_coe.comp ((continuous_apply i).comp hX)).sub (hTx i))
  have hpos (u : Fin n → ℝ) (hu : u ∈ Q) : 0 < gap u := by
    have hne : X u ≠ 0 := by
      intro hx
      have hh := hsum u hu
      simp [hx,oneNorm] at hh
      exact hr.ne' hh.symm
    have ht : ¬ ∀ i, X u i ≤ T (X u) i := hsgc (X u) hne
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    have hg : 0 < g u i := sub_pos.mpr (NNReal.coe_lt_coe.mpr hi)
    exact hg.trans_le (Finset.le_sup' (g u) (Finset.mem_univ i))
  obtain ⟨u0,hu0,hmin⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn hQ hgap.continuousOn
  let eps := gap u0 / 2
  have heps : 0 < eps := half_pos (hpos u0 hu0)
  let Y (u : Fin n → ℝ) (i : Fin n) := (T (X u) i : ℝ) + eps
  have hY (u : Fin n → ℝ) (i : Fin n) : 0 < Y u i := add_pos_of_nonneg_of_pos (T (X u) i).2 heps
  let S (u : Fin n → ℝ) : ℝ := ∑ i, Y u i
  have hS (u : Fin n → ℝ) : 0 < S u :=
    (hY u e).trans_le (Finset.single_le_sum (f := Y u) (fun i _ => (hY u i).le) (Finset.mem_univ _))
  have hYc (i : Fin n) : Continuous (fun u => Y u i) := (hTx i).add continuous_const
  have hSc : Continuous S := continuous_finsetSum _ (fun i _ => hYc i)
  let f (u : Fin n → ℝ) : Fin n → ℝ := fun i => Y u i / S u
  have hf : Continuous f := continuous_pi fun i => (hYc i).div hSc (fun u => (hS u).ne')
  have hfQ : Set.MapsTo f Q Q := fun u _ =>
    ⟨fun i => (div_pos (hY u i) (hS u)).le,by simp only [f,← Finset.sum_div]; exact div_self (hS u).ne'⟩
  obtain ⟨u,hu,hu'⟩ := AGT.brouwer_fixed_point (convex_stdSimplex ℝ (Fin n))
    (isCompact_stdSimplex ℝ (Fin n)) hQ f hf.continuousOn hfQ
  have heq (i : Fin n) : (T (X u) i : ℝ) + eps = u i * S u :=
    (div_eq_iff (hS u).ne').mp (congrFun hu' i)
  have hlam : S u < (r : ℝ) := by
    by_contra! h
    have hg : gap u ≤ eps := Finset.sup'_le hnI (g u) (fun i _ => by
      have hmul := mul_le_mul_of_nonneg_left h (hu.1 i)
      dsimp [g]
      rw [hco u hu]
      linarith only [hmul,heq i,show (r:ℝ)*u i = u i*(r:ℝ) from mul_comm _ _])
    have hh := hmin hu
    change gap u0 ≤ gap u at hh
    dsimp [eps] at heps hg
    linarith
  refine ⟨X u,?_,hsum u hu⟩
  intro i
  apply NNReal.coe_lt_coe.mp
  rw [hco u hu]
  have h := mul_le_mul_of_nonneg_left hlam.le (hu.1 i)
  linarith only [h,heq i,heps,show (r:ℝ)*u i = u i*(r:ℝ) from mul_comm _ _]


end SmallGainISS.OmegaPath
