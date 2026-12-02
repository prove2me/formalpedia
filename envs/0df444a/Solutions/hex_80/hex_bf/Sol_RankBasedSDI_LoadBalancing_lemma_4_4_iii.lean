-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_4_iii
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:46:28.234966+00:00
-- url     : https://prove2.me/submissions/1651b4e2-4dc5-4e3a-aa2e-a8fcc42b8a11

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_c8.hex_65.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_i
import Theorems.hex_d7.hex_cc.Thm_RankBasedSDI_LoadBalancing_eq_4_5
import Theorems.hex_f1.hex_97.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Phat
import Theorems.hex_6d.hex_6d.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Mhat
import Theorems.hex_81.hex_47.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Uhat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_lem44iii
open RankBasedSDI.LoadBalancing

theorem modulus_mono {m : ℕ} (f : ℝ → Fin m → ℝ) (t : ℝ) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    modulus f t δ₁ ≤ modulus f t δ₂ := by
  unfold modulus
  exact iSup_mono fun u => iSup_mono fun s => iSup_le fun hh =>
    le_iSup_of_le (⟨hh.1, hh.2.1, hh.2.2.trans h⟩ : u ∈ Set.Icc 0 t ∧ s ∈ Set.Icc 0 t ∧ |u - s| ≤ δ₂) le_rfl

/-- C-tightness transfers along a pathwise domination by a constant multiple. -/
theorem ctight_of_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m' : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (U : ℕ → Ω → ℝ → Fin m' → ℝ) (c : ℕ) (hc : 0 < c)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, 0 < δ →
      supDist (Z n ω) (fun _ _ => 0) t ≤ c * supDist (U n ω) (fun _ _ => 0) t ∧
      modulus (Z n ω) t δ ≤ c * modulus (U n ω) t δ)
    (hU : IsCTight P U) : IsCTight P Z := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  constructor
  · intro t ht η hη
    obtain ⟨K, hK⟩ := hU.1 t ht η hη
    refine ⟨c * max K 0, ?_⟩
    filter_upwards [hK] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hdom n] with ω hω
    intro hlt
    have h1 := (hω t ht 1 one_pos).1
    have hlt' : ENNReal.ofReal (c * max K 0) < supDist (Z n ω) (fun _ _ => 0) t := hlt
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_natCast] at hlt'
    have h2 := lt_of_lt_of_le hlt' h1
    rw [ENNReal.mul_lt_mul_iff_right hc0 hct] at h2
    show ENNReal.ofReal K < supDist (U n ω) (fun _ _ => 0) t
    calc ENNReal.ofReal K ≤ ENNReal.ofReal (max K 0) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ < _ := h2
  · intro t ht ε hε η hη
    obtain ⟨δ, hδ, hK⟩ := hU.2 t ht (ε / c) (by positivity) η hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hK] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hdom n] with ω hω
    intro hlt
    have hlt' : ENNReal.ofReal ε < modulus (Z n ω) t δ := hlt
    have h1 := (hω t ht δ hδ).2
    have h2 := lt_of_lt_of_le hlt' h1
    have e : ENNReal.ofReal ε = c * ENNReal.ofReal (ε / c) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg c)]
      congr 1
      have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      field_simp
    rw [e, ENNReal.mul_lt_mul_iff_right hc0 hct] at h2
    exact h2

/-- C-tightness is preserved under pathwise domination by a sum. -/
theorem ctight_of_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m1 m2 : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (U : ℕ → Ω → ℝ → Fin m1 → ℝ) (V : ℕ → Ω → ℝ → Fin m2 → ℝ)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, 0 < δ →
      supDist (Z n ω) (fun _ _ => 0) t ≤
        supDist (U n ω) (fun _ _ => 0) t + supDist (V n ω) (fun _ _ => 0) t ∧
      modulus (Z n ω) t δ ≤ modulus (U n ω) t δ + modulus (V n ω) t δ)
    (hU : IsCTight P U) (hV : IsCTight P V) : IsCTight P Z := by
  have hhalf : ∀ x : ℝ, 0 < x → ENNReal.ofReal (x / 2) + ENNReal.ofReal (x / 2) = ENNReal.ofReal x := by
    intro x hx
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  constructor
  · intro t ht η hη
    obtain ⟨K1, hK1⟩ := hU.1 t ht (η / 2) (by positivity)
    obtain ⟨K2, hK2⟩ := hV.1 t ht (η / 2) (by positivity)
    refine ⟨max K1 0 + max K2 0, ?_⟩
    filter_upwards [hK1, hK2] with n h1 h2
    calc P {ω | ENNReal.ofReal (max K1 0 + max K2 0) < supDist (Z n ω) (fun _ _ => 0) t}
        ≤ P ({ω | ENNReal.ofReal K1 < supDist (U n ω) (fun _ _ => 0) t} ∪
            {ω | ENNReal.ofReal K2 < supDist (V n ω) (fun _ _ => 0) t}) := by
          refine measure_mono_ae ?_
          filter_upwards [hdom n] with ω hω
          intro hlt
          have hlt' : ENNReal.ofReal (max K1 0 + max K2 0) < supDist (Z n ω) (fun _ _ => 0) t :=
            hlt
          by_contra hcon
          change ¬ (_ ∨ _) at hcon
          simp only [not_or] at hcon
          have hc1 : supDist (U n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal K1 := not_lt.1 hcon.1
          have hc2 : supDist (V n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal K2 := not_lt.1 hcon.2
          have h3 : supDist (Z n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal (max K1 0 + max K2 0) := by
            rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
            refine (hω t ht 1 one_pos).1.trans (add_le_add (hc1.trans ?_) (hc2.trans ?_))
            · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
            · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          exact absurd hlt' (not_lt.2 h3)
      _ ≤ P {ω | ENNReal.ofReal K1 < supDist (U n ω) (fun _ _ => 0) t} +
            P {ω | ENNReal.ofReal K2 < supDist (V n ω) (fun _ _ => 0) t} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal η := hhalf η hη
  · intro t ht ε hε η hη
    obtain ⟨δ1, hδ1, hK1⟩ := hU.2 t ht (ε / 2) (by positivity) (η / 2) (by positivity)
    obtain ⟨δ2, hδ2, hK2⟩ := hV.2 t ht (ε / 2) (by positivity) (η / 2) (by positivity)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
    filter_upwards [hK1, hK2] with n h1 h2
    calc P {ω | ENNReal.ofReal ε < modulus (Z n ω) t (min δ1 δ2)}
        ≤ P ({ω | ENNReal.ofReal (ε / 2) < modulus (U n ω) t δ1} ∪
            {ω | ENNReal.ofReal (ε / 2) < modulus (V n ω) t δ2}) := by
          refine measure_mono_ae ?_
          filter_upwards [hdom n] with ω hω
          intro hlt
          have hlt' : ENNReal.ofReal ε < modulus (Z n ω) t (min δ1 δ2) := hlt
          by_contra hcon
          change ¬ (_ ∨ _) at hcon
          simp only [not_or] at hcon
          have hc1 : modulus (U n ω) t δ1 ≤ ENNReal.ofReal (ε / 2) := not_lt.1 hcon.1
          have hc2 : modulus (V n ω) t δ2 ≤ ENNReal.ofReal (ε / 2) := not_lt.1 hcon.2
          have h3 : modulus (Z n ω) t (min δ1 δ2) ≤ ENNReal.ofReal ε := by
            rw [← hhalf ε hε]
            refine (hω t ht _ (lt_min hδ1 hδ2)).2.trans (add_le_add ?_ ?_)
            · exact (modulus_mono _ t (min_le_left _ _)).trans hc1
            · exact (modulus_mono _ t (min_le_right _ _)).trans hc2
          exact absurd hlt' (not_lt.2 h3)
      _ ≤ P {ω | ENNReal.ofReal (ε / 2) < modulus (U n ω) t δ1} +
            P {ω | ENNReal.ofReal (ε / 2) < modulus (V n ω) t δ2} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal η := hhalf η hη

theorem cadlag_sub_cont (f g : ℝ → ℝ) (hf : IsCadlag f) (hg : ContinuousOn g (Set.Ici 0)) :
    IsCadlag (fun s => f s - g s) := by
  constructor
  · intro t ht
    exact (hf.1 t ht).sub ((hg t ht).mono (Set.Ici_subset_Ici.2 ht))
  · intro t ht
    obtain ⟨l, hl⟩ := hf.2 t ht
    refine ⟨l - g t, hl.sub ?_⟩
    have h1 : Set.Ici (0 : ℝ) ∈ 𝓝[<] t := mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht)
    exact ((hg t ht.le).tendsto).mono_left (nhdsWithin_le_of_mem h1)

theorem cadlag_div (f : ℝ → ℝ) (c : ℝ) (hf : IsCadlag f) : IsCadlag (fun s => f s / c) :=
  ⟨fun t ht => (hf.1 t ht).div_const c, fun t ht =>
    let ⟨l, hl⟩ := hf.2 t ht; ⟨l / c, hl.div_const c⟩⟩

/-- Pathwise consequences of `(X̂, L̂) = Γ(Û)` and the bounds (4.5). -/
theorem path_bounds {N : ℕ} (U L X : ℝ → Fin N → ℝ) (hX : ∀ i, IsCadlag (fun s => X s i))
    (hL : ∀ i, IsC0Up (fun s => L s i))
    (hXUL : ∀ i, ∀ s : ℝ, 0 ≤ s → X s i = U s i + L s i)
    (hLreg : ∀ i, ∀ s : ℝ, 0 ≤ s → L s i = skorokhodReg (fun r => U r i) s)
    (t δ : ℝ) (ht : 0 ≤ t) (hδ : 0 < δ) :
    (supDist L (fun _ _ => 0) t ≤ ((N + 1 : ℕ) : ℝ≥0∞) * supDist U (fun _ _ => 0) t ∧
      modulus L t δ ≤ ((N + 1 : ℕ) : ℝ≥0∞) * modulus U t δ) ∧
    (supDist X (fun _ _ => 0) t ≤ supDist U (fun _ _ => 0) t + supDist L (fun _ _ => 0) t ∧
      modulus X t δ ≤ modulus U t δ + modulus L t δ) := by
  set y : Fin N → ℝ → ℝ := fun i s => X s i - L s i with hy
  have hyc : ∀ i, IsCadlag (y i) := fun i => cadlag_sub_cont _ _ (hX i) (hL i).1
  have hyU : ∀ i, ∀ s : ℝ, 0 ≤ s → y i s = U s i := by
    intro i s hs; simp only [hy]; rw [hXUL i s hs]; ring
  have hreg : ∀ i, ∀ s : ℝ, 0 ≤ s → skorokhodReg (y i) s = L s i := by
    intro i s hs
    rw [hLreg i s hs]
    unfold skorokhodReg
    congr 1
    exact Set.image_congr fun r hr => by rw [hyU i r hr.1]
  have hL0 : ∀ i, ∀ s : ℝ, 0 ≤ s → 0 ≤ L s i := by
    intro i s hs
    have := (hL i).2.1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
    have h0 := (hL i).2.2
    simp only at this h0
    linarith
  have hsup1 : ∀ i, ∀ s : ℝ, s ≤ t →
      supDist (fun s (_ : Fin 1) => y i s) (fun _ _ => 0) s ≤ supDist U (fun _ _ => 0) t := by
    intro i s hst
    unfold supDist
    refine iSup₂_le fun r hr => ?_
    refine le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
      ENNReal.ofReal (∑ j, |U r j - 0|)) r ⟨hr.1, hr.2.trans hst⟩ (ENNReal.ofReal_le_ofReal ?_)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_zero]
    rw [hyU i r hr.1]
    exact Finset.single_le_sum (f := fun j => |U r j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hmod1 : ∀ i, modulus (fun s (_ : Fin 1) => y i s) t δ ≤ modulus U t δ := by
    intro i
    unfold modulus
    refine iSup_mono fun u => iSup_mono fun s => iSup_mono fun h => ENNReal.ofReal_le_ofReal ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hyU i u h.1.1, hyU i s h.2.1.1]
    exact Finset.single_le_sum (f := fun j => |U u j - U s j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hNle : ∀ a : ℝ≥0∞, (N : ℝ≥0∞) * a ≤ ((N + 1 : ℕ) : ℝ≥0∞) * a := fun a =>
    mul_le_mul_left (by exact_mod_cast Nat.le_succ N) a
  have hLsup : supDist L (fun _ _ => 0) t ≤ ((N + 1 : ℕ) : ℝ≥0∞) * supDist U (fun _ _ => 0) t := by
    refine le_trans ?_ (hNle _)
    unfold supDist
    refine iSup₂_le fun s hs => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    calc ∑ i, ENNReal.ofReal |L s i - 0|
        ≤ ∑ _i : Fin N, ⨆ (s : ℝ) (_ : s ∈ Set.Icc 0 t), ENNReal.ofReal (∑ j, |U s j - 0|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sub_zero, abs_of_nonneg (hL0 i s hs.1), ← hreg i s hs.1]
          exact ((eq_4_5 (y i) (hyc i) s 1 hs.1 one_pos).1).trans (hsup1 i s hs.2)
      _ = N * ⨆ (s : ℝ) (_ : s ∈ Set.Icc 0 t), ENNReal.ofReal (∑ j, |U s j - 0|) := by
          simp
  have hLmod : modulus L t δ ≤ ((N + 1 : ℕ) : ℝ≥0∞) * modulus U t δ := by
    refine le_trans ?_ (hNle _)
    conv_lhs => unfold modulus
    refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    calc ∑ i, ENNReal.ofReal |L u i - L s i| ≤ ∑ _i : Fin N, modulus U t δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← hreg i u h.1.1, ← hreg i s h.2.1.1]
          have h1 : ENNReal.ofReal |skorokhodReg (y i) u - skorokhodReg (y i) s| ≤
              modulus (fun s (_ : Fin 1) => skorokhodReg (y i) s) t δ := by
            have : ENNReal.ofReal (∑ _k : Fin 1, |skorokhodReg (y i) u - skorokhodReg (y i) s|) ≤
                modulus (fun s (_ : Fin 1) => skorokhodReg (y i) s) t δ := by
              unfold modulus
              exact le_iSup_of_le u (le_iSup_of_le s (le_iSup_of_le h le_rfl))
            simpa using this
          exact h1.trans (((eq_4_5 (y i) (hyc i) t δ ht hδ).2).trans (hmod1 i))
      _ = N * modulus U t δ := by simp
  refine ⟨⟨hLsup, hLmod⟩, ?_, ?_⟩
  · unfold supDist
    refine iSup₂_le fun s hs => ?_
    have e : ∑ i, |X s i - 0| ≤ ∑ i, |U s i - 0| + ∑ i, |L s i - 0| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hXUL i s hs.1, sub_zero, sub_zero, sub_zero]
      exact abs_add_le _ _
    refine (ENNReal.ofReal_le_ofReal e).trans ?_
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact add_le_add (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
        ENNReal.ofReal (∑ j, |U r j - 0|)) s hs le_rfl)
      (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
        ENNReal.ofReal (∑ j, |L r j - 0|)) s hs le_rfl)
  · conv_lhs => unfold modulus
    refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
    have e : ∑ i, |X u i - X s i| ≤ ∑ i, |U u i - U s i| + ∑ i, |L u i - L s i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hXUL i u h.1.1, hXUL i s h.2.1.1]
      calc |U u i + L u i - (U s i + L s i)| = |(U u i - U s i) + (L u i - L s i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    refine (ENNReal.ofReal_le_ofReal e).trans ?_
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    refine add_le_add ?_ ?_
    · unfold modulus; exact le_iSup_of_le u (le_iSup_of_le s (le_iSup_of_le h le_rfl))
    · unfold modulus; exact le_iSup_of_le u (le_iSup_of_le s (le_iSup_of_le h le_rfl))

end Aux_RankBasedSDI_lem44iii

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_lem44iii in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) :
    IsCTight S.P (Phat S) ∧ IsCTight S.P (Lhat S) ∧ IsCTight S.P (Xhat S) ∧
      UocInProb S.P (Mhat S) (fun _ _ => 0) := by
  have hU := lemma_4_4_iii_Uhat S H μ₀ hIC
  have hpath : ∀ n, ∀ᵐ ω ∂S.P, ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, 0 < δ →
      (supDist (Lhat S n ω) (fun _ _ => 0) t ≤
          ((N + 1 : ℕ) : ℝ≥0∞) * supDist (Uhat H n ω) (fun _ _ => 0) t ∧
        modulus (Lhat S n ω) t δ ≤ ((N + 1 : ℕ) : ℝ≥0∞) * modulus (Uhat H n ω) t δ) ∧
      (supDist (Xhat S n ω) (fun _ _ => 0) t ≤
          supDist (Uhat H n ω) (fun _ _ => 0) t + supDist (Lhat S n ω) (fun _ _ => 0) t ∧
        modulus (Xhat S n ω) t δ ≤ modulus (Uhat H n ω) t δ + modulus (Lhat S n ω) t δ) := by
    intro n
    have h := ae_all_iff.2 (fun i => lemma_4_4_i S H n i)
    filter_upwards [h] with ω hω
    intro t ht δ hδ
    exact path_bounds (Uhat H n ω) (Lhat S n ω) (Xhat S n ω)
      (fun i => cadlag_div _ _ (S.X_cadlag n i ω)) (fun i => (hω i).2.1)
      (fun i s hs => (hω i).1 s hs) (fun i s hs => ((hω i).2.2.2 s hs).2) t δ ht hδ
  have hL : IsCTight S.P (Lhat S) :=
    ctight_of_dom S.P (Lhat S) (Uhat H) (N + 1) (Nat.succ_pos N)
      (fun n => (hpath n).mono fun ω hω t ht δ hδ => (hω t ht δ hδ).1) hU
  have hX : IsCTight S.P (Xhat S) :=
    ctight_of_add S.P (Xhat S) (Uhat H) (Lhat S)
      (fun n => (hpath n).mono fun ω hω t ht δ hδ => (hω t ht δ hδ).2) hU hL
  exact ⟨lemma_4_4_iii_Phat S H, hL, hX, lemma_4_4_iii_Mhat S H⟩
