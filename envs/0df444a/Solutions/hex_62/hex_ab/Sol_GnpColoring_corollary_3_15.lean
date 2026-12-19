-- Prove2me | solution 1 for GnpColoring.corollary_3_15
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-19T09:21:03.633491+00:00
-- url     : https://prove2.me/submissions/4a4897d1-aee0-4686-b44c-2ecdfed5ecf6

import Mathlib
import Definitions.hex_31.hex_bb.Def_GnpColoring_accelSingle
import Definitions.hex_9f.hex_1b.Def_GnpColoring_blockLap
import Definitions.hex_44.hex_21.Def_GnpColoring_portGrad
import Definitions.hex_73.hex_6e.Def_GnpColoring_recolorGrad
import Definitions.hex_ee.hex_59.Def_GnpColoring_ports
import Definitions.hex_e8.hex_f3.Def_GnpColoring_portOf
import Definitions.hex_71.hex_d3.Def_GnpColoring_extBoundary
import Definitions.hex_cd.hex_1f.Def_GnpColoring_blocks
import Definitions.hex_73.hex_67.Def_GnpColoring_IsValidPartition
import Definitions.hex_dd.hex_c0.Def_GnpColoring_IsFeasible
import Definitions.hex_92.hex_f1.Def_GnpColoring_PortCovBound
import Definitions.hex_c2.hex_02.Def_GnpColoring_expect
import Definitions.hex_65.hex_cb.Def_GnpColoring_alphaW
import Definitions.hex_1a.hex_05.Def_GnpColoring_deltaBar
import Definitions.hex_61.hex_6a.Def_mm_spectral

open scoped Classical
open Finset

namespace GnpColoring

private lemma properColoringDist_nonneg315 {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 ≤ MarkovMixing.properColoringDist G q x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs
  · positivity
  · rfl

private lemma properColoringDist_pos_iff315 {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 < MarkovMixing.properColoringDist G q x ↔ MarkovMixing.IsProperColoring G x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      have hcard : 0 < Fintype.card {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} :=
        Fintype.card_pos_iff.mpr ⟨⟨x, h⟩⟩
      positivity
  · constructor
    · intro hlt; linarith
    · intro hx; exact False.elim (h hx)

private lemma properColoringDist_eq_of_proper315 {n q : ℕ} (G : SimpleGraph (Fin n))
    {x y : Fin n → Fin q} (hx : MarkovMixing.IsProperColoring G x) (hy : MarkovMixing.IsProperColoring G y) :
    MarkovMixing.properColoringDist G q x = MarkovMixing.properColoringDist G q y := by
  simp [MarkovMixing.properColoringDist, hx, hy]

private lemma blockOf_mem_of_mem315 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {v u w : Fin n} (hu : u ∈ blockOf G S v) (hw : w ∉ S) (hadj : G.Adj u w) :
    w ∈ blockOf G S v := by
  simp only [blockOf, mem_filter, mem_univ, true_and] at hu ⊢
  rcases hu with ⟨hv, p, hp⟩
  refine ⟨hv, p.concat hadj, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
  rcases hz with hzp | rfl
  · exact hp z hzp
  · exact hw

private lemma mem_blocks_adj_mem315 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) {u w : Fin n} (hu : u ∈ B) (hw : w ∉ S)
    (hadj : G.Adj u w) : w ∈ B := by
  rw [blocks, mem_image] at hB
  rcases hB with ⟨v, _, rfl⟩
  exact blockOf_mem_of_mem315 G S hu hw hadj

private lemma extBoundary_subset_S {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) : extBoundary G B ⊆ S := by
  intro s hs
  rw [extBoundary, mem_filter] at hs
  rcases hs with ⟨_, hsB, u, huB, hadj⟩
  by_contra hsS
  exact hsB (mem_blocks_adj_mem315 G S hB huB hsS hadj.symm)

private lemma deg_le_deltaBar_of_gb315 {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C : ℝ} (hd : 0 < d) (hA : 0 < A) (hα : 1 < alphaW C d)
    {v : Fin n} (hv : v ∈ globalBreakpoints G d η A C) :
    (G.degree v : ℝ) ≤ deltaBar d η := by
  rw [globalBreakpoints, mem_filter] at hv
  have h0 := hv.2 0 v SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp)
  simp only [SimpleGraph.Walk.support_nil, List.map_singleton, List.prod_singleton] at h0
  by_contra hgt
  push Not at hgt
  have hvw : vertexWeight G d η A C v = alphaW C d ^ A * (G.degree v : ℝ) / d := by
    simp [vertexWeight, not_le.mpr hgt]
  have hd_lt : d < (G.degree v : ℝ) := by
    have hpow : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd _
    have : deltaBar d η = d + d ^ ((1 : ℝ) / 2 + η) := rfl
    linarith
  have h1 : 1 < alphaW C d ^ A := Real.one_lt_rpow hα hA
  have h2 : 1 < (G.degree v : ℝ) / d := (one_lt_div hd).mpr hd_lt
  have h3 : 1 < alphaW C d ^ A * ((G.degree v : ℝ) / d) := one_lt_mul_of_lt_of_le h1 h2.le
  rw [mul_div_assoc] at hvw
  linarith

private lemma deg_le_deltaBar_of_port {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D : ℝ} (S : Finset (Fin n)) (hd : 0 < d) (hA1 : 1 ≤ A) (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) {ρ : Fin n} (hρ : ρ ∈ ports G B) :
    (G.degree ρ : ℝ) ≤ deltaBar d η := by
  rw [ports, mem_filter] at hρ
  rcases hρ with ⟨hρB, s, hs_ext, hadj⟩
  have hsS : s ∈ S := extBoundary_subset_S G S hB hs_ext
  have hs_gb : s ∈ globalBreakpoints G d η A C := hS.2.1 hsS
  have hs_deg : (G.degree s : ℝ) ≤ deltaBar d η :=
    deg_le_deltaBar_of_gb315 G hd (by linarith) hα hs_gb
  have hws : vertexWeight G d η A C s = (alphaW C d)⁻¹ := by
    simp [vertexWeight, hs_deg]
  have hs_ne_ρ : s ≠ ρ := G.ne_of_adj hadj.symm
  let p : G.Walk s ρ := SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil
  have hp_path : p.IsPath := by
    refine SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil ?_
    simp [hs_ne_ρ]
  rw [globalBreakpoints, mem_filter] at hs_gb
  have h1 := hs_gb.2 1 ρ p hp_path (by simp [p])
  simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
  by_contra hgt
  push Not at hgt
  have hwρ : vertexWeight G d η A C ρ = alphaW C d ^ A * (G.degree ρ : ℝ) / d := by
    simp [vertexWeight, not_le.mpr hgt]
  have hpow_ge : alphaW C d ≤ alphaW C d ^ A := by
    calc alphaW C d = alphaW C d ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ alphaW C d ^ A := Real.rpow_le_rpow_of_exponent_le hα.le hA1
  have hd_lt : d < (G.degree ρ : ℝ) := by
    have hpow : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd _
    have : deltaBar d η = d + d ^ ((1 : ℝ) / 2 + η) := rfl
    linarith
  have hdiv_gt : 1 < (G.degree ρ : ℝ) / d := (one_lt_div hd).mpr hd_lt
  have hprod : vertexWeight G d η A C s * vertexWeight G d η A C ρ =
      ((alphaW C d)⁻¹ * alphaW C d ^ A) * ((G.degree ρ : ℝ) / d) := by
    rw [hws, hwρ]; ring
  have hα_ge : 1 ≤ (alphaW C d)⁻¹ * alphaW C d ^ A := by
    rw [inv_mul_eq_div, one_le_div (by linarith)]
    exact hpow_ge
  have hgt1 : 1 < ((alphaW C d)⁻¹ * alphaW C d ^ A) * ((G.degree ρ : ℝ) / d) :=
    lt_of_lt_of_le hdiv_gt (le_mul_of_one_le_left (by positivity) hα_ge)
  linarith

private lemma isProper_update_iff315 {n q : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n)
    {x : Fin n → Fin q} (hx : MarkovMixing.IsProperColoring G x) (c : Fin q) :
    MarkovMixing.IsProperColoring G (Function.update x s c) ↔ ∀ u, G.Adj s u → x u ≠ c := by
  constructor
  · intro h u hu
    have hus : u ≠ s := (G.ne_of_adj hu).symm
    have h1 := h s u hu
    rw [Function.update_self, Function.update_of_ne hus] at h1
    exact h1.symm
  · intro hc a b hadj
    by_cases has : a = s
    · subst has
      have hba : b ≠ a := (G.ne_of_adj hadj).symm
      rw [Function.update_self, Function.update_of_ne hba]
      exact (hc b hadj).symm
    · by_cases hbs : b = s
      · subst hbs
        rw [Function.update_self, Function.update_of_ne has]
        exact hc a hadj.symm
      · rw [Function.update_of_ne has, Function.update_of_ne hbs]
        exact hx a b hadj

private lemma availCount_ge_q_sub_deg315 {n q : ℕ} (G : SimpleGraph (Fin n))
    (σ : Fin n → Fin q) (s : Fin n) :
    (q : ℝ) - (G.degree s : ℝ) ≤ (availCount G σ s : ℝ) := by
  have hcompl : (univ : Finset (Fin q)) \ (G.neighborFinset s).image σ ⊆
      univ.filter (fun c : Fin q => ∀ u, G.Adj s u → σ u ≠ c) := by
    intro c hc
    rw [mem_sdiff, mem_image] at hc
    rw [mem_filter]
    refine ⟨hc.1, fun u hu heq => hc.2 ⟨u, (G.mem_neighborFinset s u).mpr hu, heq⟩⟩
  have hle := card_le_card hcompl
  have hsdiff : q - ((G.neighborFinset s).image σ).card ≤
      ((univ : Finset (Fin q)) \ (G.neighborFinset s).image σ).card := by
    have h1 := card_sdiff_add_card_inter (univ : Finset (Fin q)) ((G.neighborFinset s).image σ)
    rw [univ_inter, card_fin] at h1
    omega
  have him : ((G.neighborFinset s).image σ).card ≤ G.degree s := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using
      (card_image_le (f := σ) (s := G.neighborFinset s))
  have hnat : q ≤ availCount G σ s + G.degree s := by
    have hle' : ((univ : Finset (Fin q)) \ (G.neighborFinset s).image σ).card ≤ availCount G σ s := by
      dsimp [availCount]
      convert hle using 2
    omega
  have hcast : (q : ℝ) ≤ (availCount G σ s : ℝ) + (G.degree s : ℝ) := by exact_mod_cast hnat
  linarith

private lemma cavityProb_le_inv_a {n q : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D : ℝ} (S : Finset (Fin n)) (hd : 0 < d) (hA1 : 1 ≤ A) (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) {ρ : Fin n} (hρ : ρ ∈ ports G B)
    (ha_pos : 0 < (q : ℝ) - deltaBar d η) (c : Fin q) {x : Fin n → Fin q}
    (hx : 0 < MarkovMixing.properColoringDist G q x) :
    cavityProb (MarkovMixing.properColoringDist G q) B ρ c x ≤ ((q : ℝ) - deltaBar d η)⁻¹ := by
  set μ := MarkovMixing.properColoringDist G q
  have hdeg := deg_le_deltaBar_of_port G S hd hA1 hα hS hB hρ
  have ha_le : ∀ σ : Fin n → Fin q, (q : ℝ) - deltaBar d η ≤ (availCount G σ ρ : ℝ) := fun σ => by
    have h1 := availCount_ge_q_sub_deg315 G σ ρ
    linarith
  have hρB : ρ ∈ B := by
    rw [ports, mem_filter] at hρ
    exact hρ.1
  let F := univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w)
  let F_prop := F.filter (fun z => MarkovMixing.IsProperColoring G z)
  have hF_prop_ne : F_prop.Nonempty :=
    ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩,
      (properColoringDist_pos_iff315 G x).mp hx⟩⟩
  have hZ_eq : (∑ z ∈ F, μ z) = (F_prop.card : ℝ) * μ x := by
    have hterm : ∀ z ∈ F, μ z = if MarkovMixing.IsProperColoring G z then μ x else 0 := fun z _ => by
      by_cases hz : MarkovMixing.IsProperColoring G z
      · rw [if_pos hz]
        exact properColoringDist_eq_of_proper315 G hz ((properColoringDist_pos_iff315 G x).mp hx)
      · rw [if_neg hz]
        dsimp only [μ, MarkovMixing.properColoringDist]; rw [if_neg hz]
    rw [sum_congr rfl hterm, ← sum_filter]
    simp [F_prop, mul_comm]
  have hnum_eq : (∑ z ∈ F, μ z * (if z ρ = c then (1 : ℝ) else 0)) =
      ((F_prop.filter fun z => z ρ = c).card : ℝ) * μ x := by
    have hterm : ∀ z ∈ F, μ z * (if z ρ = c then (1 : ℝ) else 0) =
        if MarkovMixing.IsProperColoring G z ∧ z ρ = c then μ x else 0 := fun z _ => by
      by_cases hz : MarkovMixing.IsProperColoring G z
      · by_cases hzc : z ρ = c
        · rw [if_pos hzc, mul_one, if_pos ⟨hz, hzc⟩]
          exact properColoringDist_eq_of_proper315 G hz ((properColoringDist_pos_iff315 G x).mp hx)
        · rw [if_neg hzc, mul_zero, if_neg (fun h => hzc h.2)]
      · simp [hz, μ, MarkovMixing.properColoringDist]
    rw [sum_congr rfl hterm, ← sum_filter]
    have hfe : F.filter (fun z => MarkovMixing.IsProperColoring G z ∧ z ρ = c) =
        F_prop.filter fun z => z ρ = c := by
      ext z; simp [F_prop, and_assoc]
    rw [hfe]
    simp [mul_comm]
  -- Partition F_prop by z ↦ Function.update z ρ c (all elements in a fiber differ only at ρ)
  let proj : (Fin n → Fin q) → (Fin n → Fin q) := fun z => Function.update z ρ c
  have hcard_le : ((q : ℝ) - deltaBar d η) * ((F_prop.filter fun z => z ρ = c).card : ℝ) ≤
      (F_prop.card : ℝ) := by
    have hfib_sum : (F_prop.card : ℝ) = ∑ r ∈ F_prop.image proj,
        ((F_prop.filter fun z => proj z = r).card : ℝ) := by
      norm_cast
      exact Finset.card_eq_sum_card_fiberwise (fun z hz => mem_image_of_mem proj hz)
    have hfib_c : ((F_prop.filter fun z => z ρ = c).card : ℝ) ≤
        ∑ r ∈ F_prop.image proj, (1 : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      refine card_le_card_of_injOn proj (fun z hz => mem_image_of_mem proj (mem_filter.mp hz).1) ?_
      intro z₁ hz₁ z₂ hz₂ hproj
      rw [mem_coe, mem_filter] at hz₁ hz₂
      funext w
      by_cases hw : w = ρ
      · subst hw; rw [hz₁.2, hz₂.2]
      · have h1 := congrFun hproj w
        simpa [proj, Function.update_of_ne hw] using h1
    have hfib_lb : ∀ r ∈ F_prop.image proj,
        (q : ℝ) - deltaBar d η ≤ ((F_prop.filter fun z => proj z = r).card : ℝ) := by
      intro r hr
      rw [mem_image] at hr
      rcases hr with ⟨z₀, hz₀, rfl⟩
      have hz₀' := mem_filter.mp hz₀
      have hz₀_F : z₀ ∈ F := hz₀'.1
      have hz₀_prop : MarkovMixing.IsProperColoring G z₀ := hz₀'.2
      have ha_z₀ := ha_le z₀
      have hcard_av : (availCount G z₀ ρ : ℝ) ≤
          ((F_prop.filter fun z => proj z = proj z₀).card : ℝ) := by
        norm_cast
        dsimp [availCount]
        refine card_le_card_of_injOn (fun col => Function.update z₀ ρ col) ?_ ?_
        · intro col hcol
          rw [mem_coe, mem_filter] at hcol
          rw [mem_coe, mem_filter]
          refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩, ?_⟩, ?_⟩
          · have hwρ : w ≠ ρ := fun h => (mem_sdiff.mp hw).2 (h ▸ hρB)
            dsimp only
            rw [Function.update_of_ne hwρ]
            exact (mem_filter.mp hz₀_F).2 w hw
          · exact (isProper_update_iff315 G ρ hz₀_prop col).mpr hcol.2
          · funext w
            by_cases hw : w = ρ
            · subst hw; simp [proj]
            · simp [proj, Function.update_of_ne hw]
        · intro col₁ _ col₂ _ heq
          have h1 := congrFun heq ρ
          simpa using h1
      linarith
    rw [hfib_sum]
    calc ((q : ℝ) - deltaBar d η) * ((F_prop.filter fun z => z ρ = c).card : ℝ)
        ≤ ((q : ℝ) - deltaBar d η) * ∑ r ∈ F_prop.image proj, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hfib_c ha_pos.le
      _ = ∑ r ∈ F_prop.image proj, ((q : ℝ) - deltaBar d η) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ r ∈ F_prop.image proj, ((F_prop.filter fun z => proj z = r).card : ℝ) :=
          sum_le_sum hfib_lb
  have hF_pos : (0 : ℝ) < (F_prop.card : ℝ) := by
    exact_mod_cast card_pos.mpr hF_prop_ne
  have hcav : cavityProb μ B ρ c x =
      ((F_prop.filter fun z => z ρ = c).card : ℝ) / (F_prop.card : ℝ) := by
    have hnum_den : cavityProb μ B ρ c x =
        (((F_prop.filter fun z => z ρ = c).card : ℝ) * μ x) / ((F_prop.card : ℝ) * μ x) := by
      dsimp only [cavityProb, SpinGirth5.condExp]
      congr 1
      · convert hnum_eq using 2
        exact Finset.filter_congr_decidable _ _ _
      · convert hZ_eq using 2
        exact Finset.filter_congr_decidable _ _ _
    rw [hnum_den, mul_div_mul_right _ _ hx.ne']
  rw [hcav, div_le_iff₀ hF_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ ha_pos]
  linarith

private lemma expect_pin_eq_condExp315 {n q : ℕ} (μ : (Fin n → Fin q) → ℝ)
    (Λ : Finset (Fin n)) (x : Fin n → Fin q) (X : (Fin n → Fin q) → ℝ) :
    expect (SpinGirth5.pin μ Λ x) X = SpinGirth5.condExp μ Λ X x := by
  simp only [expect, SpinGirth5.pin, SpinGirth5.condExp, ite_mul, zero_mul]
  rw [← sum_filter, div_eq_mul_inv, sum_mul]
  refine sum_congr (by ext σ; simp) fun σ _ => by ring

private lemma innerPi_condExp_eq_double_sum_315 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ g) =
      ∑ x : V → Fin q, ∑ y : V → Fin q,
        if ∀ w ∈ Λ, y w = x w then
          f x * g y * μ x * μ y /
            ∑ z ∈ univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w), μ z
        else 0 := by
  simp only [MarkovMixing.innerPi]
  refine sum_congr rfl fun x _ => ?_
  set F := univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w)
  set Z := ∑ z ∈ F, μ z
  by_cases hZ : Z = 0
  · have hμx : μ x = 0 := by
      have hxF : x ∈ F := by simp [F]
      linarith [single_le_sum (fun z _ => hμ z) hxF, hμ x]
    simp [hμx, Z]
  · have hsplit : (∑ y : V → Fin q, if ∀ w ∈ Λ, y w = x w then
        f x * g y * μ x * μ y / Z else 0) =
        ∑ y ∈ F, f x * g y * μ x * μ y / Z := by
      rw [← sum_filter]
    rw [hsplit]
    have hpull : (∑ y ∈ F, f x * g y * μ x * μ y / Z) =
        (f x * μ x) * ((∑ y ∈ F, μ y * g y) / Z) := by
      have : ∀ y ∈ F, f x * g y * μ x * μ y / Z = (f x * μ x / Z) * (μ y * g y) := by
        intro y _; ring
      rw [sum_congr rfl this, ← mul_sum]; ring
    rw [hpull]
    simp only [SpinGirth5.condExp, F, Z]
    ring

private lemma innerPi_condExp_symm_315 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ g) =
      MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) g := by
  have hswap : MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) g =
      MarkovMixing.innerPi μ g (SpinGirth5.condExp μ Λ f) := by
    simp only [MarkovMixing.innerPi]
    refine sum_congr rfl fun x _ => by ring
  rw [hswap, innerPi_condExp_eq_double_sum_315 μ hμ Λ f g, innerPi_condExp_eq_double_sum_315 μ hμ Λ g f, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hxy : ∀ w ∈ Λ, y w = x w
  · have hyx : ∀ w ∈ Λ, x w = y w := fun w hw => (hxy w hw).symm
    have hfilt : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) =
        univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = x w := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hz w hw => (hz w hw).trans (hxy w hw), fun hz w hw => (hz w hw).trans (hyx w hw)⟩
    rw [if_pos hxy, if_pos hyx, hfilt]
    ring
  · have hyx : ¬ ∀ w ∈ Λ, x w = y w := fun h => hxy fun w hw => (h w hw).symm
    rw [if_neg hxy, if_neg hyx]

private lemma sum_condExp_eq315 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (g : (V → Fin q) → ℝ) :
    ∑ x : V → Fin q, μ x * SpinGirth5.condExp μ Λ g x = ∑ x : V → Fin q, μ x * g x := by
  have h1 : (∑ x : V → Fin q, μ x * SpinGirth5.condExp μ Λ g x) =
      MarkovMixing.innerPi μ (fun _ => 1) (SpinGirth5.condExp μ Λ g) := by
    simp only [MarkovMixing.innerPi]; refine sum_congr rfl fun x _ => by ring
  rw [h1, innerPi_condExp_symm_315 μ hμ Λ]
  simp only [MarkovMixing.innerPi]
  refine sum_congr rfl fun x _ => ?_
  by_cases hZ : (∑ z ∈ univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w), μ z) = 0
  · have hμx : μ x = 0 := by
      have hxF : x ∈ univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w) := by simp
      linarith [single_le_sum (fun z _ => hμ z) hxF, hμ x]
    simp [hμx]
  · have hce1 : SpinGirth5.condExp μ Λ (fun _ => 1) x = 1 := by
      simp only [SpinGirth5.condExp, mul_one, div_self hZ]
    rw [hce1]; ring

private lemma condExp_condExp_self_315 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f : (V → Fin q) → ℝ)
    {x : V → Fin q} (hx : 0 < μ x) :
    SpinGirth5.condExp μ Λ (SpinGirth5.condExp μ Λ f) x = SpinGirth5.condExp μ Λ f x := by
  set F := univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w)
  set Z := ∑ y ∈ F, μ y
  have hZ : Z ≠ 0 := by
    have hxF : x ∈ F := by simp [F]
    linarith [single_le_sum (fun z _ => hμ z) hxF]
  have hfilt : ∀ y ∈ F, SpinGirth5.condExp μ Λ f y = SpinGirth5.condExp μ Λ f x := by
    intro y hy; rw [mem_filter] at hy
    have hfe : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) = F := by
      ext z; simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨fun hz w hw => (hz w hw).trans (hy.2 w hw), fun hz w hw => (hz w hw).trans (hy.2 w hw).symm⟩
    dsimp only [SpinGirth5.condExp]; rw [hfe]
  have hnum : (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) = Z * SpinGirth5.condExp μ Λ f x := by
    calc (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y)
        = ∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f x := sum_congr rfl fun y hy => by rw [hfilt y hy]
      _ = Z * SpinGirth5.condExp μ Λ f x := by rw [← sum_mul]
  dsimp only [SpinGirth5.condExp]
  show (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) / Z = (∑ y ∈ F, μ y * f y) / Z
  rw [hnum, mul_div_cancel_left₀ _ hZ]; rfl

private lemma sum_sq_condExp_eq315 {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f : (V → Fin q) → ℝ) :
    ∑ x : V → Fin q, μ x * SpinGirth5.condExp μ Λ f x ^ 2 =
      MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ f) := by
  have h1 : (∑ x : V → Fin q, μ x * SpinGirth5.condExp μ Λ f x ^ 2) =
      MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) (SpinGirth5.condExp μ Λ f) := by
    simp only [MarkovMixing.innerPi]; refine sum_congr rfl fun x _ => by ring
  rw [h1, innerPi_condExp_symm_315 μ hμ Λ]
  simp only [MarkovMixing.innerPi]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < μ x
  · rw [condExp_condExp_self_315 μ hμ Λ f hx]; ring
  · have h0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ x)
    simp [h0]

private lemma sum_variance_pin_eq315 {n q : ℕ} (μ : (Fin n → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (B : Finset (Fin n)) (f : (Fin n → Fin q) → ℝ) :
    ∑ x : Fin n → Fin q, μ x * variance (SpinGirth5.pin μ (univ \ B) x) f =
      MarkovMixing.innerPi μ f (blockLap μ B f) := by
  simp only [variance, expect_pin_eq_condExp315, mul_sub, sum_sub_distrib]
  rw [sum_condExp_eq315 μ hμ (univ \ B) (fun y => f y ^ 2), sum_sq_condExp_eq315 μ hμ (univ \ B) f]
  simp only [MarkovMixing.innerPi, blockLap, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => by ring

private lemma portProj_fiber_eq {n q : ℕ} (μ : (Fin n → Fin q) → ℝ) (B : Finset (Fin n))
    (ρ : Fin n) (f : (Fin n → Fin q) → ℝ) {x y : Fin n → Fin q}
    (hxy : ∀ w ∈ insert ρ (univ \ B), y w = x w) :
    portProj μ B ρ f y = portProj μ B ρ f x := by
  dsimp only [portProj, SpinGirth5.condExp]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hz w hw => (hz w hw).trans (hxy w hw), fun hz w hw => (hz w hw).trans (hxy w hw).symm⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hz w hw => (hz w hw).trans (hxy w hw), fun hz w hw => (hz w hw).trans (hxy w hw).symm⟩

private lemma cavityProb_fiber_eq {n q : ℕ} (μ : (Fin n → Fin q) → ℝ) (B : Finset (Fin n))
    (ρ : Fin n) (c : Fin q) {x y : Fin n → Fin q}
    (hxy : ∀ w ∈ univ \ B, y w = x w) :
    cavityProb μ B ρ c y = cavityProb μ B ρ c x := by
  dsimp only [cavityProb, SpinGirth5.condExp]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hz w hw => (hz w hw).trans (hxy w hw), fun hz w hw => (hz w hw).trans (hxy w hw).symm⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hz w hw => (hz w hw).trans (hxy w hw), fun hz w hw => (hz w hw).trans (hxy w hw).symm⟩

private lemma expect_pin_eq_div315 {n q : ℕ} (μ : (Fin n → Fin q) → ℝ) (Λ : Finset (Fin n))
    (x : Fin n → Fin q) (X : (Fin n → Fin q) → ℝ) :
    expect (SpinGirth5.pin μ Λ x) X =
      (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ Λ, z w = x w), μ z * X z) /
        (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ Λ, z w = x w), μ z) := by
  rw [expect_pin_eq_condExp315]
  dsimp only [SpinGirth5.condExp]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    exact Finset.filter_congr_decidable _ _ _
  · refine sum_congr ?_ fun _ _ => rfl
    exact Finset.filter_congr_decidable _ _ _

private lemma block_diag_le_innerPi_blockLap {n q : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D : ℝ} (S : Finset (Fin n)) (hd : 0 < d) (hA1 : 1 ≤ A) (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S)
    (lam : ℝ) (hlam1 : 1 ≤ lam)
    (hlam : ∀ B ∈ blocks G S, ∀ x : Fin n → Fin q, IsFeasible G q B x → PortCovBound G q B x lam)
    (ha : 2 ≤ (q : ℝ) - deltaBar d η)
    (f : (Fin n → Fin q) → ℝ) {B : Finset (Fin n)} (hB : B ∈ blocks G S) :
    ((q : ℝ) - deltaBar d η) / (2 * lam) * ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
        (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) ≤
      (q : ℝ) ^ 2 * MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f
        (blockLap (MarkovMixing.properColoringDist G q) B f) := by
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg315 (q := q) G
  have ha_pos : 0 < (q : ℝ) - deltaBar d η := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hpt : ∀ x : Fin n → Fin q, 0 < μ x →
      ((q : ℝ) - deltaBar d η) / (2 * lam) * ∑ c : Fin q,
          expect (SpinGirth5.pin μ (univ \ B) x) (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) ≤
        (q : ℝ) ^ 2 * variance (SpinGirth5.pin μ (univ \ B) x) f := by
    intro x hx
    let ν := SpinGirth5.pin μ (univ \ B) x
    have hν_nn : ∀ y, 0 ≤ ν y := fun y => by
      dsimp only [ν, SpinGirth5.pin]
      split_ifs
      · exact div_nonneg (hμ y) (sum_nonneg fun z _ => hμ z)
      · rfl
    have hν_sum : ∑ y, ν y = 1 := by
      have h1 : expect ν (fun _ => 1) = 1 := by
        rw [expect_pin_eq_div315]
        have hZ : (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w), μ z) ≠ 0 := by
          have hxF : x ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w) := by simp
          linarith [single_le_sum (fun z _ => hμ z) hxF]
        simp_rw [mul_one]
        exact div_self hZ
      simpa [expect] using h1
    have hfeas : IsFeasible G q B x := ⟨x, (properColoringDist_pos_iff315 G x).mp hx, fun _ _ => rfl⟩
    have hcov := hlam B hB x hfeas
    let g : Fin n → Fin q → ℝ := fun ρ c => portProj μ B ρ f (Function.update x ρ c)
    have hg_eq : ∀ ρ : Fin n, ∀ y : Fin n → Fin q, 0 < ν y → portProj μ B ρ f y = g ρ (y ρ) := by
      intro ρ y hy
      have hy_fib : ∀ w ∈ univ \ B, y w = x w := by
        by_contra h
        have : ν y = 0 := by dsimp only [ν, SpinGirth5.pin]; rw [if_neg h]
        linarith
      refine portProj_fiber_eq μ B ρ f fun w hw => ?_
      rw [mem_insert] at hw
      rcases hw with rfl | hwB
      · simp
      · by_cases hwρ : w = ρ
        · subst hwρ; simp
        · rw [Function.update_of_ne hwρ, hy_fib w hwB]
    have hcov_g := hcov g
    -- Step A: ∑_ρ Var_ν(g_ρ) ≤ lam * Var_ν(f) via Cov(f, ∑ g_ρ) = ∑ Var(g_ρ)
    have hvar_sum_le : ∑ ρ ∈ ports G B, variance ν (fun σ => g ρ (σ ρ)) ≤ lam * variance ν f := by
      let S_var := ∑ ρ ∈ ports G B, variance ν (fun σ => g ρ (σ ρ))
      have hvar_nn : ∀ X, 0 ≤ variance ν X := fun X => by
        have h1 : variance ν X = expect ν (fun σ => (X σ - expect ν X) ^ 2) := by
          simp only [variance, expect]
          have : (∑ σ, ν σ * (X σ - ∑ τ, ν τ * X τ) ^ 2) =
              ∑ σ, (ν σ * X σ ^ 2 - 2 * (∑ τ, ν τ * X τ) * (ν σ * X σ) + (∑ τ, ν τ * X τ) ^ 2 * ν σ) := by
            refine sum_congr rfl fun σ _ => by ring
          rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hν_sum]
          ring
        rw [h1]
        exact sum_nonneg fun σ _ => mul_nonneg (hν_nn σ) (sq_nonneg _)
      have hS_nn : 0 ≤ S_var := sum_nonneg fun ρ _ => hvar_nn _
      by_cases hS0 : S_var = 0
      · change S_var ≤ lam * variance ν f
        rw [hS0]; exact mul_nonneg hlam_pos.le (hvar_nn f)
      have hS_pos : 0 < S_var := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      -- Cov(f, g_ρ(σ ρ)) = Var(g_ρ(σ ρ))
      have hcov_eq : ∀ ρ ∈ ports G B,
          expect ν (fun σ => (f σ - expect ν f) * (g ρ (σ ρ) - expect ν (fun τ => g ρ (τ ρ)))) =
            variance ν (fun σ => g ρ (σ ρ)) := by
        intro ρ hρ
        have hρB : ρ ∈ B := by rw [ports, mem_filter] at hρ; exact hρ.1
        have hproj_eq : expect ν (fun σ => f σ * g ρ (σ ρ)) = expect ν (fun σ => g ρ (σ ρ) ^ 2) := by
          let F := univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w)
          let Z := ∑ z ∈ F, μ z
          have hν_eq : ∀ X, expect ν X = (∑ z ∈ F, μ z * X z) / Z := fun X =>
            expect_pin_eq_div315 μ (univ \ B) x X
          rw [hν_eq, hν_eq]
          congr 1
          have hpart : ∀ X : (Fin n → Fin q) → ℝ,
              ∑ z ∈ F, μ z * X z = ∑ k : Fin q, ∑ z ∈ F.filter (fun z => z ρ = k), μ z * X z := by
            intro X
            rw [← sum_biUnion (fun k _ k' _ hne => Finset.disjoint_filter.mpr fun z _ h1 h2 => hne (h1.symm.trans h2))]
            congr 1
            ext z; simp only [mem_biUnion, mem_univ, mem_filter, true_and, exists_eq_right']
          rw [hpart (fun z => f z * g ρ (z ρ)), hpart (fun z => g ρ (z ρ) ^ 2)]
          refine sum_congr rfl fun k _ => ?_
          have hL : (∑ z ∈ F.filter (fun z => z ρ = k), μ z * (f z * g ρ (z ρ))) =
              g ρ k * ∑ z ∈ F.filter (fun z => z ρ = k), μ z * f z := by
            rw [mul_sum]
            refine sum_congr rfl fun z hz => ?_
            rw [(mem_filter.mp hz).2]; ring
          have hR : (∑ z ∈ F.filter (fun z => z ρ = k), μ z * g ρ (z ρ) ^ 2) =
              g ρ k ^ 2 * ∑ z ∈ F.filter (fun z => z ρ = k), μ z := by
            rw [mul_sum]
            refine sum_congr rfl fun z hz => ?_
            rw [(mem_filter.mp hz).2]; ring
          rw [hL, hR]
          by_cases hZk : (∑ z ∈ F.filter (fun z => z ρ = k), μ z) = 0
          · have h0 : ∑ z ∈ F.filter (fun z => z ρ = k), μ z * f z = 0 := by
              refine sum_eq_zero fun z hz => ?_
              have hμz : μ z = 0 := le_antisymm (by
                linarith [single_le_sum (fun y _ => hμ y) hz, hμ z]) (hμ z)
              simp [hμz]
            rw [hZk, h0, mul_zero, mul_zero]
          · have hgk : g ρ k = (∑ z ∈ F.filter (fun z => z ρ = k), μ z * f z) /
                (∑ z ∈ F.filter (fun z => z ρ = k), μ z) := by
              have hfe : (univ.filter fun z : Fin n → Fin q => ∀ w ∈ insert ρ (univ \ B), z w = Function.update x ρ k w) =
                  F.filter (fun z => z ρ = k) := by
                ext z; simp only [F, mem_filter, mem_univ, true_and, mem_insert]
                constructor
                · intro h
                  refine ⟨fun w hw => ?_, ?_⟩
                  · have hwρ : w ≠ ρ := fun hweq => (mem_sdiff.mp hw).2 (hweq ▸ hρB)
                    have h1 := h w (Or.inr hw)
                    rwa [Function.update_of_ne hwρ] at h1
                  · simpa using h ρ (Or.inl rfl)
                · intro h w hw
                  rcases hw with rfl | hwB
                  · simp [h.2]
                  · have hwρ : w ≠ ρ := fun hweq => (mem_sdiff.mp hwB).2 (hweq ▸ hρB)
                    rw [Function.update_of_ne hwρ]
                    exact h.1 w hwB
              dsimp only [g, portProj, SpinGirth5.condExp]
              congr 1
              · refine sum_congr ?_ fun _ _ => rfl
                convert hfe using 1; exact Finset.filter_congr_decidable _ _ _
              · refine sum_congr ?_ fun _ _ => rfl
                convert hfe using 1; exact Finset.filter_congr_decidable _ _ _
            rw [hgk]
            set A := ∑ z ∈ F.filter (fun z => z ρ = k), μ z * f z
            set B := ∑ z ∈ F.filter (fun z => z ρ = k), μ z
            change (A / B) * A = (A / B) ^ 2 * B
            field_simp [hZk]
        have hlin : ∀ A B : (Fin n → Fin q) → ℝ,
            expect ν (fun σ => (A σ - expect ν A) * (B σ - expect ν B)) =
              expect ν (fun σ => A σ * B σ) - expect ν A * expect ν B := by
          intro A B
          simp only [expect]
          have hsum : (∑ σ, ν σ * ((A σ - ∑ τ, ν τ * A τ) * (B σ - ∑ τ, ν τ * B τ))) =
              ∑ σ, (ν σ * (A σ * B σ) - (∑ τ, ν τ * A τ) * (ν σ * B σ) -
                (∑ τ, ν τ * B τ) * (ν σ * A σ) + (∑ τ, ν τ * A τ) * (∑ τ, ν τ * B τ) * ν σ) := by
            refine sum_congr rfl fun σ _ => by ring
          rw [hsum, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hν_sum]
          ring
        have hexp_f : expect ν (fun σ => f σ) = expect ν (fun σ => g ρ (σ ρ)) := by
          let F := univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w)
          let Z := ∑ z ∈ F, μ z
          have hν_eq : ∀ X, expect ν X = (∑ z ∈ F, μ z * X z) / Z := fun X =>
            expect_pin_eq_div315 μ (univ \ B) x X
          rw [hν_eq, hν_eq]
          congr 1
          have hpart : ∀ X : (Fin n → Fin q) → ℝ,
              ∑ z ∈ F, μ z * X z = ∑ k : Fin q, ∑ z ∈ F.filter (fun z => z ρ = k), μ z * X z := by
            intro X
            rw [← sum_biUnion (fun k _ k' _ hne => Finset.disjoint_filter.mpr fun z _ h1 h2 => hne (h1.symm.trans h2))]
            congr 1; ext z; simp only [mem_biUnion, mem_univ, mem_filter, true_and, exists_eq_right']
          rw [hpart f, hpart (fun z => g ρ (z ρ))]
          refine sum_congr rfl fun k _ => ?_
          have hR : (∑ z ∈ F.filter (fun z => z ρ = k), μ z * g ρ (z ρ)) =
              g ρ k * ∑ z ∈ F.filter (fun z => z ρ = k), μ z := by
            rw [mul_sum]; refine sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]; ring
          rw [hR]
          by_cases hZk : (∑ z ∈ F.filter (fun z => z ρ = k), μ z) = 0
          · have h0 : ∑ z ∈ F.filter (fun z => z ρ = k), μ z * f z = 0 := by
              refine sum_eq_zero fun z hz => ?_
              have hμz : μ z = 0 := le_antisymm (by
                linarith [single_le_sum (fun y _ => hμ y) hz, hμ z]) (hμ z)
              simp [hμz]
            rw [hZk, h0, mul_zero]
          · have hgk : g ρ k = (∑ z ∈ F.filter (fun z => z ρ = k), μ z * f z) /
                (∑ z ∈ F.filter (fun z => z ρ = k), μ z) := by
              have hfe : (univ.filter fun z : Fin n → Fin q => ∀ w ∈ insert ρ (univ \ B), z w = Function.update x ρ k w) =
                  F.filter (fun z => z ρ = k) := by
                ext z; simp only [F, mem_filter, mem_univ, true_and, mem_insert]
                constructor
                · intro h; refine ⟨fun w hw => ?_, ?_⟩
                  · have hwρ : w ≠ ρ := fun hweq => (mem_sdiff.mp hw).2 (hweq ▸ hρB)
                    have h1 := h w (Or.inr hw); rwa [Function.update_of_ne hwρ] at h1
                  · simpa using h ρ (Or.inl rfl)
                · intro h w hw; rcases hw with rfl | hwB
                  · simp [h.2]
                  · have hwρ : w ≠ ρ := fun hweq => (mem_sdiff.mp hwB).2 (hweq ▸ hρB)
                    rw [Function.update_of_ne hwρ]; exact h.1 w hwB
              dsimp only [g, portProj, SpinGirth5.condExp]
              congr 1
              · refine sum_congr ?_ fun _ _ => rfl
                convert hfe using 1; exact Finset.filter_congr_decidable _ _ _
              · refine sum_congr ?_ fun _ _ => rfl
                convert hfe using 1; exact Finset.filter_congr_decidable _ _ _
            rw [hgk, div_mul_cancel₀ _ hZk]
        rw [hlin, hproj_eq, hexp_f, variance, sq]
      -- Now Cauchy-Schwarz: S_var^2 ≤ Var_ν(f) * Var_ν(∑ g_ρ)
      have hcov_sum : expect ν (fun σ => (f σ - expect ν f) *
          (∑ ρ ∈ ports G B, g ρ (σ ρ) - expect ν (fun τ => ∑ ρ ∈ ports G B, g ρ (τ ρ)))) = S_var := by
        have hEsum : expect ν (fun τ => ∑ ρ ∈ ports G B, g ρ (τ ρ)) =
            ∑ ρ ∈ ports G B, expect ν (fun τ => g ρ (τ ρ)) := by
          simp only [expect, mul_sum, sum_comm (s := univ) (t := ports G B)]
        rw [hEsum]
        have hpt_sum : ∀ σ, (f σ - expect ν f) * (∑ ρ ∈ ports G B, g ρ (σ ρ) - ∑ ρ ∈ ports G B, expect ν (fun τ => g ρ (τ ρ))) =
            ∑ ρ ∈ ports G B, (f σ - expect ν f) * (g ρ (σ ρ) - expect ν (fun τ => g ρ (τ ρ))) := by
          intro σ; rw [← sum_sub_distrib, mul_sum]
        simp only [expect]
        calc (∑ σ, ν σ * ((f σ - ∑ τ, ν τ * f τ) * (∑ ρ ∈ ports G B, g ρ (σ ρ) - ∑ ρ ∈ ports G B, ∑ τ, ν τ * g ρ (τ ρ))))
            = ∑ σ, ∑ ρ ∈ ports G B, ν σ * ((f σ - ∑ τ, ν τ * f τ) * (g ρ (σ ρ) - ∑ τ, ν τ * g ρ (τ ρ))) := by
                refine sum_congr rfl fun σ _ => ?_
                have h1 := hpt_sum σ
                dsimp only [expect] at h1
                rw [h1, mul_sum]
          _ = ∑ ρ ∈ ports G B, ∑ σ, ν σ * ((f σ - ∑ τ, ν τ * f τ) * (g ρ (σ ρ) - ∑ τ, ν τ * g ρ (τ ρ))) := sum_comm
          _ = S_var := sum_congr rfl hcov_eq
      have hvar_eq : ∀ X, variance ν X = expect ν (fun σ => (X σ - expect ν X) ^ 2) := fun X => by
        simp only [variance, expect]
        have : (∑ σ, ν σ * (X σ - ∑ τ, ν τ * X τ) ^ 2) =
            ∑ σ, (ν σ * X σ ^ 2 - 2 * (∑ τ, ν τ * X τ) * (ν σ * X σ) + (∑ τ, ν τ * X τ) ^ 2 * ν σ) := by
          refine sum_congr rfl fun σ _ => by ring
        rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hν_sum]
        ring
      have hcs : S_var ^ 2 ≤ variance ν f * variance ν (fun σ => ∑ ρ ∈ ports G B, g ρ (σ ρ)) := by
        rw [← hcov_sum, hvar_eq f, hvar_eq (fun σ => ∑ ρ ∈ ports G B, g ρ (σ ρ))]
        simp only [expect]
        have hcs' := sum_mul_sq_le_sq_mul_sq univ
          (fun σ => Real.sqrt (ν σ) * (f σ - ∑ τ, ν τ * f τ))
          (fun σ => Real.sqrt (ν σ) * (∑ ρ ∈ ports G B, g ρ (σ ρ) - ∑ τ, ν τ * ∑ ρ ∈ ports G B, g ρ (τ ρ)))
        have hL : (∑ σ, (Real.sqrt (ν σ) * (f σ - ∑ τ, ν τ * f τ)) *
            (Real.sqrt (ν σ) * (∑ ρ ∈ ports G B, g ρ (σ ρ) - ∑ τ, ν τ * ∑ ρ ∈ ports G B, g ρ (τ ρ)))) =
            ∑ σ, ν σ * ((f σ - ∑ τ, ν τ * f τ) *
              (∑ ρ ∈ ports G B, g ρ (σ ρ) - ∑ τ, ν τ * ∑ ρ ∈ ports G B, g ρ (τ ρ))) := by
          refine sum_congr rfl fun σ _ => ?_
          calc (Real.sqrt (ν σ) * _) * (Real.sqrt (ν σ) * _)
              = (Real.sqrt (ν σ) * Real.sqrt (ν σ)) * ((f σ - ∑ τ, ν τ * f τ) *
                  (∑ ρ ∈ ports G B, g ρ (σ ρ) - ∑ τ, ν τ * ∑ ρ ∈ ports G B, g ρ (τ ρ))) := by ring
            _ = ν σ * _ := by rw [Real.mul_self_sqrt (hν_nn σ)]
        have hR1 : (∑ σ, (Real.sqrt (ν σ) * (f σ - ∑ τ, ν τ * f τ)) ^ 2) =
            ∑ σ, ν σ * (f σ - ∑ τ, ν τ * f τ) ^ 2 := by
          refine sum_congr rfl fun σ _ => ?_
          rw [mul_pow, Real.sq_sqrt (hν_nn σ)]
        have hR2 : (∑ σ, (Real.sqrt (ν σ) * (∑ ρ ∈ ports G B, g ρ (σ ρ) - ∑ τ, ν τ * ∑ ρ ∈ ports G B, g ρ (τ ρ))) ^ 2) =
            ∑ σ, ν σ * (∑ ρ ∈ ports G B, g ρ (σ ρ) - ∑ τ, ν τ * ∑ ρ ∈ ports G B, g ρ (τ ρ)) ^ 2 := by
          refine sum_congr rfl fun σ _ => ?_
          rw [mul_pow, Real.sq_sqrt (hν_nn σ)]
        rwa [hL, hR1, hR2] at hcs'
      have hcs2 : S_var ^ 2 ≤ variance ν f * (lam * S_var) :=
        le_trans hcs (mul_le_mul_of_nonneg_left hcov_g (hvar_nn f))
      nlinarith
    -- Step B: bound portGrad^2 per port ρ ∈ ports G B via cavityProb ≤ 1 / a
    have hport_bd : ∀ ρ ∈ ports G B,
        ∑ c : Fin q, expect ν (fun σ => portGrad G q B f c σ ρ ^ 2) ≤
          2 * (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) * variance ν (fun σ => g ρ (σ ρ)) := by
      intro ρ hρ
      have hρB : ρ ∈ B := by rw [ports, mem_filter] at hρ; exact hρ.1
      let p : Fin q → ℝ := fun k => cavityProb μ B ρ k x
      have hp_eq : ∀ k : Fin q, p k = expect ν (fun σ => if σ ρ = k then 1 else 0) := fun k => by
        dsimp only [p, cavityProb]
        exact (expect_pin_eq_condExp315 μ (univ \ B) x (fun y => if y ρ = k then 1 else 0)).symm
      have hp_nn : ∀ k, 0 ≤ p k := fun k => by
        rw [hp_eq k, expect]
        refine sum_nonneg fun σ _ => mul_nonneg (hν_nn σ) ?_
        split_ifs <;> norm_num
      have hp_sum : ∑ k : Fin q, p k = 1 := by
        simp_rw [hp_eq, expect]
        rw [sum_comm]
        have h1 : ∀ σ, (∑ k : Fin q, ν σ * (if σ ρ = k then (1 : ℝ) else 0)) = ν σ := fun σ => by
          rw [← mul_sum]; simp
        simp_rw [h1]
        exact hν_sum
      have hp_le : ∀ c : Fin q, p c ≤ ((q : ℝ) - deltaBar d η)⁻¹ := fun c =>
        cavityProb_le_inv_a G S hd hA1 hα hS hB hρ ha_pos c hx
      have hterm_eq : ∀ c : Fin q,
          expect ν (fun σ => portGrad G q B f c σ ρ ^ 2) =
            (q : ℝ) ^ 2 * p c ^ 2 * ∑ k : Fin q, p k * (g ρ c - g ρ k) ^ 2 := by
        intro c
        have hsub : ∀ σ, 0 < ν σ →
            portGrad G q B f c σ ρ = (q : ℝ) * p c * (g ρ c - g ρ (σ ρ)) := by
          intro σ hνσ
          have hσ_fib : ∀ w ∈ univ \ B, σ w = x w := by
            by_contra h
            have : ν σ = 0 := by dsimp only [ν, SpinGirth5.pin]; rw [if_neg h]
            linarith
          have hcav_eq : cavityProb μ B ρ c σ = p c := cavityProb_fiber_eq μ B ρ c hσ_fib
          have hupd_eq : portProj μ B ρ f (Function.update σ ρ c) = g ρ c := by
            refine portProj_fiber_eq μ B ρ f fun w hw => ?_
            rw [mem_insert] at hw
            rcases hw with rfl | hwB
            · simp
            · have hwρ : w ≠ ρ := fun hweq => (mem_sdiff.mp hwB).2 (hweq ▸ hρB)
              rw [Function.update_of_ne hwρ, Function.update_of_ne hwρ, hσ_fib w hwB]
          have hcur_eq : portProj μ B ρ f σ = g ρ (σ ρ) := hg_eq ρ σ hνσ
          dsimp only [portGrad]
          rw [hcav_eq, hupd_eq, hcur_eq]
        have hE1 : expect ν (fun σ => portGrad G q B f c σ ρ ^ 2) =
            expect ν (fun σ => ((q : ℝ) * p c * (g ρ c - g ρ (σ ρ))) ^ 2) := by
          simp only [expect]
          refine sum_congr rfl fun σ _ => ?_
          by_cases hνσ : 0 < ν σ
          · rw [hsub σ hνσ]
          · have h0 : ν σ = 0 := le_antisymm (not_lt.mp hνσ) (hν_nn σ)
            simp [h0]
        rw [hE1]
        have hE2 : expect ν (fun σ => ((q : ℝ) * p c * (g ρ c - g ρ (σ ρ))) ^ 2) =
            (q : ℝ) ^ 2 * p c ^ 2 * expect ν (fun σ => (g ρ c - g ρ (σ ρ)) ^ 2) := by
          simp only [expect, mul_sum]
          refine sum_congr rfl fun σ _ => by ring
        rw [hE2]
        congr 1
        have hpart : expect ν (fun σ => (g ρ c - g ρ (σ ρ)) ^ 2) =
            ∑ k : Fin q, p k * (g ρ c - g ρ k) ^ 2 := by
          simp_rw [hp_eq, expect]
          have h1 : ∀ k : Fin q, (∑ σ, ν σ * (if σ ρ = k then (1 : ℝ) else 0)) * (g ρ c - g ρ k) ^ 2 =
              ∑ σ, ν σ * (if σ ρ = k then (g ρ c - g ρ (σ ρ)) ^ 2 else 0) := by
            intro k; rw [sum_mul]
            refine sum_congr rfl fun σ _ => ?_
            split_ifs with h
            · rw [h]; ring
            · ring
          simp_rw [h1]
          rw [sum_comm]
          refine sum_congr rfl fun σ _ => ?_
          rw [← mul_sum]
          have hsum_ite : (∑ k : Fin q, if σ ρ = k then (g ρ c - g ρ (σ ρ)) ^ 2 else 0) =
              (g ρ c - g ρ (σ ρ)) ^ 2 := by
            simp
          rw [hsum_ite]
        exact hpart
      have hvar_id : ∑ c : Fin q, ∑ k : Fin q, p c * p k * (g ρ c - g ρ k) ^ 2 =
          2 * variance ν (fun σ => g ρ (σ ρ)) := by
        have hEg : expect ν (fun σ => g ρ (σ ρ)) = ∑ k : Fin q, p k * g ρ k := by
          simp_rw [hp_eq, expect]
          have h1 : ∀ k : Fin q, (∑ σ, ν σ * (if σ ρ = k then (1 : ℝ) else 0)) * g ρ k =
              ∑ σ, ν σ * (if σ ρ = k then g ρ (σ ρ) else 0) := fun k => by
            rw [sum_mul]; refine sum_congr rfl fun σ _ => by split_ifs with h <;> [rw [h]; skip] <;> ring
          simp_rw [h1]
          rw [sum_comm]
          refine sum_congr rfl fun σ _ => by
            rw [← mul_sum]
            have hsum_ite : (∑ k : Fin q, if σ ρ = k then g ρ (σ ρ) else 0) = g ρ (σ ρ) := by
              simp
            rw [hsum_ite]
        have hEg2 : expect ν (fun σ => g ρ (σ ρ) ^ 2) = ∑ k : Fin q, p k * g ρ k ^ 2 := by
          simp_rw [hp_eq, expect]
          have h1 : ∀ k : Fin q, (∑ σ, ν σ * (if σ ρ = k then (1 : ℝ) else 0)) * g ρ k ^ 2 =
              ∑ σ, ν σ * (if σ ρ = k then g ρ (σ ρ) ^ 2 else 0) := fun k => by
            rw [sum_mul]; refine sum_congr rfl fun σ _ => by split_ifs with h <;> [rw [h]; skip] <;> ring
          simp_rw [h1]
          rw [sum_comm]
          refine sum_congr rfl fun σ _ => by
            rw [← mul_sum]
            have hsum_ite : (∑ k : Fin q, if σ ρ = k then g ρ (σ ρ) ^ 2 else 0) = g ρ (σ ρ) ^ 2 := by
              simp
            rw [hsum_ite]
        rw [variance, hEg, hEg2]
        have hexp : ∀ c : Fin q, (∑ k : Fin q, p c * p k * (g ρ c - g ρ k) ^ 2) =
            p c * g ρ c ^ 2 * (∑ k, p k) + p c * (∑ k, p k * g ρ k ^ 2) -
              2 * (p c * g ρ c) * (∑ k, p k * g ρ k) := fun c => by
          have : ∀ k, p c * p k * (g ρ c - g ρ k) ^ 2 =
              p c * g ρ c ^ 2 * p k + p c * (p k * g ρ k ^ 2) - 2 * (p c * g ρ c) * (p k * g ρ k) :=
            fun k => by ring
          simp_rw [this, sum_sub_distrib, sum_add_distrib, ← mul_sum]
        simp_rw [hexp, hp_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hp_sum]
        ring
      calc ∑ c : Fin q, expect ν (fun σ => portGrad G q B f c σ ρ ^ 2)
          = ∑ c : Fin q, (q : ℝ) ^ 2 * p c ^ 2 * ∑ k : Fin q, p k * (g ρ c - g ρ k) ^ 2 :=
              sum_congr rfl fun c _ => hterm_eq c
        _ ≤ ∑ c : Fin q, (q : ℝ) ^ 2 * (((q : ℝ) - deltaBar d η)⁻¹ * p c) *
              ∑ k : Fin q, p k * (g ρ c - g ρ k) ^ 2 := by
              refine sum_le_sum fun c _ => ?_
              have hsq : p c ^ 2 ≤ ((q : ℝ) - deltaBar d η)⁻¹ * p c := by
                rw [sq]; exact mul_le_mul_of_nonneg_right (hp_le c) (hp_nn c)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
                (sum_nonneg fun k _ => mul_nonneg (hp_nn k) (sq_nonneg _))
        _ = (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) *
              ∑ c : Fin q, ∑ k : Fin q, p c * p k * (g ρ c - g ρ k) ^ 2 := by
              rw [mul_sum]
              refine sum_congr rfl fun c _ => ?_
              have hinner : (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) * ∑ k : Fin q, p c * p k * (g ρ c - g ρ k) ^ 2 =
                  (q : ℝ) ^ 2 * (((q : ℝ) - deltaBar d η)⁻¹ * p c) * ∑ k : Fin q, p k * (g ρ c - g ρ k) ^ 2 := by
                rw [mul_sum, mul_sum]
                refine sum_congr rfl fun k _ => ?_
                simp only [div_eq_mul_inv]
                ring
              exact hinner.symm
        _ = 2 * (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) * variance ν (fun σ => g ρ (σ ρ)) := by
              rw [hvar_id]; ring
    have hsum_port : ∑ c : Fin q, expect ν (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) ≤
        2 * (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) * (lam * variance ν f) := by
      have hswap : (∑ c : Fin q, expect ν (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2)) =
          ∑ ρ ∈ ports G B, ∑ c : Fin q, expect ν (fun σ => portGrad G q B f c σ ρ ^ 2) := by
        have h1 : ∀ c, expect ν (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) =
            ∑ ρ ∈ ports G B, expect ν (fun σ => portGrad G q B f c σ ρ ^ 2) := fun c => by
          simp only [expect, mul_sum]; exact sum_comm
        simp_rw [h1]
        exact sum_comm
      rw [hswap]
      calc ∑ ρ ∈ ports G B, ∑ c : Fin q, expect ν (fun σ => portGrad G q B f c σ ρ ^ 2)
          ≤ ∑ ρ ∈ ports G B, (2 * (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) *
              variance ν (fun σ => g ρ (σ ρ))) := sum_le_sum hport_bd
        _ = 2 * (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) *
              ∑ ρ ∈ ports G B, variance ν (fun σ => g ρ (σ ρ)) := by rw [← mul_sum]
        _ ≤ 2 * (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) * (lam * variance ν f) :=
              mul_le_mul_of_nonneg_left hvar_sum_le (by positivity)
    calc ((q : ℝ) - deltaBar d η) / (2 * lam) *
          ∑ c : Fin q, expect ν (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2)
        ≤ ((q : ℝ) - deltaBar d η) / (2 * lam) *
            (2 * (q : ℝ) ^ 2 / ((q : ℝ) - deltaBar d η) * (lam * variance ν f)) :=
          mul_le_mul_of_nonneg_left hsum_port (by positivity)
      _ = (q : ℝ) ^ 2 * variance ν f := by
          field_simp [ha_pos.ne', hlam_pos.ne']
  -- Integrate hpt over μ
  have hL_eq : ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) =
      ∑ x, μ x * ∑ c : Fin q, expect (SpinGirth5.pin μ (univ \ B) x)
        (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) := by
    have h1 : ∀ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) =
        ∑ x, μ x * expect (SpinGirth5.pin μ (univ \ B) x)
          (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) := fun c => by
      have hce := sum_condExp_eq315 μ hμ (univ \ B) (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2)
      simp only [expect]
      rw [← hce]
      refine sum_congr rfl fun x _ => ?_
      rw [← expect_pin_eq_condExp315 μ (univ \ B) x (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2), expect]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => by rw [mul_sum]
  rw [hL_eq, mul_sum, ← sum_variance_pin_eq315 μ hμ B f, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : 0 < μ x
  · calc ((q : ℝ) - deltaBar d η) / (2 * lam) * (μ x * ∑ c : Fin q,
          expect (SpinGirth5.pin μ (univ \ B) x) (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2))
        = μ x * (((q : ℝ) - deltaBar d η) / (2 * lam) * ∑ c : Fin q,
          expect (SpinGirth5.pin μ (univ \ B) x) (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2)) := by ring
      _ ≤ μ x * ((q : ℝ) ^ 2 * variance (SpinGirth5.pin μ (univ \ B) x) f) :=
          mul_le_mul_of_nonneg_left (hpt x hx) hx.le
      _ = (q : ℝ) ^ 2 * (μ x * variance (SpinGirth5.pin μ (univ \ B) x) f) := by ring
  · have h0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ x)
    simp [h0]

private noncomputable def tvZ315 {q : ℕ} (As : Finset (Fin q)) (p0 : Fin q → ℝ) : ℝ :=
  ∑ a ∈ As, (1 - p0 a)

private noncomputable def tvLhs315 (q : ℕ) (As : Finset (Fin q)) (p0 : Fin q → ℝ)
    (h : Fin q → Fin q → ℝ) : ℝ :=
  ∑ a ∈ As, ∑ r : Fin q, if r ≠ a then (q : ℝ) * (p0 r / tvZ315 As p0) *
    (∑ c ∈ As, if c ≠ r then h a r - h c r else 0) *
    (h a r - (∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0) / (1 - p0 a)) else 0

private noncomputable def tvPort315 (q : ℕ) (As : Finset (Fin q)) (p0 : Fin q → ℝ)
    (h : Fin q → Fin q → ℝ) : ℝ :=
  ∑ a ∈ As, ∑ r : Fin q, if r ≠ a then (p0 r / tvZ315 As p0) * ∑ c : Fin q,
    (if c ∈ As ∧ c ≠ r then h c r - h a r else 0) *
    (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) else 0

private noncomputable def tvPgsq315 (q : ℕ) (As : Finset (Fin q)) (p0 : Fin q → ℝ)
    (h : Fin q → Fin q → ℝ) : ℝ :=
  ∑ a ∈ As, ∑ r : Fin q, if r ≠ a then (p0 r / tvZ315 As p0) * ∑ c : Fin q,
    (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) ^ 2 else 0

private noncomputable def tvS315 {q : ℕ} (p0 : Fin q → ℝ) (a : Fin q) : ℝ :=
  ∑ b : Fin q, if b ≠ a then p0 b ^ 2 else 0

private noncomputable def tvG315 {q : ℕ} (p0 : Fin q → ℝ) (h : Fin q → Fin q → ℝ) (a r : Fin q) : ℝ :=
  h a r - (if tvS315 p0 a = 0 then 0 else (∑ b : Fin q, if b ≠ a then p0 b ^ 2 * h a b else 0) / tvS315 p0 a)

private lemma tvS_ge315 {q : ℕ} (hq : 0 < q) (p0 : Fin q → ℝ) (hp0_sum : ∑ r, p0 r = 1) (a : Fin q) :
    (1 - p0 a) ^ 2 / (q : ℝ) ≤ tvS315 p0 a := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hsum1 : ∑ b ∈ univ.erase a, p0 b = 1 - p0 a := by
    have := add_sum_erase univ p0 (mem_univ a)
    linarith
  have hcard : ((univ.erase a : Finset (Fin q)).card : ℝ) ≤ q := by
    have : (univ.erase a : Finset (Fin q)).card ≤ (univ : Finset (Fin q)).card := card_le_univ _
    rw [card_fin] at this
    exact_mod_cast this
  have hcs := sum_mul_sq_le_sq_mul_sq (univ.erase a) (fun _ => (1 : ℝ)) p0
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hS_eq : tvS315 p0 a = ∑ b ∈ univ.erase a, p0 b ^ 2 := by
    dsimp only [tvS315]; rw [← sum_filter]
    refine sum_congr (by ext b; simp [ne_comm]) fun _ _ => rfl
  rw [hsum1] at hcs
  have h1 : (1 - p0 a) ^ 2 ≤ (q : ℝ) * tvS315 p0 a := by
    rw [hS_eq]
    exact le_trans hcs (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _))
  rwa [div_le_iff₀ hq_pos, mul_comm]

private lemma tv_pgsq_lb315 (q : ℕ) (hq : 0 < q) (As : Finset (Fin q))
    (p0 : Fin q → ℝ) (hp0_nn : ∀ r, 0 ≤ p0 r) (hp0_sum : ∑ r, p0 r = 1)
    (hZa : ∀ a ∈ As, 0 < 1 - p0 a) (hZ_pos : 0 < tvZ315 As p0) (h : Fin q → Fin q → ℝ) :
    ∑ a ∈ As, ((q : ℝ) ^ 2 * tvS315 p0 a / (tvZ315 As p0 * (1 - p0 a) ^ 2)) *
        ∑ r : Fin q, (if r ≠ a then p0 r * tvG315 p0 h a r ^ 2 else 0) ≤
      tvPgsq315 q As p0 h := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  dsimp only [tvPgsq315]
  refine sum_le_sum fun a ha => ?_
  have hZa_pos := hZa a ha
  have hS_pos : 0 < tvS315 p0 a :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hZa_pos) hq_pos) (tvS_ge315 hq p0 hp0_sum a)
  have hg_ortho : ∑ b : Fin q, (if b ≠ a then p0 b ^ 2 * tvG315 p0 h a b else 0) = 0 := by
    have hy_eq : ∀ b, tvG315 p0 h a b =
        h a b - (∑ c : Fin q, if c ≠ a then p0 c ^ 2 * h a c else 0) / tvS315 p0 a := fun b => by
      dsimp only [tvG315]; rw [if_neg hS_pos.ne']
    have hsplit : (∑ b : Fin q, if b ≠ a then p0 b ^ 2 * tvG315 p0 h a b else 0) =
        (∑ b : Fin q, if b ≠ a then p0 b ^ 2 * h a b else 0) -
          ((∑ c : Fin q, if c ≠ a then p0 c ^ 2 * h a c else 0) / tvS315 p0 a) *
            (∑ b : Fin q, if b ≠ a then p0 b ^ 2 else 0) := by
      have ht : ∀ b : Fin q, (if b ≠ a then p0 b ^ 2 * tvG315 p0 h a b else 0) =
          (if b ≠ a then p0 b ^ 2 * h a b else 0) -
            ((∑ c : Fin q, if c ≠ a then p0 c ^ 2 * h a c else 0) / tvS315 p0 a) *
              (if b ≠ a then p0 b ^ 2 else 0) := fun b => by
        rw [hy_eq b]; split_ifs <;> ring
      simp_rw [ht, sum_sub_distrib, ← mul_sum]
    rw [hsplit]
    change _ - (_ / tvS315 p0 a) * tvS315 p0 a = 0
    rw [div_mul_cancel₀ _ hS_pos.ne', sub_self]
  have hstep1 : ∀ r : Fin q, (if r ≠ a then (p0 r / tvZ315 As p0) * ∑ c : Fin q,
      (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) ^ 2 else 0) =
      (if r ≠ a then (p0 r / tvZ315 As p0) * ((q : ℝ) ^ 2 / (1 - p0 a) ^ 2) *
        ∑ c : Fin q, (if c ≠ a then p0 c ^ 2 * (tvG315 p0 h a c - tvG315 p0 h a r) ^ 2 else 0) else 0) := by
    intro r
    split_ifs with hr
    · rw [mul_assoc]; congr 1
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      split_ifs with hc
      · have hdiff : h a c - h a r = tvG315 p0 h a c - tvG315 p0 h a r := by dsimp only [tvG315]; ring
        rw [hdiff]
        field_simp [hZa_pos.ne']
      · ring
    · rfl
  simp_rw [hstep1]
  have hstep2 : ∀ r : Fin q, (if r ≠ a then p0 r * tvG315 p0 h a r ^ 2 else 0) * tvS315 p0 a ≤
      (if r ≠ a then p0 r * ∑ c : Fin q,
        (if c ≠ a then p0 c ^ 2 * (tvG315 p0 h a c - tvG315 p0 h a r) ^ 2 else 0) else 0) := by
    intro r
    split_ifs with hr
    · have hid : ∑ c : Fin q, (if c ≠ a then p0 c ^ 2 * (tvG315 p0 h a c - tvG315 p0 h a r) ^ 2 else 0) =
          (∑ c : Fin q, if c ≠ a then p0 c ^ 2 * tvG315 p0 h a c ^ 2 else 0) -
            2 * tvG315 p0 h a r * (∑ c : Fin q, if c ≠ a then p0 c ^ 2 * tvG315 p0 h a c else 0) +
            tvG315 p0 h a r ^ 2 * tvS315 p0 a := by
        have ht : ∀ c : Fin q, (if c ≠ a then p0 c ^ 2 * (tvG315 p0 h a c - tvG315 p0 h a r) ^ 2 else 0) =
            (if c ≠ a then p0 c ^ 2 * tvG315 p0 h a c ^ 2 else 0) -
              2 * tvG315 p0 h a r * (if c ≠ a then p0 c ^ 2 * tvG315 p0 h a c else 0) +
              tvG315 p0 h a r ^ 2 * (if c ≠ a then p0 c ^ 2 else 0) := fun c => by
          split_ifs <;> ring
        simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum]; rfl
      rw [hid, hg_ortho, mul_zero, sub_zero]
      have hsum_nn : 0 ≤ ∑ c : Fin q, if c ≠ a then p0 c ^ 2 * tvG315 p0 h a c ^ 2 else 0 :=
        sum_nonneg fun c _ => by split_ifs <;> positivity
      have hle : tvG315 p0 h a r ^ 2 * tvS315 p0 a ≤
          (∑ c : Fin q, if c ≠ a then p0 c ^ 2 * tvG315 p0 h a c ^ 2 else 0) + tvG315 p0 h a r ^ 2 * tvS315 p0 a :=
        le_add_of_nonneg_left hsum_nn
      calc p0 r * tvG315 p0 h a r ^ 2 * tvS315 p0 a = p0 r * (tvG315 p0 h a r ^ 2 * tvS315 p0 a) := by ring
        _ ≤ p0 r * _ := mul_le_mul_of_nonneg_left hle (hp0_nn r)
    · simp
  calc ((q : ℝ) ^ 2 * tvS315 p0 a / (tvZ315 As p0 * (1 - p0 a) ^ 2)) *
        ∑ r : Fin q, (if r ≠ a then p0 r * tvG315 p0 h a r ^ 2 else 0)
      = ((q : ℝ) ^ 2 / (tvZ315 As p0 * (1 - p0 a) ^ 2)) *
          ∑ r : Fin q, ((if r ≠ a then p0 r * tvG315 p0 h a r ^ 2 else 0) * tvS315 p0 a) := by
        rw [← sum_mul]; ring
    _ ≤ ((q : ℝ) ^ 2 / (tvZ315 As p0 * (1 - p0 a) ^ 2)) * ∑ r : Fin q,
          (if r ≠ a then p0 r * ∑ c : Fin q,
            (if c ≠ a then p0 c ^ 2 * (tvG315 p0 h a c - tvG315 p0 h a r) ^ 2 else 0) else 0) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => hstep2 r) (by positivity)
    _ = ∑ r : Fin q, (if r ≠ a then (p0 r / tvZ315 As p0) * ((q : ℝ) ^ 2 / (1 - p0 a) ^ 2) *
          ∑ c : Fin q, (if c ≠ a then p0 c ^ 2 * (tvG315 p0 h a c - tvG315 p0 h a r) ^ 2 else 0) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        split_ifs
        · field_simp [hZ_pos.ne', hZa_pos.ne']
        · ring

private def tvP315 {q : ℕ} (a c r c2 : Fin q) : Prop :=
  a ≠ c ∧ r ≠ c2 ∧ r ≠ a ∧ r ≠ c ∧ c2 ≠ a ∧ c2 ≠ c

private noncomputable def tvT315 (q : ℕ) (As : Finset (Fin q)) (p0 : Fin q → ℝ)
    (h : Fin q → Fin q → ℝ) (a c r c2 : Fin q) : ℝ :=
  ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) * (1 - p0 a)⁻¹ * (h a r - h c r) * (h a r - h a c2)

private lemma tv_lhs_sub_port_sym315 (q : ℕ) (As : Finset (Fin q)) (p0 : Fin q → ℝ)
    (hp0_sum : ∑ r, p0 r = 1) (hZa : ∀ a ∈ As, 0 < 1 - p0 a) (h : Fin q → Fin q → ℝ) :
    tvLhs315 q As p0 h - tvPort315 q As p0 h =
      (1 / 4 : ℝ) * ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
        if tvP315 a c r c2 then
          ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
            ((1 - p0 a)⁻¹ * (tvG315 p0 h a r - tvG315 p0 h a c2) -
             (1 - p0 c)⁻¹ * (tvG315 p0 h c r - tvG315 p0 h c c2)) *
            ((tvG315 p0 h a r - tvG315 p0 h a c2) - (tvG315 p0 h c r - tvG315 p0 h c c2))
        else 0 := by
  have hZa_sum : ∀ a, ∑ r : Fin q, (if r ≠ a then p0 r else 0) = 1 - p0 a := fun a => by
    have h1 := add_sum_erase univ p0 (mem_univ a)
    have h2 : ∑ r : Fin q, (if r ≠ a then p0 r else 0) = ∑ r ∈ univ.erase a, p0 r := by
      rw [← sum_filter]; refine sum_congr (by ext r; simp [ne_comm]) fun _ _ => rfl
    linarith
  have hlhs_expand : tvLhs315 q As p0 h = ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
      if r ≠ a ∧ c ≠ r ∧ c2 ≠ a then tvT315 q As p0 h a c r c2 else 0 := by
    dsimp only [tvLhs315]
    refine sum_congr rfl fun a ha => ?_
    have hZa_ne : 1 - p0 a ≠ 0 := (hZa a ha).ne'
    have hinner : ∀ r : Fin q,
        (if r ≠ a then (q : ℝ) * (p0 r / tvZ315 As p0) * (∑ c ∈ As, if c ≠ r then h a r - h c r else 0) *
          (h a r - (∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0) / (1 - p0 a)) else 0) =
        ∑ c ∈ As, ∑ c2 : Fin q, if r ≠ a ∧ c ≠ r ∧ c2 ≠ a then tvT315 q As p0 h a c r c2 else 0 := by
      intro r
      by_cases hr : r ≠ a
      · rw [if_pos hr]
        have hdiff_eq : h a r - (∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0) / (1 - p0 a) =
            (∑ c2 : Fin q, if c2 ≠ a then p0 c2 * (h a r - h a c2) else 0) / (1 - p0 a) := by
          have h1 : ∑ c2 : Fin q, (if c2 ≠ a then p0 c2 * (h a r - h a c2) else 0) =
              h a r * (∑ c2 : Fin q, if c2 ≠ a then p0 c2 else 0) -
                ∑ c2 : Fin q, if c2 ≠ a then p0 c2 * h a c2 else 0 := by
            have ht : ∀ c2 : Fin q, (if c2 ≠ a then p0 c2 * (h a r - h a c2) else 0) =
                h a r * (if c2 ≠ a then p0 c2 else 0) - (if c2 ≠ a then p0 c2 * h a c2 else 0) :=
              fun c2 => by split_ifs <;> ring
            simp_rw [ht, sum_sub_distrib, ← mul_sum]
          rw [h1, hZa_sum a, sub_div, mul_div_cancel_right₀ _ hZa_ne]
        rw [hdiff_eq, mul_sum, sum_mul]
        refine sum_congr rfl fun c _ => ?_
        have hpull : (q : ℝ) * (p0 r / tvZ315 As p0) * (if c ≠ r then h a r - h c r else 0) *
            ((∑ c2 : Fin q, if c2 ≠ a then p0 c2 * (h a r - h a c2) else 0) / (1 - p0 a)) =
            (q : ℝ) * (p0 r / tvZ315 As p0) * (if c ≠ r then h a r - h c r else 0) * (1 - p0 a)⁻¹ *
              ∑ c2 : Fin q, if c2 ≠ a then p0 c2 * (h a r - h a c2) else 0 := by
          simp only [div_eq_mul_inv]; ring
        rw [hpull, mul_sum]
        refine sum_congr rfl fun c2 _ => ?_
        by_cases hcr : c ≠ r <;> by_cases hc2a : c2 ≠ a <;>
          (simp [hr, hcr, hc2a, tvT315]; try ring)
      · rw [if_neg hr]
        symm
        refine sum_eq_zero fun c _ => sum_eq_zero fun c2 _ => by simp [hr]
    simp_rw [hinner]
    rw [sum_comm]
  have hport_expand : tvPort315 q As p0 h = ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
      if r ≠ a ∧ c ≠ r ∧ c2 ≠ a ∧ c2 = c then tvT315 q As p0 h a c r c2 else 0 := by
    dsimp only [tvPort315]
    refine sum_congr rfl fun a _ => ?_
    have h1 : ∀ r : Fin q, (if r ≠ a then (p0 r / tvZ315 As p0) * ∑ c : Fin q,
        (if c ∈ As ∧ c ≠ r then h c r - h a r else 0) *
        (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) else 0) =
        ∑ c ∈ As, ∑ c2 : Fin q, if r ≠ a ∧ c ≠ r ∧ c2 ≠ a ∧ c2 = c then tvT315 q As p0 h a c r c2 else 0 := by
      intro r
      have hsub : (∑ c : Fin q, (if c ∈ As ∧ c ≠ r then h c r - h a r else 0) *
          (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0)) =
          ∑ c ∈ As, (if c ≠ r ∧ c ≠ a then (h c r - h a r) * ((q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r)) else 0) := by
        have h2 : (∑ c : Fin q, (if c ∈ As ∧ c ≠ r then h c r - h a r else 0) *
            (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0)) =
            ∑ c ∈ univ.filter (fun c => c ∈ As),
              (if c ≠ r ∧ c ≠ a then (h c r - h a r) * ((q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r)) else 0) := by
          rw [sum_filter]
          refine sum_congr rfl fun c _ => ?_
          by_cases hc : c ∈ As <;> by_cases hcr : c ≠ r <;> by_cases hca : c ≠ a <;> simp [hc, hcr, hca]
        rw [h2]
        refine sum_congr (by ext c; simp) fun _ _ => rfl
      by_cases hr : r ≠ a
      · rw [if_pos hr, hsub, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        have h2 : (∑ c2 : Fin q, if r ≠ a ∧ c ≠ r ∧ c2 ≠ a ∧ c2 = c then tvT315 q As p0 h a c r c2 else 0) =
            if c ≠ r ∧ c ≠ a then tvT315 q As p0 h a c r c else 0 := by
          by_cases hcr : c ≠ r <;> by_cases hca : c ≠ a
          · rw [Finset.sum_eq_single c]
            · rw [if_pos ⟨hr, hcr, hca, rfl⟩, if_pos ⟨hcr, hca⟩]
            · intro b _ hbc; exact if_neg (fun h => hbc h.2.2.2)
            · simp
          · rw [if_neg (fun h => hca h.2)]
            exact Finset.sum_eq_zero fun b _ => if_neg (fun ⟨_, _, hba, hbc⟩ => hca (hbc ▸ hba))
          · rw [if_neg (fun h => hcr h.1)]
            exact Finset.sum_eq_zero fun b _ => if_neg (fun ⟨_, hcr', _⟩ => hcr hcr')
          · rw [if_neg (fun h => hcr h.1)]
            exact Finset.sum_eq_zero fun b _ => if_neg (fun ⟨_, hcr', _⟩ => hcr hcr')
        rw [h2]
        by_cases hcr : c ≠ r <;> by_cases hca : c ≠ a
        · rw [if_pos ⟨hcr, hca⟩, if_pos ⟨hcr, hca⟩]; dsimp only [tvT315]; ring
        · simp [hca]
        · simp [hcr]
        · simp [hcr]
      · rw [if_neg hr]
        symm
        refine sum_eq_zero fun c _ => sum_eq_zero fun c2 _ => by simp [hr]
    simp_rw [h1]
    rw [sum_comm]
  have hlhs_sub_port_T : tvLhs315 q As p0 h - tvPort315 q As p0 h =
      ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
        if tvP315 a c r c2 then tvT315 q As p0 h a c r c2 else 0 := by
    rw [hlhs_expand, hport_expand, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun c _ => by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun r _ => by
          rw [← sum_sub_distrib]; refine sum_congr rfl fun c2 _ => ?_
          by_cases hac : a = c
          · subst hac; simp [tvP315, tvT315]
          · by_cases hrc2 : r = c2
            · subst hrc2; simp [tvP315, tvT315]
            · by_cases hcond : r ≠ a ∧ c ≠ r ∧ c2 ≠ a
              · have hP : tvP315 a c r c2 ↔ c2 ≠ c := by simp only [tvP315]; tauto
                by_cases hc2c : c2 = c
                · simp [hcond, hc2c, tvP315, hac]
                · have hP' : tvP315 a c r c2 := hP.mpr hc2c
                  simp [hcond, hc2c, hP']
              · have hnP : ¬ tvP315 a c r c2 := fun hP => hcond ⟨hP.2.2.1, hP.2.2.2.1.symm, hP.2.2.2.2.1⟩
                have hcond2 : ¬(r ≠ a ∧ c ≠ r ∧ c2 ≠ a ∧ c2 = c) := fun h => hcond ⟨h.1, h.2.1, h.2.2.1⟩
                simp [hcond, hnP, hcond2]
  let F : Fin q → Fin q → Fin q → Fin q → ℝ := fun a c r c2 =>
    if tvP315 a c r c2 then tvT315 q As p0 h a c r c2 else 0
  have h1 : (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F a c r c2) =
      ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F c a r c2 := sum_comm
  have h2 : (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F a c r c2) =
      ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F a c c2 r :=
    sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_comm
  have h3 : (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F a c r c2) =
      ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F c a c2 r := by
    rw [h1]; exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_comm
  have h4 : 4 * (tvLhs315 q As p0 h - tvPort315 q As p0 h) = ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
      (F a c r c2 + F c a r c2 + F a c c2 r + F c a c2 r) := by
    rw [hlhs_sub_port_T]
    change 4 * (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F a c r c2) = _
    have hsum4 : 4 * (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F a c r c2) =
        (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F a c r c2) +
        (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F c a r c2) +
        (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F a c c2 r) +
        (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, F c a c2 r) := by
      rw [← h1, ← h2, ← h3]; ring
    rw [hsum4]
    simp only [← sum_add_distrib]
  have h4' : tvLhs315 q As p0 h - tvPort315 q As p0 h =
      (1 / 4 : ℝ) * (4 * (tvLhs315 q As p0 h - tvPort315 q As p0 h)) := by ring
  rw [h4', h4]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun c2 _ => ?_
  by_cases hP : tvP315 a c r c2
  · have hP1 : tvP315 c a r c2 := ⟨hP.1.symm, hP.2.1, hP.2.2.2.1, hP.2.2.1, hP.2.2.2.2.2, hP.2.2.2.2.1⟩
    have hP2 : tvP315 a c c2 r := ⟨hP.1, hP.2.1.symm, hP.2.2.2.2.1, hP.2.2.2.2.2, hP.2.2.1, hP.2.2.2.1⟩
    have hP3 : tvP315 c a c2 r := ⟨hP.1.symm, hP.2.1.symm, hP.2.2.2.2.2, hP.2.2.2.2.1, hP.2.2.2.1, hP.2.2.1⟩
    simp only [F, if_pos hP, if_pos hP1, if_pos hP2, if_pos hP3, tvT315, tvG315]
    ring
  · have hP1 : ¬tvP315 c a r c2 := fun h => hP ⟨h.1.symm, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
    have hP2 : ¬tvP315 a c c2 r := fun h => hP ⟨h.1, h.2.1.symm, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
    have hP3 : ¬tvP315 c a c2 r := fun h => hP ⟨h.1.symm, h.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1, h.2.2.2.1, h.2.2.1⟩
    simp [F, hP, hP1, hP2, hP3]

private lemma two_var_fiber_ineq315 (q : ℕ) (hq : 0 < q) (As : Finset (Fin q))
    (p0 : Fin q → ℝ) (hp0_nn : ∀ r, 0 ≤ p0 r) (hp0_sum : ∑ r, p0 r = 1)
    (hZa : ∀ a ∈ As, 0 < 1 - p0 a) (h : Fin q → Fin q → ℝ) :
    tvPort315 q As p0 h ≤ tvLhs315 q As p0 h + (1 / (2 * (q : ℝ))) * tvPgsq315 q As p0 h := by
  have hZ_nn : 0 ≤ tvZ315 As p0 := sum_nonneg fun a ha => (hZa a ha).le
  by_cases hZ0 : tvZ315 As p0 = 0
  · simp only [tvLhs315, tvPort315, tvPgsq315, hZ0, div_zero, mul_zero, zero_mul, ite_self, sum_const_zero, add_zero, le_refl]
  have hZ_pos : 0 < tvZ315 As p0 := lt_of_le_of_ne hZ_nn (Ne.symm hZ0)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hZa_sum : ∀ a, ∑ r : Fin q, (if r ≠ a then p0 r else 0) = 1 - p0 a := fun a => by
    have h1 := add_sum_erase univ p0 (mem_univ a)
    have h2 : ∑ r : Fin q, (if r ≠ a then p0 r else 0) = ∑ r ∈ univ.erase a, p0 r := by
      rw [← sum_filter]; refine sum_congr (by ext r; simp [ne_comm]) fun _ _ => rfl
    linarith
  have hquad : ∀ a ∈ As, ∀ c ∈ As, ∀ xa xc : ℝ,
      -(if p0 a > p0 c then ((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹) * xc ^ 2
        else if p0 c > p0 a then ((1 - p0 c)⁻¹ - (1 - p0 a)⁻¹) ^ 2 / (4 * (1 - p0 c)⁻¹) * xa ^ 2
        else 0) ≤
        ((1 - p0 a)⁻¹ * xa - (1 - p0 c)⁻¹ * xc) * (xa - xc) := by
    intro a ha c hc xa xc
    have hwa : 0 < (1 - p0 a)⁻¹ := inv_pos.mpr (hZa a ha)
    have hwc : 0 < (1 - p0 c)⁻¹ := inv_pos.mpr (hZa c hc)
    set wa := (1 - p0 a)⁻¹
    set wc := (1 - p0 c)⁻¹
    by_cases hgt : p0 a > p0 c
    · rw [if_pos hgt]
      have hsq : 0 ≤ (wa * xa - (wa + wc) / 2 * xc) ^ 2 / wa := div_nonneg (sq_nonneg _) hwa.le
      have hid : (wa * xa - wc * xc) * (xa - xc) =
          (wa * xa - (wa + wc) / 2 * xc) ^ 2 / wa - (wa - wc) ^ 2 / (4 * wa) * xc ^ 2 := by
        field_simp [hwa.ne']; ring
      linarith
    · rw [if_neg hgt]
      by_cases hlt : p0 c > p0 a
      · rw [if_pos hlt]
        have hsq : 0 ≤ (wc * xc - (wa + wc) / 2 * xa) ^ 2 / wc := div_nonneg (sq_nonneg _) hwc.le
        have hid : (wa * xa - wc * xc) * (xa - xc) =
            (wc * xc - (wa + wc) / 2 * xa) ^ 2 / wc - (wc - wa) ^ 2 / (4 * wc) * xa ^ 2 := by
          field_simp [hwc.ne']; ring
        linarith
      · rw [if_neg hlt]
        have heq : p0 a = p0 c := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hweq : wa = wc := by simp [wa, wc, heq]
        rw [hweq]
        nlinarith [sq_nonneg (xa - xc), hwc]
  let negTerm : Fin q → Fin q → Fin q → Fin q → ℝ := fun a c r c2 =>
    if tvP315 a c r c2 ∧ p0 a > p0 c then
      ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
        (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) * (tvG315 p0 h c r - tvG315 p0 h c c2) ^ 2
    else 0
  have h1 : -(tvLhs315 q As p0 h - tvPort315 q As p0 h) ≤
      (1 / 2 : ℝ) * ∑ c ∈ As, ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 := by
    rw [tv_lhs_sub_port_sym315 q As p0 hp0_sum hZa h, neg_mul_eq_mul_neg]
    have hterm_le : ∀ a ∈ As, ∀ c ∈ As, ∀ r : Fin q, ∀ c2 : Fin q,
        -(if tvP315 a c r c2 then ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
            ((1 - p0 a)⁻¹ * (tvG315 p0 h a r - tvG315 p0 h a c2) -
             (1 - p0 c)⁻¹ * (tvG315 p0 h c r - tvG315 p0 h c c2)) *
            ((tvG315 p0 h a r - tvG315 p0 h a c2) - (tvG315 p0 h c r - tvG315 p0 h c c2)) else 0) ≤
          negTerm a c r c2 + negTerm c a r c2 := by
      intro a ha c hc r c2
      by_cases hP : tvP315 a c r c2
      · have hPc : tvP315 c a r c2 := ⟨hP.1.symm, hP.2.1, hP.2.2.2.1, hP.2.2.1, hP.2.2.2.2.2, hP.2.2.2.2.1⟩
        rw [if_pos hP]
        have hq4 := hquad a ha c hc (tvG315 p0 h a r - tvG315 p0 h a c2) (tvG315 p0 h c r - tvG315 p0 h c c2)
        have hfac_nn : 0 ≤ (q : ℝ) * p0 r * p0 c2 / tvZ315 As p0 :=
          div_nonneg (mul_nonneg (mul_nonneg hq_pos.le (hp0_nn r)) (hp0_nn c2)) hZ_pos.le
        have hmul := mul_le_mul_of_nonneg_left hq4 hfac_nn
        by_cases hgt : p0 a > p0 c
        · have hn : ¬(p0 c > p0 a) := not_lt.mpr hgt.le
          rw [if_pos hgt] at hmul
          have hnt1 : negTerm a c r c2 = ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
              (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) *
              (tvG315 p0 h c r - tvG315 p0 h c c2) ^ 2 := if_pos ⟨hP, hgt⟩
          have hnt2 : negTerm c a r c2 = 0 := if_neg (fun h => hn h.2)
          rw [hnt1, hnt2, add_zero]
          linarith
        · by_cases hlt : p0 c > p0 a
          · rw [if_neg hgt, if_pos hlt] at hmul
            have hnt1 : negTerm a c r c2 = 0 := if_neg (fun h => hgt h.2)
            have hnt2 : negTerm c a r c2 = ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
                (((1 - p0 c)⁻¹ - (1 - p0 a)⁻¹) ^ 2 / (4 * (1 - p0 c)⁻¹)) *
                (tvG315 p0 h a r - tvG315 p0 h a c2) ^ 2 := if_pos ⟨hPc, hlt⟩
            rw [hnt1, hnt2, zero_add]
            linarith
          · rw [if_neg hgt, if_neg hlt, neg_zero, mul_zero] at hmul
            have hnt1 : negTerm a c r c2 = 0 := if_neg (fun h => hgt h.2)
            have hnt2 : negTerm c a r c2 = 0 := if_neg (fun h => hlt h.2)
            rw [hnt1, hnt2, add_zero]
            linarith
      · have hPc : ¬tvP315 c a r c2 := fun h => hP ⟨h.1.symm, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
        simp [negTerm, hP, hPc]
    have hsum_neg : (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
        -(if tvP315 a c r c2 then ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
            ((1 - p0 a)⁻¹ * (tvG315 p0 h a r - tvG315 p0 h a c2) -
             (1 - p0 c)⁻¹ * (tvG315 p0 h c r - tvG315 p0 h c c2)) *
            ((tvG315 p0 h a r - tvG315 p0 h a c2) - (tvG315 p0 h c r - tvG315 p0 h c c2)) else 0)) ≤
        2 * ∑ c ∈ As, ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 := by
      have hle1 : (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
          -(if tvP315 a c r c2 then ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
              ((1 - p0 a)⁻¹ * (tvG315 p0 h a r - tvG315 p0 h a c2) -
               (1 - p0 c)⁻¹ * (tvG315 p0 h c r - tvG315 p0 h c c2)) *
              ((tvG315 p0 h a r - tvG315 p0 h a c2) - (tvG315 p0 h c r - tvG315 p0 h c c2)) else 0)) ≤
          ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, (negTerm a c r c2 + negTerm c a r c2) := by
        refine sum_le_sum fun a ha => sum_le_sum fun c hc =>
          sum_le_sum fun r _ => sum_le_sum fun c2 _ => hterm_le a ha c hc r c2
      have hsplit : (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, (negTerm a c r c2 + negTerm c a r c2)) =
          2 * ∑ c ∈ As, ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 := by
        have hs : ∀ a c r, (∑ c2 : Fin q, (negTerm a c r c2 + negTerm c a r c2)) =
            (∑ c2 : Fin q, negTerm a c r c2) + ∑ c2 : Fin q, negTerm c a r c2 := fun a c r => sum_add_distrib
        simp_rw [hs, sum_add_distrib]
        have hswap : (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2) =
            ∑ c ∈ As, ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 := sum_comm
        have hswap2 : (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm c a r c2) =
            ∑ c ∈ As, ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 := rfl
        linarith
      linarith
    have hpush : -(∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
        (if tvP315 a c r c2 then ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
            ((1 - p0 a)⁻¹ * (tvG315 p0 h a r - tvG315 p0 h a c2) -
             (1 - p0 c)⁻¹ * (tvG315 p0 h c r - tvG315 p0 h c c2)) *
            ((tvG315 p0 h a r - tvG315 p0 h a c2) - (tvG315 p0 h c r - tvG315 p0 h c c2)) else 0)) =
        ∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q,
          -(if tvP315 a c r c2 then ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
              ((1 - p0 a)⁻¹ * (tvG315 p0 h a r - tvG315 p0 h a c2) -
               (1 - p0 c)⁻¹ * (tvG315 p0 h c r - tvG315 p0 h c c2)) *
              ((tvG315 p0 h a r - tvG315 p0 h a c2) - (tvG315 p0 h c r - tvG315 p0 h c c2)) else 0) := by
      simp_rw [← sum_neg_distrib]
    calc (1 / 4 : ℝ) * -(∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, _)
        = (1 / 4 : ℝ) * (∑ a ∈ As, ∑ c ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, -_) := by rw [hpush]
      _ ≤ (1 / 4 : ℝ) * (2 * ∑ c ∈ As, ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2) :=
            mul_le_mul_of_nonneg_left hsum_neg (by norm_num)
      _ = (1 / 2 : ℝ) * ∑ c ∈ As, ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 := by ring
  have h2 : ∀ c ∈ As, (1 / 2 : ℝ) * ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 ≤
      (1 / (2 * (q : ℝ))) * ((q : ℝ) ^ 2 * tvS315 p0 c / (tvZ315 As p0 * (1 - p0 c) ^ 2)) *
        ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0) := by
    intro c hc
    have hZc_pos := hZa c hc
    have hinner_a : ∀ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 ≤
        if p0 a > p0 c then
          ((q : ℝ) / tvZ315 As p0) * ((p0 a - p0 c) ^ 2 / (1 - p0 c) ^ 2) *
            ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0)
        else 0 := by
      intro a ha
      by_cases hgt : p0 a > p0 c
      · rw [if_pos hgt]
        have hZa_pos := hZa a ha
        have hcoeff_eq : (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) * (1 - p0 a) =
            (1 / 4 : ℝ) * ((p0 a - p0 c) ^ 2 / (1 - p0 c) ^ 2) := by
          field_simp [hZa_pos.ne', hZc_pos.ne']; ring
        have hcoeff_nn : 0 ≤ ((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹) := by positivity
        let K := ((q : ℝ) / tvZ315 As p0) * (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹))
        have hK_nn : 0 ≤ K := mul_nonneg (div_nonneg hq_pos.le hZ_pos.le) hcoeff_nn
        have hterm_bd : ∀ r c2, negTerm a c r c2 ≤
            2 * K * (if r ≠ c ∧ c2 ≠ a then (p0 r * tvG315 p0 h c r ^ 2) * p0 c2 else 0) +
            2 * K * (if r ≠ a ∧ c2 ≠ c then p0 r * (p0 c2 * tvG315 p0 h c c2 ^ 2) else 0) := by
          intro r c2
          by_cases hP : tvP315 a c r c2
          · have h1 : r ≠ c ∧ c2 ≠ a := ⟨hP.2.2.2.1, hP.2.2.2.2.1⟩
            have h2' : r ≠ a ∧ c2 ≠ c := ⟨hP.2.2.1, hP.2.2.2.2.2⟩
            rw [if_pos h1, if_pos h2']
            have hnt : negTerm a c r c2 = ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
                (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) *
                (tvG315 p0 h c r - tvG315 p0 h c c2) ^ 2 := if_pos ⟨hP, hgt⟩
            rw [hnt]
            have hfac_nn : 0 ≤ ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
                (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) :=
              mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hq_pos.le (hp0_nn r)) (hp0_nn c2)) hZ_pos.le) hcoeff_nn
            have hsq_bd : (tvG315 p0 h c r - tvG315 p0 h c c2) ^ 2 ≤ 2 * tvG315 p0 h c r ^ 2 + 2 * tvG315 p0 h c c2 ^ 2 := by
              nlinarith [sq_nonneg (tvG315 p0 h c r + tvG315 p0 h c c2)]
            have hmul := mul_le_mul_of_nonneg_left hsq_bd hfac_nn
            have hsplit : ((q : ℝ) * p0 r * p0 c2 / tvZ315 As p0) *
                (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) *
                (2 * tvG315 p0 h c r ^ 2 + 2 * tvG315 p0 h c c2 ^ 2) =
                2 * K * ((p0 r * tvG315 p0 h c r ^ 2) * p0 c2) +
                  2 * K * (p0 r * (p0 c2 * tvG315 p0 h c c2 ^ 2)) := by
              dsimp only [K]; ring
            linarith
          · have hnt : negTerm a c r c2 = 0 := if_neg (fun h => hP h.1)
            rw [hnt]
            have ha1 : 0 ≤ 2 * K * (if r ≠ c ∧ c2 ≠ a then (p0 r * tvG315 p0 h c r ^ 2) * p0 c2 else 0) := by
              split_ifs
              · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hp0_nn r) (sq_nonneg _)) (hp0_nn c2))
              · positivity
            have ha2 : 0 ≤ 2 * K * (if r ≠ a ∧ c2 ≠ c then p0 r * (p0 c2 * tvG315 p0 h c c2 ^ 2) else 0) := by
              split_ifs
              · exact mul_nonneg (by positivity) (mul_nonneg (hp0_nn r) (mul_nonneg (hp0_nn c2) (sq_nonneg _)))
              · positivity
            linarith
        have hS1 : ∑ r : Fin q, ∑ c2 : Fin q,
              (if r ≠ c ∧ c2 ≠ a then (p0 r * tvG315 p0 h c r ^ 2) * p0 c2 else 0) =
            (∑ r : Fin q, if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0) *
              (∑ c2 : Fin q, if c2 ≠ a then p0 c2 else 0) := by
          rw [sum_mul]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun c2 _ => ?_
          by_cases hrc : r ≠ c <;> by_cases hc2a : c2 ≠ a <;> simp [hrc, hc2a]
        have hS2 : ∑ r : Fin q, ∑ c2 : Fin q,
              (if r ≠ a ∧ c2 ≠ c then p0 r * (p0 c2 * tvG315 p0 h c c2 ^ 2) else 0) =
            (∑ r : Fin q, if r ≠ a then p0 r else 0) *
              (∑ c2 : Fin q, if c2 ≠ c then p0 c2 * tvG315 p0 h c c2 ^ 2 else 0) := by
          rw [sum_mul]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun c2 _ => ?_
          by_cases hra : r ≠ a <;> by_cases hc2c : c2 ≠ c <;> simp [hra, hc2c]
        calc ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2
            ≤ ∑ r : Fin q, ∑ c2 : Fin q,
                (2 * K * (if r ≠ c ∧ c2 ≠ a then (p0 r * tvG315 p0 h c r ^ 2) * p0 c2 else 0) +
                 2 * K * (if r ≠ a ∧ c2 ≠ c then p0 r * (p0 c2 * tvG315 p0 h c c2 ^ 2) else 0)) :=
              sum_le_sum fun r _ => sum_le_sum fun c2 _ => hterm_bd r c2
          _ = 2 * K * (∑ r : Fin q, ∑ c2 : Fin q,
                (if r ≠ c ∧ c2 ≠ a then (p0 r * tvG315 p0 h c r ^ 2) * p0 c2 else 0)) +
              2 * K * (∑ r : Fin q, ∑ c2 : Fin q,
                (if r ≠ a ∧ c2 ≠ c then p0 r * (p0 c2 * tvG315 p0 h c c2 ^ 2) else 0)) := by
              simp_rw [sum_add_distrib, ← mul_sum]
          _ = 4 * ((q : ℝ) / tvZ315 As p0) * (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) *
                (1 - p0 a) * ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0) := by
              rw [hS1, hS2, hZa_sum a]; dsimp only [K]; ring
          _ = ((q : ℝ) / tvZ315 As p0) * ((p0 a - p0 c) ^ 2 / (1 - p0 c) ^ 2) *
                ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0) := by
              have h4eq : 4 * ((q : ℝ) / tvZ315 As p0) *
                  (((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) * (1 - p0 a) =
                  4 * ((q : ℝ) / tvZ315 As p0) *
                    ((((1 - p0 a)⁻¹ - (1 - p0 c)⁻¹) ^ 2 / (4 * (1 - p0 a)⁻¹)) * (1 - p0 a)) := by ring
              rw [h4eq, hcoeff_eq]; ring
      · rw [if_neg hgt]
        have h0 : ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 = 0 := by
          refine sum_eq_zero fun r _ => sum_eq_zero fun c2 _ => ?_
          exact if_neg (fun h => hgt h.2)
        rw [h0]
    have hsum_pa : ∑ a ∈ As, (if p0 a > p0 c then (p0 a - p0 c) ^ 2 else 0) ≤ tvS315 p0 c := by
      have hle_a : ∀ a ∈ As, (if p0 a > p0 c then (p0 a - p0 c) ^ 2 else 0) ≤
          if a ≠ c then p0 a ^ 2 else 0 := by
        intro a _
        by_cases hgt : p0 a > p0 c
        · have hac : a ≠ c := fun h => by subst h; linarith
          rw [if_pos hgt, if_pos hac]
          have h1 : 0 ≤ p0 a - p0 c := sub_nonneg.mpr hgt.le
          have h2 : p0 a - p0 c ≤ p0 a := sub_le_self _ (hp0_nn c)
          exact sq_le_sq' (by linarith) h2
        · rw [if_neg hgt]; split_ifs <;> positivity
      calc ∑ a ∈ As, (if p0 a > p0 c then (p0 a - p0 c) ^ 2 else 0)
          ≤ ∑ a ∈ As, (if a ≠ c then p0 a ^ 2 else 0) := sum_le_sum hle_a
        _ ≤ ∑ a : Fin q, (if a ≠ c then p0 a ^ 2 else 0) :=
            sum_le_univ_sum_of_nonneg fun a => by split_ifs <;> positivity
        _ = tvS315 p0 c := rfl
    calc (1 / 2 : ℝ) * ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2
        ≤ (1 / 2 : ℝ) * ∑ a ∈ As, (if p0 a > p0 c then
            ((q : ℝ) / tvZ315 As p0) * ((p0 a - p0 c) ^ 2 / (1 - p0 c) ^ 2) *
              ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0)
          else 0) := mul_le_mul_of_nonneg_left (sum_le_sum hinner_a) (by norm_num)
      _ = (1 / 2 : ℝ) * (((q : ℝ) / (tvZ315 As p0 * (1 - p0 c) ^ 2)) *
            (∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0))) *
            ∑ a ∈ As, (if p0 a > p0 c then (p0 a - p0 c) ^ 2 else 0) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          split_ifs
          · field_simp [hZ_pos.ne', hZc_pos.ne']
          · ring
      _ ≤ (1 / 2 : ℝ) * (((q : ℝ) / (tvZ315 As p0 * (1 - p0 c) ^ 2)) *
            (∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0))) * tvS315 p0 c := by
          refine mul_le_mul_of_nonneg_left hsum_pa ?_
          exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hq_pos.le (mul_nonneg hZ_pos.le (sq_nonneg _)))
            (sum_nonneg fun r _ => by split_ifs <;> [exact mul_nonneg (hp0_nn r) (sq_nonneg _); rfl]))
      _ = (1 / (2 * (q : ℝ))) * ((q : ℝ) ^ 2 * tvS315 p0 c / (tvZ315 As p0 * (1 - p0 c) ^ 2)) *
            ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0) := by
          field_simp [hq_pos.ne']
  have hneg_ub : -(tvLhs315 q As p0 h - tvPort315 q As p0 h) ≤
      (1 / (2 * (q : ℝ))) * ∑ c ∈ As, ((q : ℝ) ^ 2 * tvS315 p0 c / (tvZ315 As p0 * (1 - p0 c) ^ 2)) *
        ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0) := by
    calc -(tvLhs315 q As p0 h - tvPort315 q As p0 h)
        ≤ (1 / 2 : ℝ) * ∑ c ∈ As, ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 := h1
      _ = ∑ c ∈ As, (1 / 2 : ℝ) * ∑ a ∈ As, ∑ r : Fin q, ∑ c2 : Fin q, negTerm a c r c2 := by rw [mul_sum]
      _ ≤ ∑ c ∈ As, (1 / (2 * (q : ℝ))) * ((q : ℝ) ^ 2 * tvS315 p0 c / (tvZ315 As p0 * (1 - p0 c) ^ 2)) *
            ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0) := sum_le_sum h2
      _ = (1 / (2 * (q : ℝ))) * ∑ c ∈ As, ((q : ℝ) ^ 2 * tvS315 p0 c / (tvZ315 As p0 * (1 - p0 c) ^ 2)) *
            ∑ r : Fin q, (if r ≠ c then p0 r * tvG315 p0 h c r ^ 2 else 0) := by
          rw [mul_sum]; refine sum_congr rfl fun c _ => by ring
  have hfinal : -(tvLhs315 q As p0 h - tvPort315 q As p0 h) ≤ (1 / (2 * (q : ℝ))) * tvPgsq315 q As p0 h :=
    le_trans hneg_ub (mul_le_mul_of_nonneg_left (tv_pgsq_lb315 q hq As p0 hp0_nn hp0_sum hZa hZ_pos h) (by positivity))
  linarith

private lemma portOf_spec315 {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D : ℝ} (S : Finset (Fin n)) (hS : IsValidPartition G d η A C D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) {s : Fin n} (hs : s ∈ extBoundary G B) :
    portOf G B s ∈ B ∧ G.Adj s (portOf G B s) ∧ portOf G B s ∈ ports G B ∧
      s ∉ B ∧ (∀ u, G.Adj s u → u ≠ portOf G B s → u ∈ univ \ B) := by
  have hs_mem := hs
  rw [extBoundary, mem_filter] at hs_mem
  have hsB : s ∉ B := hs_mem.2.1
  have hex : ∃ u, u ∈ B ∧ G.Adj s u := hs_mem.2.2
  have hspec := Classical.choose_spec hex
  have hρ_eq : portOf G B s = Classical.choose hex := by simp [portOf, hex]
  have hρB : portOf G B s ∈ B := hρ_eq ▸ hspec.1
  have hadj : G.Adj s (portOf G B s) := hρ_eq ▸ hspec.2
  have hρ_ports : portOf G B s ∈ ports G B := by
    rw [ports, mem_filter]
    exact ⟨hρB, s, hs, hadj.symm⟩
  have hsS : s ∈ S := extBoundary_subset_S G S hB hs
  have huniq := hS.2.2.2.1 s hsS B hB
  refine ⟨hρB, hadj, hρ_ports, hsB, fun u hsu hune => ?_⟩
  rw [mem_sdiff]
  refine ⟨mem_univ _, fun huB => ?_⟩
  have hsub : ({u, portOf G B s} : Finset (Fin n)) ⊆ B.filter (fun v => G.Adj s v) := by
    intro v hv
    rw [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_filter.mpr ⟨huB, hsu⟩
    · exact mem_filter.mpr ⟨hρB, hadj⟩
  have hcard2 := card_le_card hsub
  rw [card_pair hune] at hcard2
  omega

private lemma condExp_eq_div_of_set {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (Λ : Finset V) (f : (V → Fin q) → ℝ) (x : V → Fin q)
    (S : Finset (V → Fin q)) (hS : ∀ y, (∀ w ∈ Λ, y w = x w) ↔ y ∈ S) :
    SpinGirth5.condExp μ Λ f x = (∑ y ∈ S, μ y * f y) / (∑ y ∈ S, μ y) := by
  dsimp only [SpinGirth5.condExp]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext y; simp only [mem_filter, mem_univ, true_and]; exact hS y
  · refine sum_congr ?_ fun _ _ => rfl
    ext y; simp only [mem_filter, mem_univ, true_and]; exact hS y

private lemma block_cross_single_le {n q : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D : ℝ} (S : Finset (Fin n)) (hd : 0 < d) (hA : 0 < A) (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S) (ha : 2 ≤ (q : ℝ) - deltaBar d η)
    (f : (Fin n → Fin q) → ℝ) {B : Finset (Fin n)} (hB : B ∈ blocks G S)
    {s : Fin n} (hs : s ∈ extBoundary G B) :
    ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
        (fun σ => recolorGrad G f c σ s * portGrad G q B f c σ (portOf G B s)) ≤
      (q : ℝ) * MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) (accelSingle G q s f)
          (blockLap (MarkovMixing.properColoringDist G q) B f) +
        (2 / ((q : ℝ) - deltaBar d η)) * ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
          (fun σ => portGrad G q B f c σ (portOf G B s) ^ 2) := by
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg315 (q := q) G
  set ρ := portOf G B s
  obtain ⟨hρB, hadj_sρ, _, hsB, huniq_s⟩ := portOf_spec315 G S hS hB hs
  have hs_ne_ρ : s ≠ ρ := G.ne_of_adj hadj_sρ
  have ha_pos : 0 < (q : ℝ) - deltaBar d η := by linarith
  have hΔ_pos : 0 < deltaBar d η := by
    have : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd _
    dsimp [deltaBar]; linarith
  have hq_gt_a : (q : ℝ) - deltaBar d η < (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < q := by linarith
  have hq_nat_pos : 0 < q := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0; simp at hq_pos
  let Λ : Finset (Fin n) := (univ \ B).erase s
  have hsΛ : s ∉ Λ := notMem_erase s (univ \ B)
  have hρΛ : ρ ∉ Λ := fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hρB
  have hinsert_Λ : insert s Λ = univ \ B := insert_erase (mem_sdiff.mpr ⟨mem_univ _, hsB⟩)
  -- Fiberwise inequality at each x with 0 < μ x
  have hfib : ∀ x : Fin n → Fin q, 0 < μ x →
      let F := univ.filter (fun z : Fin n → Fin q => ∀ w ∈ Λ, z w = x w)
      ∑ z ∈ F, μ z * ∑ c : Fin q, recolorGrad G f c z s * portGrad G q B f c z ρ ≤
        (q : ℝ) * ∑ z ∈ F, μ z * (accelSingle G q s f z * blockLap μ B f z) +
          (2 / ((q : ℝ) - deltaBar d η)) * ∑ z ∈ F, μ z * ∑ c : Fin q, portGrad G q B f c z ρ ^ 2 := by
    intro x hx F
    let A_s_all : Finset (Fin q) := univ.filter (fun c : Fin q => ∀ u ∈ Λ, G.Adj s u → x u ≠ c)
    have hsS : s ∈ S := extBoundary_subset_S G S hB hs
    have hdeg_s : (G.degree s : ℝ) ≤ deltaBar d η :=
      deg_le_deltaBar_of_gb315 G hd hA hα (hS.2.1 hsS)
    have hAs_card : 3 ≤ A_s_all.card := by
      let bad : Finset (Fin q) := ((G.neighborFinset s).erase ρ).image x
      have hcompl : (univ : Finset (Fin q)) \ bad ⊆ A_s_all := by
        intro c hc
        rw [mem_sdiff, mem_image] at hc
        rw [mem_filter]
        refine ⟨hc.1, fun u hu hsu hux => hc.2 ⟨u, mem_erase.mpr ⟨?_, (G.mem_neighborFinset s u).mpr hsu⟩, hux⟩⟩
        exact fun hur => hρΛ (hur ▸ hu)
      have hbad_card : bad.card ≤ G.degree s - 1 := by
        calc bad.card ≤ ((G.neighborFinset s).erase ρ).card := card_image_le
          _ = (G.neighborFinset s).card - 1 := card_erase_of_mem ((G.mem_neighborFinset s ρ).mpr hadj_sρ)
          _ = G.degree s - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      have h1 : q - (G.degree s - 1) ≤ A_s_all.card := by
        have hle := card_le_card hcompl
        have hsdiff : q - bad.card ≤ ((univ : Finset (Fin q)) \ bad).card := by
          have := card_sdiff_add_card_inter (univ : Finset (Fin q)) bad
          rw [univ_inter, card_fin] at this
          omega
        omega
      have hdeg1 : 1 ≤ G.degree s := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact card_pos.mpr ⟨ρ, (G.mem_neighborFinset s ρ).mpr hadj_sρ⟩
      have hq3 : (3 : ℝ) ≤ (q : ℝ) - ((G.degree s : ℝ) - 1) := by linarith
      have hnat3 : 3 ≤ q - (G.degree s - 1) := by
        have hcast1 : ((G.degree s - 1 : ℕ) : ℝ) = (G.degree s : ℝ) - 1 := by
          rw [Nat.cast_sub hdeg1]; norm_num
        have hq3' : (3 : ℝ) ≤ ((q - (G.degree s - 1) : ℕ) : ℝ) := by
          by_cases hle : G.degree s - 1 ≤ q
          · rw [Nat.cast_sub hle, hcast1]; linarith
          · exfalso
            have hlt : q < G.degree s - 1 := not_le.mp hle
            have hlt' : (q : ℝ) < ((G.degree s - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
            rw [hcast1] at hlt'
            linarith
        exact_mod_cast hq3'
      omega
    have hex_ne : ∀ r : Fin q, ∃ a ∈ A_s_all, a ≠ r := fun r => by
      have hcard_pos : 0 < (A_s_all.erase r).card := by
        have := card_erase_le (a := r) (s := A_s_all)
        have : A_s_all.card - 1 ≤ (A_s_all.erase r).card := by
          by_cases hr : r ∈ A_s_all
          · rw [card_erase_of_mem hr]
          · rw [erase_eq_of_notMem hr]; omega
        omega
      rcases card_pos.mp hcard_pos with ⟨a, ha⟩
      exact ⟨a, mem_of_mem_erase ha, ne_of_mem_erase ha⟩
    let F_ar : Fin q → Fin q → Finset (Fin n → Fin q) := fun a r =>
      F.filter (fun z => z s = a ∧ z ρ = r ∧ MarkovMixing.IsProperColoring G z)
    have hF_ar_eq : ∀ r : Fin q, ∀ a ∈ A_s_all, a ≠ r → ∀ a' ∈ A_s_all, a' ≠ r →
        (F_ar a r).card = (F_ar a' r).card := by
      have hle_sub : ∀ r : Fin q, ∀ a ∈ A_s_all, a ≠ r → ∀ a' ∈ A_s_all, a' ≠ r →
          (F_ar a r).card ≤ (F_ar a' r).card := by
        intro r a _ _ a' ha' ha'r
        refine card_le_card_of_injOn (fun z => Function.update z s a') ?_ ?_
        · intro z hz
          rw [mem_coe, mem_filter] at hz
          rcases hz with ⟨hzF, hzs, hzρ, hzprop⟩
          rw [mem_coe, mem_filter]
          refine ⟨mem_filter.mpr ⟨mem_univ _, fun w hw => ?_⟩, Function.update_self _ _ _, ?_, ?_⟩
          · have hws : w ≠ s := fun h => hsΛ (h ▸ hw)
            dsimp only
            rw [Function.update_of_ne hws]
            exact (mem_filter.mp hzF).2 w hw
          · dsimp only
            rw [Function.update_of_ne hs_ne_ρ.symm, hzρ]
          · refine (isProper_update_iff315 G s hzprop a').mpr fun u hsu => ?_
            by_cases huρ : u = ρ
            · subst huρ; rw [hzρ]; exact ha'r.symm
            · have huB := huniq_s u hsu huρ
              have hus : u ≠ s := (G.ne_of_adj hsu).symm
              have huΛ : u ∈ Λ := mem_erase.mpr ⟨hus, huB⟩
              rw [(mem_filter.mp hzF).2 u huΛ]
              exact (mem_filter.mp ha').2 u huΛ hsu
        · intro z₁ hz₁ z₂ hz₂ heq
          rw [mem_coe, mem_filter] at hz₁ hz₂
          funext w
          by_cases hws : w = s
          · subst hws; rw [hz₁.2.1, hz₂.2.1]
          · have h1 := congrFun heq w
            simpa [Function.update_of_ne hws] using h1
      intro r a ha har a' ha' ha'r
      exact le_antisymm (hle_sub r a ha har a' ha' ha'r) (hle_sub r a' ha' ha'r a ha har)
    let w : Fin q → ℕ := fun r => (F_ar (Classical.choose (hex_ne r)) r).card
    have hw_eq : ∀ r : Fin q, ∀ a ∈ A_s_all, a ≠ r → (F_ar a r).card = w r := fun r a ha har => by
      have hspec := Classical.choose_spec (hex_ne r)
      exact hF_ar_eq r a ha har _ hspec.1 hspec.2
    have hprop_mem : ∀ z ∈ F, MarkovMixing.IsProperColoring G z → z s ∈ A_s_all ∧ z s ≠ z ρ := by
      intro z hzF hzprop
      refine ⟨mem_filter.mpr ⟨mem_univ _, fun u hu hsu => ?_⟩, ?_⟩
      · have h1 := hzprop s u hsu
        rw [(mem_filter.mp hzF).2 u hu] at h1
        exact h1.symm
      · exact hzprop s ρ hadj_sρ
    have hxF : x ∈ F := mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩
    have hx_prop : MarkovMixing.IsProperColoring G x := (properColoringDist_pos_iff315 G x).mp hx
    have hx_mem := hprop_mem x hxF hx_prop
    let W : ℝ := ∑ r : Fin q, (w r : ℝ)
    have hW_pos : 0 < W := by
      have hw_x : 0 < w (x ρ) := by
        rw [← hw_eq (x ρ) (x s) hx_mem.1 hx_mem.2]
        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hxF, rfl, rfl, hx_prop⟩⟩
      have hx_le : (w (x ρ) : ℝ) ≤ W :=
        single_le_sum (fun r _ => Nat.cast_nonneg (w r)) (mem_univ (x ρ))
      linarith [show (0 : ℝ) < (w (x ρ) : ℝ) from by exact_mod_cast hw_x]
    let p0 : Fin q → ℝ := fun r => (w r : ℝ) / W
    have hp0_nn : ∀ r, 0 ≤ p0 r := fun r => div_nonneg (Nat.cast_nonneg _) hW_pos.le
    have hp0_sum : ∑ r, p0 r = 1 := by
      simp only [p0, ← sum_div]
      exact div_self hW_pos.ne'
    let As : Finset (Fin q) := A_s_all.filter (fun a => 0 < 1 - p0 a)
    have hZa : ∀ a ∈ As, 0 < 1 - p0 a := fun a ha => (mem_filter.mp ha).2
    have hnotAs : ∀ a : Fin q, a ∈ A_s_all → a ∉ As → ∀ r : Fin q, r ≠ a → w r = 0 := by
      intro a ha haAs r hra
      rw [mem_filter] at haAs
      have hle : 1 - p0 a ≤ 0 := not_lt.mp fun hlt => haAs ⟨ha, hlt⟩
      have hp0_a_le : p0 a ≤ 1 := by
        rw [← hp0_sum]
        exact single_le_sum (fun r' _ => hp0_nn r') (mem_univ a)
      have hp0_a_eq : p0 a = 1 := le_antisymm hp0_a_le (by linarith)
      have hp0_r : p0 r = 0 := by
        have hsum_er : ∑ r' ∈ univ.erase a, p0 r' = 0 := by
          have := add_sum_erase univ p0 (mem_univ a)
          linarith
        exact le_antisymm (by
          have := single_le_sum (fun r' _ => hp0_nn r') (mem_erase.mpr ⟨hra, mem_univ r⟩)
          linarith) (hp0_nn r)
      have hw_r0 : (w r : ℝ) = 0 := by
        have := div_eq_zero_iff.mp hp0_r
        rcases this with h0 | hW0
        · exact h0
        · exact False.elim (hW_pos.ne' hW0)
      exact_mod_cast hw_r0
    have hprop_As : ∀ z ∈ F, MarkovMixing.IsProperColoring G z → z s ∈ As := by
      intro z hzF hzprop
      have hz_m := hprop_mem z hzF hzprop
      by_contra hzAs
      have hw0 := hnotAs (z s) hz_m.1 hzAs (z ρ) hz_m.2.symm
      have hpos : 0 < (F_ar (z s) (z ρ)).card :=
        card_pos.mpr ⟨z, mem_filter.mpr ⟨hzF, rfl, rfl, hzprop⟩⟩
      rw [hw_eq (z ρ) (z s) hz_m.1 hz_m.2] at hpos
      omega
    have hne_prop : Nonempty {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} := ⟨⟨x, hx_prop⟩⟩
    have hcard_prop_pos : (0 : ℝ) < (Fintype.card {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} : ℝ) := by
      exact_mod_cast Fintype.card_pos
    let u0 : ℝ := (Fintype.card {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} : ℝ)⁻¹
    have hu0_pos : 0 < u0 := inv_pos.mpr hcard_prop_pos
    have hμ_eq : ∀ z : Fin n → Fin q, μ z = if MarkovMixing.IsProperColoring G z then u0 else 0 := fun z => by
      by_cases h : MarkovMixing.IsProperColoring G z <;> simp [μ, MarkovMixing.properColoringDist, u0, h]
    have hZ_eq : ∑ z ∈ F, μ z = u0 * W * tvZ315 As p0 := by
      have hpart : ∑ z ∈ F, μ z = ∑ a ∈ As, ∑ r ∈ univ.erase a, ∑ z ∈ F_ar a r, u0 := by
        have hsum_F : ∑ z ∈ F, μ z = ∑ z ∈ F.filter (fun z => MarkovMixing.IsProperColoring G z), u0 := by
          have h1 : ∀ z ∈ F, μ z = if MarkovMixing.IsProperColoring G z then u0 else 0 := fun z _ => hμ_eq z
          rw [sum_congr rfl h1, ← sum_filter]
        rw [hsum_F]
        have hbi : F.filter (fun z => MarkovMixing.IsProperColoring G z) =
            As.biUnion (fun a => (univ.erase a).biUnion (fun r => F_ar a r)) := by
          ext z; simp only [mem_filter, mem_biUnion, mem_erase, mem_univ, F_ar]
          constructor
          · intro ⟨hzF, hzprop⟩
            refine ⟨z s, hprop_As z hzF hzprop, z ρ, ⟨(hprop_mem z hzF hzprop).2.symm, trivial⟩, hzF, rfl, rfl, hzprop⟩
          · intro ⟨a, _, r, _, hzF, _, _, hzprop⟩
            exact ⟨hzF, hzprop⟩
        rw [hbi, sum_biUnion]
        · refine sum_congr rfl fun a _ => sum_biUnion fun r₁ _ r₂ _ hrne =>
            Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
              hrne ((mem_filter.mp hz₁).2.2.1.symm.trans (mem_filter.mp hz₂).2.2.1)
        · intro a₁ _ a₂ _ hane
          refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
          rw [mem_biUnion] at hz₁ hz₂
          rcases hz₁ with ⟨r₁, _, hz₁⟩
          rcases hz₂ with ⟨r₂, _, hz₂⟩
          exact hane ((mem_filter.mp hz₁).2.1.symm.trans (mem_filter.mp hz₂).2.1)
      rw [hpart]
      have hterm : ∀ a ∈ As, (∑ r ∈ univ.erase a, ∑ _ ∈ F_ar a r, u0) = u0 * W * (1 - p0 a) := by
        intro a ha
        have ha_all : a ∈ A_s_all := (mem_filter.mp ha).1
        have hinner : ∀ r ∈ univ.erase a, (∑ _ ∈ F_ar a r, u0) = u0 * (w r : ℝ) := fun r hr => by
          rw [sum_const, nsmul_eq_mul, hw_eq r a ha_all (ne_of_mem_erase hr).symm, mul_comm]
        rw [sum_congr rfl hinner, ← mul_sum]
        have hp_sum : ∑ r ∈ univ.erase a, (w r : ℝ) = W * (1 - p0 a) := by
          have h1 : ∀ r ∈ univ.erase a, (w r : ℝ) = W * p0 r := fun r _ => by
            dsimp only [p0]; rw [mul_div_cancel₀ _ hW_pos.ne']
          rw [sum_congr rfl h1, ← mul_sum]
          congr 1
          have := add_sum_erase univ p0 (mem_univ a)
          linarith
        rw [hp_sum]; ring
      rw [sum_congr rfl hterm, ← mul_sum]
      rfl
    have hZ_F_pos : 0 < ∑ z ∈ F, μ z := by
      linarith [single_le_sum (fun z _ => hμ z) hxF, hx]
    have hZ_tv_pos : 0 < tvZ315 As p0 := by
      rw [hZ_eq] at hZ_F_pos
      exact pos_of_mul_pos_right hZ_F_pos (mul_pos hu0_pos hW_pos).le
    let h : Fin q → Fin q → ℝ := fun a r =>
      if w r = 0 then 0 else (∑ y ∈ F_ar a r, f y) / (w r : ℝ)
    -- Helper: value of portProj μ B ρ f on F_ar a r
    have hportProj_eq : ∀ a ∈ A_s_all, ∀ r : Fin q, a ≠ r → 0 < w r → ∀ z ∈ F_ar a r,
        portProj μ B ρ f z = h a r := by
      intro a ha r har hwr z hz
      have hz' := mem_filter.mp hz
      have hfe : (univ.filter fun y : Fin n → Fin q => ∀ v ∈ insert ρ (univ \ B), y v = z v) =
          F.filter (fun y => y s = a ∧ y ρ = r) := by
        ext y; simp only [F, mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro hy
          refine ⟨fun v hv => ?_, ?_, ?_⟩
          · have hvB : v = ρ ∨ v ∈ univ \ B := Or.inr (mem_of_mem_erase hv)
            rw [hy v hvB, (mem_filter.mp hz'.1).2 v hv]
          · have hsB' : s = ρ ∨ s ∈ univ \ B := Or.inr (mem_sdiff.mpr ⟨mem_univ _, hsB⟩)
            rw [hy s hsB', hz'.2.1]
          · rw [hy ρ (Or.inl rfl), hz'.2.2.1]
        · intro ⟨hyF, hys, hyρ⟩ v hv
          rcases hv with rfl | hvB
          · rw [hyρ, hz'.2.2.1]
          · by_cases hvs : v = s
            · subst hvs; rw [hys, hz'.2.1]
            · have hvΛ : v ∈ Λ := mem_erase.mpr ⟨hvs, hvB⟩
              rw [hyF v hvΛ, (mem_filter.mp hz'.1).2 v hvΛ]
      have h1_sub : F_ar a r = (F.filter (fun y => y s = a ∧ y ρ = r)).filter (fun y => MarkovMixing.IsProperColoring G y) := by
        ext y; simp [F_ar, and_assoc]
      have hnum : (∑ y ∈ F.filter (fun y => y s = a ∧ y ρ = r), μ y * f y) =
          u0 * ∑ y ∈ F_ar a r, f y := by
        have ht : ∀ y ∈ F.filter (fun y => y s = a ∧ y ρ = r),
            μ y * f y = if MarkovMixing.IsProperColoring G y then u0 * f y else 0 := fun y _ => by
          rw [hμ_eq y]; split_ifs <;> ring
        rw [sum_congr rfl ht, ← sum_filter, ← h1_sub, mul_sum]
      have hden : (∑ y ∈ F.filter (fun y => y s = a ∧ y ρ = r), μ y) = u0 * (w r : ℝ) := by
        have hc : (F_ar a r).card = w r := hw_eq r a ha har
        rw [← hc]
        have hterm : ∀ y ∈ F.filter (fun y => y s = a ∧ y ρ = r), μ y = if MarkovMixing.IsProperColoring G y then u0 else 0 :=
          fun y _ => hμ_eq y
        rw [sum_congr rfl hterm, ← sum_filter, ← h1_sub, sum_const, nsmul_eq_mul, mul_comm]
      dsimp only [portProj, h]
      rw [if_neg (Nat.ne_of_gt hwr)]
      rw [condExp_eq_div_of_set μ (insert ρ (univ \ B)) f z (F.filter (fun y => y s = a ∧ y ρ = r))
        (fun y => by simp only [← hfe, mem_filter, mem_univ, true_and])]
      rw [hnum, hden, mul_div_mul_left _ _ hu0_pos.ne']
    -- Helper: value of cavityProb μ B ρ c and blockLap μ B f on F_ar a r
    have hcond_B_eq : ∀ a ∈ As, ∀ z ∈ F, z s = a → MarkovMixing.IsProperColoring G z →
        (∀ c : Fin q, cavityProb μ B ρ c z = if c ≠ a then p0 c / (1 - p0 a) else 0) ∧
        SpinGirth5.condExp μ (univ \ B) f z = (∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0) / (1 - p0 a) := by
      intro a ha z hzF hzs hzprop
      have ha_all : a ∈ A_s_all := (mem_filter.mp ha).1
      have hZa_pos := hZa a ha
      have hfe_B : (univ.filter fun y : Fin n → Fin q => ∀ v ∈ univ \ B, y v = z v) =
          F.filter (fun y => y s = a) := by
        ext y; simp only [F, mem_filter, mem_univ, true_and]
        constructor
        · intro hy
          refine ⟨fun v hv => ?_, ?_⟩
          · rw [hy v (mem_of_mem_erase hv), (mem_filter.mp hzF).2 v hv]
          · rw [hy s (mem_sdiff.mpr ⟨mem_univ _, hsB⟩), hzs]
        · intro ⟨hyF, hys⟩ v hv
          by_cases hvs : v = s
          · subst hvs; rw [hys, hzs]
          · have hvΛ : v ∈ Λ := mem_erase.mpr ⟨hvs, hv⟩
            rw [hyF v hvΛ, (mem_filter.mp hzF).2 v hvΛ]
      have hbi_B : (F.filter (fun y => y s = a)).filter (fun y => MarkovMixing.IsProperColoring G y) =
          (univ.erase a).biUnion (fun r => F_ar a r) := by
        ext y; simp only [F_ar, mem_filter, mem_biUnion, mem_erase, mem_univ]
        constructor
        · intro ⟨⟨hyF, hys⟩, hyprop⟩
          exact ⟨y ρ, ⟨by rw [← hys]; exact (hprop_mem y hyF hyprop).2.symm, trivial⟩, hyF, hys, rfl, hyprop⟩
        · intro ⟨r, _, hyF, hys, _, hyprop⟩
          exact ⟨⟨hyF, hys⟩, hyprop⟩
      have hdisj_B : ∀ r₁ ∈ univ.erase a, ∀ r₂ ∈ univ.erase a, r₁ ≠ r₂ → Disjoint (F_ar a r₁) (F_ar a r₂) :=
        fun r₁ _ r₂ _ hrne => Finset.disjoint_left.mpr fun y hy₁ hy₂ =>
          hrne ((mem_filter.mp hy₁).2.2.1.symm.trans (mem_filter.mp hy₂).2.2.1)
      have hden_B : (∑ y ∈ F.filter (fun y => y s = a), μ y) = u0 * W * (1 - p0 a) := by
        have hsum1 : (∑ y ∈ F.filter (fun y => y s = a), μ y) =
            ∑ y ∈ (F.filter (fun y => y s = a)).filter (fun y => MarkovMixing.IsProperColoring G y), u0 := by
          have h1 : ∀ y ∈ F.filter (fun y => y s = a), μ y = if MarkovMixing.IsProperColoring G y then u0 else 0 :=
            fun y _ => hμ_eq y
          rw [sum_congr rfl h1, ← sum_filter]
        rw [hsum1, hbi_B, sum_biUnion hdisj_B]
        have hinner : ∀ r ∈ univ.erase a, (∑ _ ∈ F_ar a r, u0) = u0 * (w r : ℝ) := fun r hr => by
          rw [sum_const, nsmul_eq_mul, hw_eq r a ha_all (ne_of_mem_erase hr).symm, mul_comm]
        rw [sum_congr rfl hinner, ← mul_sum]
        have hp_sum : ∑ r ∈ univ.erase a, (w r : ℝ) = W * (1 - p0 a) := by
          have h1 : ∀ r ∈ univ.erase a, (w r : ℝ) = W * p0 r := fun r _ => by
            dsimp only [p0]; rw [mul_div_cancel₀ _ hW_pos.ne']
          rw [sum_congr rfl h1, ← mul_sum]
          congr 1
          have := add_sum_erase univ p0 (mem_univ a)
          linarith
        rw [hp_sum]; ring
      constructor
      · intro c
        have hnum_c : (∑ y ∈ F.filter (fun y => y s = a), μ y * (if y ρ = c then (1 : ℝ) else 0)) =
            if c ≠ a then u0 * W * p0 c else 0 := by
          have hsum1 : (∑ y ∈ F.filter (fun y => y s = a), μ y * (if y ρ = c then (1 : ℝ) else 0)) =
              ∑ y ∈ (F.filter (fun y => y s = a)).filter (fun y => MarkovMixing.IsProperColoring G y),
                if y ρ = c then u0 else 0 := by
            have h1 : ∀ y ∈ F.filter (fun y => y s = a),
                μ y * (if y ρ = c then (1 : ℝ) else 0) =
                  if MarkovMixing.IsProperColoring G y then (if y ρ = c then u0 else 0) else 0 := by
              intro y _; rw [hμ_eq y]; split_ifs <;> ring
            rw [sum_congr rfl h1, ← sum_filter]
          rw [hsum1, hbi_B, sum_biUnion hdisj_B]
          have hinner : ∀ r ∈ univ.erase a, (∑ y ∈ F_ar a r, if y ρ = c then u0 else 0) =
              if r = c then u0 * (w c : ℝ) else 0 := fun r hr => by
            by_cases hrc : r = c
            · subst hrc
              rw [if_pos rfl]
              have ht : ∀ y ∈ F_ar a r, (if y ρ = r then u0 else 0) = u0 := fun y hy =>
                if_pos (mem_filter.mp hy).2.2.1
              rw [sum_congr rfl ht, sum_const, nsmul_eq_mul,
                hw_eq r a ha_all (ne_of_mem_erase hr).symm, mul_comm]
            · rw [if_neg hrc]
              refine sum_eq_zero fun y hy => if_neg (fun h => hrc ((mem_filter.mp hy).2.2.1.symm.trans h))
          rw [sum_congr rfl hinner]
          by_cases hca : c ≠ a
          · rw [if_pos hca]
            rw [Finset.sum_eq_single c]
            · rw [if_pos rfl]; dsimp only [p0]; rw [mul_assoc, mul_div_cancel₀ _ hW_pos.ne']
            · intro r _ hrc; exact if_neg hrc
            · intro hmem; exact False.elim (hmem (mem_erase.mpr ⟨hca, mem_univ c⟩))
          · rw [if_neg hca]
            refine sum_eq_zero fun r hr => if_neg (fun hrc => hca (by rw [← hrc]; exact ne_of_mem_erase hr))
        dsimp only [cavityProb]
        rw [condExp_eq_div_of_set μ (univ \ B) (fun y => if y ρ = c then (1 : ℝ) else 0) z
          (F.filter (fun y => y s = a)) (fun y => by simp only [← hfe_B, mem_filter, mem_univ, true_and])]
        rw [hnum_c, hden_B]
        split_ifs
        · field_simp [hu0_pos.ne', hW_pos.ne', hZa_pos.ne']
        · simp
      · have hnum_f : (∑ y ∈ F.filter (fun y => y s = a), μ y * f y) =
            u0 * W * ∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0 := by
          have hsum1 : (∑ y ∈ F.filter (fun y => y s = a), μ y * f y) =
              ∑ y ∈ (F.filter (fun y => y s = a)).filter (fun y => MarkovMixing.IsProperColoring G y),
                u0 * f y := by
            have h1 : ∀ y ∈ F.filter (fun y => y s = a),
                μ y * f y = if MarkovMixing.IsProperColoring G y then u0 * f y else 0 := by
              intro y _; rw [hμ_eq y]; split_ifs <;> ring
            rw [sum_congr rfl h1, ← sum_filter]
          rw [hsum1, hbi_B, sum_biUnion hdisj_B]
          have hinner : ∀ r ∈ univ.erase a, (∑ y ∈ F_ar a r, u0 * f y) = u0 * W * (p0 r * h a r) := by
            intro r hr
            rw [← mul_sum]
            by_cases hwr : w r = 0
            · have hc0 : (F_ar a r).card = 0 := by rw [hw_eq r a ha_all (ne_of_mem_erase hr).symm, hwr]
              have hF0 : F_ar a r = ∅ := card_eq_zero.mp hc0
              have hp0 : p0 r = 0 := by simp [p0, hwr]
              rw [hF0, sum_empty, mul_zero, hp0, zero_mul, mul_zero]
            · have hsum_f : ∑ y ∈ F_ar a r, f y = (w r : ℝ) * h a r := by
                dsimp only [h]; rw [if_neg hwr, mul_div_cancel₀ _ (by exact_mod_cast hwr)]
              rw [hsum_f]
              have hp_eq : (w r : ℝ) = W * p0 r := by
                dsimp only [p0]; rw [mul_div_cancel₀ _ hW_pos.ne']
              rw [hp_eq]; ring
          rw [sum_congr rfl hinner, ← mul_sum]
          congr 1
          rw [← sum_filter]
          refine sum_congr (by ext r; simp [ne_comm]) fun _ _ => rfl
        rw [condExp_eq_div_of_set μ (univ \ B) f z (F.filter (fun y => y s = a))
          (fun y => by simp only [← hfe_B, mem_filter, mem_univ, true_and])]
        rw [hnum_f, hden_B, mul_div_mul_left _ _ (mul_pos hu0_pos hW_pos).ne']
    -- Helper: value of portGrad G q B f c z ρ on F_ar a r
    have hportGrad_eq : ∀ a ∈ As, ∀ r : Fin q, r ≠ a → 0 < w r → ∀ z ∈ F_ar a r, ∀ c : Fin q,
        portGrad G q B f c z ρ =
          if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0 := by
      intro a ha r hra hwr z hz c
      have ha_all : a ∈ A_s_all := (mem_filter.mp ha).1
      have hz' := mem_filter.mp hz
      have hcond := (hcond_B_eq a ha z hz'.1 hz'.2.1 hz'.2.2.2).1 c
      dsimp only [portGrad]
      rw [hcond]
      by_cases hca : c ≠ a
      · rw [if_pos hca, if_pos hca]
        by_cases hwc : w c = 0
        · have hp0c : p0 c = 0 := by simp [p0, hwc]
          simp [hp0c]
        · have hwc_pos : 0 < w c := Nat.pos_of_ne_zero hwc
          have hcard_c : 0 < (F_ar a c).card := by
            rw [hw_eq c a ha_all hca.symm]; exact hwc_pos
          rcases card_pos.mp hcard_c with ⟨y₀, hy₀⟩
          have hy₀' := mem_filter.mp hy₀
          have hupd_eq : portProj μ B ρ f (Function.update z ρ c) = h a c := by
            have hfib_y : portProj μ B ρ f (Function.update z ρ c) = portProj μ B ρ f y₀ := by
              refine portProj_fiber_eq μ B ρ f fun v hv => ?_
              rw [mem_insert] at hv
              rcases hv with rfl | hvB
              · rw [Function.update_self, hy₀'.2.2.1]
              · have hvρ : v ≠ ρ := fun h => (mem_sdiff.mp hvB).2 (h ▸ hρB)
                rw [Function.update_of_ne hvρ]
                by_cases hvs : v = s
                · subst hvs; rw [hz'.2.1, hy₀'.2.1]
                · have hvΛ : v ∈ Λ := mem_erase.mpr ⟨hvs, hvB⟩
                  rw [(mem_filter.mp hz'.1).2 v hvΛ, (mem_filter.mp hy₀'.1).2 v hvΛ]
            rw [hfib_y]
            exact hportProj_eq a ha_all c hca.symm hwc_pos y₀ hy₀
          have hcur_eq : portProj μ B ρ f z = h a r := hportProj_eq a ha_all r hra.symm hwr z hz
          rw [hupd_eq, hcur_eq]
      · rw [if_neg hca, if_neg hca]; simp
    -- Helper: sum of f z over F_ar a r is w r * h a r
    have hsum_F_ar : ∀ a : Fin q, ∀ r : Fin q, a ≠ r → a ∈ A_s_all → 0 < w r →
        ∑ z ∈ F_ar a r, f z = (w r : ℝ) * h a r := fun a r _ _ hwr => by
      dsimp only [h]; rw [if_neg hwr.ne', mul_div_cancel₀ _ (by exact_mod_cast hwr.ne')]
    have hbi_sum : ∀ X : (Fin n → Fin q) → ℝ,
        ∑ z ∈ F, μ z * X z = ∑ a ∈ As, ∑ r ∈ univ.erase a, ∑ z ∈ F_ar a r, u0 * X z := by
      intro X
      have h1 : ∑ z ∈ F, μ z * X z = ∑ z ∈ F.filter (fun z => MarkovMixing.IsProperColoring G z), u0 * X z := by
        have ht : ∀ z ∈ F, μ z * X z = if MarkovMixing.IsProperColoring G z then u0 * X z else 0 := fun z _ => by
          rw [hμ_eq z]; split_ifs <;> ring
        rw [sum_congr rfl ht, ← sum_filter]
      have hbi : F.filter (fun z => MarkovMixing.IsProperColoring G z) =
          As.biUnion (fun a => (univ.erase a).biUnion (fun r => F_ar a r)) := by
        ext z; simp only [mem_filter, mem_biUnion, mem_erase, mem_univ, F_ar]
        constructor
        · intro ⟨hzF, hzprop⟩
          exact ⟨z s, hprop_As z hzF hzprop, z ρ, ⟨(hprop_mem z hzF hzprop).2.symm, trivial⟩, hzF, rfl, rfl, hzprop⟩
        · intro ⟨a, _, r, _, hzF, _, _, hzprop⟩
          exact ⟨hzF, hzprop⟩
      rw [h1, hbi, sum_biUnion]
      · refine sum_congr rfl fun a _ => sum_biUnion fun r₁ _ r₂ _ hrne =>
          Finset.disjoint_left.mpr fun z hz₁ hz₂ =>
            hrne ((mem_filter.mp hz₁).2.2.1.symm.trans (mem_filter.mp hz₂).2.2.1)
      · intro a₁ _ a₂ _ hane
        refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
        rw [mem_biUnion] at hz₁ hz₂
        rcases hz₁ with ⟨r₁, _, hz₁⟩
        rcases hz₂ with ⟨r₂, _, hz₂⟩
        exact hane ((mem_filter.mp hz₁).2.1.symm.trans (mem_filter.mp hz₂).2.1)
    -- Compute ∑ z ∈ F, μ z * ∑ c, recolorGrad * portGrad = Z_F * tvPort
    have hF_port : ∑ z ∈ F, μ z * ∑ c : Fin q, recolorGrad G f c z s * portGrad G q B f c z ρ =
        (u0 * W * tvZ315 As p0) * tvPort315 q As p0 h := by
      rw [hbi_sum]
      dsimp only [tvPort315]
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have ha_all : a ∈ A_s_all := (mem_filter.mp ha).1
      have hterm_r : ∀ r : Fin q, (if r ≠ a then ∑ z ∈ F_ar a r, u0 * ∑ c : Fin q,
            recolorGrad G f c z s * portGrad G q B f c z ρ else 0) =
          (u0 * W * tvZ315 As p0) * (if r ≠ a then (p0 r / tvZ315 As p0) * ∑ c : Fin q,
            (if c ∈ As ∧ c ≠ r then h c r - h a r else 0) *
            (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) else 0) := by
        intro r
        by_cases hra : r ≠ a
        · rw [if_pos hra, if_pos hra]
          by_cases hwr : w r = 0
          · have hc0 : (F_ar a r).card = 0 := by rw [hw_eq r a ha_all hra.symm, hwr]
            have hF0 : F_ar a r = ∅ := card_eq_zero.mp hc0
            have hp0r : p0 r = 0 := by simp [p0, hwr]
            rw [hF0, sum_empty, hp0r, zero_div, zero_mul, mul_zero]
          · have hwr_pos : 0 < w r := Nat.pos_of_ne_zero hwr
            have hswap : ∑ z ∈ F_ar a r, u0 * ∑ c : Fin q, recolorGrad G f c z s * portGrad G q B f c z ρ =
                u0 * ∑ c : Fin q, (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) *
                  ∑ z ∈ F_ar a r, recolorGrad G f c z s := by
              rw [← mul_sum]; congr 1
              rw [sum_comm]
              refine sum_congr rfl fun c _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun z hz => ?_
              rw [hportGrad_eq a ha r hra hwr_pos z hz c, mul_comm]
            have hrec_sum : ∀ c : Fin q, ∑ z ∈ F_ar a r, recolorGrad G f c z s =
                if c ∈ As ∧ c ≠ r then (w r : ℝ) * (h c r - h a r) else 0 := by
              intro c
              have hrec_cond : ∀ z ∈ F_ar a r,
                  (∀ u, G.Adj s u → z u ≠ c) ↔ c ∈ As ∧ c ≠ r := by
                intro z hz
                have hz' := mem_filter.mp hz
                constructor
                · intro hc_adj
                  have hcr : c ≠ r := fun heq => hc_adj ρ hadj_sρ (heq ▸ hz'.2.2.1)
                  have hc_all : c ∈ A_s_all := mem_filter.mpr ⟨mem_univ _, fun u hu hsu hux => by
                    have h1 := hc_adj u hsu
                    rw [(mem_filter.mp hz'.1).2 u hu] at h1
                    exact h1 hux⟩
                  have hc_As : c ∈ As := by
                    by_contra hcAs
                    have := hnotAs c hc_all hcAs r hcr.symm
                    omega
                  exact ⟨hc_As, hcr⟩
                · intro ⟨hc_As, hcr⟩ u hsu
                  by_cases huρ : u = ρ
                  · subst huρ; rw [hz'.2.2.1]; exact hcr.symm
                  · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
                    rw [(mem_filter.mp hz'.1).2 u huΛ]
                    exact (mem_filter.mp (mem_filter.mp hc_As).1).2 u huΛ hsu
              by_cases hc : c ∈ As ∧ c ≠ r
              · rw [if_pos hc]
                have h1 : ∀ z ∈ F_ar a r, recolorGrad G f c z s = f (Function.update z s c) - f z := by
                  intro z hz; dsimp only [recolorGrad]; rw [if_pos ((hrec_cond z hz).mpr hc)]
                rw [sum_congr rfl h1, sum_sub_distrib]
                have hc_all : c ∈ A_s_all := (mem_filter.mp hc.1).1
                have hbij : ∑ z ∈ F_ar a r, f (Function.update z s c) = ∑ y ∈ F_ar c r, f y := by
                  refine sum_bij (fun z _ => Function.update z s c) ?_ ?_ ?_ ?_
                  · intro z hz
                    have hz' := mem_filter.mp hz
                    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩,
                      Function.update_self _ _ _, ?_, ?_⟩
                    · have hvs : v ≠ s := fun h => hsΛ (h ▸ hv)
                      rw [Function.update_of_ne hvs]
                      exact (mem_filter.mp hz'.1).2 v hv
                    · rw [Function.update_of_ne hs_ne_ρ.symm, hz'.2.2.1]
                    · exact (isProper_update_iff315 G s hz'.2.2.2 c).mpr ((hrec_cond z hz).mpr hc)
                  · intro z₁ hz₁ z₂ hz₂ heq
                    have hz₁' := mem_filter.mp hz₁
                    have hz₂' := mem_filter.mp hz₂
                    funext v
                    by_cases hvs : v = s
                    · subst hvs; rw [hz₁'.2.1, hz₂'.2.1]
                    · have h1' := congrFun heq v; simpa [Function.update_of_ne hvs] using h1'
                  · intro y hy
                    have hy' := mem_filter.mp hy
                    refine ⟨Function.update y s a, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩,
                      Function.update_self _ _ _, ?_, ?_⟩, ?_⟩
                    · have hvs : v ≠ s := fun h => hsΛ (h ▸ hv)
                      rw [Function.update_of_ne hvs]
                      exact (mem_filter.mp hy'.1).2 v hv
                    · rw [Function.update_of_ne hs_ne_ρ.symm, hy'.2.2.1]
                    · refine (isProper_update_iff315 G s hy'.2.2.2 a).mpr fun u hsu => ?_
                      by_cases huρ : u = ρ
                      · subst huρ; rw [hy'.2.2.1]; exact hra
                      · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
                        rw [(mem_filter.mp hy'.1).2 u huΛ]
                        exact (mem_filter.mp ha_all).2 u huΛ hsu
                    · funext v
                      by_cases hvs : v = s
                      · subst hvs; simp [hy'.2.1]
                      · simp [Function.update_of_ne hvs]
                  · intro _ _; rfl
                rw [hbij, hsum_F_ar c r hc.2 hc_all hwr_pos, hsum_F_ar a r hra.symm ha_all hwr_pos]
                ring
              · rw [if_neg hc]
                refine sum_eq_zero fun z hz => ?_
                dsimp only [recolorGrad]
                exact if_neg (fun h => hc ((hrec_cond z hz).mp h))
            rw [hswap]
            simp_rw [hrec_sum]
            have hp_eq : (w r : ℝ) = W * p0 r := by
              dsimp only [p0]; rw [mul_div_cancel₀ _ hW_pos.ne']
            calc u0 * ∑ c : Fin q, (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) *
                    (if c ∈ As ∧ c ≠ r then (w r : ℝ) * (h c r - h a r) else 0)
                = u0 * (w r : ℝ) * ∑ c : Fin q, (if c ∈ As ∧ c ≠ r then h c r - h a r else 0) *
                    (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) := by
                  rw [mul_assoc]; congr 1
                  rw [mul_sum]
                  refine sum_congr rfl fun c _ => ?_
                  split_ifs <;> ring
              _ = (u0 * W * tvZ315 As p0) * ((p0 r / tvZ315 As p0) * ∑ c : Fin q,
                    (if c ∈ As ∧ c ≠ r then h c r - h a r else 0) *
                    (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0)) := by
                  rw [hp_eq]; field_simp [hZ_tv_pos.ne']
        · rw [if_neg hra, if_neg hra, mul_zero]
      have hrewrite : (∑ r ∈ univ.erase a, ∑ z ∈ F_ar a r, u0 * ∑ c : Fin q,
            recolorGrad G f c z s * portGrad G q B f c z ρ) =
          ∑ r : Fin q, if r ≠ a then ∑ z ∈ F_ar a r, u0 * ∑ c : Fin q,
            recolorGrad G f c z s * portGrad G q B f c z ρ else 0 := by
        rw [← sum_filter]
        refine sum_congr (by ext r; simp [ne_comm]) fun _ _ => rfl
      rw [hrewrite, mul_sum]
      exact sum_congr rfl fun r _ => hterm_r r
    -- Compute ∑ z ∈ F, μ z * ∑ c, portGrad^2 = Z_F * tvPgsq
    have hF_pgsq : ∑ z ∈ F, μ z * ∑ c : Fin q, portGrad G q B f c z ρ ^ 2 =
        (u0 * W * tvZ315 As p0) * tvPgsq315 q As p0 h := by
      rw [hbi_sum]
      dsimp only [tvPgsq315]
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      have ha_all : a ∈ A_s_all := (mem_filter.mp ha).1
      have hrewrite : (∑ r ∈ univ.erase a, ∑ z ∈ F_ar a r, u0 * ∑ c : Fin q,
            portGrad G q B f c z ρ ^ 2) =
          ∑ r : Fin q, if r ≠ a then ∑ z ∈ F_ar a r, u0 * ∑ c : Fin q,
            portGrad G q B f c z ρ ^ 2 else 0 := by
        rw [← sum_filter]
        refine sum_congr (by ext r; simp [ne_comm]) fun _ _ => rfl
      rw [hrewrite, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases hra : r ≠ a
      · rw [if_pos hra, if_pos hra]
        by_cases hwr : w r = 0
        · have hc0 : (F_ar a r).card = 0 := by rw [hw_eq r a ha_all hra.symm, hwr]
          have hF0 : F_ar a r = ∅ := card_eq_zero.mp hc0
          have hp0r : p0 r = 0 := by simp [p0, hwr]
          rw [hF0, sum_empty, hp0r, zero_div, zero_mul, mul_zero]
        · have hwr_pos : 0 < w r := Nat.pos_of_ne_zero hwr
          have hconst : ∀ z ∈ F_ar a r, u0 * ∑ c : Fin q, portGrad G q B f c z ρ ^ 2 =
              u0 * ∑ c : Fin q, (if c ≠ a then (q : ℝ) * (p0 c / (1 - p0 a)) * (h a c - h a r) else 0) ^ 2 := by
            intro z hz
            congr 1
            refine sum_congr rfl fun c _ => ?_
            rw [hportGrad_eq a ha r hra hwr_pos z hz c]
          rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, hw_eq r a ha_all hra.symm]
          have hp_eq : (w r : ℝ) = W * p0 r := by
            dsimp only [p0]; rw [mul_div_cancel₀ _ hW_pos.ne']
          rw [hp_eq]
          field_simp [hZ_tv_pos.ne']
      · rw [if_neg hra, if_neg hra, mul_zero]
    -- Lower bound ∑ z ∈ F, μ z * (accelSingle * blockLap) ≥ (Z_F / q) * tvLhs
    have hF_lhs : (u0 * W * tvZ315 As p0 / (q : ℝ)) * tvLhs315 q As p0 h ≤
        ∑ z ∈ F, μ z * (accelSingle G q s f z * blockLap μ B f z) := by
      rw [hbi_sum]
      let gF : (Fin n → Fin q) → ℝ := fun z => f z - h (z s) (z ρ)
      have haccel_eq : ∀ a ∈ As, ∀ r : Fin q, r ≠ a → 0 < w r → ∀ z ∈ F_ar a r,
          accelSingle G q s f z =
            (∑ c ∈ As, if c ≠ r then h a r - h c r else 0) +
              (∑ c ∈ As, if c ≠ r then gF z - gF (Function.update z s c) else 0) := by
        intro a ha r hra hwr_pos z hz
        have hz' := mem_filter.mp hz
        have hrec_cond : ∀ c : Fin q, (∀ u, G.Adj s u → z u ≠ c) ↔ c ∈ As ∧ c ≠ r := by
          intro c
          constructor
          · intro hc_adj
            have hcr : c ≠ r := fun heq => hc_adj ρ hadj_sρ (heq ▸ hz'.2.2.1)
            have hc_all : c ∈ A_s_all := mem_filter.mpr ⟨mem_univ _, fun u hu hsu hux => by
              have h1 := hc_adj u hsu
              rw [(mem_filter.mp hz'.1).2 u hu] at h1
              exact h1 hux⟩
            have hc_As : c ∈ As := by
              by_contra hcAs
              have := hnotAs c hc_all hcAs r hcr.symm
              omega
            exact ⟨hc_As, hcr⟩
          · intro ⟨hc_As, hcr⟩ u hsu
            by_cases huρ : u = ρ
            · subst huρ; rw [hz'.2.2.1]; exact hcr.symm
            · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
              rw [(mem_filter.mp hz'.1).2 u huΛ]
              exact (mem_filter.mp (mem_filter.mp hc_As).1).2 u huΛ hsu
        have hav_eq : availCount G z s = (As.erase r).card := by
          dsimp only [availCount]
          congr 1
          ext c
          simp only [mem_filter, mem_univ, true_and, mem_erase, hrec_cond]
          exact and_comm
        have hav_pos : 0 < availCount G z s := by
          rw [hav_eq]
          exact card_pos.mpr ⟨a, mem_erase.mpr ⟨hra.symm, ha⟩⟩
        have hsum_s : ∀ X : (Fin n → Fin q) → ℝ,
            (∑ y ∈ univ.filter (fun y : Fin n → Fin q => ∀ v ∈ univ.erase s, y v = z v), μ y * X y) =
              u0 * ∑ c ∈ As.erase r, X (Function.update z s c) := by
          intro X
          have hfe_s : (univ.filter fun y : Fin n → Fin q => ∀ v ∈ univ.erase s, y v = z v) =
              univ.image (fun c => Function.update z s c) := by
            ext y; simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase]
            constructor
            · intro hy
              refine ⟨y s, funext fun v => ?_⟩
              by_cases hvs : v = s
              · subst hvs; simp
              · rw [Function.update_of_ne hvs]; exact (hy v ⟨hvs, trivial⟩).symm
            · rintro ⟨c, hc⟩ v hvs
              rw [← hc]
              exact Function.update_of_ne hvs.1 c z
          rw [hfe_s, sum_image]
          · have hterm : ∀ c : Fin q, μ (Function.update z s c) * X (Function.update z s c) =
                if c ∈ As.erase r then u0 * X (Function.update z s c) else 0 := by
              intro c
              rw [hμ_eq]
              have hprop_c : MarkovMixing.IsProperColoring G (Function.update z s c) ↔ c ∈ As.erase r := by
                rw [isProper_update_iff315 G s hz'.2.2.2 c, hrec_cond c, mem_erase, and_comm]
              by_cases h1 : MarkovMixing.IsProperColoring G (Function.update z s c)
              · rw [if_pos h1, if_pos (hprop_c.mp h1)]
              · rw [if_neg h1, if_neg (fun h => h1 (hprop_c.mpr h)), zero_mul]
            simp_rw [hterm, ← sum_filter, mul_sum]
            refine sum_congr (by ext c; simp) fun _ _ => rfl
          · intro c₁ _ c₂ _ heq
            have h1 := congrFun heq s; simpa using h1
        have hhb : SpinGirth5.heatBath μ s f z =
            (∑ c ∈ As.erase r, f (Function.update z s c)) / ((As.erase r).card : ℝ) := by
          dsimp only [SpinGirth5.heatBath]
          rw [condExp_eq_div_of_set μ (univ.erase s) f z (univ.filter fun y : Fin n → Fin q => ∀ v ∈ univ.erase s, y v = z v)
            (fun y => by simp only [mem_filter, mem_univ, true_and])]
          have h1 := hsum_s (fun _ => (1 : ℝ))
          simp only [mul_one, sum_const, nsmul_eq_mul] at h1
          rw [hsum_s f, h1, mul_div_mul_left _ _ hu0_pos.ne']
        have hav_ne : ((As.erase r).card : ℝ) ≠ 0 := by
          rw [← hav_eq]; exact_mod_cast hav_pos.ne'
        dsimp only [accelSingle, SpinGirth5.singleLap]
        rw [hav_eq, hhb, mul_sub, mul_div_cancel₀ _ hav_ne]
        have hconst_sum : ((As.erase r).card : ℝ) * f z = ∑ _ ∈ As.erase r, f z := by
          rw [sum_const, nsmul_eq_mul]
        rw [hconst_sum, ← sum_sub_distrib]
        have hsplit : ∑ c ∈ As.erase r, (f z - f (Function.update z s c)) =
            (∑ c ∈ As.erase r, (h a r - h c r)) +
              ∑ c ∈ As.erase r, (gF z - gF (Function.update z s c)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun c _ => ?_
          dsimp only [gF]
          rw [hz'.2.1, hz'.2.2.1, Function.update_self, Function.update_of_ne hs_ne_ρ.symm, hz'.2.2.1]
          ring
        rw [hsplit]
        congr 1
        · rw [← sum_filter]; refine sum_congr (by ext c; simp [mem_erase, and_comm]) fun _ _ => rfl
        · rw [← sum_filter]; refine sum_congr (by ext c; simp [mem_erase, and_comm]) fun _ _ => rfl
      have hblock_eq : ∀ a ∈ As, ∀ r : Fin q, r ≠ a → ∀ z ∈ F_ar a r,
          blockLap μ B f z =
            (h a r - (∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0) / (1 - p0 a)) + gF z := by
        intro a ha r _ z hz
        have hz' := mem_filter.mp hz
        dsimp only [blockLap, gF]
        rw [(hcond_B_eq a ha z hz'.1 hz'.2.1 hz'.2.2.2).2, hz'.2.1, hz'.2.2.1]
        ring
      -- Expand ∑ a, ∑ r ≠ a, ∑ z ∈ F_ar a r, u0 * (accel * block)
      have hsum_gF_zero : ∀ a : Fin q, ∀ r : Fin q, a ≠ r → a ∈ A_s_all → 0 < w r →
          ∑ z ∈ F_ar a r, gF z = 0 := fun a r har ha_all hwr => by
        have h1 : ∀ z ∈ F_ar a r, gF z = f z - h a r := fun z hz => by
          have hz' := mem_filter.mp hz
          dsimp only [gF]; rw [hz'.2.1, hz'.2.2.1]
        rw [sum_congr rfl h1, sum_sub_distrib, sum_const, nsmul_eq_mul,
          hw_eq r a ha_all har, hsum_F_ar a r har ha_all hwr, sub_self]
      -- Main decomposition on each (a, r)
      have hdecomp : ∑ a ∈ As, ∑ r ∈ univ.erase a, ∑ z ∈ F_ar a r, u0 * (accelSingle G q s f z * blockLap μ B f z) =
          (u0 * W * tvZ315 As p0 / (q : ℝ)) * tvLhs315 q As p0 h +
          u0 * ∑ r : Fin q, if 0 < w r then
            ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
              ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z
            else 0 else 0 else 0 := by
        -- For each (a, r) with r ≠ a and w r > 0, cross terms vanish
        have hcross_vanish : ∀ a ∈ As, ∀ r ∈ univ.erase a,
            ∑ z ∈ F_ar a r, u0 * (accelSingle G q s f z * blockLap μ B f z) =
            (u0 * W * tvZ315 As p0 / (q : ℝ)) * (if r ≠ a then (q : ℝ) * (p0 r / tvZ315 As p0) *
              (∑ c ∈ As, if c ≠ r then h a r - h c r else 0) *
              (h a r - (∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0) / (1 - p0 a)) else 0) +
            u0 * (if 0 < w r then ∑ c ∈ As, if c ≠ r then
              ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z else 0 else 0) := by
          intro a ha r hr_er
          have ha_all : a ∈ A_s_all := (mem_filter.mp ha).1
          have hra : r ≠ a := ne_of_mem_erase hr_er
          by_cases hwr : w r = 0
          · have hc0 : (F_ar a r).card = 0 := by rw [hw_eq r a ha_all hra.symm, hwr]
            have hF0 : F_ar a r = ∅ := card_eq_zero.mp hc0
            have hp0r : p0 r = 0 := by simp [p0, hwr]
            rw [hF0, sum_empty, if_pos hra, hp0r, zero_div, mul_zero, zero_mul, zero_mul, mul_zero,
              if_neg (by omega : ¬ 0 < w r), mul_zero, add_zero]
          · have hwr_pos : 0 < w r := Nat.pos_of_ne_zero hwr
            rw [if_pos hra, if_pos hwr_pos]
            let A1 := ∑ c ∈ As, if c ≠ r then h a r - h c r else 0
            let B1 := h a r - (∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0) / (1 - p0 a)
            have hterm_z : ∀ z ∈ F_ar a r, u0 * (accelSingle G q s f z * blockLap μ B f z) =
                u0 * (A1 * B1) + u0 * (A1 * gF z) +
                u0 * ((∑ c ∈ As, if c ≠ r then gF z - gF (Function.update z s c) else 0) * B1) +
                u0 * ((∑ c ∈ As, if c ≠ r then gF z - gF (Function.update z s c) else 0) * gF z) := by
              intro z hz
              rw [haccel_eq a ha r hra hwr_pos z hz, hblock_eq a ha r hra z hz]
              dsimp only [A1, B1]; ring
            rw [sum_congr rfl hterm_z, sum_add_distrib, sum_add_distrib, sum_add_distrib]
            have hz1 : ∑ _ ∈ F_ar a r, u0 * (A1 * B1) =
                (u0 * W * tvZ315 As p0 / (q : ℝ)) * ((q : ℝ) * (p0 r / tvZ315 As p0) * A1 * B1) := by
              rw [sum_const, nsmul_eq_mul, hw_eq r a ha_all hra.symm]
              have hp_eq : (w r : ℝ) = W * p0 r := by
                dsimp only [p0]; rw [mul_div_cancel₀ _ hW_pos.ne']
              rw [hp_eq]
              field_simp [hq_pos.ne', hZ_tv_pos.ne']
            have hz2 : ∑ z ∈ F_ar a r, u0 * (A1 * gF z) = 0 := by
              rw [← mul_sum, ← mul_sum, hsum_gF_zero a r hra.symm ha_all hwr_pos, mul_zero, mul_zero]
            have hz3 : ∑ z ∈ F_ar a r, u0 * ((∑ c ∈ As, if c ≠ r then gF z - gF (Function.update z s c) else 0) * B1) = 0 := by
              rw [← mul_sum, ← sum_mul, sum_comm]
              have hzero_c : ∀ c ∈ As, ∑ z ∈ F_ar a r, (if c ≠ r then gF z - gF (Function.update z s c) else 0) = 0 := by
                intro c hc
                by_cases hcr : c ≠ r
                · simp only [if_pos hcr, sum_sub_distrib]
                  have hc_all : c ∈ A_s_all := (mem_filter.mp hc).1
                  have hbij : ∑ z ∈ F_ar a r, gF (Function.update z s c) = ∑ y ∈ F_ar c r, gF y := by
                    refine sum_bij (fun z _ => Function.update z s c) ?_ ?_ ?_ ?_
                    · intro z hz
                      have hz' := mem_filter.mp hz
                      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩,
                        Function.update_self _ _ _, ?_, ?_⟩
                      · have hvs : v ≠ s := fun h => hsΛ (h ▸ hv)
                        rw [Function.update_of_ne hvs]
                        exact (mem_filter.mp hz'.1).2 v hv
                      · rw [Function.update_of_ne hs_ne_ρ.symm, hz'.2.2.1]
                      · refine (isProper_update_iff315 G s hz'.2.2.2 c).mpr fun u hsu => ?_
                        by_cases huρ : u = ρ
                        · subst huρ; rw [hz'.2.2.1]; exact hcr.symm
                        · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
                          rw [(mem_filter.mp hz'.1).2 u huΛ]
                          exact (mem_filter.mp hc_all).2 u huΛ hsu
                    · intro z₁ hz₁ z₂ hz₂ heq
                      have hz₁' := mem_filter.mp hz₁; have hz₂' := mem_filter.mp hz₂
                      funext v
                      by_cases hvs : v = s
                      · subst hvs; rw [hz₁'.2.1, hz₂'.2.1]
                      · have h1' := congrFun heq v; simpa [Function.update_of_ne hvs] using h1'
                    · intro y hy
                      have hy' := mem_filter.mp hy
                      refine ⟨Function.update y s a, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩,
                        Function.update_self _ _ _, ?_, ?_⟩, ?_⟩
                      · have hvs : v ≠ s := fun h => hsΛ (h ▸ hv)
                        rw [Function.update_of_ne hvs]
                        exact (mem_filter.mp hy'.1).2 v hv
                      · rw [Function.update_of_ne hs_ne_ρ.symm, hy'.2.2.1]
                      · refine (isProper_update_iff315 G s hy'.2.2.2 a).mpr fun u hsu => ?_
                        by_cases huρ : u = ρ
                        · subst huρ; rw [hy'.2.2.1]; exact hra
                        · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
                          rw [(mem_filter.mp hy'.1).2 u huΛ]
                          exact (mem_filter.mp ha_all).2 u huΛ hsu
                      · funext v
                        by_cases hvs : v = s
                        · subst hvs; simp [hy'.2.1]
                        · simp [Function.update_of_ne hvs]
                    · intro _ _; rfl
                  rw [hsum_gF_zero a r hra.symm ha_all hwr_pos, hbij, hsum_gF_zero c r hcr hc_all hwr_pos, sub_zero]
                · simp [hcr]
              rw [sum_congr rfl hzero_c, sum_const_zero, zero_mul, mul_zero]
            have hz4 : ∑ z ∈ F_ar a r, u0 * ((∑ c ∈ As, if c ≠ r then gF z - gF (Function.update z s c) else 0) * gF z) =
                u0 * ∑ c ∈ As, if c ≠ r then ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z else 0 := by
              rw [← mul_sum]; congr 1
              simp_rw [sum_mul]
              rw [sum_comm]
              refine sum_congr rfl fun c _ => ?_
              by_cases hcr : c ≠ r
              · simp [hcr]
              · simp [hcr]
            rw [hz1, hz2, hz3, hz4]; ring
        rw [sum_congr rfl fun a ha => sum_congr rfl fun r hr => hcross_vanish a ha r hr]
        simp_rw [sum_add_distrib]
        congr 1
        · dsimp only [tvLhs315]
          rw [mul_sum (s := As)]
          refine sum_congr rfl fun a _ => ?_
          rw [← mul_sum]
          congr 1
          let T : Fin q → ℝ := fun r =>
            ((q : ℝ) * (p0 r / tvZ315 As p0) * (∑ c ∈ As, if c ≠ r then h a r - h c r else 0)) *
              (h a r - (∑ r2 : Fin q, if r2 ≠ a then p0 r2 * h a r2 else 0) / (1 - p0 a))
          change ∑ r ∈ univ.erase a, (if r ≠ a then T r else 0) = ∑ r : Fin q, (if r ≠ a then T r else 0)
          have hL : ∑ r ∈ univ.erase a, (if r ≠ a then T r else 0) = ∑ r ∈ univ.erase a, T r :=
            sum_congr rfl fun r hr => if_pos (ne_of_mem_erase hr)
          have hR : ∑ r : Fin q, (if r ≠ a then T r else 0) = ∑ r ∈ univ.filter (fun r => r ≠ a), T r :=
            (Finset.sum_filter (fun r => r ≠ a) T).symm
          rw [hL, hR]
          refine sum_congr (by ext r; simp) fun _ _ => rfl
        · have hpull_u0 : (∑ x ∈ As, ∑ x_1 ∈ univ.erase x, u0 * if 0 < w x_1 then
                ∑ c ∈ As, if c ≠ x_1 then ∑ z ∈ F_ar x x_1, (gF z - gF (Function.update z s c)) * gF z else 0
                else 0) =
              u0 * ∑ a ∈ As, ∑ r ∈ univ.erase a, if 0 < w r then
                ∑ c ∈ As, if c ≠ r then ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z else 0
                else 0 := by
            rw [mul_sum]; refine sum_congr rfl fun _ _ => (mul_sum ..).symm
          rw [hpull_u0]
          congr 1
          have hswap_ar : (∑ a ∈ As, ∑ r ∈ univ.erase a,
                if 0 < w r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z else 0 else 0) =
              ∑ r : Fin q, if 0 < w r then ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z else 0 else 0 else 0 := by
            have h1 : ∀ a ∈ As, (∑ r ∈ univ.erase a, if 0 < w r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z else 0 else 0) =
                ∑ r : Fin q, if r ≠ a then (if 0 < w r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z else 0 else 0) else 0 := by
              intro a _
              rw [← Finset.sum_filter (p := fun r => r ≠ a)]
              refine sum_congr (by ext r; simp [ne_comm]) fun _ _ => rfl
            rw [sum_congr rfl h1, sum_comm]
            refine sum_congr rfl fun r _ => ?_
            by_cases hwr : 0 < w r
            · rw [if_pos hwr]
              refine sum_congr rfl fun a _ => ?_
              by_cases har : a ≠ r
              · rw [if_pos har.symm, if_pos hwr, if_pos har]
              · have har' : ¬ r ≠ a := fun h => har h.symm
                rw [if_neg har', if_neg har]
            · rw [if_neg hwr]
              refine sum_eq_zero fun a _ => ?_
              by_cases har : r ≠ a <;> simp [har, hwr]
          exact hswap_ar
      -- Show the gF residual term is ≥ 0 by (a ↔ c) symmetry!
      have hg_nonneg : 0 ≤ u0 * ∑ r : Fin q, if 0 < w r then
          ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
            ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z
          else 0 else 0 else 0 := by
        refine mul_nonneg hu0_pos.le (sum_nonneg fun r _ => ?_)
        by_cases hwr : 0 < w r
        · rw [if_pos hwr]
          let G_term := ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
            ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) * gF z else 0 else 0
          have hsym_sq : 2 * G_term = ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
              ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) ^ 2 else 0 else 0 := by
            have hcross_eq : (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 else 0) =
                ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, gF z * gF (Function.update z s c) else 0 else 0 := by
              have hinv : ∀ a ∈ As, a ≠ r → ∀ c ∈ As, c ≠ r →
                  (∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z) =
                    ∑ y ∈ F_ar c r, gF y * gF (Function.update y s a) := by
                intro a ha har c hc hcr
                have ha_all := (mem_filter.mp ha).1
                have hc_all := (mem_filter.mp hc).1
                refine sum_bij (fun z _ => Function.update z s c) ?_ ?_ ?_ ?_
                · intro z hz
                  have hz' := mem_filter.mp hz
                  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩,
                    Function.update_self _ _ _, ?_, ?_⟩
                  · have hvs : v ≠ s := fun h => hsΛ (h ▸ hv)
                    rw [Function.update_of_ne hvs]; exact (mem_filter.mp hz'.1).2 v hv
                  · rw [Function.update_of_ne hs_ne_ρ.symm, hz'.2.2.1]
                  · refine (isProper_update_iff315 G s hz'.2.2.2 c).mpr fun u hsu => ?_
                    by_cases huρ : u = ρ
                    · subst huρ; rw [hz'.2.2.1]; exact hcr.symm
                    · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
                      rw [(mem_filter.mp hz'.1).2 u huΛ]; exact (mem_filter.mp hc_all).2 u huΛ hsu
                · intro z₁ hz₁ z₂ hz₂ heq
                  have hz₁' := mem_filter.mp hz₁; have hz₂' := mem_filter.mp hz₂
                  funext v
                  by_cases hvs : v = s
                  · subst hvs; rw [hz₁'.2.1, hz₂'.2.1]
                  · have h1' := congrFun heq v; simpa [Function.update_of_ne hvs] using h1'
                · intro y hy
                  have hy' := mem_filter.mp hy
                  refine ⟨Function.update y s a, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩,
                    Function.update_self _ _ _, ?_, ?_⟩, ?_⟩
                  · have hvs : v ≠ s := fun h => hsΛ (h ▸ hv)
                    rw [Function.update_of_ne hvs]; exact (mem_filter.mp hy'.1).2 v hv
                  · rw [Function.update_of_ne hs_ne_ρ.symm, hy'.2.2.1]
                  · refine (isProper_update_iff315 G s hy'.2.2.2 a).mpr fun u hsu => ?_
                    by_cases huρ : u = ρ
                    · subst huρ; rw [hy'.2.2.1]; exact har.symm
                    · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
                      rw [(mem_filter.mp hy'.1).2 u huΛ]; exact (mem_filter.mp ha_all).2 u huΛ hsu
                  · funext v
                    by_cases hvs : v = s
                    · subst hvs; simp [hy'.2.1]
                    · simp [Function.update_of_ne hvs]
                · intro z hz
                  have hz' := mem_filter.mp hz
                  have hupd2 : Function.update (Function.update z s c) s a = z := by
                    funext v
                    by_cases hvs : v = s
                    · subst hvs; simp [hz'.2.1]
                    · simp [Function.update_of_ne hvs]
                  rw [hupd2]
              have hswap_ac : (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 else 0) =
                  ∑ c ∈ As, if c ≠ r then ∑ a ∈ As, if a ≠ r then
                    ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 else 0 := by
                have hpush1 : (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                    ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 else 0) =
                    ∑ a ∈ As, ∑ c ∈ As, if a ≠ r ∧ c ≠ r then
                      ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 := by
                  refine sum_congr rfl fun a _ => ?_
                  by_cases har : a ≠ r
                  · rw [if_pos har]; refine sum_congr rfl fun c _ => by simp [har]
                  · rw [if_neg har]; symm; refine sum_eq_zero fun c _ => by simp [har]
                have hpush2 : (∑ c ∈ As, if c ≠ r then ∑ a ∈ As, if a ≠ r then
                    ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 else 0) =
                    ∑ c ∈ As, ∑ a ∈ As, if a ≠ r ∧ c ≠ r then
                      ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 := by
                  refine sum_congr rfl fun c _ => ?_
                  by_cases hcr : c ≠ r
                  · rw [if_pos hcr]; refine sum_congr rfl fun a _ => by simp [hcr]
                  · rw [if_neg hcr]; symm; refine sum_eq_zero fun a _ => by simp [hcr]
                rw [hpush1, hpush2, sum_comm]
              rw [hswap_ac]
              refine sum_congr rfl fun c hc => ?_
              by_cases hcr : c ≠ r
              · rw [if_pos hcr, if_pos hcr]
                refine sum_congr rfl fun a ha => ?_
                by_cases har : a ≠ r
                · rw [if_pos har, if_pos har, hinv a ha har c hc hcr]
                · rw [if_neg har, if_neg har]
              · rw [if_neg hcr, if_neg hcr]
            have hsq_eq : (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                ∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2 else 0 else 0) =
                ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, gF z ^ 2 else 0 else 0 := by
              have hinv2 : ∀ a ∈ As, a ≠ r → ∀ c ∈ As, c ≠ r →
                  (∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2) = ∑ y ∈ F_ar c r, gF y ^ 2 := by
                intro a ha har c hc hcr
                have ha_all := (mem_filter.mp ha).1; have hc_all := (mem_filter.mp hc).1
                refine sum_bij (fun z _ => Function.update z s c) ?_ ?_ ?_ ?_
                · intro z hz
                  have hz' := mem_filter.mp hz
                  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩,
                    Function.update_self _ _ _, ?_, ?_⟩
                  · have hvs : v ≠ s := fun h => hsΛ (h ▸ hv)
                    rw [Function.update_of_ne hvs]; exact (mem_filter.mp hz'.1).2 v hv
                  · rw [Function.update_of_ne hs_ne_ρ.symm, hz'.2.2.1]
                  · refine (isProper_update_iff315 G s hz'.2.2.2 c).mpr fun u hsu => ?_
                    by_cases huρ : u = ρ
                    · subst huρ; rw [hz'.2.2.1]; exact hcr.symm
                    · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
                      rw [(mem_filter.mp hz'.1).2 u huΛ]; exact (mem_filter.mp hc_all).2 u huΛ hsu
                · intro z₁ hz₁ z₂ hz₂ heq
                  have hz₁' := mem_filter.mp hz₁; have hz₂' := mem_filter.mp hz₂
                  funext v
                  by_cases hvs : v = s
                  · subst hvs; rw [hz₁'.2.1, hz₂'.2.1]
                  · have h1' := congrFun heq v; simpa [Function.update_of_ne hvs] using h1'
                · intro y hy
                  have hy' := mem_filter.mp hy
                  refine ⟨Function.update y s a, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun v hv => ?_⟩,
                    Function.update_self _ _ _, ?_, ?_⟩, ?_⟩
                  · have hvs : v ≠ s := fun h => hsΛ (h ▸ hv)
                    rw [Function.update_of_ne hvs]; exact (mem_filter.mp hy'.1).2 v hv
                  · rw [Function.update_of_ne hs_ne_ρ.symm, hy'.2.2.1]
                  · refine (isProper_update_iff315 G s hy'.2.2.2 a).mpr fun u hsu => ?_
                    by_cases huρ : u = ρ
                    · subst huρ; rw [hy'.2.2.1]; exact har.symm
                    · have huΛ : u ∈ Λ := mem_erase.mpr ⟨(G.ne_of_adj hsu).symm, huniq_s u hsu huρ⟩
                      rw [(mem_filter.mp hy'.1).2 u huΛ]; exact (mem_filter.mp ha_all).2 u huΛ hsu
                  · funext v
                    by_cases hvs : v = s
                    · subst hvs; simp [hy'.2.1]
                    · simp [Function.update_of_ne hvs]
                · intro _ _; rfl
              have hswap_ac2 : (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2 else 0 else 0) =
                  ∑ c ∈ As, if c ≠ r then ∑ a ∈ As, if a ≠ r then
                    ∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2 else 0 else 0 := by
                have hpush1 : (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                    ∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2 else 0 else 0) =
                    ∑ a ∈ As, ∑ c ∈ As, if a ≠ r ∧ c ≠ r then
                      ∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2 else 0 := by
                  refine sum_congr rfl fun a _ => ?_
                  by_cases har : a ≠ r
                  · rw [if_pos har]; refine sum_congr rfl fun c _ => by simp [har]
                  · rw [if_neg har]; symm; refine sum_eq_zero fun c _ => by simp [har]
                have hpush2 : (∑ c ∈ As, if c ≠ r then ∑ a ∈ As, if a ≠ r then
                    ∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2 else 0 else 0) =
                    ∑ c ∈ As, ∑ a ∈ As, if a ≠ r ∧ c ≠ r then
                      ∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2 else 0 := by
                  refine sum_congr rfl fun c _ => ?_
                  by_cases hcr : c ≠ r
                  · rw [if_pos hcr]; refine sum_congr rfl fun a _ => by simp [hcr]
                  · rw [if_neg hcr]; symm; refine sum_eq_zero fun a _ => by simp [hcr]
                rw [hpush1, hpush2, sum_comm]
              rw [hswap_ac2]
              refine sum_congr rfl fun c hc => ?_
              by_cases hcr : c ≠ r
              · rw [if_pos hcr, if_pos hcr]
                refine sum_congr rfl fun a ha => ?_
                by_cases har : a ≠ r
                · rw [if_pos har, if_pos har, hinv2 a ha har c hc hcr]
                · rw [if_neg har, if_neg har]
              · rw [if_neg hcr, if_neg hcr]
            have h1 : G_term = (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                ∑ z ∈ F_ar a r, gF z ^ 2 else 0 else 0) -
                ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 else 0 := by
              dsimp only [G_term]
              rw [← sum_sub_distrib]
              refine sum_congr rfl fun a _ => ?_
              by_cases har : a ≠ r
              · rw [if_pos har, if_pos har, if_pos har, ← sum_sub_distrib]
                refine sum_congr rfl fun c _ => ?_
                by_cases hcr : c ≠ r
                · rw [if_pos hcr, if_pos hcr, if_pos hcr, ← sum_sub_distrib]
                  refine sum_congr rfl fun z _ => by ring
                · simp [hcr]
              · simp [har]
            have h2 : (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) ^ 2 else 0 else 0) =
                (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, gF z ^ 2 else 0 else 0) +
                (∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, gF (Function.update z s c) ^ 2 else 0 else 0) -
                2 * ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
                  ∑ z ∈ F_ar a r, gF (Function.update z s c) * gF z else 0 else 0 := by
              rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
              refine sum_congr rfl fun a _ => ?_
              by_cases har : a ≠ r
              · rw [if_pos har, if_pos har, if_pos har, if_pos har, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
                refine sum_congr rfl fun c _ => ?_
                by_cases hcr : c ≠ r
                · rw [if_pos hcr, if_pos hcr, if_pos hcr, if_pos hcr, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
                  refine sum_congr rfl fun z _ => by ring
                · simp [hcr]
              · simp [har]
            linarith
          have hsq_nn : 0 ≤ ∑ a ∈ As, if a ≠ r then ∑ c ∈ As, if c ≠ r then
              ∑ z ∈ F_ar a r, (gF z - gF (Function.update z s c)) ^ 2 else 0 else 0 := by
            refine sum_nonneg fun a _ => ?_
            split_ifs
            · refine sum_nonneg fun c _ => ?_
              split_ifs
              · exact sum_nonneg fun z _ => sq_nonneg _
              · rfl
            · rfl
          linarith
        · rw [if_neg hwr]
      linarith [hdecomp, hg_nonneg]
    have htv := two_var_fiber_ineq315 q hq_nat_pos As p0 hp0_nn hp0_sum hZa h
    have hZ_F_pos' : 0 < u0 * W * tvZ315 As p0 := by rw [← hZ_eq]; exact hZ_F_pos
    have hmul := mul_le_mul_of_nonneg_left htv hZ_F_pos'.le
    have ha_le_q : 1 / (2 * (q : ℝ)) ≤ 2 / ((q : ℝ) - deltaBar d η) := by
      rw [div_le_div_iff₀ (by positivity) ha_pos]
      nlinarith
    have hpg_nn : 0 ≤ (u0 * W * tvZ315 As p0) * tvPgsq315 q As p0 h := by
      rw [← hF_pgsq]
      exact sum_nonneg fun z _ => mul_nonneg (hμ z) (sum_nonneg fun c _ => sq_nonneg _)
    calc ∑ z ∈ F, μ z * ∑ c : Fin q, recolorGrad G f c z s * portGrad G q B f c z ρ
        = (u0 * W * tvZ315 As p0) * tvPort315 q As p0 h := hF_port
      _ ≤ (u0 * W * tvZ315 As p0) * (tvLhs315 q As p0 h + (1 / (2 * (q : ℝ))) * tvPgsq315 q As p0 h) := hmul
      _ = (q : ℝ) * ((u0 * W * tvZ315 As p0 / (q : ℝ)) * tvLhs315 q As p0 h) +
            (1 / (2 * (q : ℝ))) * ((u0 * W * tvZ315 As p0) * tvPgsq315 q As p0 h) := by
          field_simp [hq_pos.ne']
      _ ≤ (q : ℝ) * ∑ z ∈ F, μ z * (accelSingle G q s f z * blockLap μ B f z) +
            (2 / ((q : ℝ) - deltaBar d η)) * ∑ z ∈ F, μ z * ∑ c : Fin q, portGrad G q B f c z ρ ^ 2 := by
          refine add_le_add (mul_le_mul_of_nonneg_left hF_lhs hq_pos.le) ?_
          rw [hF_pgsq]
          exact mul_le_mul_of_nonneg_right ha_le_q hpg_nn
  -- Integrate hfib over Λ using sum_condExp_eq315
  have hcond_le : ∀ x : Fin n → Fin q, 0 < μ x →
      SpinGirth5.condExp μ Λ (fun z => ∑ c : Fin q, recolorGrad G f c z s * portGrad G q B f c z ρ) x ≤
        (q : ℝ) * SpinGirth5.condExp μ Λ (fun z => accelSingle G q s f z * blockLap μ B f z) x +
          (2 / ((q : ℝ) - deltaBar d η)) * SpinGirth5.condExp μ Λ (fun z => ∑ c : Fin q, portGrad G q B f c z ρ ^ 2) x := by
    intro x hx
    let Z_x := ∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ Λ, z w = x w), μ z
    have hZ_pos : 0 < Z_x := by
      have hxF : x ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ Λ, z w = x w) := by simp
      linarith [single_le_sum (fun z _ => hμ z) hxF]
    have h1 := hfib x hx
    have hdiv := div_le_div_of_nonneg_right h1 hZ_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    let F_x := univ.filter (fun z : Fin n → Fin q => ∀ w ∈ Λ, z w = x w)
    have hF_x_eq : ∀ z, (∀ w ∈ Λ, z w = x w) ↔ z ∈ F_x := fun z => by
      simp only [F_x, mem_filter, mem_univ, true_and]
    rw [condExp_eq_div_of_set μ Λ _ x F_x hF_x_eq,
      condExp_eq_div_of_set μ Λ _ x F_x hF_x_eq,
      condExp_eq_div_of_set μ Λ _ x F_x hF_x_eq]
    exact hdiv
  have hL_sum : ∑ c : Fin q, expect μ (fun σ => recolorGrad G f c σ s * portGrad G q B f c σ ρ) =
      ∑ x, μ x * SpinGirth5.condExp μ Λ (fun z => ∑ c : Fin q, recolorGrad G f c z s * portGrad G q B f c z ρ) x := by
    have hswap : (∑ c : Fin q, expect μ (fun σ => recolorGrad G f c σ s * portGrad G q B f c σ ρ)) =
        ∑ σ, μ σ * ∑ c : Fin q, recolorGrad G f c σ s * portGrad G q B f c σ ρ := by
      simp only [expect, mul_sum]; exact sum_comm
    rw [hswap, sum_condExp_eq315 μ hμ Λ]
  have hR1_sum : MarkovMixing.innerPi μ (accelSingle G q s f) (blockLap μ B f) =
      ∑ x, μ x * SpinGirth5.condExp μ Λ (fun z => accelSingle G q s f z * blockLap μ B f z) x := by
    rw [sum_condExp_eq315 μ hμ Λ]
    simp only [MarkovMixing.innerPi]
    refine sum_congr rfl fun x _ => by ring
  have hR2_sum : ∑ c : Fin q, expect μ (fun σ => portGrad G q B f c σ ρ ^ 2) =
      ∑ x, μ x * SpinGirth5.condExp μ Λ (fun z => ∑ c : Fin q, portGrad G q B f c z ρ ^ 2) x := by
    have hswap : (∑ c : Fin q, expect μ (fun σ => portGrad G q B f c σ ρ ^ 2)) =
        ∑ σ, μ σ * ∑ c : Fin q, portGrad G q B f c σ ρ ^ 2 := by
      simp only [expect, mul_sum]; exact sum_comm
    rw [hswap, sum_condExp_eq315 μ hμ Λ]
  rw [hL_sum, hR1_sum, hR2_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : 0 < μ x
  · have := mul_le_mul_of_nonneg_left (hcond_le x hx) hx.le
    linarith
  · have h0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ x)
    simp [h0]

theorem corollary_3_15 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D κ : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S) (lam : ℝ) (hlam1 : 1 ≤ lam)
    (hlam : ∀ B ∈ blocks G S, ∀ x : Fin n → Fin q, IsFeasible G q B x → PortCovBound G q B x lam)
    (hA1 : 1 ≤ A) (ha : 2 ≤ (q : ℝ) - deltaBar d η)
    (hκ : 8 * lam * deltaBar d η / ((q : ℝ) - deltaBar d η) ^ 2 ≤ 1 - κ) (f : (Fin n → Fin q) → ℝ) :
    (((q : ℝ) - deltaBar d η) * (1 - κ) / (2 * lam) - 4 * deltaBar d η / ((q : ℝ) - deltaBar d η)) *
        ∑ B ∈ blocks G S, ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
          (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) +
      2 * ∑ B ∈ blocks G S, ∑ s ∈ extBoundary G B, ∑ c : Fin q, expect (MarkovMixing.properColoringDist G q)
          (fun σ => recolorGrad G f c σ s * portGrad G q B f c σ (portOf G B s)) ≤
    (q : ℝ) ^ 2 * (1 - κ) * ∑ B ∈ blocks G S,
        MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (blockLap (MarkovMixing.properColoringDist G q) B f) +
      2 * (q : ℝ) * ∑ B ∈ blocks G S, ∑ s ∈ extBoundary G B,
        MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) (accelSingle G q s f) (blockLap (MarkovMixing.properColoringDist G q) B f) := by
  have _ := hη
  have _ := hη2
  have _ := hC
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg315 (q := q) G
  have ha_pos : 0 < (q : ℝ) - deltaBar d η := by linarith
  have hΔ_pos : 0 < deltaBar d η := by
    have : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd _
    dsimp [deltaBar]; linarith
  have hκ_pos : 0 ≤ 1 - κ := by
    have hpos : 0 ≤ 8 * lam * deltaBar d η / ((q : ℝ) - deltaBar d η) ^ 2 := by positivity
    linarith
  have hdiag : ((q : ℝ) - deltaBar d η) * (1 - κ) / (2 * lam) *
        ∑ B ∈ blocks G S, ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) ≤
      (q : ℝ) ^ 2 * (1 - κ) * ∑ B ∈ blocks G S, MarkovMixing.innerPi μ f (blockLap μ B f) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun B hB => ?_
    have hB_le := block_diag_le_innerPi_blockLap G S hd hA1 hα hS lam hlam1 hlam ha f hB
    have hmul := mul_le_mul_of_nonneg_left hB_le hκ_pos
    calc ((q : ℝ) - deltaBar d η) * (1 - κ) / (2 * lam) *
          ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2)
        = (1 - κ) * (((q : ℝ) - deltaBar d η) / (2 * lam) *
            ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2)) := by ring
      _ ≤ (1 - κ) * ((q : ℝ) ^ 2 * MarkovMixing.innerPi μ f (blockLap μ B f)) := hmul
      _ = (q : ℝ) ^ 2 * (1 - κ) * MarkovMixing.innerPi μ f (blockLap μ B f) := by ring
  have hcross_B : ∀ B ∈ blocks G S,
      2 * ∑ s ∈ extBoundary G B, ∑ c : Fin q, expect μ
          (fun σ => recolorGrad G f c σ s * portGrad G q B f c σ (portOf G B s)) ≤
        2 * (q : ℝ) * ∑ s ∈ extBoundary G B, MarkovMixing.innerPi μ (accelSingle G q s f) (blockLap μ B f) +
        4 * deltaBar d η / ((q : ℝ) - deltaBar d η) *
          ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) := by
    intro B hB
    have hsum_s : ∑ s ∈ extBoundary G B, ∑ c : Fin q, expect μ
          (fun σ => recolorGrad G f c σ s * portGrad G q B f c σ (portOf G B s)) ≤
        (q : ℝ) * ∑ s ∈ extBoundary G B, MarkovMixing.innerPi μ (accelSingle G q s f) (blockLap μ B f) +
        (2 / ((q : ℝ) - deltaBar d η)) * ∑ s ∈ extBoundary G B,
          ∑ c : Fin q, expect μ (fun σ => portGrad G q B f c σ (portOf G B s) ^ 2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun s hs => block_cross_single_le G S hd hA hα hS ha f hB hs
    have hport_deg : ∑ s ∈ extBoundary G B, ∑ c : Fin q,
          expect μ (fun σ => portGrad G q B f c σ (portOf G B s) ^ 2) ≤
        deltaBar d η * ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) := by
      have hswap : (∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2)) =
          ∑ ρ ∈ ports G B, ∑ c : Fin q, expect μ (fun σ => portGrad G q B f c σ ρ ^ 2) := by
        have h1 : ∀ c, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) =
            ∑ ρ ∈ ports G B, expect μ (fun σ => portGrad G q B f c σ ρ ^ 2) := fun c => by
          simp only [expect, mul_sum]; exact sum_comm
        simp_rw [h1]; exact sum_comm
      rw [hswap]
      have hfib_s : ∑ s ∈ extBoundary G B, ∑ c : Fin q,
            expect μ (fun σ => portGrad G q B f c σ (portOf G B s) ^ 2) =
          ∑ ρ ∈ ports G B, ∑ s ∈ (extBoundary G B).filter (fun s => portOf G B s = ρ),
            ∑ c : Fin q, expect μ (fun σ => portGrad G q B f c σ ρ ^ 2) := by
        have hinner : ∀ ρ ∈ ports G B,
            (∑ s ∈ (extBoundary G B).filter (fun s => portOf G B s = ρ),
              ∑ c : Fin q, expect μ (fun σ => portGrad G q B f c σ ρ ^ 2)) =
            ∑ s ∈ (extBoundary G B).filter (fun s => portOf G B s = ρ),
              ∑ c : Fin q, expect μ (fun σ => portGrad G q B f c σ (portOf G B s) ^ 2) := by
          intro ρ _
          refine sum_congr rfl fun s hs => ?_
          rw [(mem_filter.mp hs).2]
        rw [sum_congr rfl hinner]
        symm
        rw [← sum_biUnion]
        · refine sum_congr ?_ fun _ _ => rfl
          ext s; simp only [mem_biUnion, mem_filter]
          exact ⟨fun ⟨_, _, hs', _⟩ => hs', fun hs' => ⟨portOf G B s, (portOf_spec315 G S hS hB hs').2.2.1, hs', rfl⟩⟩
        · intro ρ₁ _ ρ₂ _ hne
          exact Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
            hne ((mem_filter.mp hs₁).2.symm.trans (mem_filter.mp hs₂).2)
      rw [hfib_s, mul_sum]
      refine sum_le_sum fun ρ hρ => ?_
      rw [sum_const, nsmul_eq_mul]
      have hcard_le : (((extBoundary G B).filter (fun s => portOf G B s = ρ)).card : ℝ) ≤ deltaBar d η := by
        have hsub : (extBoundary G B).filter (fun s => portOf G B s = ρ) ⊆ G.neighborFinset ρ := by
          intro s hs
          rw [mem_filter] at hs
          rw [G.mem_neighborFinset]
          exact hs.2 ▸ (portOf_spec315 G S hS hB hs.1).2.1.symm
        have hnat := card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hnat
        exact le_trans (by exact_mod_cast hnat) (deg_le_deltaBar_of_port G S hd hA1 hα hS hB hρ)
      have hnn : 0 ≤ ∑ c : Fin q, expect μ (fun σ => portGrad G q B f c σ ρ ^ 2) :=
        sum_nonneg fun c _ => sum_nonneg fun σ _ => mul_nonneg (hμ σ) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hcard_le hnn
    have hmul2 := mul_le_mul_of_nonneg_left hsum_s (by norm_num : (0 : ℝ) ≤ 2)
    have hmul_port := mul_le_mul_of_nonneg_left hport_deg (by positivity : 0 ≤ 4 / ((q : ℝ) - deltaBar d η))
    have hrew1 : 2 * ((q : ℝ) * ∑ s ∈ extBoundary G B, MarkovMixing.innerPi μ (accelSingle G q s f) (blockLap μ B f) +
        (2 / ((q : ℝ) - deltaBar d η)) * ∑ s ∈ extBoundary G B, ∑ c : Fin q,
          expect μ (fun σ => portGrad G q B f c σ (portOf G B s) ^ 2)) =
        2 * (q : ℝ) * ∑ s ∈ extBoundary G B, MarkovMixing.innerPi μ (accelSingle G q s f) (blockLap μ B f) +
        4 / ((q : ℝ) - deltaBar d η) * ∑ s ∈ extBoundary G B, ∑ c : Fin q,
          expect μ (fun σ => portGrad G q B f c σ (portOf G B s) ^ 2) := by ring
    have hrew2 : 4 / ((q : ℝ) - deltaBar d η) * (deltaBar d η * ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2)) =
        4 * deltaBar d η / ((q : ℝ) - deltaBar d η) * ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) := by ring
    linarith
  have hcross_sum : 2 * ∑ B ∈ blocks G S, ∑ s ∈ extBoundary G B, ∑ c : Fin q, expect μ
        (fun σ => recolorGrad G f c σ s * portGrad G q B f c σ (portOf G B s)) ≤
      2 * (q : ℝ) * ∑ B ∈ blocks G S, ∑ s ∈ extBoundary G B,
        MarkovMixing.innerPi μ (accelSingle G q s f) (blockLap μ B f) +
      4 * deltaBar d η / ((q : ℝ) - deltaBar d η) *
        ∑ B ∈ blocks G S, ∑ c : Fin q, expect μ (fun σ => ∑ ρ ∈ ports G B, portGrad G q B f c σ ρ ^ 2) := by
    simp only [mul_sum]
    have h1 := sum_le_sum hcross_B
    rw [sum_add_distrib] at h1
    simpa [mul_sum] using h1
  linarith

end GnpColoring

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D κ : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < GnpColoring.alphaW C d)
    (hS : GnpColoring.IsValidPartition G d η A C D S) (lam : ℝ) (hlam1 : 1 ≤ lam)
    (hlam : ∀ B ∈ GnpColoring.blocks G S, ∀ x : Fin n → Fin q, GnpColoring.IsFeasible G q B x → GnpColoring.PortCovBound G q B x lam)
    (hA1 : 1 ≤ A) (ha : 2 ≤ (q : ℝ) - GnpColoring.deltaBar d η)
    (hκ : 8 * lam * GnpColoring.deltaBar d η / ((q : ℝ) - GnpColoring.deltaBar d η) ^ 2 ≤ 1 - κ) (f : (Fin n → Fin q) → ℝ) :
    (((q : ℝ) - GnpColoring.deltaBar d η) * (1 - κ) / (2 * lam) - 4 * GnpColoring.deltaBar d η / ((q : ℝ) - GnpColoring.deltaBar d η)) *
        ∑ B ∈ GnpColoring.blocks G S, ∑ c : Fin q, GnpColoring.expect (MarkovMixing.properColoringDist G q)
          (fun σ => ∑ ρ ∈ GnpColoring.ports G B, GnpColoring.portGrad G q B f c σ ρ ^ 2) +
      2 * ∑ B ∈ GnpColoring.blocks G S, ∑ s ∈ GnpColoring.extBoundary G B, ∑ c : Fin q, GnpColoring.expect (MarkovMixing.properColoringDist G q)
          (fun σ => GnpColoring.recolorGrad G f c σ s * GnpColoring.portGrad G q B f c σ (GnpColoring.portOf G B s)) ≤
    (q : ℝ) ^ 2 * (1 - κ) * ∑ B ∈ GnpColoring.blocks G S,
        MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (GnpColoring.blockLap (MarkovMixing.properColoringDist G q) B f) +
      2 * (q : ℝ) * ∑ B ∈ GnpColoring.blocks G S, ∑ s ∈ GnpColoring.extBoundary G B,
        MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) (GnpColoring.accelSingle G q s f) (GnpColoring.blockLap (MarkovMixing.properColoringDist G q) B f) :=
  GnpColoring.corollary_3_15 G q d η A C D κ S hd hη hη2 hA hC hα hS lam hlam1 hlam hA1 ha hκ f

