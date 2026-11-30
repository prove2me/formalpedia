-- Prove2me | solution 1 for TestingEstimation.Dense.testing_implies_estimation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:53:36.391288+00:00
-- url     : https://prove2.me/submissions/8e5d32f0-814b-4e95-afc2-d46c076fe0f9

import Theorems.hex_1b.hex_d6.Thm_TestingEstimation_Dense_canonical_tester
import Theorems.hex_46.hex_d5.Thm_TestingEstimation_Dense_label_optimum
import Theorems.hex_db.hex_be.Thm_TestingEstimation_Dense_csp_identity
import Theorems.hex_b8.hex_6f.Thm_TestingEstimation_Dense_dense_csp_subsampling
import Theorems.hex_ad.hex_84.Thm_TestingEstimation_Dense_Main_card_edge
import Theorems.hex_12.hex_f6.Thm_TestingEstimation_Dense_Main_procedure_of_queries
import Theorems.hex_ca.hex_d7.Thm_TestingEstimation_Dense_Main_chebyshev_average
import Theorems.hex_90.hex_77.Thm_TestingEstimation_Dense_Main_tuple_mean_eq_subset_mean
import Theorems.hex_2c.hex_42.Thm_TestingEstimation_Dense_Main_budget
import Theorems.hex_29.hex_e7.Thm_CSPSubsample_claim_A_1
import Theorems.hex_b4.hex_04.Thm_TestingEstimation_Dense_Main_label_card_log

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace MGGlue

theorem mkEdge_comm {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    mkEdge u v h = mkEdge v u (Ne.symm h) := by
  unfold mkEdge
  by_cases huv : u < v
  · have hvu : ¬ v < u := fun h' => lt_asymm huv h'
    simp [huv, hvu]
  · by_cases hvu : v < u
    · simp [huv, hvu]
    · exact absurd (le_antisymm (le_of_not_gt hvu) (le_of_not_gt huv)) h

theorem mapEdge_mem_image {k m n : ℕ} (w : Fin m ↪ Fin n) (v : Fin k ↪ Fin n)
    (hv : ∀ i, v i ∈ Finset.univ.map w) (e : Edge k) :
    mapEdge v e ∈ Finset.univ.image (mapEdge w) := by
  obtain ⟨x, -, hx⟩ := Finset.mem_map.1 (hv e.val.1)
  obtain ⟨y, -, hy⟩ := Finset.mem_map.1 (hv e.val.2)
  have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
  have hxy : x ≠ y := by
    intro h; apply hne; apply v.injective; rw [← hx, ← hy, h]
  refine Finset.mem_image.2 ⟨mkEdge x y hxy, Finset.mem_univ _, ?_⟩
  unfold mapEdge
  have key : ∀ (p q : Fin m) (hpq : p ≠ q) (h1 : w p ≠ w q),
      mkEdge (w (mkEdge p q hpq).val.1) (w (mkEdge p q hpq).val.2)
        (fun h => (ne_of_lt (mkEdge p q hpq).property) (w.injective h)) = mkEdge (w p) (w q) h1 := by
    intro p q hpq h1
    unfold mkEdge
    by_cases hlt : p < q
    · simp only [hlt, dite_true]
    · simp only [hlt, dite_false]
      exact (mkEdge_comm (w q) (w p) (Ne.symm h1))
  rw [key x y hxy (fun h => hxy (w.injective h))]
  simp only [hx, hy]

theorem tupleLoss_congr {a n : ℕ} (f : Rule (a+2)) (γ : ℝ) (G G' : Graph n)
    (v : Fin (a+2) ↪ Fin n) (ζ : Fin (a+2) → Label a γ)
    (h : ∀ e, G (mapEdge v e) = G' (mapEdge v e)) :
    tupleLoss f γ G v ζ = tupleLoss f γ G' v ζ := by
  have hY : tupleDecoded f γ G v ζ = tupleDecoded f γ G' v ζ := by
    funext e; unfold tupleDecoded; rw [h e]
  unfold tupleLoss
  simp only [hY, h]

theorem cspValue_congr {a n m : ℕ} (f : Rule (a+2)) (γ : ℝ) (G G' : Graph n)
    (w : Fin m ↪ Fin n)
    (h : ∀ e ∈ Finset.univ.image (mapEdge w), G e = G' e) :
    cspValue (graphInstance f γ G) (Finset.univ.map w) =
      cspValue (graphInstance f γ G') (Finset.univ.map w) := by
  unfold cspValue
  congr 1
  ext x
  simp only [Set.mem_range]
  have hs : ∀ z, cspScore (graphInstance f γ G) (Finset.univ.map w) z =
      cspScore (graphInstance f γ G') (Finset.univ.map w) z := by
    intro z
    unfold cspScore
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    show 1 - tupleLoss f γ G _ _ / 3 = 1 - tupleLoss f γ G' _ _ / 3
    rw [tupleLoss_congr f γ G G']
    intro e
    apply h
    apply mapEdge_mem_image w
    intro i
    exact (v i).property
  simp only [hs]

theorem cspScore_bounds {n k : ℕ} {A : Type} (I : DenseCSP n k A) (hI : PayoffsIn01 I)
    (U : Finset (Fin n)) (z : {u // u ∈ U} → A) :
    0 ≤ cspScore I U z ∧ cspScore I U z ≤ 1 := by
  unfold cspScore
  have hsum0 : 0 ≤ ∑ v : Fin k ↪ {u // u ∈ U},
      I.payoff (v.trans ⟨Subtype.val, Subtype.val_injective⟩) (fun i => z (v i)) :=
    Finset.sum_nonneg (fun v _ => (hI _ _).1)
  have hsum1 : ∑ v : Fin k ↪ {u // u ∈ U},
      I.payoff (v.trans ⟨Subtype.val, Subtype.val_injective⟩) (fun i => z (v i)) ≤
      (Fintype.card (Fin k ↪ {u // u ∈ U}) : ℝ) := by
    calc _ ≤ ∑ _v : Fin k ↪ {u // u ∈ U}, (1:ℝ) := Finset.sum_le_sum (fun v _ => (hI _ _).2)
      _ = _ := by simp
  have hcard : (Fintype.card (Fin k ↪ {u // u ∈ U}) : ℝ) ≤ (U.card : ℝ)^k := by
    rw [Fintype.card_embedding_eq]
    simp only [Fintype.card_fin, Fintype.card_coe]
    exact_mod_cast Nat.descFactorial_le_pow _ _
  constructor
  · exact div_nonneg hsum0 (by positivity)
  · rcases (eq_or_lt_of_le (by positivity : (0:ℝ) ≤ (U.card : ℝ)^k)) with h0 | hpos
    · rw [← h0, div_zero]; norm_num
    · exact (div_le_one hpos).2 (hsum1.trans hcard)

theorem cspValue_bounds {n k : ℕ} {A : Type} (I : DenseCSP n k A) (hI : PayoffsIn01 I)
    (U : Finset (Fin n)) (hU : IsGreatest (Set.range (cspScore I U)) (cspValue I U)) :
    0 ≤ cspValue I U ∧ cspValue I U ≤ 1 := by
  obtain ⟨⟨z, hz⟩, -⟩ := hU
  rw [← hz]
  exact cspScore_bounds I hI U z

theorem collision_half (n s : ℕ) (hs : 1 ≤ s) (hn : 2 * s^2 ≤ n) :
    (1:ℝ)/2 ≤ collisionFactor n s ∧ collisionFactor n s ≤ 1 := by
  have hsn : s ≤ n := by nlinarith
  obtain ⟨h1, h2⟩ := CSPSubsample.claim_A_1 s n hs hsn
  unfold collisionFactor
  refine ⟨?_, h2⟩
  have hnpos : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have : (s:ℝ)^2 / n ≤ 1/2 := by
    rw [div_le_iff₀ hnpos]
    have : ((2 * s^2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  linarith

theorem mean_mono {α : Type} [Fintype α] (f g : α → ℝ) (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem mean_one_sub {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    mean (fun x => 1 - f x) = 1 - mean f := by
  unfold mean
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem cheb_num (T : ℕ) (ε : ℝ) (hε : 0 < ε) (hT : 432 / ε^2 ≤ (T:ℝ)) :
    1 / (4 * (T:ℝ) * (ε/24)^2) ≤ 1/3 := by
  have h432 : 432 ≤ (T:ℝ) * ε^2 := by
    rw [div_le_iff₀ (by positivity)] at hT; linarith
  have hTpos : 0 < (T:ℝ) := by
    have : (0:ℝ) < 432 / ε^2 := by positivity
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end MGGlue

open MGGlue

set_option maxHeartbeats 2000000 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∀ (P : Property) (q : ℝ → ℝ),
      (∀ η : ℝ, 0 < η → η < 1 →
        ∃ A : (n : ℕ) → Procedure n Bool, IsTester P η A ∧ HasQueryBound A (q η)) →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ A : (n : ℕ) → Procedure n ℝ, IsEstimator P ε A ∧
          HasQueryBound A (C * (max 1 (q (ε/100)) + 1/ε)^d) := by
  obtain ⟨C1, hC1, hcan⟩ := canonical_tester
  obtain ⟨c, C2, hc, hC2, hsub⟩ := dense_csp_subsampling
  obtain ⟨C, hC, d, hbud⟩ := Main.budget C1 c C2 hC1 hc hC2
  refine ⟨C, hC, d, ?_⟩
  intro P q hq ε hε hε1
  have hτ : 0 < ε/100 := by positivity
  have hτ3 : ε/100 ≤ (1:ℝ)/3 := by linarith
  obtain ⟨At, hAt, hAtq⟩ := hq (ε/100) hτ (by linarith)
  obtain ⟨s, hs2, hsle, hf⟩ := hcan P (ε/100) (q (ε/100)) hτ hτ3 ⟨At, hAt, hAtq⟩
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  have : Nonempty (Rule (a+2)) := ⟨⟨fun _ => 0, fun _ => by norm_num⟩⟩
  choose! f hfsym hfN2 using hf

  set K : ℕ := (a+2).choose 2 with hK
  set γ : ℝ := ε / (100 * (1 + 4 * (K:ℝ))) with hγdef
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hγ : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    rw [hγdef, div_lt_one (by positivity)]; nlinarith
  have hKγ : (1 + 4 * (K:ℝ)) * γ = ε / 100 := by
    rw [hγdef]; field_simp
  set Q : ℝ := (Fintype.card (Label a γ) : ℝ) with hQ
  set θ : ℝ := ε / (24 * max C2 1) with hθdef
  have hmax : (1:ℝ) ≤ max C2 1 := le_max_right _ _
  have hθ : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθdef, div_lt_one (by positivity)]; nlinarith
  have hC2θ : C2 * θ ≤ ε / 24 := by
    rw [hθdef, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : C2 ≤ max C2 1 := le_max_left _ _
    nlinarith
  set L : ℝ := logTwo (Q * ((a+2 : ℕ):ℝ)^2 / θ) with hL
  set m : ℕ := ⌈c * ((a+2 : ℕ):ℝ)^12 * (θ^6)⁻¹ * L^2⌉₊ with hm
  set N0 : ℕ := max (max ⌈c^2 * ((a+2 : ℕ):ℝ)^24 * (θ^13)⁻¹ * L^4⌉₊ m) (2 * (a+2)^2) with hN0
  set T : ℕ := ⌈432 / ε^2⌉₊ with hT
  have hTpos : 0 < T := by
    rw [hT]; apply Nat.ceil_pos.2; positivity
  have hT432 : 432 / ε^2 ≤ (T:ℝ) := Nat.le_ceil _

  have hQ1 : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Fintype.card_pos
  have hQlog : logTwo Q ≤ (((ε / (100 * (1 + 4 * (((a+2:ℕ)).choose 2 : ℝ))))^2)⁻¹ + 1) *
      (3 * ((a+2 : ℕ):ℝ)^2) := Main.label_card_log a γ hγ
  obtain ⟨hb1, hb2⟩ := hbud ε (q (ε/100)) (a+2) Q hε hε1 hs2 hsle hQ1 hQlog
  set X : ℝ := max 1 (q (ε/100)) + 1/ε with hX
  have hCX : 0 ≤ C * X^d := by
    have : 0 < X := by rw [hX]; have := le_max_left 1 (q (ε/100)); positivity
    positivity

  have hper : ∀ n : ℕ, ∃ An : Procedure n ℝ,
      (∀ G : Graph n, (2:ℝ)/3 ≤ probability An G (fun x => |x - distance P G| ≤ ε)) ∧
      (∀ (G : Graph n) (r : Fin An.seeds), ((An.tree r).queries G : ℝ) ≤ C * X^d) := by
    intro n
    by_cases hP : (P.graphs n).Nonempty
    swap
    ·
      obtain ⟨A0, hA0p, hA0q⟩ := Main.procedure_of_queries (n := n) Unit (fun _ => ∅)
        (fun _ _ => (1:ℝ)) (fun _ _ _ _ => rfl)
      refine ⟨A0, fun G => ?_, fun G r => ?_⟩
      · rw [hA0p]
        have hd : distance P G = 1 := by unfold distance; simp [hP]
        simp [mean, hd, hε.le]; norm_num
      · obtain ⟨_, hr⟩ := hA0q G r
        calc _ ≤ ((∅ : Finset (Edge n)).card : ℝ) := hr
          _ = 0 := by simp
          _ ≤ _ := hCX
    by_cases hn2 : n < 2
    · obtain ⟨A0, hA0p, hA0q⟩ := Main.procedure_of_queries (n := n) Unit (fun _ => ∅)
        (fun _ _ => (0:ℝ)) (fun _ _ _ _ => rfl)
      refine ⟨A0, fun G => ?_, fun G r => ?_⟩
      · rw [hA0p]
        have hd : distance P G = 0 := by unfold distance; simp [hP, hn2]
        simp [mean, hd, hε.le]; norm_num
      · obtain ⟨_, hr⟩ := hA0q G r
        calc _ ≤ ((∅ : Finset (Edge n)).card : ℝ) := hr
          _ = 0 := by simp
          _ ≤ _ := hCX
    by_cases hsmall : n ≤ N0
    · obtain ⟨A0, hA0p, hA0q⟩ := Main.procedure_of_queries (n := n) Unit (fun _ => Finset.univ)
        (fun _ G => distance P G) (fun _ G G' h => by
          have : G = G' := funext (fun e => h e (Finset.mem_univ _))
          rw [this])
      refine ⟨A0, fun G => ?_, fun G r => ?_⟩
      · rw [hA0p]
        simp [mean, hε.le]; norm_num
      · obtain ⟨_, hr⟩ := hA0q G r
        rw [Finset.card_univ, Main.card_edge] at hr
        have h1 : n.choose 2 ≤ N0.choose 2 := Nat.choose_le_choose 2 hsmall
        have h2 : ((n.choose 2 : ℕ) : ℝ) ≤ (N0.choose 2 : ℕ) := by exact_mod_cast h1
        exact hr.trans (h2.trans hb1)

    have hN0n : N0 < n := lt_of_not_ge hsmall
    have hmN0 : m ≤ N0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have hmn : m ≤ n := by omega
    have h2s : 2 * (a+2)^2 ≤ n := by
      have : 2 * (a+2)^2 ≤ N0 := le_max_right _ _
      omega
    have h4s : 4 * (a+2) ≤ n := by nlinarith
    have hsn : a + 2 ≤ n := by omega
    have hthr : c^2 * ((a+2 : ℕ):ℝ)^24 * (θ^13)⁻¹ * L^4 ≤ (n:ℝ) := by
      have h1 : c^2 * ((a+2 : ℕ):ℝ)^24 * (θ^13)⁻¹ * L^4 ≤
          (⌈c^2 * ((a+2 : ℕ):ℝ)^24 * (θ^13)⁻¹ * L^4⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈c^2 * ((a+2 : ℕ):ℝ)^24 * (θ^13)⁻¹ * L^4⌉₊ ≤ n := by
        have : ⌈c^2 * ((a+2 : ℕ):ℝ)^24 * (θ^13)⁻¹ * L^4⌉₊ ≤ N0 :=
          le_trans (le_max_left _ _) (le_max_left _ _)
        omega
      have h3 : ((⌈c^2 * ((a+2 : ℕ):ℝ)^24 * (θ^13)⁻¹ * L^4⌉₊ : ℕ) : ℝ) ≤ (n:ℝ) := by
        exact_mod_cast h2
      linarith

    have hLO := label_optimum h4s P (ε/100) hτ hτ3 (f n) (hfsym n hsn) (hfN2 n hsn) γ hγ hγ1
    have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
    obtain ⟨Aw, hAwp, hAwq⟩ := Main.procedure_of_queries (n := n) (Fin T → (Fin m ↪ Fin n))
      (fun ω => Finset.univ.biUnion (fun i => Finset.univ.image (mapEdge (ω i))))
      (fun ω G => 3 * (1 - ((∑ i, cspValue (graphInstance (f n) γ G) (Finset.univ.map (ω i))) / T)
          / collisionFactor n (a+2)))
      (by
        intro ω G G' h
        have hh : ∀ i, cspValue (graphInstance (f n) γ G) (Finset.univ.map (ω i)) =
            cspValue (graphInstance (f n) γ G') (Finset.univ.map (ω i)) := fun i =>
          cspValue_congr (f n) γ G G' (ω i)
            (fun e he => h e (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, he⟩))
        simp only [hh])
    refine ⟨Aw, fun G => ?_, fun G r => ?_⟩
    swap
    · obtain ⟨ω, hr⟩ := hAwq G r
      have hcard : (Finset.univ.biUnion (fun i => Finset.univ.image (mapEdge (ω i)))).card ≤
          T * m.choose 2 := by
        calc _ ≤ ∑ i : Fin T, (Finset.univ.image (mapEdge (ω i))).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin T, m.choose 2 := Finset.sum_le_sum (fun i _ => by
                calc _ ≤ (Finset.univ : Finset (Edge m)).card := Finset.card_image_le
                  _ = m.choose 2 := by rw [Finset.card_univ, Main.card_edge])
          _ = T * m.choose 2 := by simp
      have hcard' : (((Finset.univ.biUnion (fun i => Finset.univ.image (mapEdge (ω i)))).card : ℕ) : ℝ)
          ≤ (T:ℝ) * (m.choose 2 : ℝ) := by exact_mod_cast hcard
      exact hr.trans (hcard'.trans hb2)
    rw [hAwp]
    obtain ⟨hcspE, hOPT, hloss, hpay, hgreat⟩ := csp_identity hsn (f n) (hfsym n hsn) γ hγ hγ1 G
    obtain ⟨hM1, hM2, hMleast, hMdist⟩ := hLO G
    obtain ⟨hd1, hd2⟩ := hMdist hP
    have hS := hsub (a+2) (by omega) (Label a γ) θ hθ hθ1 n (graphInstance (f n) γ G) hpay
    obtain ⟨hSV, hVG⟩ := hS hthr hmn
    set Y : (Fin m ↪ Fin n) → ℝ := fun v => cspValue (graphInstance (f n) γ G) (Finset.univ.map v)
      with hYdef
    have hY : ∀ v, 0 ≤ Y v ∧ Y v ≤ 1 := fun v => cspValue_bounds _ hpay _ (hVG _)
    have hmeanY : mean Y = sampleValue (graphInstance (f n) γ G) m := by
      unfold sampleValue
      exact Main.tuple_mean_eq_subset_mean hmn (fun U => cspValue (graphInstance (f n) γ G) U)
    have hcheb := Main.chebyshev_average T hTpos Y hY (ε/24) (by positivity)
    obtain ⟨ha1, ha2⟩ := collision_half n (a+2) (by omega) h2s
    set M := labelMinimum (f n) γ G with hMdef
    set OPT := optimum (graphInstance (f n) γ G) with hOPTdef
    set an := collisionFactor n (a+2) with handef
    have hpt : ∀ ω : Fin T → (Fin m ↪ Fin n),
        1 - (if ε/24 < |(∑ i, Y (ω i)) / T - mean Y| then (1:ℝ) else 0) ≤
        (if |3 * (1 - ((∑ i, cspValue (graphInstance (f n) γ G) (Finset.univ.map (ω i))) / T)
            / an) - distance P G| ≤ ε then (1:ℝ) else 0) := by
      intro ω
      by_cases hb : ε/24 < |(∑ i, Y (ω i)) / T - mean Y|
      · rw [if_pos hb]; split_ifs <;> norm_num
      · rw [if_neg hb, if_pos]
        · norm_num
        have hb' : |(∑ i, Y (ω i)) / T - mean Y| ≤ ε/24 := le_of_not_gt hb
        set avg := (∑ i, Y (ω i)) / T with havg
        have havg' : (∑ i, cspValue (graphInstance (f n) γ G) (Finset.univ.map (ω i))) / T = avg := rfl
        have hapos : 0 < an := by linarith
        have hkey : 3 * (1 - avg / an) = M + 3 * (OPT - avg) / an := by
          rw [hOPT]; field_simp; ring
        have hOA : |OPT - avg| ≤ ε / 12 := by
          rw [hmeanY] at hb'
          have h1 := abs_sub_le OPT (sampleValue (graphInstance (f n) γ G) m) avg
          rw [abs_sub_comm] at hSV
          rw [abs_sub_comm (sampleValue _ m) avg] at h1
          linarith
        have h3 : |3 * (OPT - avg) / an| ≤ ε / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hapos]
          rw [div_le_iff₀ hapos]
          norm_num
          nlinarith [abs_nonneg (OPT - avg)]
        rw [hkey]
        have hM3 : |M - distance P G| ≤ 3 * ε / 100 := by
          rw [abs_le]; constructor <;> linarith
        calc |M + 3 * (OPT - avg) / an - distance P G|
            = |(M - distance P G) + 3 * (OPT - avg) / an| := by ring_nf
          _ ≤ |M - distance P G| + |3 * (OPT - avg) / an| := abs_add_le _ _
          _ ≤ ε := by linarith
    have hfinal : mean (fun ω : Fin T → (Fin m ↪ Fin n) =>
        1 - (if ε/24 < |(∑ i, Y (ω i)) / T - mean Y| then (1:ℝ) else 0)) ≤
        mean (fun ω : Fin T → (Fin m ↪ Fin n) =>
        (if |3 * (1 - ((∑ i, cspValue (graphInstance (f n) γ G) (Finset.univ.map (ω i))) / T)
            / an) - distance P G| ≤ ε then (1:ℝ) else 0)) := mean_mono _ _ hpt
    rw [mean_one_sub] at hfinal
    have hTε : 1 / (4 * (T:ℝ) * (ε/24)^2) ≤ 1/3 := cheb_num T ε hε hT432
    have hgood : 2/3 ≤ mean (fun ω : Fin T → (Fin m ↪ Fin n) =>
        (if |3 * (1 - ((∑ i, cspValue (graphInstance (f n) γ G) (Finset.univ.map (ω i))) / T)
            / an) - distance P G| ≤ ε then (1:ℝ) else 0)) := by
      linarith only [hfinal, hcheb, hTε]
    exact hgood
  choose A hAp hAq using hper
  exact ⟨A, fun n G => hAp n G, fun n G r => hAq n G r⟩

end
