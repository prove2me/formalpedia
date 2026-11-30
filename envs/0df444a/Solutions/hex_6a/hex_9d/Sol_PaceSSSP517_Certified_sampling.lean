-- Prove2me | solution 1 for PaceSSSP517.Certified.sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:52:53.244209+00:00
-- url     : https://prove2.me/submissions/e34789f4-33eb-41bf-b6a1-45495255aa10

import Theorems.hex_be.hex_37.Thm_PaceSSSP517_Certified_local_exact
import Theorems.hex_14.hex_56.Thm_PaceSSSP517_Certified_traj_structure2
import Theorems.hex_31.hex_61.Thm_PaceSSSP517_Certified_sample_avoid
import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
def smpTree {n : ℕ} (s₀ : Fin n) (π : Fin n → Fin n) : Finset (Edge n) :=
  (Finset.univ.erase s₀).image (fun v => edge (π v) v)
noncomputable def smpPsi {n : ℕ} (G : WeightedGraph n) (s₀ : Fin n) (π : Fin n → Fin n) :
    Fin n → ℝ :=
  fun x => (edistance G (smpTree s₀ π) s₀ x).toReal
theorem smp_profile_eq {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n)
    (hK : K ⊆ G.edges) (hc : Connected K) :
    localProfile G K s₀ = smpPsi G s₀ (parent G K s₀) := by
  obtain ⟨-, hd, -, -, hT⟩ := local_exact G K s₀ hK hc
  funext x
  rw [hd x]
  unfold smpPsi distance
  have := hT.2.2.2 x
  have h2 : shortestTree G K s₀ = smpTree s₀ (parent G K s₀) := rfl
  rw [h2] at this
  rw [this]
theorem smp_nofail {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n)
    (hK : K ⊆ G.edges) (hc : Connected K) (e : Edge n) (he : e ∈ K) :
    ¬ fails G (localProfile G K s₀) e := by
  obtain ⟨hdist, -, -, htri, -⟩ := local_exact G K s₀ hK hc
  have heE := hK he
  have hord := G.ordered e heE
  have hpos := G.positive e heE
  have hedge : edge e.1 e.2 = e := by
    unfold edge; rw [if_pos hord.le]
  have hwalk : IsWalk K e.1 e.2 [e.1, e.2] := by
    refine ⟨rfl, rfl, ?_⟩
    rw [List.isChain_cons_cons]
    refine ⟨?_, List.IsChain.singleton _⟩
    show edge e.1 e.2 ∈ K
    rw [hedge]; exact he
  have hcost : pathCost G [e.1, e.2] = G.weight e := by
    simp [pathCost, hedge]
  have hle : edistance G K e.1 e.2 ≤ ENNReal.ofReal (G.weight e) := by
    unfold edistance
    rw [← hcost]
    exact iInf₂_le _ hwalk
  have hdle : distance G K e.1 e.2 ≤ G.weight e := by
    unfold distance
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hpos.le] at this
  have hsym : distance G K e.2 e.1 = distance G K e.1 e.2 := by
    unfold distance; rw [(hdist e.2 e.1).2.1]
  have h1 := htri e.1 e.2
  have h2 := htri e.2 e.1
  rw [hsym] at h2
  unfold fails
  push Not
  rw [abs_sub_le_iff]
  constructor <;> linarith
theorem smp_compl {α : Type*} (p : PMF α) (E : Set α) (x : ℝ) (hx : 0 ≤ x)
    (h : probability p Eᶜ ≤ ENNReal.ofReal x) :
    ENNReal.ofReal (1 - x) ≤ probability p E := by
  have htot : probability p E + probability p Eᶜ = 1 := by
    unfold probability
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    rw [← p.tsum_coe]
    congr 1; funext y
    by_cases hy : y ∈ E <;> simp [Set.indicator, hy]
  have hne : probability p Eᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  rw [ENNReal.ofReal_sub _ hx, ENNReal.ofReal_one]
  calc 1 - ENNReal.ofReal x ≤ 1 - probability p Eᶜ := tsub_le_tsub_left h _
    _ = probability p E := by rw [← htot]; exact ENNReal.add_sub_cancel_right hne
theorem smp_walk_nonempty {n : ℕ} (K : Finset (Edge n)) (u v : Fin n) (p : List (Fin n))
    (hp : IsWalk K u v p) (huv : u ≠ v) : K.Nonempty := by
  obtain ⟨hh, hl, hc⟩ := hp
  match p, hh, hl, hc with
  | [], hh, _, _ => simp at hh
  | [x], hh, hl, _ =>
    simp at hh hl; exact absurd (hh.symm.trans hl) huv
  | x :: y :: t, _, _, hc =>
    rw [List.isChain_cons_cons] at hc
    exact ⟨_, hc.1⟩
theorem smp_theta_budget (n k : ℕ) (ε : ℝ) (hn : 0 < (n : ℝ)) (hk : 0 < (k : ℝ)) (hε : 0 < ε) :
    theta n k ε * budget n k ε = 2 * n * Real.log n := by
  unfold theta budget root
  have hr : (0 : ℝ) < (n : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hn _
  rw [Real.rpow_add hn, Real.rpow_one]
  field_simp
  ring
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution
    (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (a : State n) (ha : PreHistory G H s₀ k ε a) :
    ENNReal.ofReal (1 - ((n : ℝ)^n)⁻¹) ≤
      probability (sampleLaw G a) {F |
        violatingWeight G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε * a.Q ∧
        fraction G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε} := by
  obtain ⟨Fs, -, rfl, -⟩ := ha
  obtain ⟨hk2, hε0, hε1, hkl, h12⟩ := hparams
  have TS := traj_structure2 G H s₀ k ε Fs
  simp only at TS
  obtain ⟨-, -, -, -, -, hpin, hrate, -, -, -, hQ⟩ := TS
  set a := trajectory G H s₀ k ε Fs with ha_def
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hn48 : (48 : ℝ) ≤ n := by nlinarith
  have hn : (0 : ℝ) < n := by linarith
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hHE : H ⊆ G.edges := hH.1
  have hne : G.edges.Nonempty := by
    obtain ⟨p, hp⟩ := hG ⟨0, by omega⟩ ⟨1, by omega⟩
    exact smp_walk_nonempty _ _ _ p hp (by simp [Fin.ext_iff])
  obtain ⟨hQpos, hQsum⟩ := hQ hne
  have hbud : 0 < budget n k ε := by
    unfold budget
    have : 0 < (n : ℝ) ^ (1 + 1 / (k : ℝ)) := Real.rpow_pos_of_pos hn _
    positivity
  have hr := hrate hbud.le
  have hpinE := hpin hHE hH.2.1
  have hθ : 0 ≤ theta n k ε := by
    unfold theta root
    have : 0 < (n : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hn _
    positivity
  have hθs := smp_theta_budget n k ε hn (by linarith) hε0
  have hKE : ∀ F : Finset (Edge n), roundGraph G H a F ⊆ G.edges := by
    intro F e he
    unfold roundGraph at he
    rcases Finset.mem_union.1 he with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hHE h
      · exact hpinE h
    · exact (Finset.mem_inter.1 h).2
  have hKc : ∀ F : Finset (Edge n), Connected (roundGraph G H a F) := by
    intro F u v
    obtain ⟨p, h1, h2, h3⟩ := hH.2.1 u v
    refine ⟨p, h1, h2, h3.imp ?_⟩
    intro x y hxy
    show edge x y ∈ roundGraph G H a F
    unfold roundGraph
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hxy)
  let S : Finset (Fin n → Fin n) := Finset.univ.filter
    (fun π => 2 * theta n k ε * a.Q < violatingWeight G a (smpPsi G s₀ π))
  let A : (Fin n → Fin n) → Set (Finset (Edge n)) :=
    fun π => {F | ∀ e ∈ violators G (smpPsi G s₀ π), e ∉ F}
  have hsub : {F : Finset (Edge n) | violatingWeight G a (freshProfile G H s₀ a F) ≤
        2 * theta n k ε * a.Q ∧ fraction G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε}ᶜ
      ⊆ ⋃ π ∈ S, A π := by
    intro F hF
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hF
    have hprof : freshProfile G H s₀ a F = smpPsi G s₀ (parent G (roundGraph G H a F) s₀) :=
      smp_profile_eq G _ s₀ (hKE F) (hKc F)
    have hbad : 2 * theta n k ε * a.Q < violatingWeight G a (freshProfile G H s₀ a F) := by
      by_contra hc
      push Not at hc
      apply hF
      refine ⟨hc, ?_⟩
      unfold fraction
      rw [div_le_iff₀ hQpos]; exact hc
    rw [Set.mem_iUnion₂]
    refine ⟨parent G (roundGraph G H a F) s₀, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hprof]; exact hbad
    · intro e he heF
      rw [← hprof] at he
      unfold violators at he
      have he' := Finset.mem_filter.1 he
      have heK : e ∈ roundGraph G H a F := by
        unfold roundGraph
        exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨heF, he'.1⟩)
      exact smp_nofail G _ s₀ (hKE F) (hKc F) e heK he'.2
  set c : ℝ := Real.exp (-(2 * n * Real.log n)) with hc_def
  have hterm : ∀ π ∈ S, probability (sampleLaw G a) (A π) ≤ ENNReal.ofReal c := by
    intro π hπ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hB : violators G (smpPsi G s₀ π) ⊆ G.edges.toList.toFinset := by
      rw [Finset.toList_toFinset]
      intro e he; unfold violators at he; exact (Finset.mem_filter.1 he).1
    have key := sample_avoid (inclusion G a) (fun e => by
        change max 0 (min 1 (a.rate * edgeWeight G a e / a.Q)) ≤ (1 : ℝ)
        exact max_le (by norm_num) (min_le_left _ _)) G.edges.toList (Finset.nodup_toList _)
      (violators G (smpPsi G s₀ π)) hB (fun e => a.rate * edgeWeight G a e / a.Q)
      (by intro e _; simp only [inclusion]; exact le_max_right _ _)
    refine le_trans key (ENNReal.ofReal_le_ofReal ?_)
    rw [hc_def]
    apply Real.exp_le_exp.2
    apply neg_le_neg
    have hsum : ∑ e ∈ violators G (smpPsi G s₀ π), a.rate * edgeWeight G a e / a.Q =
        a.rate / a.Q * violatingWeight G a (smpPsi G s₀ π) := by
      unfold violatingWeight
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by ring)
    rw [hsum]
    have hrq : 0 < a.rate / a.Q := div_pos (by linarith) hQpos
    calc 2 * n * Real.log n = theta n k ε * budget n k ε := hθs.symm
      _ ≤ 2 * theta n k ε * a.rate := by nlinarith
      _ = a.rate / a.Q * (2 * theta n k ε * a.Q) := by field_simp
      _ ≤ a.rate / a.Q * violatingWeight G a (smpPsi G s₀ π) :=
          mul_le_mul_of_nonneg_left hπ.le hrq.le
  have hc_eq : c = ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n)⁻¹ := by
    rw [hc_def]
    have h1 : Real.exp ((n : ℝ) * Real.log n) = (n : ℝ) ^ n := by
      rw [Real.exp_nat_mul, Real.exp_log hn]
    rw [show -(2 * (n : ℝ) * Real.log n) = -((n : ℝ) * Real.log n) + -((n : ℝ) * Real.log n) by ring,
      Real.exp_add, Real.exp_neg, h1]
  have hcard : (S.card : ℝ) ≤ (n : ℝ) ^ n := by
    have : S.card ≤ n ^ n := by
      have := Finset.card_le_univ S
      simpa [Fintype.card_fun, Fintype.card_fin] using this
    exact_mod_cast this
  apply smp_compl _ _ _ (by positivity)
  calc probability (sampleLaw G a) _ ≤ probability (sampleLaw G a) (⋃ π ∈ S, A π) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ π ∈ S, probability (sampleLaw G a) (A π) := MeasureTheory.measure_biUnion_finset_le S A
    _ ≤ ∑ π ∈ S, ENNReal.ofReal c := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (S.card * c) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((n : ℝ) ^ n)⁻¹) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hc_eq]
        have hpn : 0 < (n : ℝ) ^ n := by positivity
        calc (S.card : ℝ) * (((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n)⁻¹)
            ≤ (n : ℝ) ^ n * (((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n)⁻¹) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ((n : ℝ) ^ n)⁻¹ := by field_simp
