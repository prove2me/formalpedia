-- Prove2me | solution 1 for DetStreamClique.MaxClique.lemma_3_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:20:50.050409+00:00
-- url     : https://prove2.me/submissions/2534071b-ac49-4324-8cce-dd953f1014bb

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DetStreamClique_MaxClique_HardInstance
import Theorems.hex_7d.hex_9b.Thm_DetStreamClique_MaxClique_proposition_2_1
import Theorems.hex_1d.hex_32.Thm_DetStreamClique_MaxClique_Counting_output_card_le
import Theorems.hex_42.hex_08.Thm_BollobasChromatic_Main_gnpProb_compl

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.L318Aux

open DetStreamClique.MaxClique

lemma gnpWeight_half (n : ℕ) (G : Graph n) :
    BollobasChromatic.Main.gnpWeight n (1/2) G = (1/2 : ℝ) ^ (n.choose 2) := by
  unfold BollobasChromatic.Main.gnpWeight
  have h : G.edgeFinset.card ≤ n.choose 2 := by
    have := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    simpa using this
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_cancel' h]

lemma graphProbability_eq (n : ℕ) (P : Graph n → Prop) :
    graphProbability n P =
      ((Finset.univ.filter P).card : ℝ) * (1/2 : ℝ) ^ (n.choose 2) := by
  unfold graphProbability BollobasChromatic.Main.gnpProb
  simp_rw [gnpWeight_half]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

lemma card_univ_le (n : ℕ) :
    ((Finset.univ : Finset (Graph n)).card) ≤ 2 ^ (n.choose 2) := by
  have hinj : Set.InjOn (fun G : Graph n => G.edgeFinset) (Finset.univ : Finset (Graph n)) := by
    intro G _ H _ h
    exact SimpleGraph.edgeFinset_inj.1 h
  have hmaps : Set.MapsTo (fun G : Graph n => G.edgeFinset) (Finset.univ : Finset (Graph n))
      ((⊤ : Graph n).edgeFinset.powerset : Finset (Finset (Edge n))) := by
    intro G _
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    exact SimpleGraph.edgeFinset_mono le_top
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_powerset] at this
  have htop : (⊤ : Graph n).edgeFinset.card = n.choose 2 := by
    have := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    simpa using this
  rwa [htop] at this

lemma graphProbability_mono (n : ℕ) (P Q : Graph n → Prop) (h : ∀ G, P G → Q G) :
    graphProbability n P ≤ graphProbability n Q := by
  rw [graphProbability_eq, graphProbability_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun G _ hG => h G hG))

lemma graphProbability_and (n : ℕ) (P Q : Graph n → Prop) :
    graphProbability n P + graphProbability n Q - 1 ≤
      graphProbability n (fun G => P G ∧ Q G) := by
  rw [graphProbability_eq, graphProbability_eq, graphProbability_eq]
  have hu := card_univ_le n
  have hsub : ((Finset.univ.filter P ∩ Finset.univ.filter Q).card : ℝ) ≤
      ((@Finset.filter _ (fun G => P G ∧ Q G) (fun G => Classical.propDecidable _) Finset.univ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun G hG => by
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and] at hG ⊢; exact hG)
  have h1 := Finset.card_union_add_card_inter (Finset.univ.filter P) (Finset.univ.filter Q)
  have h2 : (Finset.univ.filter P ∪ Finset.univ.filter Q).card ≤ 2 ^ (n.choose 2) :=
    le_trans (Finset.card_le_univ _) hu
  have h3 : ((Finset.univ.filter P).card : ℝ) + (Finset.univ.filter Q).card ≤
      2 ^ (n.choose 2) + ((Finset.univ.filter P ∩ Finset.univ.filter Q).card : ℝ) := by
    have : (Finset.univ.filter P).card + (Finset.univ.filter Q).card ≤
        2 ^ (n.choose 2) + (Finset.univ.filter P ∩ Finset.univ.filter Q).card := by omega
    exact_mod_cast this
  have hw : (2 : ℝ) ^ (n.choose 2) * (1/2 : ℝ) ^ (n.choose 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) ≤ (1/2 : ℝ) ^ (n.choose 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 hpos, mul_le_mul_of_nonneg_right hsub hpos]

lemma graphProbability_compl (n : ℕ) (P : Graph n → Prop) :
    graphProbability n (fun G => P Gᶜ) = graphProbability n P := by
  unfold graphProbability
  rw [BollobasChromatic.Main.gnpProb_compl]
  norm_num

end DetStreamClique.MaxClique.L318Aux

open DetStreamClique.MaxClique DetStreamClique.MaxClique.L318Aux in
theorem solution {n ℓ k : ℕ} (hn : 1 ≤ n)
    (B : BlockSystem n ℓ k) (hk : 9 ≤ k) {M : Type} [Fintype M]
    (π : OneWayProtocol (Graph n) (Graph n) M (Finset (Fin n)))
    (hvalid : ProtocolCliqueValid π) (i : Fin ℓ) :
    1 - 2 / (n : ℝ) ≤ graphProbability n (fun G =>
      ∀ A : Tuple B, ∀ a' ∈ projectedFiber B π G (π.send (aliceGraph G A)) i,
        ((π.receive (π.send (aliceGraph G A))
          (bobGraph B π G (π.send (aliceGraph G A)) i a')).card : ℝ) ≤
            6 * Real.logb 2 (n : ℝ)) := by
  set L := Real.logb 2 (n : ℝ)
  have h1 := proposition_2_1 n hn
  have h2 : 1 - 1 / (n : ℝ) ≤ graphProbability n (fun G => ((Gᶜ).cliqueNum : ℝ) ≤ 3 * L) := by
    rw [graphProbability_compl n (fun G => (G.cliqueNum : ℝ) ≤ 3 * L)]; exact h1
  have h3 := graphProbability_and n (fun G => (G.cliqueNum : ℝ) ≤ 3 * L)
    (fun G => ((Gᶜ).cliqueNum : ℝ) ≤ 3 * L)
  have h4 := graphProbability_mono n
    (fun G => (G.cliqueNum : ℝ) ≤ 3 * L ∧ ((Gᶜ).cliqueNum : ℝ) ≤ 3 * L)
    (fun G => ∀ A : Tuple B, ∀ a' ∈ projectedFiber B π G (π.send (aliceGraph G A)) i,
        ((π.receive (π.send (aliceGraph G A))
          (bobGraph B π G (π.send (aliceGraph G A)) i a')).card : ℝ) ≤ 6 * L)
    (by
      rintro G ⟨hG, hGc⟩ A a' ha'
      have hc1 : ∀ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) → (U.card : ℝ) ≤ 3 * L := by
        intro U hU
        have : U.card ≤ G.cliqueNum := SimpleGraph.IsClique.card_le_cliqueNum (tc := hU)
        exact le_trans (by exact_mod_cast this) hG
      have hc2 : ∀ U : Finset (Fin n), Gᶜ.IsClique (U : Set (Fin n)) → (U.card : ℝ) ≤ 3 * L := by
        intro U hU
        have : U.card ≤ Gᶜ.cliqueNum := SimpleGraph.IsClique.card_le_cliqueNum (tc := hU)
        exact le_trans (by exact_mod_cast this) hGc
      have := Counting.output_card_le B π hvalid G (3 * L) hc1 hc2 A i a' ha'
      linarith)
  have : 1 - 2 / (n : ℝ) = (1 - 1 / (n : ℝ)) + (1 - 1 / (n : ℝ)) - 1 := by ring
  rw [this]
  linarith
