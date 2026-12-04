-- Prove2me | solution 1 for KallMayerSLP.Bonferroni.eq_3_18_spanning_tree_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:55:19.504436+00:00
-- url     : https://prove2.me/submissions/81a59afa-835e-4a92-a8e8-2ed5086efa3d

import Mathlib
import Definitions.hex_47.hex_74.Def_KallMayerSLP_Bonferroni_binomialMoment
import Definitions.hex_4a.hex_91.Def_KallMayerSLP_Bonferroni_exceedanceEvent
import Definitions.hex_34.hex_9c.Def_KallMayerSLP_Bonferroni_jointCDF
import Definitions.hex_06.hex_23.Def_KallMayerSLP_Bonferroni_treeWeight

open MeasureTheory KallMayerSLP.Bonferroni

open Classical in
/-- A tree has at most `|K| - 1` edges inside a nonempty vertex set `K`. -/
lemma kmst_edges_inside_le {r : ℕ} (T : SimpleGraph (Fin r)) (hT : T.IsTree)
    (K : Finset (Fin r)) (hK : K.Nonempty) :
    ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ T.Adj p.1 p.2)).filter
        (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card + 1 ≤ K.card := by
  have : Nonempty ↥(K : Set (Fin r)) := ⟨⟨hK.choose, hK.choose_spec⟩⟩
  set H : SimpleGraph ↥(K : Set (Fin r)) := T.induce (K : Set (Fin r))
  obtain ⟨F, hHF, -, hF⟩ :=
    (SimpleGraph.connected_top (V := ↥(K : Set (Fin r)))).exists_isTree_le_of_le_of_isAcyclic
      (le_top : H ≤ ⊤) (hT.isAcyclic.induce _)
  have hcard := hF.card_edgeFinset
  have hKc : Fintype.card ↥(K : Set (Fin r)) = K.card := by simp
  rw [hKc] at hcard
  have hle : H.edgeFinset.card ≤ F.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hHF)
  have hinj : ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ T.Adj p.1 p.2)).filter
        (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card ≤ H.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => if h : p.1 ∈ K ∧ p.2 ∈ K then s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else
        s(⟨hK.choose, hK.choose_spec⟩, ⟨hK.choose, hK.choose_spec⟩)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [hp.2, and_self, dite_true, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, H, SimpleGraph.comap_adj, SimpleGraph.induce,
        Function.Embedding.subtype_apply]
      exact hp.1.2
    · intro p hp q hq h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      simp only [hp.2, hq.2, and_self, dite_true, Sym2.eq_iff, Subtype.mk.injEq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have a := hp.1.1
        rw [h1, h2] at a
        exact lt_asymm a hq.1.1
  omega

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (ξ : Ω → Fin r → ℝ) (hξ : Measurable ξ) (x : Fin r → ℝ) (T : SimpleGraph (Fin r)) (hT : T.IsTree) :
    1 - binomialMoment μ (exceedanceEvent ξ x) 1 + treeWeight μ (exceedanceEvent ξ x) T ≤
      jointCDF μ ξ x := by
  classical
  set B := exceedanceEvent ξ x
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp hξ)
  set E := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2 ∧ T.Adj p.1 p.2)
  have hS1 : binomialMoment μ B 1 = ∑ i, μ.real (B i) := by
    unfold binomialMoment
    rw [Finset.powersetCard_one, Finset.sum_map]
    simp
  have hw : treeWeight μ B T = ∑ p ∈ E, μ.real (B p.1 ∩ B p.2) := by
    unfold treeWeight; rfl
  have hF : jointCDF μ ξ x = 1 - μ.real (⋃ i, B i) := by
    have hc : {ω | ∀ i, ξ ω i ≤ x i} = (⋃ i, B i)ᶜ := by
      ext ω; simp [B, exceedanceEvent]
    unfold jointCDF
    rw [hc, probReal_compl_eq_one_sub (MeasurableSet.iUnion hB)]
  rw [hS1, hw, hF]
  suffices h : μ.real (⋃ i, B i) ≤ ∑ i, μ.real (B i) - ∑ p ∈ E, μ.real (B p.1 ∩ B p.2) by
    linarith
  have hU : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion hB
  have hint : ∀ s : Set Ω, MeasurableSet s → Integrable (s.indicator (1 : Ω → ℝ)) μ :=
    fun s hs => (integrable_const (1 : ℝ)).indicator hs
  rw [← integral_indicator_one hU]
  have e1 : ∑ i, μ.real (B i) = ∫ ω, ∑ i, (B i).indicator (1 : Ω → ℝ) ω ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hint _ (hB i))]
    simp [integral_indicator_one (hB _)]
  have e2 : ∑ p ∈ E, μ.real (B p.1 ∩ B p.2) =
      ∫ ω, ∑ p ∈ E, (B p.1 ∩ B p.2).indicator (1 : Ω → ℝ) ω ∂μ := by
    rw [integral_finsetSum _ (fun p _ => hint _ ((hB _).inter (hB _)))]
    simp [integral_indicator_one ((hB _).inter (hB _))]
  rw [e1, e2, ← integral_sub (integrable_finsetSum _ (fun i _ => hint _ (hB i)))
    (integrable_finsetSum _ (fun p _ => hint _ ((hB _).inter (hB _))))]
  refine integral_mono (hint _ hU) ((integrable_finsetSum _ (fun i _ => hint _ (hB i))).sub
    (integrable_finsetSum _ (fun p _ => hint _ ((hB _).inter (hB _))))) fun ω => ?_
  set K := Finset.univ.filter (fun i => ω ∈ B i)
  have hs1 : ∑ i, (B i).indicator (1 : Ω → ℝ) ω = (K.card : ℝ) := by
    simp [Set.indicator_apply, K, Finset.sum_boole]
  have hs2 : ∑ p ∈ E, (B p.1 ∩ B p.2).indicator (1 : Ω → ℝ) ω =
      ((E.filter (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by
    simp [Set.indicator_apply, K, Finset.sum_boole]
  simp only [hs1, hs2]
  by_cases hω : ω ∈ ⋃ i, B i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    have hK : K.Nonempty := ⟨i, by simp [K, hi]⟩
    have := kmst_edges_inside_le T hT K hK
    rw [Set.indicator_of_mem hω]
    simp only [Pi.one_apply]
    have : ((E.filter (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) + 1 ≤ K.card := by
      exact_mod_cast this
    linarith
  · have hK : K = ∅ := by
      ext i; simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Set.mem_iUnion, not_exists] at hω
      simp [hω i]
    rw [Set.indicator_of_notMem hω, hK]
    simp
