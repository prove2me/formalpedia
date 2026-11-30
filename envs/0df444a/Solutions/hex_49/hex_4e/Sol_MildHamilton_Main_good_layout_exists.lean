-- Prove2me | solution 1 for MildHamilton.Main.good_layout_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:47:51.291968+00:00
-- url     : https://prove2.me/submissions/fe55e245-bc7f-4e23-8703-8da901821712

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda
import Theorems.hex_2e.hex_08.Thm_MildHamilton_Main_lemma_2_2_norm
import Theorems.hex_01.hex_92.Thm_MildHamilton_Main_hypergeom_tails
import Theorems.hex_b4.hex_13.Thm_MildHamilton_Main_perm_block_transfer
import Theorems.hex_f1.hex_d7.Thm_MildHamilton_Main_bip_cutdense_of_norm
section GLpart1
open MildHamilton.Main
namespace MHx_GL
section Prob
variable {β : Type*}
lemma ul_mono {Ω : Finset β} {P Q : β → Prop} {x : ℝ} (h : ∀ ω ∈ Ω, P ω → Q ω)
    (hQ : UniformProbLE Ω Q x) : UniformProbLE Ω P x := by
  classical
  unfold UniformProbLE at *
  refine le_trans ?_ hQ
  have : Ω.filter P ⊆ Ω.filter Q := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    exact ⟨hω.1, h ω hω.1 hω.2⟩
  exact_mod_cast Finset.card_le_card (by convert this)
lemma ul_mono_x {Ω : Finset β} {P : β → Prop} {x y : ℝ} (hxy : x ≤ y)
    (hP : UniformProbLE Ω P x) : UniformProbLE Ω P y := by
  unfold UniformProbLE at *
  exact le_trans hP (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _))
lemma ul_or {Ω : Finset β} {P Q : β → Prop} {x y : ℝ}
    (hP : UniformProbLE Ω P x) (hQ : UniformProbLE Ω Q y) :
    UniformProbLE Ω (fun ω => P ω ∨ Q ω) (x + y) := by
  classical
  unfold UniformProbLE at *
  have h1 : Ω.filter (fun ω => P ω ∨ Q ω) = Ω.filter P ∪ Ω.filter Q := Finset.filter_or _ _ _
  have h2 := Finset.card_union_le (Ω.filter P) (Ω.filter Q)
  have h3 : ((Ω.filter (fun ω => P ω ∨ Q ω)).card : ℝ) ≤ (Ω.filter P).card + (Ω.filter Q).card := by
    rw [h1]; exact_mod_cast h2
  calc _ ≤ ((Ω.filter P).card : ℝ) + (Ω.filter Q).card := by convert h3
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (by convert hP) (by convert hQ)
lemma ul_exists {ι : Type*} {Ω : Finset β} (I : Finset ι) (P : ι → β → Prop) (x : ι → ℝ)
    (h : ∀ i ∈ I, UniformProbLE Ω (P i) (x i)) :
    UniformProbLE Ω (fun ω => ∃ i ∈ I, P i ω) (∑ i ∈ I, x i) := by
  classical
  unfold UniformProbLE at *
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card
    (t := I.biUnion (fun i => Ω.filter (P i))) ?_).trans Finset.card_biUnion_le)) ?_
  · intro ω hω
    simp only [Finset.mem_filter] at hω
    obtain ⟨i, hi, hp⟩ := hω.2
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hω.1, hp⟩⟩
  · push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by convert h i hi
lemma ul_compl {Ω : Finset β} {P : β → Prop} {x : ℝ} (h : UniformProbGE Ω P (1 - x)) :
    UniformProbLE Ω (fun ω => ¬ P ω) x := by
  classical
  unfold UniformProbLE UniformProbGE at *
  have hc := Finset.card_filter_add_card_filter_not (s := Ω) P
  have : ((Ω.filter (fun ω => ¬ P ω)).card : ℝ) = Ω.card - (Ω.filter P).card := by
    rw [← hc]; push_cast; ring
  have e2 : ((Ω.filter P).card : ℝ) =
      ((@Finset.filter _ P (fun _ => Classical.propDecidable _) Ω).card : ℝ) := by
    congr 2
  have e3 : ((@Finset.filter _ (fun ω => ¬ P ω) (fun _ => Classical.propDecidable _) Ω).card : ℝ) =
      ((Ω.filter (fun ω => ¬ P ω)).card : ℝ) := by
    congr 2; ext; simp
  rw [e3, this, e2]
  linarith
lemma exists_of_ul {Ω : Finset β} {P : β → Prop} {x : ℝ} (h : UniformProbLE Ω P x) (hx : x < 1)
    (hne : Ω.Nonempty) : ∃ ω ∈ Ω, ¬ P ω := by
  classical
  by_contra hcon
  push Not at hcon
  unfold UniformProbLE at h
  have : Ω.filter P = Ω := Finset.filter_true_of_mem hcon
  have hpos : (0 : ℝ) < Ω.card := by exact_mod_cast hne.card_pos
  rw [this] at h
  nlinarith
end Prob
section Blocks
variable {V : Type*} [Fintype V] [DecidableEq V]
lemma exists_disjoint_family (k : ℕ → ℕ) (N : ℕ) (h : ∑ i ∈ Finset.range N, k i ≤ Fintype.card V) :
    ∃ B : ℕ → Finset V, (∀ i < N, (B i).card = k i) ∧
      (∀ i j, i < N → j < N → i ≠ j → Disjoint (B i) (B j)) ∧
      ((Finset.range N).biUnion B).card = ∑ i ∈ Finset.range N, k i := by
  induction N with
  | zero => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | succ N ih =>
    rw [Finset.sum_range_succ] at h
    obtain ⟨B, hc, hd, hu⟩ := ih (by omega)
    set U := (Finset.range N).biUnion B
    have hrem : k N ≤ (Finset.univ \ U).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hu]; omega
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hrem
    have htU : Disjoint t U := by
      rw [Finset.disjoint_left]; intro a ha haU
      have := ht ha; rw [Finset.mem_sdiff] at this; exact this.2 haU
    have hdis : ∀ i < N, Disjoint (B i) t := by
      intro i hi
      exact (htU.mono_right (Finset.subset_biUnion_of_mem B (Finset.mem_range.mpr hi))).symm
    refine ⟨Function.update B N t, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hiN : i = N
      · subst hiN; rw [Function.update_self]; exact htc
      · rw [Function.update_of_ne hiN]; exact hc i (by omega)
    · intro i j hi hj hij
      by_cases hiN : i = N
      · subst hiN
        have hj' : j < i := by omega
        rw [Function.update_self, Function.update_of_ne (by omega)]; exact (hdis j hj').symm
      · by_cases hjN : j = N
        · subst hjN
          rw [Function.update_of_ne hiN, Function.update_self]; exact hdis i (by omega)
        · rw [Function.update_of_ne hiN, Function.update_of_ne hjN]
          exact hd i j (by omega) (by omega) hij
    · rw [Finset.range_add_one, Finset.biUnion_insert, Function.update_self]
      have : (Finset.range N).biUnion (Function.update B N t) = U := by
        apply Finset.biUnion_congr rfl; intro i hi
        rw [Function.update_of_ne (by rw [Finset.mem_range] at hi; omega)]
      rw [this, Finset.card_union_of_disjoint htU, htc, hu, Finset.sum_insert (by simp)]
end Blocks
end MHx_GL
end GLpart1
section GLpart2
open MildHamilton.Main
namespace MHx_GL
section Events
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def mu (V : Type*) [Fintype V] (d : ℕ) (k : ℕ) : ℝ := (k : ℝ) / Fintype.card V * d
lemma mu_nonneg (d k : ℕ) : 0 ≤ mu V d k := by unfold mu; positivity
lemma nbr_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (U : Finset V) :
    (nbrCount G v U : ℝ) = ((U ∩ G.neighborFinset v).card : ℝ) := by
  unfold nbrCount
  congr 2
  ext x
  simp [SimpleGraph.mem_neighborFinset]
lemma exp_le_inv (n : ℝ) (hn : 0 < n) (X : ℝ) (hX : 4 * Real.log n ≤ X) :
    Real.exp (-X) ≤ 1 / n ^ 4 := by
  have h4 : 4 * Real.log n = Real.log (n ^ 4) := by rw [Real.log_pow]; push_cast; ring
  calc Real.exp (-X) ≤ Real.exp (-(4 * Real.log n)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / n ^ 4 := by
      rw [Real.exp_neg, h4, Real.exp_log (by positivity), one_div]
lemma rpow_neg_four (n : ℝ) (hn : 0 < n) : n ^ (-(4 : ℝ)) = 1 / n ^ 4 := by
  rw [Real.rpow_neg hn.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
lemma tails_perm (hreg : G.IsRegularOfDegree d) (I : Finset V) (v : V) :
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      UniformProbLE (Finset.univ : Finset (Equiv.Perm V))
        (fun σ => (1 + ε) * mu V d I.card ≤ (nbrCount G v (I.map σ.toEmbedding) : ℝ))
        (Real.exp (-(ε ^ 2 * mu V d I.card / 3)))) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      UniformProbLE (Finset.univ : Finset (Equiv.Perm V))
        (fun σ => (nbrCount G v (I.map σ.toEmbedding) : ℝ) ≤ (1 - ε) * mu V d I.card)
        (Real.exp (-(ε ^ 2 * mu V d I.card / 2)))) ∧
    (∀ x : ℝ, 7 * mu V d I.card ≤ x →
      UniformProbLE (Finset.univ : Finset (Equiv.Perm V))
        (fun σ => x ≤ (nbrCount G v (I.map σ.toEmbedding) : ℝ)) (Real.exp (-x))) := by
  obtain ⟨hup, hlo, hld⟩ := hypergeom_tails (G.neighborFinset v) I.card (Finset.card_le_univ I)
  have hN : ((G.neighborFinset v).card : ℝ) = d := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  have hmu : ((G.neighborFinset v).card : ℝ) * I.card / Fintype.card V = mu V d I.card := by
    rw [hN]; unfold mu; ring
  have tr := (perm_block_transfer (α := V)).1
  refine ⟨fun ε h0 h1 => ?_, fun ε h0 h1 => ?_, fun x hx => ?_⟩
  · have := tr I _ _ (hup ε h0 h1)
    rw [hmu] at this
    simp only [nbr_eq]; exact this
  · have := tr I _ _ (hlo ε h0 h1)
    rw [hmu] at this
    simp only [nbr_eq]; exact this
  · have := tr I _ _ (hld x (by rw [hmu]; exact hx))
    simp only [nbr_eq]; exact this
lemma deg_two_sided (hreg : G.IsRegularOfDegree d) (I : Finset V) (v : V) (ε : ℝ)
    (h0 : 0 ≤ ε) (h1 : ε < 1) :
    UniformProbLE (Finset.univ : Finset (Equiv.Perm V))
      (fun σ => ¬ |(nbrCount G v (I.map σ.toEmbedding) : ℝ) - mu V d I.card| ≤ ε * mu V d I.card)
      (2 * Real.exp (-(ε ^ 2 * mu V d I.card / 3))) := by
  obtain ⟨hup, hlo, -⟩ := tails_perm G d hreg I v
  have hor := ul_or (hup ε h0 h1.le) (hlo ε h0 h1)
  have hm := mu_nonneg (V := V) d I.card
  refine ul_mono_x ?_ (ul_mono ?_ hor)
  · have : Real.exp (-(ε ^ 2 * mu V d I.card / 2)) ≤ Real.exp (-(ε ^ 2 * mu V d I.card / 3)) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ ε ^ 2 * mu V d I.card := by positivity
      linarith
    linarith
  · intro σ _ hσ
    rw [abs_le] at hσ
    push Not at hσ
    by_cases hc : -(ε * mu V d I.card) ≤ (nbrCount G v (I.map σ.toEmbedding) : ℝ) - mu V d I.card
    · left; have := hσ hc; linarith
    · right; push Not at hc; linarith
lemma spec_bound (n : ℕ) (lam δ : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hlam : lam ≤ (1 - δ) * d) (I J : Finset V) (hIJ : Disjoint I J)
    (hc : I.card = J.card) (hm : 2 ≤ I.card) (hp : (I.card : ℝ) / n ≤ δ / 100)
    (hD : 10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (I.card : ℝ) / n * d) (hn : 0 < n) :
    UniformProbLE (Finset.univ : Finset (Equiv.Perm V))
      (fun σ => ¬ opNorm (centeredBiadj G ((d : ℝ) / n) (I.map σ.toEmbedding) (J.map σ.toEmbedding))
        ≤ (1 - δ / 2) * ((I.card : ℝ) / n * d))
      (1 / (n : ℝ) ^ 4) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hz : 0 ≤ δ ^ (-2 : ℤ) := by positivity
  have hL := lemma_2_2_norm G n d I.card lam δ 4 (by norm_num) hG hδ hδ1 hlam hm hp
    (le_trans (by nlinarith [mul_nonneg hz hlog]) hD)
  have hC := ul_compl (P := fun UW : Finset V × Finset V =>
    opNorm (centeredBiadj G ((d : ℝ) / n) UW.1 UW.2) ≤ (1 - δ / 2) * ((I.card : ℝ) / n * d))
    (x := (n : ℝ) ^ (-(4 : ℝ))) (by simpa using hL)
  have := (perm_block_transfer (α := V)).2 I J _ _ hIJ hc hC
  rw [rpow_neg_four _ (by exact_mod_cast hn)] at this
  exact this
lemma cut_mono {F : SimpleGraph V} {Q : Finset V} {p p' : ℝ} (h : CutDenseOn F Q p) (hp : p' ≤ p) :
    CutDenseOn F Q p' := by
  intro S hS
  refine le_trans ?_ (h S hS)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
lemma goodpair_of (δ : ℝ) (hδ : 0 < δ) (σ : Equiv.Perm V) (I J : Finset V) (hIJ : Disjoint I J)
    (hc : I.card = J.card)
    (hS : opNorm (centeredBiadj G ((d : ℝ) / Fintype.card V) (I.map σ.toEmbedding)
      (J.map σ.toEmbedding)) ≤ (1 - δ / 2) * mu V d I.card)
    (hI : ∀ v, |(nbrCount G v (I.map σ.toEmbedding) : ℝ) - mu V d I.card| ≤ δ / 100 * mu V d I.card)
    (hJ : ∀ v, |(nbrCount G v (J.map σ.toEmbedding) : ℝ) - mu V d J.card| ≤ δ / 100 * mu V d J.card) :
    GoodPair G (I.map σ.toEmbedding) (J.map σ.toEmbedding) (mu V d I.card) δ := by
  set D := mu V d I.card with hDdef
  have hD0 : 0 ≤ D := mu_nonneg d I.card
  rw [← hc] at hJ
  have hdis : Disjoint (I.map σ.toEmbedding) (J.map σ.toEmbedding) := (Finset.disjoint_map σ.toEmbedding).mpr hIJ
  refine ⟨hdis, by simp [hc], ?_, fun v => ⟨hI v, hJ v⟩⟩
  have hcut := bip_cutdense_of_norm G (I.map σ.toEmbedding) (J.map σ.toEmbedding) hdis
    ((d : ℝ) / Fintype.card V) ((1 - δ / 100) * D) ((1 - δ / 2) * D) (by positivity)
    (fun v _ => by have := (abs_le.mp (hJ v)).1; linarith)
    (fun v _ => by have := (abs_le.mp (hI v)).1; linarith) hS
  refine cut_mono hcut ?_
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.card_map, ← hc]
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · rw [h0]; simp
  · have hk : (0 : ℝ) < I.card := by exact_mod_cast hpos
    rw [div_le_div_iff₀ (by positivity) (by push_cast; positivity)]
    push_cast
    nlinarith [mul_nonneg (mul_nonneg hδ.le hD0) hk.le]
lemma Kδ (δ : ℝ) (hδ : 0 < δ) : δ ^ (-2 : ℤ) * δ ^ 2 = 1 := by
  rw [zpow_neg, zpow_two, sq, inv_mul_cancel₀ (by positivity)]
lemma expo_deg (δ L μ : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L) (hD : 10 ^ 10 * δ ^ (-2 : ℤ) * L ≤ μ) :
    4 * L ≤ (δ / 100) ^ 2 * μ / 3 := by
  have h1 := mul_le_mul_of_nonneg_left hD (sq_nonneg δ)
  have e : δ ^ 2 * (10 ^ 10 * δ ^ (-2 : ℤ) * L) = 10 ^ 10 * L := by
    rw [show δ ^ 2 * (10 ^ 10 * δ ^ (-2 : ℤ) * L) = 10 ^ 10 * L * (δ ^ (-2 : ℤ) * δ ^ 2) by ring,
      Kδ δ hδ, mul_one]
  rw [e] at h1
  have : (δ / 100) ^ 2 * μ / 3 = δ ^ 2 * μ / 30000 := by ring
  rw [this]; linarith
lemma expo_prefix (δ L μ : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L) (hD : 2 * (10 ^ 10 * δ ^ (-2 : ℤ) * L) ≤ μ) :
    4 * L ≤ (δ / 10000) ^ 2 * μ / 2 := by
  have h1 := mul_le_mul_of_nonneg_left hD (sq_nonneg δ)
  have e : δ ^ 2 * (2 * (10 ^ 10 * δ ^ (-2 : ℤ) * L)) = 2 * 10 ^ 10 * L := by
    rw [show δ ^ 2 * (2 * (10 ^ 10 * δ ^ (-2 : ℤ) * L)) = 2 * 10 ^ 10 * L * (δ ^ (-2 : ℤ) * δ ^ 2) by
      ring, Kδ δ hδ, mul_one]
  rw [e] at h1
  have : (δ / 10000) ^ 2 * μ / 2 = δ ^ 2 * μ / (2 * 10 ^ 8) := by ring
  rw [this]; linarith
lemma expo_small (δ L μ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hL : 0 ≤ L)
    (hD : 10 ^ 10 * δ ^ (-2 : ℤ) * L ≤ μ) : 4 * L ≤ δ * μ / 200 := by
  have hK := Kδ δ hδ
  have hK0 : 0 ≤ δ ^ (-2 : ℤ) := by positivity
  have hδK : 1 ≤ δ * δ ^ (-2 : ℤ) := by
    by_contra hc
    push Not at hc
    have : δ * δ ^ (-2 : ℤ) * δ < 1 * δ := mul_lt_mul_of_pos_right hc hδ
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hD hδ.le
  have h2 : 10 ^ 10 * L ≤ δ * (10 ^ 10 * δ ^ (-2 : ℤ) * L) := by
    have := mul_le_mul_of_nonneg_left hδK (by positivity : (0 : ℝ) ≤ 10 ^ 10 * L)
    nlinarith
  linarith
variable {G d} in
def PairOK (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (I J : Finset V)
    (σ : Equiv.Perm V) : Prop :=
  opNorm (centeredBiadj G ((d : ℝ) / Fintype.card V) (I.map σ.toEmbedding) (J.map σ.toEmbedding))
      ≤ (1 - δ / 2) * mu V d I.card ∧
    (∀ v, |(nbrCount G v (I.map σ.toEmbedding) : ℝ) - mu V d I.card| ≤ δ / 100 * mu V d I.card) ∧
    (∀ v, |(nbrCount G v (J.map σ.toEmbedding) : ℝ) - mu V d J.card| ≤ δ / 100 * mu V d J.card)
lemma pair_fail (lam δ : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G (Fintype.card V) d lam)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hlam : lam ≤ (1 - δ) * d) (I J : Finset V) (hIJ : Disjoint I J)
    (hc : I.card = J.card) (hm : 2 ≤ I.card) (hp : (I.card : ℝ) / Fintype.card V ≤ δ / 100)
    (hD : 10 ^ 10 * δ ^ (-2 : ℤ) * Real.log (Fintype.card V) ≤ (I.card : ℝ) / Fintype.card V * d)
    (hn : 0 < Fintype.card V) :
    UniformProbLE (Finset.univ : Finset (Equiv.Perm V)) (fun σ => ¬ PairOK G d δ I J σ)
      ((1 + 4 * Fintype.card V) * (1 / (Fintype.card V : ℝ) ^ 4)) := by
  have hS := spec_bound G d (Fintype.card V) lam δ hG hδ hδ1 hlam I J hIJ hc hm hp hD hn
  have hNpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg (by exact_mod_cast hn)
  have hdeg : ∀ I' : Finset V, I'.card = I.card → ∀ v,
      UniformProbLE (Finset.univ : Finset (Equiv.Perm V))
        (fun σ => ¬ |(nbrCount G v (I'.map σ.toEmbedding) : ℝ) - mu V d I'.card| ≤
          δ / 100 * mu V d I'.card) (2 * (1 / (Fintype.card V : ℝ) ^ 4)) := by
    intro I' hI' v
    refine ul_mono_x ?_ (deg_two_sided G d hG.1 I' v (δ / 100) (by positivity) (by linarith))
    have := exp_le_inv (Fintype.card V) hNpos _
      (expo_deg δ (Real.log (Fintype.card V)) (mu V d I'.card) hδ hlog (by rw [hI']; exact hD))
    linarith
  have hall := ul_or hS (ul_or (ul_exists Finset.univ _ _ (fun v _ => hdeg I rfl v))
    (ul_exists Finset.univ _ _ (fun v _ => hdeg J hc.symm v)))
  refine ul_mono_x ?_ (ul_mono ?_ hall)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  · intro σ _ hσ
    unfold PairOK at hσ
    by_cases h1 : opNorm (centeredBiadj G ((d : ℝ) / Fintype.card V) (I.map σ.toEmbedding)
        (J.map σ.toEmbedding)) ≤ (1 - δ / 2) * ((I.card : ℝ) / Fintype.card V * d)
    · right
      by_cases h2 : ∀ v, |(nbrCount G v (I.map σ.toEmbedding) : ℝ) - mu V d I.card| ≤
          δ / 100 * mu V d I.card
      · right
        have h3 : ¬ ∀ v, |(nbrCount G v (J.map σ.toEmbedding) : ℝ) - mu V d J.card| ≤
            δ / 100 * mu V d J.card := fun h3 => hσ ⟨h1, h2, h3⟩
        push Not at h3
        obtain ⟨v, hv⟩ := h3
        exact ⟨v, Finset.mem_univ _, not_le.mpr hv⟩
      · left
        push Not at h2
        obtain ⟨v, hv⟩ := h2
        exact ⟨v, Finset.mem_univ _, not_le.mpr hv⟩
    · left; exact h1
end Events
end MHx_GL
end GLpart2
section GLpart3
open MildHamilton.Main
namespace MHx_GL
section Layouts
variable {V : Type*} [Fintype V] [DecidableEq V]
def mapL (L : Layout V) (σ : Equiv.Perm V) : Layout V where
  RC := L.RC.map σ.toEmbedding
  RU := L.RU.map σ.toEmbedding
  RV := L.RV.map σ.toEmbedding
  Q1 := L.Q1.map σ.toEmbedding
  Q2 := L.Q2.map σ.toEmbedding
  A0 := L.A0.map σ.toEmbedding
  A1 := L.A1.map σ.toEmbedding
  B0 := L.B0.map σ.toEmbedding
  B1 := L.B1.map σ.toEmbedding
  C := fun i => (L.C i).map σ.toEmbedding
def refL (B : ℕ → Finset V) : Layout V where
  RC := B 0
  RU := B 1
  RV := B 2
  Q1 := B 3
  Q2 := B 4
  A0 := B 5
  A1 := B 6
  B0 := B 7
  B1 := B 8
  C := fun i => B (i + 8)
lemma mapL_block (L : Layout V) (σ : Equiv.Perm V) (k : ℕ) :
    (mapL L σ).block k = (L.block k).map σ.toEmbedding := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl
lemma refL_block (B : ℕ → Finset V) (k : ℕ) : (refL B).block k = B k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl
def sz (s mR mQ m h : ℕ) : ℕ → ℕ
  | 0 => s
  | 1 => mR
  | 2 => mR
  | 3 => mQ
  | 4 => mQ
  | 5 => m
  | 6 => h
  | 7 => m
  | 8 => h
  | _ + 9 => m
lemma sz_ge9 (s mR mQ m h k : ℕ) (hk : 9 ≤ k) : sz s mR mQ m h k = m := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
  rfl
lemma sum_sz (s mR mQ m h T : ℕ) :
    ∑ i ∈ Finset.range (T + 9), sz s mR mQ m h i = s + 2 * mR + 2 * mQ + 2 * m + 2 * h + T * m := by
  rw [add_comm T 9, Finset.sum_range_add]
  have : ∑ x ∈ Finset.range T, sz s mR mQ m h (9 + x) = T * m := by
    rw [Finset.sum_congr rfl (fun x _ => sz_ge9 s mR mQ m h (9 + x) (by omega))]
    simp
  rw [this]
  simp [Finset.sum_range_succ, sz]
  ring
lemma prefix_map (B : ℕ → Finset V) (σ : Equiv.Perm V) (t : ℕ) :
    (mapL (refL B) σ).A0 ∪ (mapL (refL B) σ).B0 ∪ (Finset.Icc 1 t).biUnion (mapL (refL B) σ).C =
      (B 5 ∪ B 7 ∪ (Finset.Icc 1 t).biUnion (fun i => B (i + 8))).map σ.toEmbedding := by
  simp only [mapL, refL, Finset.map_eq_image, Finset.image_union, Finset.biUnion_image]
lemma prefix_card (B : ℕ → Finset V) (s mR mQ m h T : ℕ)
    (hBc : ∀ i < T + 9, (B i).card = sz s mR mQ m h i)
    (hBd : ∀ i j, i < T + 9 → j < T + 9 → i ≠ j → Disjoint (B i) (B j)) (t : ℕ) (ht : t ≤ T) :
    (B 5 ∪ B 7 ∪ (Finset.Icc 1 t).biUnion (fun i => B (i + 8))).card = (t + 2) * m := by
  have hdC : ∀ i ∈ Finset.Icc 1 t, Disjoint (B 5 ∪ B 7) (B (i + 8)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact Finset.disjoint_union_left.mpr
      ⟨hBd 5 (i + 8) (by omega) (by omega) (by omega), hBd 7 (i + 8) (by omega) (by omega) (by omega)⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_biUnion_right _ _ _ |>.mpr hdC),
    Finset.card_union_of_disjoint (hBd 5 7 (by omega) (by omega) (by omega)),
    Finset.card_biUnion]
  · rw [hBc 5 (by omega), hBc 7 (by omega)]
    rw [Finset.sum_congr rfl (g := fun _ => m) (fun i hi => by
      rw [Finset.mem_Icc] at hi
      rw [hBc (i + 8) (by omega)]; exact sz_ge9 s mR mQ m h (i + 8) (by omega))]
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    show m + m + (t + 1 - 1) * m = (t + 2) * m
    rw [Nat.add_sub_cancel]; ring
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact hBd (i + 8) (j + 8) (by omega) (by omega) (by omega)
end Layouts
end MHx_GL
end GLpart3
open MildHamilton.Main MHx_GL
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d : ℕ) (lam δ : ℝ) (hG : ExplicitExpanders.Attach.IsNDLambda G n d lam)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hlam : lam ≤ (1 - δ) * d) (s mR mQ m h T : ℕ)
    (hsize : s + 2 * mR + 2 * mQ + 2 * m + 2 * h + T * m ≤ n) (hT : 1 ≤ T) (hn : 16 ≤ n)
    (hm : 2 ≤ m) (hmR : 2 ≤ mR) (hmQ : 2 ≤ mQ)
    (hfm : (m : ℝ) / n ≤ δ / 100) (hfR : (mR : ℝ) / n ≤ δ / 100) (hfQ : (mQ : ℝ) / n ≤ δ / 100)
    (hD : 10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (m : ℝ) / n * d)
    (hDU : 10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (mR : ℝ) / n * d)
    (hDQ : 10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (mQ : ℝ) / n * d)
    (hDC : 10 ^ 4 * Real.log n ≤ (s : ℝ) / n * d)
    (hh : (h : ℝ) ≤ δ * m / 2000) :
    ∃ L : Layout V, L.IsGood G d δ s mR mQ m h T := by
  classical
  have hreg := hG.1
  have hcard : Fintype.card V = n := hG.2.1
  subst hcard
  have hNpos : (0 : ℝ) < Fintype.card V := by
    have : (16 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hn0 : 0 < Fintype.card V := by omega
  have hlog : 0 ≤ Real.log (Fintype.card V) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
  have hδ1 : δ < 1 := by linarith
  obtain ⟨B, hBc, hBd, -⟩ := exists_disjoint_family (V := V) (sz s mR mQ m h) (T + 9)
    (by rw [sum_sz]; exact hsize)
  set η : ℝ := 1 / (Fintype.card V : ℝ) ^ 4 with hη
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set L0 := refL B with hL0
  have hη0 : 0 ≤ η := by positivity
  have hc : ∀ i, i < T + 9 → (B i).card = sz s mR mQ m h i := hBc
  have hcm : ∀ i, 9 ≤ i → i < T + 9 → (B i).card = m := fun i h9 hi => by
    rw [hc i hi, sz_ge9 _ _ _ _ _ _ h9]
  have pairB : ∀ i j k, i < T + 9 → j < T + 9 → i ≠ j → (B i).card = k → (B j).card = k → 2 ≤ k →
      (k : ℝ) / Fintype.card V ≤ δ / 100 →
      10 ^ 10 * δ ^ (-2 : ℤ) * Real.log (Fintype.card V) ≤ (k : ℝ) / Fintype.card V * d →
      UniformProbLE (Finset.univ : Finset (Equiv.Perm V)) (fun σ => ¬ PairOK G d δ (B i) (B j) σ)
        ((1 + 4 * N) * η) := by
    intro i j k hi hj hij hki hkj hk2 hkp hkD
    exact pair_fail G d lam δ hG hδ hδ1 hlam (B i) (B j) (hBd i j hi hj hij) (by rw [hki, hkj])
      (by rw [hki]; exact hk2) (by rw [hki]; exact hkp) (by rw [hki]; exact hkD) hn0
  have hp1 := pairB 1 2 mR (by omega) (by omega) (by omega) (hc 1 (by omega)) (hc 2 (by omega))
    hmR hfR hDU
  have hp2 := pairB 3 4 mQ (by omega) (by omega) (by omega) (hc 3 (by omega)) (hc 4 (by omega))
    hmQ hfQ hDQ
  have hp3 := pairB 7 9 m (by omega) (by omega) (by omega) (hc 7 (by omega)) (hcm 9 le_rfl (by omega))
    hm hfm hD
  have hp4 := ul_exists (Ω := (Finset.univ : Finset (Equiv.Perm V))) (Finset.Ico 1 T) (fun i (σ : Equiv.Perm V) => ¬ PairOK G d δ (B (i + 8)) (B (i + 9)) σ)
    (fun _ => (1 + 4 * N) * η) (fun i hi => by
      rw [Finset.mem_Ico] at hi
      exact pairB (i + 8) (i + 9) m (by omega) (by omega) (by omega) (hcm _ (by omega) (by omega))
        (hcm _ (by omega) (by omega)) hm hfm hD)
  have hp5 := ul_exists (Ω := (Finset.univ : Finset (Equiv.Perm V))) (Finset.Icc 1 T) (fun i (σ : Equiv.Perm V) => ¬ PairOK G d δ (B (i + 8)) (B 5) σ)
    (fun _ => (1 + 4 * N) * η) (fun i hi => by
      rw [Finset.mem_Icc] at hi
      exact pairB (i + 8) 5 m (by omega) (by omega) (by omega) (hcm _ (by omega) (by omega))
        (hc 5 (by omega)) hm hfm hD)
  have hp6 := ul_exists (Ω := (Finset.univ : Finset (Equiv.Perm V))) (Finset.univ : Finset V)
    (fun v (σ : Equiv.Perm V) => ¬ |(nbrCount G v ((B 0).map σ.toEmbedding) : ℝ) - mu V d (B 0).card| ≤
      1 / 4 * mu V d (B 0).card) (fun _ => 2 * η) (fun v _ => by
      refine ul_mono_x ?_ (deg_two_sided G d hreg (B 0) v (1 / 4) (by norm_num) (by norm_num))
      have hX : 4 * Real.log N ≤ (1 / 4) ^ 2 * mu V d (B 0).card / 3 := by
        have : mu V d (B 0).card = (s : ℝ) / Fintype.card V * d := by
          unfold mu; rw [hc 0 (by omega)]; rfl
        rw [this]; linarith
      have := exp_le_inv N hNpos _ hX
      linarith)
  have hsmall : ∀ i, i < T + 9 → (B i).card = h →
      UniformProbLE (Finset.univ : Finset (Equiv.Perm V))
        (fun σ => ∃ v ∈ (Finset.univ : Finset V),
          ¬ (nbrCount G v ((B i).map σ.toEmbedding) : ℝ) ≤ δ * ((m : ℝ) / Fintype.card V * d) / 200)
        (∑ _v ∈ (Finset.univ : Finset V), η) := by
    intro i hi hbi
    refine ul_exists (Ω := (Finset.univ : Finset (Equiv.Perm V))) _ _ _ (fun v _ => ?_)
    have h7 : 7 * mu V d (B i).card ≤ δ * ((m : ℝ) / Fintype.card V * d) / 200 := by
      unfold mu; rw [hbi]
      have hdn : 0 ≤ (d : ℝ) / Fintype.card V := by positivity
      have e1 : (h : ℝ) / Fintype.card V * d = h * ((d : ℝ) / Fintype.card V) := by ring
      have e2 : δ * ((m : ℝ) / Fintype.card V * d) / 200 = δ * m / 200 * ((d : ℝ) / Fintype.card V) := by
        ring
      rw [e1, e2]
      have : 7 * (h : ℝ) ≤ δ * m / 200 := by
        have : 0 ≤ δ * m := by positivity
        linarith
      nlinarith
    have hb := (tails_perm G d hreg (B i) v).2.2 _ h7
    refine ul_mono_x ?_ (ul_mono (fun σ _ hσ => le_of_lt (not_le.mp hσ)) hb)
    exact exp_le_inv N hNpos _ (expo_small δ _ _ hδ hδ2 hlog hD)
  have hp7 := hsmall 6 (by omega) (hc 6 (by omega))
  have hp8 := hsmall 8 (by omega) (hc 8 (by omega))
  have hp9 := ul_exists (Ω := (Finset.univ : Finset (Equiv.Perm V))) (Finset.range (T + 1))
    (fun t (σ : Equiv.Perm V) => ∃ v ∈ (Finset.univ : Finset V),
      ¬ (1 - δ / 10000) * ((t : ℝ) + 2) * ((m : ℝ) / Fintype.card V * d) ≤
        (nbrCount G v ((B 5 ∪ B 7 ∪ (Finset.Icc 1 t).biUnion (fun i => B (i + 8))).map
          σ.toEmbedding) : ℝ))
    (fun _ => ∑ _v ∈ (Finset.univ : Finset V), η) (fun t ht => by
      rw [Finset.mem_range] at ht
      refine ul_exists (Ω := (Finset.univ : Finset (Equiv.Perm V))) _ _ _ (fun v _ => ?_)
      set P := B 5 ∪ B 7 ∪ (Finset.Icc 1 t).biUnion (fun i => B (i + 8))
      have hPc : P.card = (t + 2) * m := prefix_card B s mR mQ m h T hc hBd t (by omega)
      have hmuP : mu V d P.card = ((t : ℝ) + 2) * ((m : ℝ) / Fintype.card V * d) := by
        unfold mu; rw [hPc]; push_cast; ring
      have hb := (tails_perm G d hreg P v).2.1 (δ / 10000) (by positivity) (by linarith)
      refine ul_mono_x ?_ (ul_mono (fun σ _ hσ => by
        rw [hmuP]; have := not_le.mp hσ; linarith) hb)
      apply exp_le_inv N hNpos
      apply expo_prefix δ _ _ hδ hlog
      rw [hmuP]
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have h0 : 0 ≤ (m : ℝ) / Fintype.card V * d := by positivity
      nlinarith)
  have hall := ul_or hp1 (ul_or hp2 (ul_or hp3 (ul_or hp4 (ul_or hp5 (ul_or hp6
    (ul_or hp7 (ul_or hp8 hp9)))))))
  have hT2 : 2 * T ≤ Fintype.card V := by
    have := Nat.mul_le_mul_left T hm
    omega
  have hx : (1 + 4 * N) * η + ((1 + 4 * N) * η + ((1 + 4 * N) * η +
      (∑ _i ∈ Finset.Ico 1 T, (1 + 4 * N) * η + (∑ _i ∈ Finset.Icc 1 T, (1 + 4 * N) * η +
      (∑ _v ∈ (Finset.univ : Finset V), 2 * η + (∑ _v ∈ (Finset.univ : Finset V), η +
      (∑ _v ∈ (Finset.univ : Finset V), η +
      ∑ _t ∈ Finset.range (T + 1), ∑ _v ∈ (Finset.univ : Finset V), η))))))) < 1 := by
    have hs1 : ∀ c : ℝ, ∑ _i ∈ Finset.Ico 1 T, c = ((T : ℝ) - 1) * c := fun c => by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hT, Nat.cast_one]
    have hs2 : ∀ c : ℝ, ∑ _i ∈ Finset.Icc 1 T, c = (T : ℝ) * c := fun c => by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    have hs3 : ∀ c : ℝ, ∑ _v ∈ (Finset.univ : Finset V), c = N * c := fun c => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs4 : ∀ c : ℝ, ∑ _t ∈ Finset.range (T + 1), c = ((T : ℝ) + 1) * c := fun c => by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    simp only [hs1, hs2, hs3, hs4]
    have hT2' : 2 * (T : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hT2
    have hN16 : (16 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hηpos : 0 < η := by rw [hη]; positivity
    have key : (2 * (T : ℝ) + 2) * (1 + 4 * N) + 4 * N + ((T : ℝ) + 1) * N < N ^ 4 := by
      have h1 : (2 * (T : ℝ) + 2) * (1 + 4 * N) ≤ (N + 2) * (1 + 4 * N) := by nlinarith
      have h2 : ((T : ℝ) + 1) * N ≤ (N / 2 + 1) * N := by nlinarith
      have h3 : (N + 2) * (1 + 4 * N) + 4 * N + (N / 2 + 1) * N < N ^ 4 := by
        have : 16 * N ^ 2 ≤ N ^ 3 := by nlinarith
        have : 16 * N ^ 3 ≤ N ^ 4 := by nlinarith
        nlinarith
      linarith
    calc _ = ((2 * (T : ℝ) + 2) * (1 + 4 * N) + 4 * N + ((T : ℝ) + 1) * N) * η := by ring
      _ < N ^ 4 * η := mul_lt_mul_of_pos_right key hηpos
      _ = 1 := by rw [hη]; field_simp
  obtain ⟨σ, -, hσ⟩ := exists_of_ul hall hx Finset.univ_nonempty
  simp only [not_or, not_exists, not_and, not_not, Finset.mem_univ, true_implies,
    Finset.mem_range] at hσ
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hσ
  have hgp : ∀ i j, i < T + 9 → j < T + 9 → i ≠ j → (B i).card = (B j).card →
      PairOK G d δ (B i) (B j) σ →
      GoodPair G ((B i).map σ.toEmbedding) ((B j).map σ.toEmbedding) (mu V d (B i).card) δ :=
    fun i j hi hj hij hcij hok =>
      goodpair_of G d δ hδ σ (B i) (B j) (hBd i j hi hj hij) hcij hok.1 hok.2.1 hok.2.2
  have hmuB : ∀ i k, (B i).card = k → mu V d (B i).card = (k : ℝ) / Fintype.card V * d := by
    intro i k hk; unfold mu; rw [hk]
  refine ⟨mapL (refL B) σ, ?_⟩
  exact {
    card_RC := by
      show ((B 0).map σ.toEmbedding).card = s; rw [Finset.card_map, hc 0 (by omega)]; rfl
    card_RU := by
      show ((B 1).map σ.toEmbedding).card = mR; rw [Finset.card_map, hc 1 (by omega)]; rfl
    card_RV := by
      show ((B 2).map σ.toEmbedding).card = mR; rw [Finset.card_map, hc 2 (by omega)]; rfl
    card_Q1 := by
      show ((B 3).map σ.toEmbedding).card = mQ; rw [Finset.card_map, hc 3 (by omega)]; rfl
    card_Q2 := by
      show ((B 4).map σ.toEmbedding).card = mQ; rw [Finset.card_map, hc 4 (by omega)]; rfl
    card_A0 := by
      show ((B 5).map σ.toEmbedding).card = m; rw [Finset.card_map, hc 5 (by omega)]; rfl
    card_A1 := by
      show ((B 6).map σ.toEmbedding).card = h; rw [Finset.card_map, hc 6 (by omega)]; rfl
    card_B0 := by
      show ((B 7).map σ.toEmbedding).card = m; rw [Finset.card_map, hc 7 (by omega)]; rfl
    card_B1 := by
      show ((B 8).map σ.toEmbedding).card = h; rw [Finset.card_map, hc 8 (by omega)]; rfl
    card_C := fun i hi => by
      rw [Finset.mem_Icc] at hi
      show ((B (i + 8)).map σ.toEmbedding).card = m
      rw [Finset.card_map]; exact hcm _ (by omega) (by omega)
    disjoint := fun i j hi hj hij => by
      rw [mapL_block, mapL_block, refL_block, refL_block]
      exact (Finset.disjoint_map _).mpr (hBd i j hi hj hij)
    pair_R := by
      have := hgp 1 2 (by omega) (by omega) (by omega)
        (by rw [hc 1 (by omega), hc 2 (by omega)]; rfl) g1
      rw [hmuB 1 mR (hc 1 (by omega))] at this; exact this
    pair_Q := by
      have := hgp 3 4 (by omega) (by omega) (by omega)
        (by rw [hc 3 (by omega), hc 4 (by omega)]; rfl) g2
      rw [hmuB 3 mQ (hc 3 (by omega))] at this; exact this
    pair_B := by
      have := hgp 7 9 (by omega) (by omega) (by omega)
        (by rw [hc 7 (by omega), hcm 9 le_rfl (by omega)]; rfl) g3
      rw [hmuB 7 m (hc 7 (by omega))] at this; exact this
    pair_C := fun i hi => by
      have hi' := Finset.mem_Ico.mp hi
      have := hgp (i + 8) (i + 9) (by omega) (by omega) (by omega)
        (by rw [hcm (i + 8) (by omega) (by omega), hcm (i + 9) (by omega) (by omega)]) (g4 i hi)
      rw [hmuB (i + 8) m (hcm (i + 8) (by omega) (by omega))] at this; exact this
    pair_A := fun i hi => by
      have hi' := Finset.mem_Icc.mp hi
      have := hgp (i + 8) 5 (by omega) (by omega) (by omega)
        (by rw [hcm (i + 8) (by omega) (by omega), hc 5 (by omega)]; rfl) (g5 i hi)
      rw [hmuB (i + 8) m (hcm (i + 8) (by omega) (by omega))] at this; exact this
    deg_RC := fun v => by
      have := g6 v
      rw [hmuB 0 s (hc 0 (by omega))] at this
      show |(nbrCount G v ((B 0).map σ.toEmbedding) : ℝ) - (s : ℝ) / Fintype.card V * d| ≤
        (s : ℝ) / Fintype.card V * d / 4
      linarith
    deg_A1 := fun v => g7 v
    deg_B1 := fun v => g8 v
    deg_prefix := fun t ht v => by
      rw [prefix_map]; exact g9 t (by omega) v }
