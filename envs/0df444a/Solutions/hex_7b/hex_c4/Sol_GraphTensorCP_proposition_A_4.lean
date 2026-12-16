-- Prove2me | solution 1 for GraphTensorCP.proposition_A_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T03:41:53.872551+00:00
-- url     : https://prove2.me/submissions/44b94627-5006-49af-bd6d-c308cdf8fabb

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Definitions.hex_70.hex_e3.Def_GraphTensorCP_IsDimMatrix
import Definitions.hex_8a.hex_f8.Def_GraphTensorCP_wt
import Definitions.hex_06.hex_92.Def_GraphTensorCP_maxCut
import Definitions.hex_e5.hex_3d.Def_GraphTensorCP_specWeight
import Definitions.hex_30.hex_20.Def_mme_tensor_rank
import Definitions.hex_95.hex_78.Def_mme_flattening
import Definitions.hex_8f.hex_c5.Def_mme_tensor_quotient
import Theorems.hex_2e.hex_e7.Thm_GraphTensorCP_lemma_A_3
import Theorems.hex_d4.hex_68.Thm_GraphTensorCP_flatteningRank_kron
import Theorems.hex_2d.hex_60.Thm_GraphTensorCP_lemma_2_25
import Theorems.hex_f2.hex_13.Thm_GraphTensorCP_lemma_2_28
import Theorems.hex_1a.hex_30.Thm_GraphTensorCP_theorem_2_20

universe u
open GraphTensorCP

private lemma flatteningRank_oneObj {K : Type u} [Field K] {n : ℕ} (σ : MME.Split (Fin n)) :
    MME.flatteningRank σ (MME.TensorObj.oneObj : MME.TensorObj K n) = 1 := by
  have h1 : MME.TensorObj.Restrict (MME.TensorObj.oneObj : MME.TensorObj K n)
      (MME.TensorObj.diagObj K n 1) := by
    refine ⟨fun _ => (LinearMap.proj 0 : (Fin 1 → K) →ₗ[K] K), ?_⟩
    show PiTensorProduct.map (fun _ => (LinearMap.proj 0 : (Fin 1 → K) →ₗ[K] K))
        (∑ j : Fin 1, PiTensorProduct.tprod K (fun _ => (Pi.single j 1 : Fin 1 → K))) =
      PiTensorProduct.tprod K (fun _ => (1 : K))
    rw [Fin.sum_univ_one, PiTensorProduct.map_tprod]; rfl
  have h2 : MME.TensorObj.Restrict (MME.TensorObj.diagObj K n 1)
      (MME.TensorObj.oneObj : MME.TensorObj K n) := by
    refine ⟨fun _ => (LinearMap.smulRight LinearMap.id (Pi.single 0 (1 : K)) :
        K →ₗ[K] (Fin 1 → K)), ?_⟩
    show PiTensorProduct.map (fun _ => (LinearMap.smulRight LinearMap.id (Pi.single 0 (1 : K)) :
        K →ₗ[K] (Fin 1 → K))) (PiTensorProduct.tprod K (fun _ => (1 : K))) =
      ∑ j : Fin 1, PiTensorProduct.tprod K (fun _ => (Pi.single j 1 : Fin 1 → K))
    rw [Fin.sum_univ_one, PiTensorProduct.map_tprod]
    congr 1; funext _; ext x; fin_cases x; simp
  have hle1 := MME.flatteningRank_mono σ h1
  have hle2 := MME.flatteningRank_mono σ h2
  rw [MME.flatteningRank_diag] at hle1 hle2; omega

private lemma flatteningRank_kronPow {K : Type u} [Field K] {n : ℕ}
    (σ : MME.Split (Fin n)) (X : MME.TensorObj K n) (m : ℕ) :
    MME.flatteningRank σ (MME.TensorObj.kronPow X m) = (MME.flatteningRank σ X) ^ m := by
  induction m with
  | zero => simp [MME.TensorObj.kronPow, flatteningRank_oneObj]
  | succ m ih => rw [MME.TensorObj.kronPow, GraphTensorCP_flatteningRank_kron, ih, pow_succ']

private lemma flatteningRank_le_tensorRankObj {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (σ : MME.Split (Fin n)) (Y : MME.TensorObj K n) :
    MME.flatteningRank σ Y ≤ MME.tensorRankObj Y := by
  have hne : {r : ℕ | MME.TensorObj.Restrict Y (MME.TensorObj.diagObj K n r)}.Nonempty :=
    (MME.TensorQ.tensorStrassen K n hn).upper_archimedean (MME.TensorQ.toQ Y)
  calc MME.flatteningRank σ Y
      ≤ MME.flatteningRank σ (MME.TensorObj.diagObj K n (MME.tensorRankObj Y)) :=
        MME.flatteningRank_mono σ (Nat.sInf_mem hne)
    _ = MME.tensorRankObj Y := MME.flatteningRank_diag σ _

private lemma properCut_nonempty {n : ℕ} (hn : 1 < n) :
    Nonempty {S : Finset (Fin n) // S.Nonempty ∧ S ≠ Finset.univ} := by
  refine ⟨⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, fun h => ?_⟩⟩
  have hc := congrArg Finset.card h
  simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega

private lemma le_maxCut {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (hS_ne : S.Nonempty) (hS_univ : S ≠ Finset.univ) :
    cutWeight W S ≤ maxCut W :=
  le_ciSup (f := fun T : {T : Finset (Fin n) // T.Nonempty ∧ T ≠ Finset.univ} =>
    cutWeight W T.1) (Set.Finite.bddAbove (Set.finite_range _)) ⟨S, hS_ne, hS_univ⟩

private lemma cutWeight_le_logb_asymptoticRank {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q)
    (S : Finset (Fin n)) (hS_ne : S.Nonempty) (hS_univ : S ≠ Finset.univ) :
    cutWeight (logWeight Q) S ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) := by
  let σ : MME.Split (Fin n) :=
    ⟨S, hS_ne, Finset.nonempty_iff_ne_empty.mpr fun h =>
      hS_univ (Finset.eq_univ_of_forall fun x =>
        by_contra fun hx => Finset.notMem_empty x (h ▸ Finset.mem_compl.mpr hx))⟩
  have hfr_eq : (MME.flatteningRank σ (wt K Q) : ℝ) = (2 : ℝ) ^ cutWeight (logWeight Q) S :=
    (lemma_A_3 (K := K) hn Q hQ σ).2.1
  have hpow : (2 : ℝ) ^ cutWeight (logWeight Q) S ≤ MME.tensorAsymptoticRank (wt K Q) := by
    refine le_ciInf fun m => ?_
    have hnat : (MME.flatteningRank σ (wt K Q)) ^ (m + 1) ≤
        MME.tensorRankObj (MME.TensorObj.kronPow (wt K Q) (m + 1)) := by
      rw [← flatteningRank_kronPow]; exact flatteningRank_le_tensorRankObj hn σ _
    have hcast : ((2 : ℝ) ^ cutWeight (logWeight Q) S) ^ (m + 1) ≤
        (MME.tensorRankObj (MME.TensorObj.kronPow (wt K Q) (m + 1)) : ℝ) := by
      rw [← hfr_eq]; exact_mod_cast hnat
    have hr := Real.rpow_le_rpow (by positivity) hcast (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (m + 1))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
    push_cast at hr
    rwa [mul_one_div_cancel (by positivity), Real.rpow_one] at hr
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _) hpow
  rw [Real.log_rpow zero_lt_two] at hlog
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  exact hlog

private lemma logWeight_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q)
    (i j : Fin n) : 0 ≤ logWeight Q i j :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast hQ.2.1 i j)

private lemma prop_A_4_part1 {K : Type u} [Field K] {n : ℕ} (hn : 1 < n)
    (Q : Matrix (Fin n) (Fin n) ℕ) (hQ : IsDimMatrix Q) :
    maxCut (logWeight Q) ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) ∧
    ((supportGraph (logWeight Q)).Colorable 2 →
      Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) = maxCut (logWeight Q) ∧
      maxCut (logWeight Q) = ∑ i, ∑ j, if i < j then logWeight Q i j else 0) := by
  have := properCut_nonempty hn
  have hlow : maxCut (logWeight Q) ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) :=
    ciSup_le fun ⟨S, hS₁, hS₂⟩ => cutWeight_le_logb_asymptoticRank hn hQ S hS₁ hS₂
  refine ⟨hlow, fun hcol => ?_⟩
  obtain ⟨φ, hφ⟩ := ((theorem_2_20 (K := K) hn).1 (wt K Q)).1
  dsimp only at hφ
  have hupper : Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) ≤
      ∑ i, ∑ j, if i < j then logWeight Q i j else 0 := by
    rw [← hφ, ((lemma_2_25 hn φ).2.2.1 Q hQ).2, Real.logb_rpow zero_lt_two (by norm_num)]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with hij
    · exact mul_le_of_le_one_right (logWeight_nonneg hQ i j) ((lemma_2_25 hn φ).1 i j hij).2
    · exact le_rfl
  obtain ⟨col⟩ := hcol
  let L : Finset (Fin n) := Finset.univ.filter (fun i => col i = 0)
  have hbip : ∀ i j : Fin n, i < j → 0 < logWeight Q i j → (i ∈ L ↔ j ∉ L) := by
    intro i j hij hpos
    have hadj : (supportGraph (logWeight Q)).Adj i j :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hij.ne, Or.inl hpos⟩
    have hci := (col i).2; have hcj := (col j).2
    have hval : (col i).1 ≠ (col j).1 := Fin.val_ne_of_ne (col.valid hadj)
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]
    omega
  have hcut_ge : (∑ i, ∑ j, if i < j then logWeight Q i j else 0) ≤ maxCut (logWeight Q) := by
    by_cases hall : ∀ i j : Fin n, i < j → logWeight Q i j = 0
    · rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        split_ifs with hij <;> [exact hall i j hij; rfl]]
      obtain ⟨⟨S₀, hS₀_ne, hS₀_univ⟩⟩ := properCut_nonempty hn
      have hnn : 0 ≤ cutWeight (logWeight Q) S₀ := Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => by split_ifs <;> [exact logWeight_nonneg hQ i j; exact le_rfl]
      exact hnn.trans (le_maxCut (logWeight Q) S₀ hS₀_ne hS₀_univ)
    · push Not at hall
      obtain ⟨i₀, j₀, hij₀, hne₀⟩ := hall
      have hcross₀ := hbip i₀ j₀ hij₀ (lt_of_le_of_ne (logWeight_nonneg hQ i₀ j₀) (Ne.symm hne₀))
      have hL_ne : L.Nonempty := by
        by_cases hi₀ : i₀ ∈ L <;> [exact ⟨i₀, hi₀⟩; exact ⟨j₀, by tauto⟩]
      have hL_univ : L ≠ Finset.univ := fun huniv =>
        hcross₀.mp (huniv ▸ Finset.mem_univ _) (huniv ▸ Finset.mem_univ _)
      have hcutL : cutWeight (logWeight Q) L = ∑ i, ∑ j, if i < j then logWeight Q i j else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · by_cases hpos : 0 < logWeight Q i j
          · simp [hij, hbip i j hij hpos]
          · simp [hij, le_antisymm (not_lt.mp hpos) (logWeight_nonneg hQ i j)]
        · simp [hij]
      rw [← hcutL]; exact le_maxCut (logWeight Q) L hL_ne hL_univ
  exact ⟨by linarith, by linarith⟩

private lemma isDimMatrix_graphDim {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsDimMatrix (graphDim G 2) :=
  ⟨by ext i j; simp [graphDim, G.adj_comm], fun i j => by dsimp [graphDim]; split_ifs <;> omega,
   fun i => by simp [graphDim]⟩

private lemma logWeight_graphDim {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    logWeight (graphDim G 2) = G.adjMatrix ℝ := by
  ext i j; dsimp [logWeight, graphDim, SimpleGraph.adjMatrix]; split_ifs <;> simp

private lemma supportGraph_adjMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    supportGraph (G.adjMatrix ℝ) = G := by
  ext i j
  simp only [supportGraph, SimpleGraph.fromRel_adj, SimpleGraph.adjMatrix_apply]
  refine ⟨?_, fun hadj => ⟨hadj.ne, Or.inl (by simp [hadj])⟩⟩
  rintro ⟨_, h | h⟩ <;> split_ifs at h with hadj <;> first | exact hadj | exact hadj.symm | norm_num at h

theorem solution {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) :
    (∀ Q : Matrix (Fin n) (Fin n) ℕ, IsDimMatrix Q →
      maxCut (logWeight Q) ≤ Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) ∧
      ((supportGraph (logWeight Q)).Colorable 2 →
        Real.logb 2 (MME.tensorAsymptoticRank (wt K Q)) = maxCut (logWeight Q) ∧
        maxCut (logWeight Q) = ∑ i, ∑ j, if i < j then logWeight Q i j else 0)) ∧
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      maxCut (G.adjMatrix ℝ) ≤ gammaF K hn (G.adjMatrix ℝ) ∧
      (G.Colorable 2 → gammaF K hn (G.adjMatrix ℝ) = maxCut (G.adjMatrix ℝ))) ∧
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤ gammaF K hn ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) := by
  have hpart2 : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      maxCut (G.adjMatrix ℝ) ≤ gammaF K hn (G.adjMatrix ℝ) ∧
      (G.Colorable 2 → gammaF K hn (G.adjMatrix ℝ) = maxCut (G.adjMatrix ℝ)) := fun G _ => by
    have h1 := prop_A_4_part1 (K := K) hn (graphDim G 2) (isDimMatrix_graphDim G)
    rw [logWeight_graphDim G, supportGraph_adjMatrix G, ← (lemma_2_28 (K := K) hn).2.1 G] at h1
    exact ⟨h1.1, fun hcol => (h1.2 hcol).1⟩
  refine ⟨prop_A_4_part1 hn, hpart2, ?_⟩
  refine le_trans ?_ (hpart2 (⊤ : SimpleGraph (Fin n))).1
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < n / 2
  have hS₀_ne : S₀.Nonempty := ⟨⟨0, by omega⟩, by simp [S₀]; omega⟩
  have hS₀_univ : S₀ ≠ Finset.univ := fun huniv => by
    have hm : (⟨n / 2, by omega⟩ : Fin n) ∈ S₀ := huniv ▸ Finset.mem_univ _
    simp [S₀] at hm
  have hS₀_card : S₀.card = n / 2 := by
    let emb : Fin (n / 2) ↪ Fin n :=
      ⟨fun i => ⟨i.1, by have := i.2; omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : S₀ = Finset.univ.map emb := by
      ext x; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hx => ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcut_eq : cutWeight ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) S₀ = ((n ^ 2 / 4 : ℕ) : ℝ) := by
    have hterm : ∀ i j : Fin n,
        (if i < j ∧ (i ∈ S₀ ↔ j ∉ S₀) then ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) i j else 0) =
        (if i ∈ S₀ then if j ∉ S₀ then (1 : ℝ) else 0 else 0) := fun i j => by
      by_cases hi : i ∈ S₀ <;> by_cases hj : j ∈ S₀
      · simp [hi, hj]
      · have hi' : i.1 < n / 2 := (Finset.mem_filter.mp hi).2
        have hj' : n / 2 ≤ j.1 := not_lt.mp fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hij : i < j := Fin.lt_def.mpr (lt_of_lt_of_le hi' hj')
        simp [hi, hj, hij, hij.ne]
      · have hi' : n / 2 ≤ i.1 := not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hj' : j.1 < n / 2 := (Finset.mem_filter.mp hj).2
        have hnot : ¬ i < j := Fin.not_lt.mpr (Fin.le_def.mpr (le_trans (le_of_lt hj') hi'))
        simp [hi, hj, hnot]
      · simp [hi, hj]
    simp_rw [cutWeight, hterm]
    have hsum_j : (∑ j : Fin n, if j ∈ S₀ then (0 : ℝ) else 1) = ((n - n / 2 : ℕ) : ℝ) := by
      have hite : ∀ j : Fin n, (if j ∈ S₀ then (0 : ℝ) else 1) = if j ∉ S₀ then 1 else 0 :=
        fun j => by split_ifs <;> simp_all
      simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfc : (Finset.univ.filter fun j : Fin n => j ∉ S₀) = S₀ᶜ := by ext x; simp
      rw [hfc, Finset.card_compl, Fintype.card_fin, hS₀_card]
    have hsum_i : ∀ i : Fin n, (∑ j : Fin n, if i ∈ S₀ then if j ∉ S₀ then (1 : ℝ) else 0 else 0) =
        if i ∈ S₀ then ((n - n / 2 : ℕ) : ℝ) else 0 := fun i => by
      by_cases hi : i ∈ S₀ <;> [simp [hi, hsum_j]; simp [hi]]
    simp_rw [hsum_i, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfs : (Finset.univ.filter fun i : Fin n => i ∈ S₀) = S₀ := by ext x; simp
    rw [hfs, hS₀_card, ← Nat.cast_mul]; congr 1
    have hmod := Nat.div_add_mod n 2
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1 <;>
      (set m := n / 2; have hn_eq : n = 2 * m + n % 2 := hmod.symm)
    · rw [h0] at hn_eq; have hsq : n ^ 2 = 4 * m ^ 2 := by rw [hn_eq]; ring
      rw [hsq, show n - m = m by omega, sq, Nat.mul_div_right _ (by decide)]
    · rw [h1] at hn_eq; have hsq : n ^ 2 = 4 * (m * (m + 1)) + 1 := by rw [hn_eq]; ring
      rw [hsq, show n - m = m + 1 by omega]; omega
  rw [← hcut_eq]
  exact le_maxCut ((⊤ : SimpleGraph (Fin n)).adjMatrix ℝ) S₀ hS₀_ne hS₀_univ
