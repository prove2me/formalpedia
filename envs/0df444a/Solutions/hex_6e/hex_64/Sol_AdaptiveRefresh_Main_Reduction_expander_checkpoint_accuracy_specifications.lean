-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expander_checkpoint_accuracy_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T07:28:07.302368+00:00
-- url     : https://prove2.me/submissions/0ea3c315-7e78-4ee0-8363-7c21cd3d842b

import Definitions.hex_e3.hex_dd.Def_AdaptiveRefresh_Main_Reduction_CheckpointAccuracy
import Theorems.hex_b5.hex_ff.Thm_AdaptiveRefresh_Main_Reduction_expander_contraction_specifications
import Theorems.hex_c7.hex_19.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_reduction_specifications
import Theorems.hex_f3.hex_1d.Thm_AdaptiveRefresh_Main_Reduction_weighted_poincare_from_balanced_cuts

set_option autoImplicit false
open Matrix SpectralSparsify.Sampling
open scoped RealInnerProductSpace

namespace AdaptiveRefresh.Main.Reduction

private lemma pairWeights_symm (n : ℕ) (G : Graph) (u v : Fin n) :
    pairWeights n G u v = pairWeights n G v u := by
  simp only [pairWeights]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact propext (by tauto)

private lemma dotProduct_lapMat_mulVec_eq_lapForm {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ u v, w u v = w v u) (x : Fin n → ℝ) :
    x ⬝ᵥ (lapMat w *ᵥ x) = lapForm w x := by
  have hL : x ⬝ᵥ (lapMat w *ᵥ x) =
      ∑ u : Fin n, ∑ v : Fin n, (w u v * x u ^ 2 - w u v * x u * x v) := by
    simp only [dotProduct, Matrix.mulVec, lapMat, degMat, adjMat, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, wDegree]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdiag : (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) =
        (∑ v : Fin n, w u v) * x u := by
      simp [Finset.sum_ite_eq]
    have hsplit : (∑ v : Fin n, ((if u = v then ∑ z : Fin n, w u z else 0) - w u v) * x v) =
        (∑ v : Fin n, (if u = v then ∑ z : Fin n, w u z else 0) * x v) -
          ∑ v : Fin n, w u v * x v := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hdiag, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
  have hswap : (∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) =
      ∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hw u v]
  have hR : lapForm w x =
      (1 / 2) * ((∑ u : Fin n, ∑ v : Fin n, w u v * x u ^ 2) -
        2 * (∑ u : Fin n, ∑ v : Fin n, w u v * x u * x v) +
        ∑ u : Fin n, ∑ v : Fin n, w u v * x v ^ 2) := by
    simp only [lapForm]
    congr 1
    have hexp : ∀ u v : Fin n, w u v * (x u - x v) ^ 2 =
        w u v * x u ^ 2 - 2 * (w u v * x u * x v) + w u v * x v ^ 2 := fun u v => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hL, hR, hswap]
  simp only [Finset.sum_sub_distrib]
  ring

private theorem weightedEnergy_append (n : ℕ) (G H : Graph) (x : Fin n → ℝ) :
    weightedEnergy n (G ++ H) x = weightedEnergy n G x + weightedEnergy n H x := by
  simp only [weightedEnergy, lapForm, pairWeights, List.map_append, List.sum_append,
    add_mul, Finset.sum_add_distrib, mul_add]

private theorem weightedEnergy_nil (n : ℕ) (x : Fin n → ℝ) :
    weightedEnergy n [] x = 0 := by
  simp [weightedEnergy, lapForm, pairWeights]

private noncomputable def valueAt {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else 0

private theorem energy_singleton {n : ℕ} (x : Fin n → ℝ) (e : Edge)
    (hu : e.u < n) (hv : e.v < n) (hne : e.u ≠ e.v) :
    weightedEnergy n [e] x = e.weight * (valueAt x e.u - valueAt x e.v) ^ 2 := by
  let u : Fin n := ⟨e.u, hu⟩
  let v : Fin n := ⟨e.v, hv⟩
  have hn : u ≠ v := fun h => hne (congrArg Fin.val h)
  have hcoeff (i j : Fin n) : pairWeights n [e] i j =
      (if i = u then if j = v then e.weight else 0 else 0) +
      (if i = v then if j = u then e.weight else 0 else 0) := by
    simp only [pairWeights, List.map_singleton, List.sum_singleton]
    have hu' (a : Fin n) : e.u = a.val ↔ a = u := by
      constructor
      · exact fun h => Fin.ext h.symm
      · rintro rfl
        rfl
    have hv' (a : Fin n) : e.v = a.val ↔ a = v := by
      constructor
      · exact fun h => Fin.ext h.symm
      · rintro rfl
        rfl
    simp only [hu', hv']
    by_cases hi : i = u
    · subst i
      simp [hn]
    · simp [hi, apply_ite]
      split <;> simp_all
  have hsum (a b : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, if i = a then if j = b
        then e.weight * (x i - x j) ^ 2 else 0 else 0) =
        e.weight * (x a - x b) ^ 2 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  simp only [weightedEnergy, lapForm, hcoeff, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, hsum]
  simp only [valueAt, dif_pos hu, dif_pos hv]
  change (1 / 2 : ℝ) * (e.weight * (x u - x v) ^ 2 +
    e.weight * (x v - x u) ^ 2) = e.weight * (x u - x v) ^ 2
  ring

private theorem weightedEnergy_cons {n : ℕ} (e : Edge) (H : Graph) (x : Fin n → ℝ) :
    weightedEnergy n (e :: H) x = weightedEnergy n [e] x + weightedEnergy n H x :=
  weightedEnergy_append n [e] H x

private theorem spectralApprox_iff_energy : (∀ {n : ℕ} {ε : ℝ} {G H : Graph}, ValidGraph n G →
      (SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
        (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
        weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x)) :=
  scheduler_dense_reduction_specifications.2

private theorem combine_expander_sparsifiers : (∀ {n : ℕ} {ε : ℝ} {G : Graph}
    (hG : ValidGraph n G) (pieces : List (ExpanderPiece × Graph))
    (hpartition : (pieces.flatMap fun item => contractPiece item.1 item.1.live).Perm G)
    (hPieces : ∀ item ∈ pieces,
      (∀ k ∈ item.1.parent, k < n) ∧ ValidGraph item.1.parent.length item.1.live ∧
      ReweightedSubgraph item.1.parent.length item.1.live item.2 ∧
      SpectralApprox item.1.parent.length ε item.1.live item.2),
    ReweightedSubgraph n G (pieces.flatMap fun item => contractPiece item.1 item.2) ∧
      SpectralApprox n ε G (pieces.flatMap fun item => contractPiece item.1 item.2)) :=
  expander_contraction_specifications.2.2.1

private theorem combined_expander_size_bound : (∀ {A : ℝ} (pieces : List (ExpanderPiece × Graph))
    (hSize : ∀ item ∈ pieces, (item.2.length : ℝ) ≤ A * item.1.parent.length),
    ((pieces.flatMap fun item => contractPiece item.1 item.2).length : ℝ) ≤
      A * ((pieces.map fun item => item.1.parent.length).sum : ℝ)) :=
  expander_contraction_specifications.2.2.2.1

private theorem energy_dotProduct (n : ℕ) (H : Graph) (x : Fin n → ℝ) :
    x ⬝ᵥ (laplacian n H *ᵥ x) = weightedEnergy n H x :=
  dotProduct_lapMat_mulVec_eq_lapForm _ (pairWeights_symm n H) x

private theorem energy_error_le_opNorm (n : ℕ) (G H : Graph) (x : Fin n → ℝ) :
    |weightedEnergy n H x - weightedEnergy n G x| ≤
      opNorm (laplacian n H - laplacian n G) * ∑ v, x v ^ 2 := by
  let A := laplacian n H - laplacian n G
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let L := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toFun A
  have hEnergy : ⟪y, L y⟫ = weightedEnergy n H x - weightedEnergy n G x := by
    change ⟪y, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A y⟫ = _
    rw [Matrix.inner_toEuclideanCLM]
    change x ⬝ᵥ ((laplacian n H - laplacian n G) *ᵥ x) = _
    rw [Matrix.sub_mulVec, dotProduct_sub, energy_dotProduct, energy_dotProduct]
  calc
    _ = |⟪y, L y⟫| := by rw [hEnergy]
    _ ≤ ‖y‖ * ‖L y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖L‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (L.le_opNorm y) (norm_nonneg y)
    _ = _ := by
      have hNorm : ‖y‖ ^ 2 = ∑ v, x v ^ 2 := EuclideanSpace.real_norm_sq_eq y
      rw [← hNorm]
      change ‖y‖ * (‖L‖ * ‖y‖) = ‖L‖ * ‖y‖ ^ 2
      ring

private theorem energy_centeredOn {n : ℕ} (G : Graph) (active : Fin n → Bool)
    (hEdges : ∀ e ∈ G, ∃ (hu : e.u < n) (hv : e.v < n),
      e.u ≠ e.v ∧ active ⟨e.u, hu⟩ = true ∧ active ⟨e.v, hv⟩ = true)
    (x : Fin n → ℝ) (a : ℝ) :
    weightedEnergy n G (centeredOn active x a) = weightedEnergy n G x := by
  induction G with
  | nil => simp [weightedEnergy_nil]
  | cons e G ih =>
    obtain ⟨hu, hv, hne, hActiveU, hActiveV⟩ := hEdges e (by simp)
    have hTail := ih (fun f hf => hEdges f (List.mem_cons_of_mem e hf))
    rw [weightedEnergy_cons e G (centeredOn active x a), weightedEnergy_cons e G x, hTail,
      energy_singleton _ e hu hv hne, energy_singleton x e hu hv hne]
    simp only [valueAt, dif_pos hu, dif_pos hv, centeredOn, hActiveU, hActiveV, if_true]
    ring

/-- An additive sparsifier becomes relative at a checkpoint whose active
vertices satisfy the stated Poincaré inequality. Isolated labels contribute
zero to both energies and are set to zero before applying the norm bound. -/
private theorem spectralApprox_of_checkpoint_opNorm {n : ℕ} {G H : Graph} {ε gap : ℝ}
    (hε : 0 ≤ ε) (hG : ValidGraph n G) (hH : ReweightedSubgraph n G H)
    (active : Fin n → Bool)
    (hActive : ∀ e ∈ G, ∃ (hu : e.u < n) (hv : e.v < n),
      active ⟨e.u, hu⟩ = true ∧ active ⟨e.v, hv⟩ = true)
    (hPoincare : ∀ x : Fin n → ℝ, ∃ a : ℝ,
      gap * (∑ v, (centeredOn active x a v) ^ 2) ≤ weightedEnergy n G x)
    (hError : opNorm (laplacian n H - laplacian n G) ≤ ε * gap) :
    SpectralApprox n ε G H := by
  apply (spectralApprox_iff_energy hG).mpr
  intro x
  obtain ⟨a, ha⟩ := hPoincare x
  have hGSupport (e : Edge) (he : e ∈ G) : ∃ (hu : e.u < n) (hv : e.v < n),
      e.u ≠ e.v ∧ active ⟨e.u, hu⟩ = true ∧ active ⟨e.v, hv⟩ = true := by
    obtain ⟨hu, hv, hAu, hAv⟩ := hActive e he
    exact ⟨hu, hv, (hG.2 e he).2.2.1, hAu, hAv⟩
  have hHSupport (e : Edge) (he : e ∈ H) : ∃ (hu : e.u < n) (hv : e.v < n),
      e.u ≠ e.v ∧ active ⟨e.u, hu⟩ = true ∧ active ⟨e.v, hv⟩ = true := by
    obtain ⟨hu, hv, hne, _, f, hf, _, hEnds⟩ := hH.2 e he
    obtain ⟨hfu, hfv, hAu, hAv⟩ := hActive f hf
    refine ⟨hu, hv, hne, ?_⟩
    rcases hEnds with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [show (⟨e.u, hu⟩ : Fin n) = ⟨f.u, hfu⟩ from Fin.ext h₁,
        show (⟨e.v, hv⟩ : Fin n) = ⟨f.v, hfv⟩ from Fin.ext h₂]
      exact ⟨hAu, hAv⟩
    · rw [show (⟨e.u, hu⟩ : Fin n) = ⟨f.v, hfv⟩ from Fin.ext h₁,
        show (⟨e.v, hv⟩ : Fin n) = ⟨f.u, hfu⟩ from Fin.ext h₂]
      exact ⟨hAv, hAu⟩
  have hQuad := energy_error_le_opNorm n G H (centeredOn active x a)
  rw [energy_centeredOn G active hGSupport, energy_centeredOn H active hHSupport] at hQuad
  have hSq : 0 ≤ ∑ v, (centeredOn active x a v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hAbsolute : |weightedEnergy n H x - weightedEnergy n G x| ≤
      ε * weightedEnergy n G x := by
    apply hQuad.trans ((mul_le_mul_of_nonneg_right hError hSq).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha hε
  obtain ⟨hl, hu⟩ := abs_le.mp hAbsolute
  constructor <;> linarith


/-- The birth degree bound and the live minimum-degree guarantee leave a
uniform accuracy parameter for all checkpoints of a piece. -/
private theorem checkpoint_error_budget {C φ ε δ Δ : ℝ}
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε)
    (hΔ : Δ ≤ C * φ⁻¹ ^ 2 * δ) :
    (ε * φ ^ 5 / (2 * C ^ 2)) * Δ ≤ ε * (φ ^ 2 / 2 * (φ * δ / C)) := by
  calc
    _ ≤ (ε * φ ^ 5 / (2 * C ^ 2)) * (C * φ⁻¹ ^ 2 * δ) :=
      mul_le_mul_of_nonneg_left hΔ (by positivity)
    _ = _ := by
      field_simp [ne_of_gt hC, ne_of_gt hφ]

private theorem sparsifier_of_decomposition_checkpoint {C φ ε A : ℝ} {n m : ℕ} {G : Graph}
    (batches : List PieceBatch) (childOutput : PieceBatch → Graph)
    (hG : ValidGraph n G) (hA : 0 ≤ A)
    (hDecomp : ValidDecomposition C φ n m G (batches.map PieceBatch.checkpoint))
    (hChild : ∀ b ∈ batches,
      ReweightedSubgraph b.checkpoint.parent.length b.checkpoint.live (childOutput b) ∧
      SpectralApprox b.checkpoint.parent.length ε b.checkpoint.live (childOutput b) ∧
      ((childOutput b).length : ℝ) ≤ A * b.checkpoint.parent.length) :
    let H := batches.flatMap fun b => contractPiece b.checkpoint (childOutput b)
    ReweightedSubgraph n G H ∧ SpectralApprox n ε G H ∧
      (H.length : ℝ) ≤ A * (C * n * logCapacity m ^ 3) := by
  obtain ⟨hPartition, _, hTotal, _, hPieces⟩ := hDecomp
  let items := batches.map fun b => (b.checkpoint, childOutput b)
  have hPartitionItems : (items.flatMap fun item => contractPiece item.1 item.1.live).Perm G := by
    simpa only [items, List.flatMap_map, Function.comp_def] using hPartition
  have hLocal (item : ExpanderPiece × Graph) (hi : item ∈ items) :
      (∀ k ∈ item.1.parent, k < n) ∧ ValidGraph item.1.parent.length item.1.live ∧
      ReweightedSubgraph item.1.parent.length item.1.live item.2 ∧
      SpectralApprox item.1.parent.length ε item.1.live item.2 := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    have h := hPieces b.checkpoint (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have hOut := hChild b hb
    exact ⟨h.2.1, h.2.2.2.1, hOut.1, hOut.2.1⟩
  have hLocalSize (item : ExpanderPiece × Graph) (hi : item ∈ items) :
      (item.2.length : ℝ) ≤ A * item.1.parent.length := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
    exact (hChild b hb).2.2
  have hTotalItems : ((items.map fun item => item.1.parent.length).sum : ℝ) ≤
      C * n * logCapacity m ^ 3 := by
    simpa only [items, List.map_map, Function.comp_def] using hTotal
  obtain ⟨hSub, hAcc⟩ := combine_expander_sparsifiers hG items hPartitionItems hLocal
  have hSize := (combined_expander_size_bound items hLocalSize).trans
    (mul_le_mul_of_nonneg_left hTotalItems hA)
  simpa only [items, List.flatMap_map, Function.comp_def] using And.intro hSub (And.intro hAcc hSize)

private theorem variation_indicator_eq_twice_cut {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (hs : ∀ u v, w u v = w v u) (S : Finset V) :
    weightedVariation w (cutIndicator S) = 2 * ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v := by
  classical
  let row (u : V) := ∑ v, w u v * |cutIndicator S u - cutIndicator S v|
  have inside (u : V) (hu : u ∈ S) : row u = ∑ v ∈ Sᶜ, w u v := by
    change (∑ v, w u v * |cutIndicator S u - cutIndicator S v|) = _
    rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) (fun v _ hv => by
      have hmem : v ∈ S := by simpa using hv
      simp [cutIndicator, hu, hmem])]
    exact Finset.sum_congr rfl fun v hv => by
      have hmem : v ∉ S := by simpa using hv
      norm_num [cutIndicator, hu, hmem]
  have outside (u : V) (hu : u ∈ Sᶜ) : row u = ∑ v ∈ S, w u v := by
    change (∑ v, w u v * |cutIndicator S u - cutIndicator S v|) = _
    have hnot : u ∉ S := by simpa using hu
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by simp [cutIndicator, hnot, hv])]
    exact Finset.sum_congr rfl fun v hv => by norm_num [cutIndicator, hnot, hv]
  have hS : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
  have hSC : Finset.univ.filter (fun u => u ∉ S) = Sᶜ := by ext u; simp
  have hSum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (fun u => u ∈ S) row
  rw [hS, hSC] at hSum
  have hIn := Finset.sum_congr (f := row) rfl inside
  have hOut := Finset.sum_congr (f := row) rfl outside
  change ∑ u, row u = _
  rw [← hSum, hIn, hOut, Finset.sum_comm (s := Sᶜ) (t := S), two_mul]
  congr 1
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hs v u

private theorem pairWeights_nonneg_of_valid {n : ℕ} {G : Graph} (hG : ValidGraph n G)
    (u v : Fin n) : 0 ≤ pairWeights n G u v := by
  unfold pairWeights
  refine List.sum_nonneg fun w hw => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  split
  · exact (hG.2 e he).2.2.2.le
  · exact le_rfl

private theorem degree_positive_of_edge {n : ℕ} {G : Graph} (hG : ValidGraph n G)
    (e : Edge) (he : e ∈ G) (hu : e.u < n) (hv : e.v < n) :
    0 < degree n G ⟨e.u, hu⟩ ∧ 0 < degree n G ⟨e.v, hv⟩ := by
  let u : Fin n := ⟨e.u, hu⟩
  let v : Fin n := ⟨e.v, hv⟩
  have hp : 0 < pairWeights n G u v := by
    apply (hG.2 e he).2.2.2.trans_le
    unfold pairWeights
    apply List.single_le_sum
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      split
      · exact (hG.2 f hf).2.2.2.le
      · exact le_rfl
    · exact List.mem_map.mpr ⟨e, he, by simp [u, v]⟩
  have huv : pairWeights n G u v ≤ degree n G u :=
    Finset.single_le_sum (fun j _ => pairWeights_nonneg_of_valid hG u j) (Finset.mem_univ v)
  have hvu : pairWeights n G v u ≤ degree n G v :=
    Finset.single_le_sum (fun j _ => pairWeights_nonneg_of_valid hG v j) (Finset.mem_univ u)
  exact ⟨hp.trans_le huv, (pairWeights_symm n G u v ▸ hp).trans_le hvu⟩

private theorem balanced_pairWeight_cuts {n : ℕ} {G : Graph} {φ : ℝ}
    (hφ : 0 ≤ φ) (hExp : Expander n φ G) (S : Finset (Fin n))
    (hVol : (∑ u ∈ S, degree n G u) ≤ (∑ u, degree n G u) / 2) :
    (2 * φ) * (∑ u ∈ S, degree n G u) ≤
      weightedVariation (pairWeights n G) (cutIndicator S) := by
  rw [variation_indicator_eq_twice_cut _ (pairWeights_symm n G)]
  by_cases hS : S.Nonempty
  · by_cases hAll : S = Finset.univ
    · subst S
      have hh : (∑ u, degree n G u) ≤ 0 := by linarith
      simpa using mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * φ by positivity) hh
    · have hSum := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun u => u ∈ S) (degree n G)
      have hS₁ : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
      have hS₂ : Finset.univ.filter (fun u => u ∉ S) = Sᶜ := by ext u; simp
      rw [hS₁, hS₂] at hSum
      have hmin : (∑ u ∈ S, degree n G u) ≤ ∑ u ∈ Sᶜ, degree n G u := by linarith
      have hConductance := hExp S hS hAll
      rw [min_eq_left hmin] at hConductance
      linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- The lower bound is needed only for nonisolated vertices at the checkpoint. -/
private theorem spectralApprox_of_additive_on_expander {n : ℕ} {G H : Graph}
    {φ ε minDegree : ℝ} (hφ : 0 ≤ φ) (hε : 0 ≤ ε) (hG : ValidGraph n G)
    (hH : ReweightedSubgraph n G H) (hExp : Expander n φ G)
    (hMin : ∀ v : Fin n, 0 < degree n G v → minDegree ≤ degree n G v)
    (hError : opNorm (laplacian n H - laplacian n G) ≤ ε * (φ ^ 2 / 2 * minDegree)) :
    SpectralApprox n ε G H := by
  classical
  let active (u : Fin n) := decide (0 < degree n G u)
  apply spectralApprox_of_checkpoint_opNorm hε hG hH active _ _ hError
  · intro e he
    obtain ⟨hu, hv, _, _⟩ := hG.2 e he
    obtain ⟨hdu, hdv⟩ := degree_positive_of_edge hG e he hu hv
    exact ⟨hu, hv, by simp [active, hdu], by simp [active, hdv]⟩
  · intro x
    have hCut (S : Finset (Fin n)) := balanced_pairWeight_cuts hφ hExp S
    obtain ⟨a, hGap⟩ := weighted_poincare_from_balanced_cuts
      (pairWeights n G) (pairWeights_nonneg_of_valid hG) (pairWeights_symm n G) hφ hCut x
    refine ⟨a, ?_⟩
    have hMass : minDegree * (∑ v, (centeredOn active x a v) ^ 2) ≤
        vertexMass (weightedDegree (pairWeights n G)) (fun v => (x v - a) ^ 2) := by
      simp only [vertexMass, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      change minDegree * (centeredOn active x a v) ^ 2 ≤ degree n G v * (x v - a) ^ 2
      by_cases hp : 0 < degree n G v
      · simp only [centeredOn, active, decide_eq_true_eq, if_pos hp]
        exact mul_le_mul_of_nonneg_right (hMin v hp) (sq_nonneg _)
      · have hDegree : 0 ≤ degree n G v := by
          change 0 ≤ ∑ z : Fin n, pairWeights n G v z
          exact Finset.sum_nonneg fun z _ => pairWeights_nonneg_of_valid hG v z
        simp only [centeredOn, active, decide_eq_true_eq, if_neg hp, zero_pow (by decide : 2 ≠ 0), mul_zero]
        exact mul_nonneg hDegree (sq_nonneg _)
    have h := (mul_le_mul_of_nonneg_left hMass (sq_nonneg φ)).trans hGap
    unfold weightedEnergy lapForm weightedSquaredDifferences at *
    linarith

/-- Theorem 4.1 can run unchanged through every single-edge deletion. Its
output is converted to relative accuracy at a valid expander checkpoint. -/
private theorem spectralApprox_of_additive_on_piece {C φ ε : ℝ} (p : ExpanderPiece) (H : Graph)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε)
    (hLive : ValidGraph p.parent.length p.live)
    (hDegrees : PieceDegrees C φ p) (hExp : Expander p.parent.length φ p.live)
    (hSub : ReweightedSubgraph p.parent.length p.live H)
    (hAdd : opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤
      (ε * φ ^ 5 / (2 * C ^ 2)) * initialMaxDegree p.parent.length p.birth) :
    SpectralApprox p.parent.length ε p.live H := by
  obtain ⟨δ, hδ, _, hBirthDegree, hMin, _⟩ := hDegrees
  let cap := C * φ⁻¹ ^ 2 * δ
  have hCap : 0 ≤ cap := by dsimp [cap]; positivity
  have hDegree (v : Fin p.parent.length) : degree p.parent.length p.birth v ≤ cap := by
    by_cases hv : 0 < degree p.parent.length p.birth v
    · exact (hBirthDegree v hv).2
    · exact (le_of_not_gt hv).trans hCap
  have hFold (xs : List ℝ) (acc : ℝ) (hAcc : acc ≤ cap)
      (hXs : ∀ z ∈ xs, z ≤ cap) : xs.foldl max acc ≤ cap := by
    induction xs generalizing acc with
    | nil => exact hAcc
    | cons z xs ih =>
      exact ih (max acc z) (max_le hAcc (hXs z (by simp)))
        (fun q hq => hXs q (List.mem_cons_of_mem z hq))
  have hMax : initialMaxDegree p.parent.length p.birth ≤ cap := by
    unfold initialMaxDegree
    apply hFold _ 0 hCap
    intro z hz
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hz
    exact hDegree v
  exact spectralApprox_of_additive_on_expander hφ.le hε hLive hSub hExp hMin
    (hAdd.trans (checkpoint_error_budget hC hφ hε hMax))

/-- Combine additive outputs held at this checkpoint of the decomposition.
Intermediate child states enter only through their additive guarantee. -/
private theorem sparsifier_of_additive_decomposition_checkpoint {C φ ε A : ℝ} {n m : ℕ} {G : Graph}
    (batches : List PieceBatch) (childOutput : PieceBatch → Graph)
    (hG : ValidGraph n G) (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hDecomp : ValidDecomposition C φ n m G (batches.map PieceBatch.checkpoint))
    (hChild : ∀ b ∈ batches,
      ReweightedSubgraph b.checkpoint.parent.length b.checkpoint.live (childOutput b) ∧
      opNorm (laplacian b.checkpoint.parent.length (childOutput b) -
        laplacian b.checkpoint.parent.length b.checkpoint.live) ≤
        (ε * φ ^ 5 / (2 * C ^ 2)) * initialMaxDegree b.checkpoint.parent.length b.checkpoint.birth ∧
      ((childOutput b).length : ℝ) ≤ A * b.checkpoint.parent.length) :
    let H := batches.flatMap fun b => contractPiece b.checkpoint (childOutput b)
    ReweightedSubgraph n G H ∧ SpectralApprox n ε G H ∧
      (H.length : ℝ) ≤ A * (C * n * logCapacity m ^ 3) := by
  apply sparsifier_of_decomposition_checkpoint batches childOutput hG hA hDecomp
  intro b hb
  have hMem : b.checkpoint ∈ batches.map PieceBatch.checkpoint := List.mem_map.mpr ⟨b, hb, rfl⟩
  obtain ⟨_, _, _, hLive, _, _, _, hDegrees, hExp, _⟩ := hDecomp.2.2.2.2 _ hMem
  obtain ⟨hSub, hAdd, hSize⟩ := hChild b hb
  exact ⟨hSub, spectralApprox_of_additive_on_piece _ _ hC hφ hε hLive hDegrees hExp hSub hAdd, hSize⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (n : ℕ) (G H : Graph) (x : Fin n → ℝ),
    |weightedEnergy n H x - weightedEnergy n G x| ≤
      opNorm (laplacian n H - laplacian n G) * ∑ v, x v ^ 2) ∧
  (∀ {n : ℕ} {G H : Graph} {ε gap : ℝ}
    (hε : 0 ≤ ε) (hG : ValidGraph n G) (hH : ReweightedSubgraph n G H)
    (active : Fin n → Bool)
    (hActive : ∀ e ∈ G, ∃ (hu : e.u < n) (hv : e.v < n),
      active ⟨e.u, hu⟩ = true ∧ active ⟨e.v, hv⟩ = true)
    (hPoincare : ∀ x : Fin n → ℝ, ∃ a : ℝ,
      gap * (∑ v, (centeredOn active x a v) ^ 2) ≤ weightedEnergy n G x)
    (hError : opNorm (laplacian n H - laplacian n G) ≤ ε * gap),
    SpectralApprox n ε G H) ∧
  (∀ {n : ℕ} {G H : Graph}
    {φ ε minDegree : ℝ} (hφ : 0 ≤ φ) (hε : 0 ≤ ε) (hG : ValidGraph n G)
    (hH : ReweightedSubgraph n G H) (hExp : Expander n φ G)
    (hMin : ∀ v : Fin n, 0 < degree n G v → minDegree ≤ degree n G v)
    (hError : opNorm (laplacian n H - laplacian n G) ≤ ε * (φ ^ 2 / 2 * minDegree)),
    SpectralApprox n ε G H) ∧
  (∀ {C φ ε : ℝ} (p : ExpanderPiece) (H : Graph)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε)
    (hLive : ValidGraph p.parent.length p.live)
    (hDegrees : PieceDegrees C φ p) (hExp : Expander p.parent.length φ p.live)
    (hSub : ReweightedSubgraph p.parent.length p.live H)
    (hAdd : opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤
      (ε * φ ^ 5 / (2 * C ^ 2)) * initialMaxDegree p.parent.length p.birth),
    SpectralApprox p.parent.length ε p.live H) ∧
  (∀ {C φ ε A : ℝ} {n m : ℕ} {G : Graph}
    (batches : List PieceBatch) (childOutput : PieceBatch → Graph)
    (hG : ValidGraph n G) (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hDecomp : ValidDecomposition C φ n m G (batches.map PieceBatch.checkpoint))
    (hChild : ∀ b ∈ batches,
      ReweightedSubgraph b.checkpoint.parent.length b.checkpoint.live (childOutput b) ∧
      opNorm (laplacian b.checkpoint.parent.length (childOutput b) -
        laplacian b.checkpoint.parent.length b.checkpoint.live) ≤
        (ε * φ ^ 5 / (2 * C ^ 2)) * initialMaxDegree b.checkpoint.parent.length b.checkpoint.birth ∧
      ((childOutput b).length : ℝ) ≤ A * b.checkpoint.parent.length),
    let H := batches.flatMap fun b => contractPiece b.checkpoint (childOutput b)
    ReweightedSubgraph n G H ∧ SpectralApprox n ε G H ∧
      (H.length : ℝ) ≤ A * (C * n * logCapacity m ^ 3)) :=
  ⟨@energy_error_le_opNorm,
    @spectralApprox_of_checkpoint_opNorm,
    @spectralApprox_of_additive_on_expander,
    @spectralApprox_of_additive_on_piece,
    @sparsifier_of_additive_decomposition_checkpoint⟩

#print axioms solution
