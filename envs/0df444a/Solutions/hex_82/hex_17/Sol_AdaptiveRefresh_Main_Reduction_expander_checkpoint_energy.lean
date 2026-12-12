-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expander_checkpoint_energy
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T02:11:31.216383+00:00
-- url     : https://prove2.me/submissions/b1dc5b5a-8d4d-4ff9-ad94-2b4ba47452ca

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification

set_option autoImplicit false

open Matrix SpectralSparsify.Sampling WeightedSpectralSketch.LowerBound
open scoped BigOperators RealInnerProductSpace

namespace AdaptiveRefresh.Main.Reduction

private lemma pairWeights_symm (n : ℕ) (G : Graph) (u v : Fin n) :
    pairWeights n G u v = pairWeights n G v u := by
  simp only [pairWeights]
  congr 1
  apply List.map_congr_left
  intro e _
  congr 1
  exact propext (by tauto)

private lemma pairWeights_diag_of (n : ℕ) (G : Graph) (hdiag : ∀ e ∈ G, e.u ≠ e.v) (u : Fin n) :
    pairWeights n G u u = 0 := by
  simp only [pairWeights]
  have hzero : ∀ e ∈ G,
      (if (e.u = u.val ∧ e.v = u.val) ∨ (e.v = u.val ∧ e.u = u.val) then e.weight else 0) = 0 := by
    intro e he
    have hne := hdiag e he
    split_ifs with h
    · exfalso
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.trans h2.symm)
      · exact hne (h2.trans h1.symm)
    · rfl
  rw [List.map_congr_left hzero]
  simp

private lemma pairWeight_slotWeights_eq (n : ℕ) (G : Graph) (hG : ValidGraph n G) :
    pairWeight (slotWeights n G) = pairWeights n G := by
  funext u v
  by_cases huv : u = v
  · subst huv
    simp [pairWeight, pairWeights_diag_of n G (fun e he => (hG.2 e he).2.2.1)]
  · simp [pairWeight, huv, slotWeights]

private lemma lapMat_isSymm {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ u v, w u v = w v u) :
    (lapMat w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, lapMat, degMat, adjMat, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.of_apply, hw u v]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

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

private noncomputable def weightedEnergy (n : ℕ) (G : Graph) (x : Fin n → ℝ) : ℝ :=
  lapForm (pairWeights n G) x

private theorem spectralApprox_iff_energy {n : ℕ} {ε : ℝ} {G H : Graph}
    (hG : ValidGraph n G) :
    SpectralApprox n ε G H ↔ ∀ x : Fin n → ℝ,
      (1 - ε) * weightedEnergy n G x ≤ weightedEnergy n H x ∧
      weightedEnergy n H x ≤ (1 + ε) * weightedEnergy n G x := by
  unfold SpectralApprox IsSpectralApprox
  have hs : (lapMat (pairWeights n H)).IsSymm := lapMat_isSymm _ (pairWeights_symm n H)
  simp only [hs, true_and, laplacian, laplacianForm, pairWeight_slotWeights_eq n G hG,
    dotProduct_lapMat_mulVec_eq_lapForm _ (pairWeights_symm n H), weightedEnergy]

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

private def centeredOn {n : ℕ} (active : Fin n → Bool) (x : Fin n → ℝ) (a : ℝ) :
    Fin n → ℝ := fun v => if active v then x v - a else 0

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
theorem _root_.solution {n : ℕ} {G H : Graph} {ε gap : ℝ}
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

end AdaptiveRefresh.Main.Reduction
