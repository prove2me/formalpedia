-- Prove2me | solution 1 for SmoothedPlanted.FFK.lemma_52
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:10:58.935473+00:00
-- url     : https://prove2.me/submissions/b284e007-6983-450e-91d5-4b218ec80dc0

import Theorems.hex_cb.hex_a8.Thm_SmoothedPlanted_FFK_claim_49
import Theorems.hex_4d.hex_f1.Thm_SmoothedPlanted_FFK_lemma_51
import Definitions.hex_a1.hex_65.Def_SmoothedPlanted_FFK_Reweighted
import Definitions.hex_0c.hex_03.Def_SmoothedPlanted_FFK_Certifiable
import Definitions.hex_2d.hex_78.Def_SmoothedPlanted_FFK_Theta

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section
open SmoothedPlanted.FFK Matrix
open scoped Matrix.Norms.L2Operator

namespace OutsideBound

-- Adapted from garyholm's proof of Lemma 44 (Prove2Me e08c8278-9e8d-4b7e-ba00-732e4523b87a).
-- Use arbitrary finite vertex types and bound each feasible mass directly.
lemma psd_entry_sum {ι : Type} [Fintype ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ∑ x, ∑ y, A x y * B x y := by
  have h := (hA.hadamard hB).dotProduct_mulVec_nonneg (fun _ => 1)
  simpa [dotProduct, Matrix.mulVec, Matrix.hadamard] using h

lemma quad_le_norm {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (x : I → ℝ) :
    x ⬝ᵥ (P *ᵥ x) ≤ ‖P‖ * (x ⬝ᵥ x) := by
  set X : EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm x
  have h2 := Matrix.l2_opNorm_mulVec P X
  have h1 := real_inner_le_norm X ((EuclideanSpace.equiv I ℝ).symm (P *ᵥ X.ofLp))
  have e1 : inner ℝ X ((EuclideanSpace.equiv I ℝ).symm (P *ᵥ X.ofLp)) = x ⬝ᵥ (P *ᵥ x) := by
    simp [X, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have e2 : ‖X‖ * ‖X‖ = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_mul_norm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [X]
  have hn : 0 ≤ ‖X‖ := norm_nonneg _
  calc x ⬝ᵥ (P *ᵥ x) ≤ ‖X‖ * ‖(EuclideanSpace.equiv I ℝ).symm (P *ᵥ X.ofLp)‖ := e1 ▸ h1
    _ ≤ ‖X‖ * (‖P‖ * ‖X‖) := mul_le_mul_of_nonneg_left h2 hn
    _ = ‖P‖ * (x ⬝ᵥ x) := by rw [← e2]; ring


lemma Qshift {I : Type} [Fintype I] [DecidableEq I] (Q : Matrix I I ℝ) (hQ : Q.IsSymm) :
    (Q + ‖Q‖ • (1 : Matrix I I ℝ)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext (fun u v => ?_)
    have := congrFun (congrFun hQ u) v
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.add_apply, Matrix.one_apply, this, eq_comm]
  · have h := quad_le_norm (-Q) x
    rw [norm_neg] at h
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.neg_mulVec, dotProduct_neg] at h ⊢
    linarith

lemma bound {I : Type} [Fintype I] [DecidableEq I] (G : SimpleGraph I)
    (B Q P : Matrix I I ℝ) (δ Λ Δ : ℝ) (k : ℕ)
    (hdecomp : adjacency G = B + Q + P) (hQ : Q.IsSymm)
    (hP : ∀ i j, 0 ≤ P i j) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hB : (B - Matrix.of (fun _ _ => δ) + Λ • (1 : Matrix I I ℝ)).PosSemidef)
    (hΔ : 0 < Δ) (M : Gram I) (hM : thetaFeasible G k Δ M) :
    mass M ≤ (Λ + spectralNorm Q) / δ + 2 * Real.sqrt (2 * Δ / δ) := by
  classical
  have hQn : 0 ≤ spectralNorm Q := norm_nonneg _
  have hr := Real.sq_sqrt (show 0 ≤ 2 * Δ / δ by positivity)
  have hr0 := Real.sqrt_nonneg (2 * Δ / δ)
  set r := Real.sqrt (2 * Δ / δ)
  have hc : 0 ≤ (Λ + spectralNorm Q) / δ := by positivity
  obtain ⟨hMp, h00, hdiag, hnn, -, hedge⟩ := hM
  set s := mass M with hs
  set T := ∑ v, ∑ w, M (some v) (some w) with hT
  have hsym : ∀ v, M (some v) none = M none (some v) := by
    intro v; have := hMp.1.apply none (some v); simpa using this
  -- T ≥ s^2
  have hTs : s ^ 2 ≤ T := by
    let u : Option I → ℝ := fun o => match o with | none => -s | some _ => 1
    have hq := hMp.dotProduct_mulVec_nonneg u
    have e1 : ∑ v, M none (some v) = s := by
      rw [hs, mass]; exact Finset.sum_congr rfl (fun v _ => hdiag v)
    have : star u ⬝ᵥ (M *ᵥ u) = s^2 - 2*s*s + T := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, star_trivial, u]
      simp only [hsym, mul_one, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul, e1, h00, hT]
      ring
    linarith
  have hMV : (M.submatrix some some).PosSemidef := hMp.submatrix some
  have hBs := psd_entry_sum hB hMV
  have hQs := psd_entry_sum (Qshift Q hQ) hMV
  have hPs : 0 ≤ ∑ v, ∑ w, P v w * M (some v) (some w) :=
    Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ => mul_nonneg (hP v w) (hnn v w)))
  have eB : ∑ v, ∑ w, ((B - Matrix.of (fun _ _ => δ) + Λ • (1 : Matrix I I ℝ) : Matrix I I ℝ)) v w *
      (M.submatrix some some) v w = ∑ v, ∑ w, B v w * M (some v) (some w) - δ * T + Λ * s := by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.submatrix_apply, smul_eq_mul, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hT, hs, mass,
      Finset.mul_sum]
  have eQ : ∑ v, ∑ w, ((Q + ‖Q‖ • (1 : Matrix I I ℝ) : Matrix I I ℝ)) v w *
      (M.submatrix some some) v w = ∑ v, ∑ w, Q v w * M (some v) (some w) + spectralNorm Q * s := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.submatrix_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hs, mass,
      Finset.mul_sum, SmoothedPlanted.FFK.spectralNorm]
  have eA : (∑ v, ∑ w, if G.Adj v w then M (some v) (some w) else 0) =
      ∑ v, ∑ w, (B v w + Q v w + P v w) * M (some v) (some w) := by
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    have := congrFun (congrFun hdecomp v) w
    simp only [Matrix.add_apply] at this
    rw [← this, adjacency]
    split_ifs <;> simp
  rw [eB] at hBs; rw [eQ] at hQs
  simp only [add_mul, Finset.sum_add_distrib] at eA
  have hE : δ * s ^ 2 - (Λ + spectralNorm Q) * s ≤ 2 * Δ := by
    have : δ * s^2 ≤ δ * T := mul_le_mul_of_nonneg_left hTs hδ.le
    linarith
  have s0 : 0 ≤ s := Finset.sum_nonneg (fun v _ => hnn v v)
  by_contra hcon
  push Not at hcon
  set c := (Λ + spectralNorm Q) / δ
  have hcδ : c * δ = Λ + spectralNorm Q := by simp only [c]; field_simp
  have hrδ : r ^ 2 * δ = 2 * Δ := by rw [hr]; field_simp
  have h1 : δ * s - (Λ + spectralNorm Q) > 2 * r * δ := by nlinarith
  have h2 : s * (δ * s - (Λ + spectralNorm Q)) ≥ 2 * r * (2 * r * δ) := by nlinarith
  nlinarith

variable {V : Type} [Fintype V] [LinearOrder V] {q : ℕ}
variable {Pi : Matrix (Fin q) (Fin q) ℝ} {δ : ℝ}

lemma bias (hp : (Pi - Matrix.of (fun _ _ => δ)).PosSemidef) :
    ((biasedMatrix Pi : Matrix (V × Fin q) (V × Fin q) ℝ) -
      Matrix.of (fun _ _ => δ) + spectralNorm Pi • 1).PosSemidef := by
  let e := Fintype.equivFin V
  let f := Equiv.prodCongr e (Equiv.refl (Fin q))
  have h := (claim_49 (m := Fintype.card V) Pi δ hp).submatrix f
  convert h using 1
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [biasedMatrix,Matrix.one_apply,f]

omit [Fintype V] in
lemma rhoSym (D : Pair V → PMF (SmoothedPlanted.FFK.Relation q)) (x y : V × Fin q) :
    rhoMatrix D x y = rhoMatrix D y x := by
  unfold rhoMatrix
  split_ifs <;> first | rfl | omega | order

lemma adjSym {W : Type} (G : SimpleGraph W) (x y : W) :
    adjacency G x y = adjacency G y x := by
  classical
  simp only [adjacency]
  split_ifs <;> first | rfl | exact False.elim (by grind [SimpleGraph.adj_comm])

omit [Fintype V] in
lemma noiseSym (D : Pair V → PMF (SmoothedPlanted.FFK.Relation q)) (Y : CSP V q)
    (hs : ∀ a b, Pi a b = Pi b a) : (reweightedQ D Pi Y).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply,reweightedQ]
  rw [rhoSym D y x,adjSym _ y x,hs y.2 x.2]
  simp only [ne_comm (a := y.1)]


omit [Fintype V] in
lemma residual (D : Pair V → PMF (SmoothedPlanted.FFK.Relation q)) (Y : CSP V q)
    (hs : ∀ a b, Pi a b = Pi b a) (hd : Dominates D Pi) (x y : V × Fin q) :
    biasedMatrix Pi x y + reweightedQ D Pi Y x y ≤ adjacency (incompatibility Y) x y := by
  classical
  have ha : 0 ≤ adjacency (incompatibilityPrime Y) x y := by
    unfold adjacency; split <;> norm_num
  have hb : adjacency (incompatibilityPrime Y) x y ≤ adjacency (incompatibility Y) x y := by
    have sub : (incompatibilityPrime Y).Adj x y → (incompatibility Y).Adj x y := by
      simp only [incompatibilityPrime,incompatibility,SimpleGraph.fromRel_adj]
      tauto
    unfold adjacency
    split_ifs <;> norm_num
    all_goals tauto
  apply le_trans _ hb
  by_cases h : x.1 = y.1
  · simpa [biasedMatrix,reweightedQ,h] using ha
  have hr : Pi x.2 y.2 ≤ rhoMatrix D x y := by
    unfold rhoMatrix
    split
    · apply hd
    split
    · rw [hs]; apply hd
    order
  simp only [biasedMatrix,if_neg h,reweightedQ]
  split
  next ht =>
    have hu := mul_le_mul_of_nonneg_right hr (div_nonneg ha ht.2.le)
    rw [mul_div_cancel₀ _ ht.2.ne'] at hu
    linarith
  next ht =>
    have hz : rhoMatrix D x y ≤ 0 := le_of_not_gt fun t => ht ⟨h,t⟩
    linarith

lemma transfer (D : Pair V → PMF (SmoothedPlanted.FFK.Relation q)) (Y : CSP V q)
    (hp : (Pi - Matrix.of (fun _ _ => δ)).PosSemidef) (hd : Dominates D Pi)
    (hδ : 0 < δ) (k : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    theta (incompatibility Y) k Δ ≤ (spectralNorm Pi + spectralNorm (reweightedQ D Pi Y)) / δ +
      2 * Real.sqrt (2 * Δ / δ) := by
  have hs (a b : Fin q) : Pi a b = Pi b a := by
    have h := hp.1.apply b a
    simpa using h
  let A := adjacency (incompatibility Y)
  let B : Matrix (V × Fin q) (V × Fin q) ℝ := biasedMatrix Pi
  let Q := reweightedQ D Pi Y
  have hb : 0 ≤ spectralNorm Pi := norm_nonneg _
  have hq : 0 ≤ spectralNorm Q := norm_nonneg _
  have hr (x y : V × Fin q) : 0 ≤ (A - (B + Q)) x y :=
    sub_nonneg.mpr (residual D Y hs hd x y)
  apply Real.sSup_le
  · rintro _ ⟨M,hM,rfl⟩
    exact bound _ B Q (A - (B + Q)) δ (spectralNorm Pi) Δ k
      (add_sub_cancel _ _).symm (noiseSym D Y hs) hr hδ hb (bias hp) hΔ M hM.1
  change 0 ≤ (spectralNorm Pi + spectralNorm Q) / δ + _
  positivity
end OutsideBound
theorem solution : ∃ C2 : ℝ, 0 < C2 ∧ ∀ q : ℕ, 1 ≤ q →
    ∃ C0 C1 c : ℝ, ∃ N0 : ℕ, 0 < C0 ∧ 0 < C1 ∧ 0 < c ∧ 2 ≤ N0 ∧
    ∀ (n k : ℕ) (S : Finset (Fin n)) (Δ δ : ℝ) (Pi : Matrix (Fin q) (Fin q) ℝ)
      (D : Pair (↑Sᶜ) → PMF (Relation q)),
      N0 ≤ n → S.card = k → 0 < Δ → Certifiable n C0 δ Pi → Dominates D Pi →
      1 - (n : ℝ) ^ (-c) ≤
        ((outsideLaw D) {Y | theta (incompatibility Y) k Δ ≤
          conditionNumber Pi δ + C1 * Real.sqrt (conditionNumber Pi δ) * Real.sqrt (n / δ) +
          C2 * Real.sqrt (Δ / δ)}).toReal := by
  refine ⟨2 * Real.sqrt 2, by positivity, ?_⟩
  intro q hq
  obtain ⟨C0,C1,c,N0,h0,h1,hc,hN,h⟩ := lemma_51 q hq
  refine ⟨C0,C1,c,N0,h0,h1,hc,hN,?_⟩
  intro n k S Δ δ Pi D hn _ hΔ hcert hd
  obtain ⟨hδ,hbox,hp,hmin⟩ := hcert
  have : IsProbabilityMeasure (outsideLaw D) := by unfold outsideLaw; infer_instance
  apply (h n S Pi D hn hbox hmin hd).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro Y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  apply (OutsideBound.transfer D Y hp hd hδ k hΔ).trans
  have hpi : 0 ≤ spectralNorm Pi := norm_nonneg _
  have he : Real.sqrt ((n:ℝ) * spectralNorm Pi) / δ =
      Real.sqrt (conditionNumber Pi δ) * Real.sqrt (n / δ) := by
    rw [conditionNumber, Real.sqrt_div hpi, Real.sqrt_div (Nat.cast_nonneg n),
      Real.sqrt_mul (Nat.cast_nonneg n),div_mul_div_comm, Real.mul_self_sqrt hδ.le, mul_comm]
  rw [add_div,show 2 * Δ / δ = 2 * (Δ / δ) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc 2]
  apply add_le_add_left
  apply add_le_add_right
  calc
    _ ≤ C1 * Real.sqrt ((n:ℝ) * spectralNorm Pi) / δ := div_le_div_of_nonneg_right hy hδ.le
    _ = _ := by rw [mul_div_assoc, he, mul_assoc]

end
