-- Prove2me | solution 1 for LimitedPersuasion.recPt_utility
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-16T03:07:14.732662+00:00
-- url     : https://prove2.me/submissions/662910f6-6f57-4c2f-b223-c9ae5eb51872

import Mathlib
import Definitions.hex_61.hex_64.Def_LimitedPersuasion_PointCollection

open LimitedPersuasion
open scoped BigOperators

variable {T : Type*} [Fintype T] [DecidableEq T] {n k : ℕ}

namespace P2MHole01_4313737a
universe u_1
theorem solution {T : Type u_1} [inst : Fintype T] [inst_1 : DecidableEq T] {n k : ℕ}
  (I : Instance T n) (hkn : k ≤ n) (C : Finset T) (φ : (Fin n → T) → Fin k → ℝ) (hφ : IsScheme φ) :
  I.qC hkn C * (I.recPt hkn φ C).2 =
    ∑ θ : Fin n → T with typesK hkn θ = C, I.q θ * ∑ j : Fin k, φ θ j * I.ξ (θ (Fin.castLE hkn j)) := by
  -- the RHS, as a named sum
  set S : ℝ := ∑ θ : Fin n → T with typesK hkn θ = C, I.q θ * ∑ j : Fin k, φ θ j * I.ξ (θ (Fin.castLE hkn j)) with hS
  -- the sender coordinate of the recommendation point is qC⁻¹ times the same sum
  have hrec : (I.recPt hkn φ C).2 = (I.qC hkn C)⁻¹ * S := by
    simp [Instance.recPt, Instance.qC, Prod.snd_sum, hS]
  by_cases hqC : I.qC hkn C = 0
  · -- qC = 0: every state with typesK θ = C has q θ = 0, so S = 0
    have hq0 : ∀ θ, typesK hkn θ = C → I.q θ = 0 := by
      intro θ hth
      have hle : I.q θ ≤ I.qC hkn C := by
        dsimp [Instance.qC]
        exact Finset.single_le_sum (fun θ' _ => I.q_nonneg θ')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hth⟩)
      rw [hqC] at hle
      linarith [I.q_nonneg θ]
    have hS0 : S = 0 := by
      rw [hS]
      have hsum : ∑ θ : Fin n → T with typesK hkn θ = C, I.q θ * ∑ j : Fin k, φ θ j * I.ξ (θ (Fin.castLE hkn j)) =
            ∑ θ : Fin n → T with typesK hkn θ = C, 0 := by
        refine Finset.sum_congr rfl ?_
        intro θ hth
        obtain ⟨_, hth2⟩ := Finset.mem_filter.mp hth
        rw [hq0 θ hth2, zero_mul]
      rw [hsum]
      simp
    rw [hS0, hqC]
    simp
  · -- qC ≠ 0: qC * qC⁻¹ = 1
    rw [hrec, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul]
end P2MHole01_4313737a

/-! Per-`C` identities: `q_C · p_S(C)` (resp. `q_C · p_R(C)`) equals the unnormalized
expected utility sum over the states `θ` with `typesK hkn θ = C`. Unconditional: for
`q_C = 0` every `q_θ` on the filtered set is `0` (the sum of nonnegative terms is `0`),
so both sides are `0`; for `q_C ≠ 0` the factor `q_C · q_C⁻¹` is `1`. -/
lemma recPt_second_eq (I : Instance T n) (hkn : k ≤ n) (C : Finset T)
    (φ : (Fin n → T) → Fin k → ℝ) (hφ : IsScheme φ) :
    I.qC hkn C * (I.recPt hkn φ C).2 =
      ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C),
        I.q θ * ∑ j : Fin k, φ θ j * I.ξ (θ (Fin.castLE hkn j)) := by
  (first | exact P2MHole01_4313737a.solution I hkn C φ hφ | (apply P2MHole01_4313737a.solution <;> assumption))

namespace P2MHole02_40c64af0
universe u_1
/-- The type-filtering set used by `qC` and `recPt`. -/
private def S {T : Type u_1} [inst : Fintype T] [inst_1 : DecidableEq T] {n k : ℕ}
    (I : Instance T n) (hkn : k ≤ n) (C : Finset T) : Finset (Fin n → T) :=
  Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C)

/-- First projection of a scaled point: `(a • p).1 = a * p.1`. -/
private lemma h_smul (a : ℝ) (p : ℝ × ℝ) : (a • p).1 = a * p.1 := by
  cases p
  simp

/-- First coordinate of `recPt`'s numerator is the scalar sum of first coordinates. -/
private lemma h_rhs {T : Type u_1} [inst : Fintype T] [inst_1 : DecidableEq T] {n k : ℕ}
    (I : Instance T n) (hkn : k ≤ n) (C : Finset T) (φ : (Fin n → T) → Fin k → ℝ) :
    ((∑ θ ∈ S I hkn C, I.q θ • ∑ j : Fin k, φ θ j • (I.ρ (θ (Fin.castLE hkn j)), I.ξ (θ (Fin.castLE hkn j)))).1 =
      ∑ θ ∈ S I hkn C, I.q θ * ∑ j : Fin k, φ θ j * I.ρ (θ (Fin.castLE hkn j))) := by
  simp only [Prod.fst_sum, h_smul]

/-- If the total mass of `S` is zero then the utility numerator sum is zero. -/
private lemma h_zero {T : Type u_1} [inst : Fintype T] [inst_1 : DecidableEq T] {n k : ℕ}
    (I : Instance T n) (hkn : k ≤ n) (C : Finset T) (φ : (Fin n → T) → Fin k → ℝ)
    (hq : (∑ θ ∈ S I hkn C, I.q θ) = 0) :
    (∑ θ ∈ S I hkn C, I.q θ * ∑ j : Fin k, φ θ j * I.ρ (θ (Fin.castLE hkn j))) = 0 := by
  have hqθ (θ : Fin n → T) (hmem : θ ∈ S I hkn C) : I.q θ = 0 := by
    have h1 : I.q θ ≤ ∑ x ∈ S I hkn C, I.q x :=
      Finset.single_le_sum (fun x hx => I.q_nonneg x) hmem
    rw [hq] at h1
    nlinarith [I.q_nonneg θ]
  rw [Finset.sum_congr rfl (fun θ hmem => by rw [hqθ θ hmem, zero_mul])]
  simp

theorem solution {T : Type u_1} [inst : Fintype T] [inst_1 : DecidableEq T] {n k : ℕ}
  (I : Instance T n) (hkn : k ≤ n) (C : Finset T) (φ : (Fin n → T) → Fin k → ℝ) (hφ : IsScheme φ) :
  I.qC hkn C * (I.recPt hkn φ C).1 =
    ∑ θ : Fin n → T with typesK hkn θ = C, I.q θ * ∑ j : Fin k, φ θ j * I.ρ (θ (Fin.castLE hkn j)) := by
  let S_def : S I hkn C = Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C) := rfl
  dsimp only [Instance.qC, Instance.recPt]
  rw [← S_def]
  rw [h_smul, h_rhs I hkn C φ]
  by_cases hc : (∑ θ ∈ S I hkn C, I.q θ) = 0
  · rw [hc]
    have h0 : (∑ θ ∈ S I hkn C, I.q θ * ∑ j : Fin k, φ θ j * I.ρ (θ (Fin.castLE hkn j))) = 0 :=
      h_zero I hkn C φ hc
    simp [h0]
  · field_simp [hc]
end P2MHole02_40c64af0

/-- The receiver-coordinate twin of `recPt_second_eq`. -/
-- riskiest
lemma recPt_first_eq (I : Instance T n) (hkn : k ≤ n) (C : Finset T)
    (φ : (Fin n → T) → Fin k → ℝ) (hφ : IsScheme φ) :
    I.qC hkn C * (I.recPt hkn φ C).1 =
      ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C),
        I.q θ * ∑ j : Fin k, φ θ j * I.ρ (θ (Fin.castLE hkn j)) := by
  (first | exact P2MHole02_40c64af0.solution I hkn C φ hφ | (apply P2MHole02_40c64af0.solution <;> assumption))

namespace P2MHole03_ad384f07
universe u_1
theorem solution {T : Type u_1} [inst : Fintype T] [inst_1 : DecidableEq T] {n k : ℕ}
  (I : Instance T n) (hkn : k ≤ n) (f : (Fin n → T) → ℝ) :
  ∑ C : Finset T, ∑ θ : Fin n → T with typesK hkn θ = C, f θ = ∑ θ : Fin n → T, f θ := by
  exact Finset.sum_fiberwise Finset.univ (typesK hkn) f
end P2MHole03_ad384f07

/-- The sets `{θ : typesK hkn θ = C}` partition the states: summing `f` over them,
over all `C`, sums `f` once over all states. -/
lemma sum_typesK_eq_sum_theta (I : Instance T n) (hkn : k ≤ n) (f : (Fin n → T) → ℝ) :
    (∑ C : Finset T, ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C), f θ) =
      ∑ θ : Fin n → T, f θ := by
  (first | exact P2MHole03_ad384f07.solution I hkn f | (apply P2MHole03_ad384f07.solution <;> assumption))

/-- Sender utility of the direct scheme, unfolded: sum over signals of the joint
sender utility `v` (definitionally equal). -/
lemma followS_unfold (I : Instance T n) (hkn : k ≤ n) (φ : (Fin n → T) → Fin k → ℝ) :
    I.followS φ (Fin.castLE hkn) =
      ∑ σ : Fin k, ∑ θ : Fin n → T, I.q θ * φ θ σ * I.ξ (θ (Fin.castLE hkn σ)) := by
  rfl

/-- Receiver utility of the direct scheme, unfolded, via `w` (definitionally equal). -/
-- riskiest
lemma followR_unfold (I : Instance T n) (hkn : k ≤ n) (φ : (Fin n → T) → Fin k → ℝ) :
    I.followR φ (Fin.castLE hkn) =
      ∑ σ : Fin k, ∑ θ : Fin n → T, I.q θ * φ θ σ * I.ρ (θ (Fin.castLE hkn σ)) := by
  rfl

namespace P2MHole04_ec436b1c
universe u_1
theorem solution {T : Type u_1} [inst : Fintype T] [inst_1 : DecidableEq T] {n k : ℕ}
  (I : Instance T n) (hkn : k ≤ n) (C : Finset T) (φ : (Fin n → T) → Fin k → ℝ) (hφ : IsScheme φ)
  (hqC : I.qC hkn C ≠ (0 : ℝ)) : I.recPt hkn φ C ∈ (convexHull ℝ) (I.pts C) := by
  let S := Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C)
  let pt (a : (Fin n → T) × Fin k) := (I.ρ (a.1 (Fin.castLE hkn a.2)), I.ξ (a.1 (Fin.castLE hkn a.2)))
  have hS : S = Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C) := rfl
  -- sum of q over S is qC
  have hsumq : (∑ θ ∈ S, I.q θ) = I.qC hkn C := rfl
  -- the weights (θ, j) ↦ q_C⁻¹ · q_θ · φ_θj are nonnegative on S × univ
  have hw : ∀ (a : (Fin n → T) × Fin k), a.1 ∈ S → 0 ≤ (I.qC hkn C)⁻¹ * I.q a.1 * φ a.1 a.2 := by
    intro a ha
    have hq : 0 ≤ I.qC hkn C := by rw [← hsumq]; exact Finset.sum_nonneg fun θ hθ => I.q_nonneg θ
    have hinv : 0 ≤ (I.qC hkn C)⁻¹ := inv_nonneg.mpr hq
    exact mul_nonneg (mul_nonneg hinv (I.q_nonneg a.1)) (hφ.1 a.1 a.2)
  -- and they sum to 1
  have hsumw : ∑ a ∈ S ×ˢ (Finset.univ : Finset (Fin k)), (I.qC hkn C)⁻¹ * I.q a.1 * φ a.1 a.2 = 1 := by
    have h1 : (∑ a ∈ S ×ˢ (Finset.univ : Finset (Fin k)), (I.qC hkn C)⁻¹ * I.q a.1 * φ a.1 a.2) =
        (I.qC hkn C)⁻¹ * (∑ a ∈ S ×ˢ (Finset.univ : Finset (Fin k)), I.q a.1 * φ a.1 a.2) := by
      rw [Finset.sum_congr rfl (fun a ha => by rw [mul_assoc]), ← Finset.mul_sum]
    rw [h1]
    have h2 : (∑ a ∈ S ×ˢ (Finset.univ : Finset (Fin k)), I.q a.1 * φ a.1 a.2) =
        ∑ θ ∈ S, ∑ j : Fin k, I.q θ * φ θ j := by
      rw [Finset.sum_product]
    rw [h2]
    have h3 : (∑ θ ∈ S, ∑ j : Fin k, I.q θ * φ θ j) = ∑ θ ∈ S, I.q θ * (∑ j : Fin k, φ θ j) := by
      rw [Finset.sum_congr rfl (fun θ hθ => by rw [← Finset.mul_sum (Finset.univ : Finset (Fin k)) (fun j : Fin k => φ θ j) (I.q θ)])]
    rw [h3]
    have h4 : (∑ θ ∈ S, I.q θ * (∑ j : Fin k, φ θ j)) = ∑ θ ∈ S, I.q θ * 1 := by
      rw [Finset.sum_congr rfl (fun θ hθ => by rw [hφ.2 θ])]
    rw [h4]
    have h5 : (∑ θ ∈ S, I.q θ * 1) = ∑ θ ∈ S, I.q θ := by
      rw [Finset.sum_congr rfl (fun θ hθ => mul_one (I.q θ))]
    rw [h5, ← hsumq]
    have hsumq0 : (∑ θ ∈ S, I.q θ) ≠ 0 := by
      rintro h
      rw [hsumq] at h
      exact hqC h
    field_simp [hsumq0]
  -- each point (ρ(θ_j), ξ(θ_j)) lies in pts C
  have hmem : ∀ (a : (Fin n → T) × Fin k), a.1 ∈ S → (I.ρ (a.1 (Fin.castLE hkn a.2)), I.ξ (a.1 (Fin.castLE hkn a.2))) ∈ I.pts C := by
    intro a ha
    have htypes : typesK hkn a.1 = C := (Finset.mem_filter.1 ha).2
    have hmemC : a.1 (Fin.castLE hkn a.2) ∈ C := by
      rw [← htypes]
      exact Finset.mem_image.mpr ⟨a.2, Finset.mem_univ _, rfl⟩
    exact Set.mem_image_of_mem (fun t => (I.ρ t, I.ξ t)) hmemC
  -- the weighted sum of those points is recPt
  have hwt : (∑ a ∈ S.product (Finset.univ : Finset (Fin k)), ((I.qC hkn C)⁻¹ * I.q a.1 * φ a.1 a.2) • pt a) = I.recPt hkn φ C := by
    -- Step 1: regroup each summand to (qC)⁻¹ • (q θ • (φ θj • p))
    have hstep1 : (∑ a ∈ S.product (Finset.univ : Finset (Fin k)), ((I.qC hkn C)⁻¹ * I.q a.1 * φ a.1 a.2) • pt a) =
        ∑ a ∈ S.product (Finset.univ : Finset (Fin k)), (I.qC hkn C)⁻¹ • (I.q a.1 • (φ a.1 a.2 • pt a)) := by
      rw [Finset.sum_congr rfl (fun a ha => by rw [mul_smul, mul_smul])]
    -- Step 2: pull (qC)⁻¹ out of the sum
    rw [hstep1, ← Finset.smul_sum]
    -- Step 3: turn the product sum into a double sum
    have hstep3 : (∑ a ∈ S.product (Finset.univ : Finset (Fin k)), I.q a.1 • (φ a.1 a.2 • pt a)) =
        ∑ θ ∈ S, ∑ j : Fin k, I.q θ • (φ θ j • pt (θ, j)) := by
      simpa [pt] using Finset.sum_product S (Finset.univ : Finset (Fin k)) (fun a => I.q a.1 • (φ a.1 a.2 • pt a))
    -- Step 4: pull q θ out of the inner sum
    rw [hstep3, Finset.sum_congr rfl (fun θ hθ => by rw [← Finset.smul_sum])]
    -- Step 5: the RHS is exactly recPt unfolded
    change (I.qC hkn C)⁻¹ • ∑ θ ∈ S, I.q θ • ∑ j : Fin k, φ θ j • pt (θ, j) =
        (I.qC hkn C)⁻¹ • ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C),
          I.q θ • ∑ j : Fin k, φ θ j • (I.ρ (θ (Fin.castLE hkn j)), I.ξ (θ (Fin.castLE hkn j)))
    rfl
  -- closure: a convex combination of points of pts C with these weights lies in the hull
  have hc : (∑ a ∈ S.product (Finset.univ : Finset (Fin k)), ((I.qC hkn C)⁻¹ * I.q a.1 * φ a.1 a.2) • pt a) ∈ (convexHull ℝ) (I.pts C) := by
    refine Convex.sum_mem ?_ ?_ ?_ ?_
    · exact convex_convexHull ℝ (I.pts C)
    · intro a ha
      exact hw a (Finset.mem_product.1 ha).1
    · exact hsumw
    · intro a ha
      exact subset_convexHull ℝ (I.pts C) (hmem a (Finset.mem_product.1 ha).1)
  rw [← hwt]
  exact hc
end P2MHole04_ec436b1c

/-- `p(C)` is the weighted average `∑_{θ∈F_C} ∑_j (q_C⁻¹·q_θ·φ(θ,j)) • (ϱ(θ_j), ξ(θ_j))`
of the points of `C`, so with `q_C ≠ 0` it lies in their convex hull: each weight is `≥ 0`
(uses `0 < q_C`), the weights sum to `1` (uses `∑_j φ(θ,j) = 1`), and each point
`(ϱ(θ_j), ξ(θ_j))` is in `pts C` (uses `typesK hkn θ = C`). -/
lemma recPt_in_hull (I : Instance T n) (hkn : k ≤ n) (C : Finset T)
    (φ : (Fin n → T) → Fin k → ℝ) (hφ : IsScheme φ) (hqC : I.qC hkn C ≠ 0) :
    I.recPt hkn φ C ∈ convexHull ℝ (I.pts C) := by
  (first | exact P2MHole04_ec436b1c.solution I hkn C φ hφ hqC | (apply P2MHole04_ec436b1c.solution <;> assumption))

/-- **Recommendation points form a point collection with the scheme's utilities**,
Gradwohl–Hahn–Hoefer–Smorodinsky, arXiv:2007.12489v2, §3.1, p.6 ("Observe that the
recommendation points of a direct and persuasive signaling scheme are a point collection, and the
utility of the collection equals the utility of the scheme, for both S and R").

For every `k`-signal scheme `φ`, read as the direct scheme in which signal `j` recommends action
`j ∈ [k]`: each recommendation point `p(C)` with `q_C ≠ 0` lies in the convex hull of the points
of `C`, `u_S(P(φ))` equals the sender's utility when the receiver follows the recommendation, and
`u_R(P(φ))` equals the receiver's.

**Formalization Note.** Persuasiveness, symmetry and distinct types are not assumed. -/
theorem solution {T : Type*} [Fintype T] [DecidableEq T] {n k : ℕ}
    (I : Instance T n) (hkn : k ≤ n) (φ : (Fin n → T) → Fin k → ℝ) (hφ : IsScheme φ) :
    I.IsPointCollection hkn (I.recPt hkn φ) ∧
      I.uSP hkn (I.recPt hkn φ) = I.followS φ (Fin.castLE hkn) ∧
      I.uRP hkn (I.recPt hkn φ) = I.followR φ (Fin.castLE hkn) := by
  constructor
  · intro C hqC
    exact recPt_in_hull I hkn C φ hφ hqC
  constructor
  · calc
      I.uSP hkn (I.recPt hkn φ)
        = ∑ C : Finset T, I.qC hkn C * (I.recPt hkn φ C).2 := rfl
      _ = ∑ C : Finset T,
            ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C),
              I.q θ * ∑ j : Fin k, φ θ j * I.ξ (θ (Fin.castLE hkn j)) := by
            rw [Finset.sum_congr rfl (fun C _ => recPt_second_eq I hkn C φ hφ)]
      _ = ∑ θ : Fin n → T, I.q θ * ∑ j : Fin k, φ θ j * I.ξ (θ (Fin.castLE hkn j)) := by
            rw [sum_typesK_eq_sum_theta I hkn]
      _ = ∑ θ : Fin n → T,
            ∑ j : Fin k, I.q θ * φ θ j * I.ξ (θ (Fin.castLE hkn j)) := by
            simp [Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin k,
            ∑ θ : Fin n → T, I.q θ * φ θ j * I.ξ (θ (Fin.castLE hkn j)) := by
            rw [Finset.sum_comm]
      _ = I.followS φ (Fin.castLE hkn) := by rw [followS_unfold I hkn φ]
  · calc
      I.uRP hkn (I.recPt hkn φ)
        = ∑ C : Finset T, I.qC hkn C * (I.recPt hkn φ C).1 := rfl
      _ = ∑ C : Finset T,
            ∑ θ ∈ Finset.univ.filter (fun θ : Fin n → T => typesK hkn θ = C),
              I.q θ * ∑ j : Fin k, φ θ j * I.ρ (θ (Fin.castLE hkn j)) := by
            rw [Finset.sum_congr rfl (fun C _ => recPt_first_eq I hkn C φ hφ)]
      _ = ∑ θ : Fin n → T, I.q θ * ∑ j : Fin k, φ θ j * I.ρ (θ (Fin.castLE hkn j)) := by
            rw [sum_typesK_eq_sum_theta I hkn]
      _ = ∑ θ : Fin n → T,
            ∑ j : Fin k, I.q θ * φ θ j * I.ρ (θ (Fin.castLE hkn j)) := by
            simp [Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin k,
            ∑ θ : Fin n → T, I.q θ * φ θ j * I.ρ (θ (Fin.castLE hkn j)) := by
            rw [Finset.sum_comm]
      _ = I.followR φ (Fin.castLE hkn) := by rw [followR_unfold I hkn φ]
