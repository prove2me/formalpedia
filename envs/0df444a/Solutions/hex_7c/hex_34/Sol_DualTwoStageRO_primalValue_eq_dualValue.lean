-- Prove2me | solution 1 for DualTwoStageRO.primalValue_eq_dualValue
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T18:43:47.442605+00:00
-- url     : https://prove2.me/submissions/8ef37a9a-1689-4d2c-a47b-fa2d16c8ba1c

import Mathlib
import Definitions.hex_bd.hex_0f.Def_DualTwoStageRO_dualValue
import Definitions.hex_53.hex_c0.Def_DualTwoStageRO_Assumption1
import Theorems.hex_d5.hex_c5.Thm_DualTwoStageRO_first_dualization
import Theorems.hex_2c.hex_d7.Thm_DualTwoStageRO_lp_duality_polyhedron

open DualTwoStageRO Matrix

private lemma ereal_coe_add_iInf' {ι : Sort*} (C : ℝ) (f : ι → EReal) :
    (C : EReal) + (⨅ i, f i) = ⨅ i, ((C : EReal) + f i) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i => add_le_add le_rfl (iInf_le f i)
  · set R : EReal := ⨅ i, ((C : EReal) + f i)
    have hle : ∀ i, R - (C : EReal) ≤ f i := by
      intro i
      have hi : R ≤ (C : EReal) + f i := iInf_le (fun j => (C : EReal) + f j) i
      cases hR : R with
      | bot => simp
      | top =>
        rw [hR] at hi
        cases hfi : f i with
        | top => simp
        | bot => rw [hfi] at hi; simp at hi
        | coe r => rw [hfi, ← EReal.coe_add] at hi; exact absurd hi (not_le_of_gt (EReal.coe_lt_top _))
      | coe r =>
        rw [hR] at hi
        cases hfi : f i with
        | top => simp
        | bot => rw [hfi] at hi; simp at hi
        | coe y =>
          rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
    have hinf : R - (C : EReal) ≤ ⨅ i, f i := le_iInf hle
    cases hR : R with
    | bot => exact bot_le
    | top =>
      rw [hR] at hinf
      have htop : (⊤ : EReal) - (C : EReal) = ⊤ := EReal.top_sub_coe C
      rw [htop, top_le_iff] at hinf
      rw [hinf, EReal.coe_add_top]
    | coe r =>
      rw [hR, ← EReal.coe_sub] at hinf
      have := add_le_add (le_refl (C : EReal)) hinf
      rw [← EReal.coe_add] at this
      have heq : C + (r - C) = r := by ring
      rw [heq] at this
      exact this

private lemma ereal_coe_add_iSup' {ι : Sort*} (C : ℝ) (f : ι → EReal) :
    (C : EReal) + (⨆ i, f i) = ⨆ i, ((C : EReal) + f i) := by
  refine le_antisymm ?_ ?_
  · set R : EReal := ⨆ i, ((C : EReal) + f i)
    have hle : ∀ i, f i ≤ R - (C : EReal) := by
      intro i
      have hi : (C : EReal) + f i ≤ R := le_iSup (fun j => (C : EReal) + f j) i
      cases hR : R with
      | top => rw [EReal.top_sub_coe]; exact le_top
      | bot =>
        rw [hR] at hi
        cases hfi : f i with
        | bot => simp
        | top => rw [hfi, EReal.coe_add_top] at hi; exact absurd hi (by decide)
        | coe y => rw [hfi, ← EReal.coe_add] at hi; exact absurd hi (not_le_of_gt (EReal.bot_lt_coe _))
      | coe r =>
        rw [hR] at hi
        cases hfi : f i with
        | bot => simp
        | top => rw [hfi, EReal.coe_add_top] at hi; exact absurd hi (not_le_of_gt (EReal.coe_lt_top _))
        | coe y =>
          rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
    have hsup : ⨆ i, f i ≤ R - (C : EReal) := iSup_le hle
    cases hR : R with
    | top => exact le_top
    | bot =>
      rw [hR] at hsup
      have hbot : (⊥ : EReal) - (C : EReal) = ⊥ := by simp
      rw [hbot, le_bot_iff] at hsup
      rw [hsup]; simp
    | coe r =>
      rw [hR, ← EReal.coe_sub] at hsup
      have := add_le_add (le_refl (C : EReal)) hsup
      rw [← EReal.coe_add] at this
      have heq : C + (r - C) = r := by ring
      rw [heq] at this
      exact this
  · refine iSup_le fun i => add_le_add le_rfl (le_iSup f i)

theorem solution {nx ny nζ m1 m2 p : ℕ} (P : Problem nx ny nζ m1 m2 p)
    (hU : P.U.Nonempty) (hf : ∀ i, ConvexOn ℝ Set.univ (P.f i))
    (hg : ∀ i, ConvexOn ℝ Set.univ (P.g i)) (x : Fin nx → ℝ) (hA1 : Assumption1At P x) :
    primalValue P x = dualValue P x := by
  let _ := hf
  unfold primalValue dualValue
  -- Step 1: Apply first_dualization at every ζ ∈ P.U
  have h1 : (⨆ ζ ∈ P.U, innerValue P x ζ) =
      ⨆ ζ ∈ P.U, ⨆ q ∈ dualSet P,
        ((∑ i, q.v i * P.f i x + ∑ i : Fin m1, q.v i.succ * (ζ ⬝ᵥ fun j => P.F i j x) +
            q.w ⬝ᵥ (P.A x *ᵥ ζ - P.b x) - ∑ i, q.z i : ℝ) : EReal) := by
    refine iSup_congr fun ζ => iSup_congr fun hζ => ?_
    exact DualTwoStageRO.first_dualization P hg x ζ (hA1 ζ hζ)
  rw [h1]
  -- Step 2: Swap sup_{ζ ∈ U} and sup_{q ∈ dualSet P}
  have hswap :
      (⨆ ζ ∈ P.U, ⨆ q ∈ dualSet P,
        ((∑ i, q.v i * P.f i x + ∑ i : Fin m1, q.v i.succ * (ζ ⬝ᵥ fun j => P.F i j x) +
            q.w ⬝ᵥ (P.A x *ᵥ ζ - P.b x) - ∑ i, q.z i : ℝ) : EReal)) =
      ⨆ q ∈ dualSet P, ⨆ ζ ∈ P.U,
        ((∑ i, q.v i * P.f i x + ∑ i : Fin m1, q.v i.succ * (ζ ⬝ᵥ fun j => P.F i j x) +
            q.w ⬝ᵥ (P.A x *ᵥ ζ - P.b x) - ∑ i, q.z i : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun ζ hζ => iSup₂_le fun q hq => ?_
      exact le_iSup₂_of_le q hq (le_iSup₂_of_le ζ hζ le_rfl)
    · refine iSup₂_le fun q hq => iSup₂_le fun ζ hζ => ?_
      exact le_iSup₂_of_le ζ hζ (le_iSup₂_of_le q hq le_rfl)
  rw [hswap]
  -- Step 3: For each q ∈ dualSet P, apply M4 (lp_duality_polyhedron)
  refine iSup_congr fun q => iSup_congr fun _ => ?_
  let K : ℝ := ∑ i, q.v i * P.f i x - q.w ⬝ᵥ P.b x - ∑ i, q.z i
  let c : Fin nζ → ℝ := fun j =>
    q.w ⬝ᵥ (fun r => P.A x r j) + ∑ i : Fin m1, q.v i.succ * P.F i j x
  have hobj_ζ : ∀ ζ : Fin nζ → ℝ,
      ∑ i, q.v i * P.f i x + ∑ i : Fin m1, q.v i.succ * (ζ ⬝ᵥ fun j => P.F i j x) +
        q.w ⬝ᵥ (P.A x *ᵥ ζ - P.b x) - ∑ i, q.z i = K + c ⬝ᵥ ζ := by
    intro ζ
    have hwA : q.w ⬝ᵥ (P.A x *ᵥ ζ - P.b x) =
        (∑ j : Fin nζ, (q.w ⬝ᵥ fun r => P.A x r j) * ζ j) - q.w ⬝ᵥ P.b x := by
      rw [dotProduct_sub]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hF : ∑ i : Fin m1, q.v i.succ * (ζ ⬝ᵥ fun j => P.F i j x) =
        ∑ j : Fin nζ, (∑ i : Fin m1, q.v i.succ * P.F i j x) * ζ j := by
      simp only [dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hc_dot : c ⬝ᵥ ζ =
        (∑ j : Fin nζ, (q.w ⬝ᵥ fun r => P.A x r j) * ζ j) +
        (∑ j : Fin nζ, (∑ i : Fin m1, q.v i.succ * P.F i j x) * ζ j) := by
      simp only [dotProduct, c, add_mul, Finset.sum_add_distrib]
    dsimp [K]
    linarith
  have hobj_lam : ∀ lam : Fin p → ℝ,
      ∑ i, q.v i * P.f i x + P.d ⬝ᵥ lam - q.w ⬝ᵥ P.b x - ∑ i, q.z i = K + P.d ⬝ᵥ lam := by
    intro lam; dsimp [K]; ring
  simp_rw [hobj_ζ, hobj_lam, EReal.coe_add]
  have hpull_sup :
      (⨆ ζ ∈ P.U, ((K : EReal) + ((c ⬝ᵥ ζ : ℝ) : EReal))) =
      (K : EReal) + ⨆ ζ ∈ P.U, ((c ⬝ᵥ ζ : ℝ) : EReal) := by
    rw [ereal_coe_add_iSup' K]
    refine iSup_congr fun ζ => ?_
    rw [ereal_coe_add_iSup' K]
  have hpull_inf :
      (⨅ lam ∈ lamFeasible P x q, ((K : EReal) + ((P.d ⬝ᵥ lam : ℝ) : EReal))) =
      (K : EReal) + ⨅ lam ∈ lamFeasible P x q, ((P.d ⬝ᵥ lam : ℝ) : EReal) := by
    rw [ereal_coe_add_iInf' K]
    refine iInf_congr fun lam => ?_
    rw [ereal_coe_add_iInf' K]
  rw [hpull_sup, hpull_inf]
  congr 1
  exact DualTwoStageRO.lp_duality_polyhedron P.D P.d hU c
