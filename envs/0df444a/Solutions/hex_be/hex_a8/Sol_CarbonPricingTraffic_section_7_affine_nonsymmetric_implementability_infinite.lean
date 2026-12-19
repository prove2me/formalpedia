-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_nonsymmetric_implementability_infinite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:45:57.286781+00:00
-- url     : https://prove2.me/submissions/82ae0182-6ecc-4d19-83e5-adc8a577f92f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_8f.hex_0e.Thm_CarbonPricingTraffic_proposition_3_1

open CarbonPricingTraffic in
theorem solution :
    let C : FunctionClass := fun N c =>
      ∃ (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ),
        (∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) ∧
        (∀ x ∈ N.feasible, ∀ p, 0 ≤ c x p) ∧ c = fun x p => ∑ q, A p q * x q + b p
    IsContinuousClass C ∧ priceOfStability C = ⊤ ∧ implementabilityFactor C = ⊤ := by
  intro C
  have hC : IsContinuousClass C := by
    intro N c hc
    obtain ⟨A, b, -, hnn, rfl⟩ := hc
    exact ⟨(by fun_prop : Continuous fun (x : N.Flow) p => ∑ q, A p q * x q + b p).continuousOn,
      hnn⟩
  have key : ∀ s : ℝ, 0 ≤ s → ENNReal.ofReal ((1 + s) / 2) ≤ priceOfStability C := by
    intro s hs
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let A : N.Path → N.Path → ℝ := fun p q => if p.2 = q.2 then 1 else if p.2 = 0 then -s else s
    let b : N.Path → ℝ := fun p => if p.2 = 0 then s else 0
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
      intro f
      rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_two]
    have hsumP : ∀ f : Fin 2 → ℝ, ∑ p : N.P (), f p = f 0 + f 1 := fun f => Fin.sum_univ_two f
    have A00 : A ⟨(), 0⟩ ⟨(), 0⟩ = 1 := by simp [A]
    have A01 : A ⟨(), 0⟩ ⟨(), 1⟩ = -s := by simp [A]
    have A10 : A ⟨(), 1⟩ ⟨(), 0⟩ = s := by simp [A]
    have A11 : A ⟨(), 1⟩ ⟨(), 1⟩ = 1 := by simp [A]
    have b0 : b ⟨(), 0⟩ = s := by simp [b]
    have b1 : b ⟨(), 1⟩ = 0 := by simp [b]
    have hτ0 : ∀ z : N.Flow, τ z ⟨(), 0⟩ = z ⟨(), 0⟩ - s * z ⟨(), 1⟩ + s := by
      intro z; simp only [τ, hsum, A00, A01, b0]; ring
    have hτ1 : ∀ z : N.Flow, τ z ⟨(), 1⟩ = s * z ⟨(), 0⟩ + z ⟨(), 1⟩ := by
      intro z; simp only [τ, hsum, A10, A11, b1]; ring
    have hall : ∀ p : N.Path, p = ⟨(), 0⟩ ∨ p = ⟨(), 1⟩ := by
      rintro ⟨⟨⟩, q⟩; fin_cases q <;> simp
    have hfeas : ∀ z ∈ N.feasible, z ⟨(), 0⟩ + z ⟨(), 1⟩ = 1 := by
      intro z hz
      have hd := hz.2 ()
      rw [hsumP] at hd
      exact hd
    have hCτ : C N τ := by
      refine ⟨A, b, fun z hz => ?_, fun z hz p => ?_, rfl⟩
      · simp only [hsum, A00, A01, A10, A11]
        have : z ⟨(), 0⟩ ≠ 0 ∨ z ⟨(), 1⟩ ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply hz
          funext p
          rcases hall p with rfl | rfl
          · exact hcon.1
          · exact hcon.2
        rcases this with h | h
        · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (z ⟨(), 1⟩)]
        · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (z ⟨(), 0⟩)]
      · have hd := hfeas z hz
        have h0 := hz.1 ⟨(), 0⟩
        have h1 := hz.1 ⟨(), 1⟩
        rcases hall p with rfl | rfl
        · rw [hτ0]; nlinarith
        · rw [hτ1]; nlinarith
    -- every equilibrium has total travel time (1 + s) / 2
    have hnum : ∀ x : N.Flow, N.IsWardrop τ x → (1 + s) / 2 ≤ totalTravel τ x := by
      intro x hx
      have hd := hfeas x hx.1
      have h0 := hx.1.1 ⟨(), 0⟩
      have h1 := hx.1.1 ⟨(), 1⟩
      have w01 : 0 < x ⟨(), 0⟩ → τ x ⟨(), 0⟩ ≤ τ x ⟨(), 1⟩ := fun h => hx.2 () 0 1 h
      have w10 : 0 < x ⟨(), 1⟩ → τ x ⟨(), 1⟩ ≤ τ x ⟨(), 0⟩ := fun h => hx.2 () 1 0 h
      rw [hτ0, hτ1] at w01 w10
      have hx0 : x ⟨(), 0⟩ = 1 / 2 := by
        rcases h0.lt_or_eq with p0 | z0
        · rcases h1.lt_or_eq with p1 | z1
          · have a := w01 p0; have c := w10 p1; nlinarith
          · have a := w01 p0; rw [← z1] at a hd; nlinarith
        · have : 0 < x ⟨(), 1⟩ := by rw [← z0] at hd; linarith
          have c := w10 this; rw [← z0] at c hd; nlinarith
      have hx1 : x ⟨(), 1⟩ = 1 / 2 := by linarith
      show (1 + s) / 2 ≤ ∑ ip, τ x ip * x ip
      rw [hsum, hτ0, hτ1, hx0, hx1]
      nlinarith
    let y : N.Flow := fun p => if p.2 = 0 then 0 else 1
    have hy : y ∈ N.feasible := by
      refine ⟨fun p => ?_, fun i => ?_⟩
      · rcases hall p with rfl | rfl <;> simp [y]
      · show ∑ p : N.P i, y ⟨i, p⟩ = 1
        rw [hsumP]; simp [y]
    have hyT : totalTravel τ y = 1 := by
      show ∑ ip, τ y ip * y ip = 1
      simp only [hsum, hτ0, hτ1]; simp [y]
    refine le_trans ?_ (le_iSup_of_le N (le_iSup_of_le τ (le_iSup_of_le hCτ le_rfl)))
    have hn : ENNReal.ofReal ((1 + s) / 2) ≤
        ⨅ (x : N.Flow) (_ : N.IsWardrop τ x), ENNReal.ofReal (totalTravel τ x) :=
      le_iInf₂ fun x hx => ENNReal.ofReal_le_ofReal (hnum x hx)
    have hd : (⨅ (x : N.Flow) (_ : x ∈ N.feasible), ENNReal.ofReal (totalTravel τ x)) ≤
        ENNReal.ofReal 1 := by
      rw [← hyT]; exact iInf₂_le y hy
    calc ENNReal.ofReal ((1 + s) / 2) = ENNReal.ofReal ((1 + s) / 2) / ENNReal.ofReal 1 := by
          simp
      _ ≤ _ := ENNReal.div_le_div hn hd
  have hPoS : priceOfStability C = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    have h := key (2 * r) (by positivity)
    refine le_trans ?_ h
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hC, hPoS, ?_⟩
  exact top_unique (hPoS ▸ proposition_3_1 C hC)
