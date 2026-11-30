-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.ae_summable_of_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:23:15.222144+00:00
-- url     : https://prove2.me/submissions/dc81946e-b797-4d2b-a752-908835639710

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon

open MeasureTheory
open scoped ENNReal

namespace MuonLastIterate110.Stochastic.AESAux

theorem Phi_measurable {m n : ℕ} (J : ℕ) (ε : ℝ) : Measurable (fun N : Mat m n => Phi J ε N) := by
  have hs : Continuous (fun Z : Matrix (Fin m) (Fin n) ℝ => nsStep Z) := by unfold nsStep; fun_prop
  have h2 : Continuous (fun Z : Mat m n => toMat Z) := by unfold toMat; fun_prop
  have h3 : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ => ofMat A) := by unfold ofMat; fun_prop
  have h1 : Continuous (fun X : Mat m n => ofMat (nsStep^[J] (toMat X))) :=
    h3.comp ((hs.iterate J).comp h2)
  exact h1.measurable.comp ((measurable_norm.add_const ε).inv.smul measurable_id)

end MuonLastIterate110.Stochastic.AESAux

open MuonLastIterate110.Stochastic MuonLastIterate110.Stochastic.AESAux in
theorem solution {m n : ℕ} (S : Muon m n) (L Finf : ℝ)
    (hF : Assumption31 S.F L Finf) (hS : S.Admissible)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ζ : ℕ → Ω → Mat m n)
    (hζ : ∀ t, Measurable (ζ t)) :
    (∀ t, Measurable (fun ω => S.W (fun s => ζ s ω) t)) ∧
    (∀ t, Measurable (fun ω => S.M (fun s => ζ s ω) t)) ∧
    (∀ t, Measurable (fun ω => S.g (fun s => ζ s ω) t)) ∧
    (∀ t, Measurable (fun ω => S.r (fun s => ζ s ω) t)) ∧
    ((∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) *
          ∫⁻ ω, ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ ∂μ) ≠ ∞ →
      (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) * ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ ∂μ) ≠ ∞ ∧
      ∀ᵐ ω ∂μ, Summable (fun t : ℕ => S.η (t + 1) * ‖S.r (fun s => ζ s ω) (t + 1)‖)) := by
  obtain ⟨_, hL, _, hLip⟩ := hF
  have hgrad : Continuous (gradient S.F) :=
    (LipschitzWith.of_dist_le' (K := L) (fun x y => by
      simpa [dist_eq_norm] using hLip x y)).continuous
  have hPhi := Phi_measurable (m := m) (n := n) S.J S.ε
  have hstate : ∀ k, Measurable (fun ω => S.state (fun s => ζ s ω) k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have h1 : Measurable (fun ω => (S.state (fun s => ζ s ω) k).1) := ih.fst
      have h2 : Measurable (fun ω => (S.state (fun s => ζ s ω) k).2) := ih.snd
      have hG : Measurable (fun ω => gradient S.F (S.state (fun s => ζ s ω) k).1 + ζ (k + 1) ω) :=
        (hgrad.measurable.comp h1).add (hζ (k + 1))
      have hM : Measurable (fun ω => S.β (k + 1) • (S.state (fun s => ζ s ω) k).2 +
          (1 - S.β (k + 1)) • (gradient S.F (S.state (fun s => ζ s ω) k).1 + ζ (k + 1) ω)) :=
        Measurable.add (h2.const_smul (S.β (k + 1))) (hG.const_smul (1 - S.β (k + 1)))
      have hN := (hM.const_smul (S.θ (k + 1))).add (hG.const_smul (1 - S.θ (k + 1)))
      have e : (fun ω => S.state (fun s => ζ s ω) (k + 1)) = fun ω =>
          ((S.state (fun s => ζ s ω) k).1 - S.η (k + 1) • Phi S.J S.ε
            (S.θ (k + 1) • (S.β (k + 1) • (S.state (fun s => ζ s ω) k).2 +
              (1 - S.β (k + 1)) • (gradient S.F (S.state (fun s => ζ s ω) k).1 + ζ (k + 1) ω)) +
             (1 - S.θ (k + 1)) • (gradient S.F (S.state (fun s => ζ s ω) k).1 + ζ (k + 1) ω)),
           S.β (k + 1) • (S.state (fun s => ζ s ω) k).2 +
              (1 - S.β (k + 1)) • (gradient S.F (S.state (fun s => ζ s ω) k).1 + ζ (k + 1) ω)) := by
        funext ω; rfl
      rw [e]
      exact (h1.sub ((hPhi.comp hN).const_smul (S.η (k + 1)))).prodMk hM
  have hW : ∀ t, Measurable (fun ω => S.W (fun s => ζ s ω) t) := fun t => (hstate (t - 1)).fst
  have hM : ∀ t, Measurable (fun ω => S.M (fun s => ζ s ω) t) := fun t => (hstate t).snd
  have hg : ∀ t, Measurable (fun ω => S.g (fun s => ζ s ω) t) := fun t =>
    hgrad.measurable.comp (hW t)
  have hr : ∀ t, Measurable (fun ω => S.r (fun s => ζ s ω) t) := by
    intro t
    unfold Muon.r Muon.N Muon.G
    have hG : Measurable (fun ω => S.g (fun s => ζ s ω) t + ζ t ω) := Measurable.add (hg t) (hζ t)
    have hN : Measurable (fun ω => S.θ t • S.M (fun s => ζ s ω) t +
        (1 - S.θ t) • (S.g (fun s => ζ s ω) t + ζ t ω)) :=
      Measurable.add ((hM t).const_smul (S.θ t)) (hG.const_smul (1 - S.θ t))
    exact Measurable.sub hN (hg t)
  refine ⟨hW, hM, hg, hr, fun hfin => ?_⟩
  have hmeas : ∀ t : ℕ, Measurable (fun ω =>
      ENNReal.ofReal (S.η (t + 1)) * ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ) := fun t =>
    ((hr (t + 1)).enorm).const_mul _
  have hint : (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) *
      ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ ∂μ) =
      ∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) * ∫⁻ ω, ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ ∂μ := by
    rw [lintegral_tsum (fun t => (hmeas t).aemeasurable)]
    congr 1; funext t
    exact lintegral_const_mul _ ((hr (t + 1)).enorm)
  refine ⟨hint ▸ hfin, ?_⟩
  have hae := ae_lt_top (Measurable.ennreal_tsum hmeas) (hint ▸ hfin)
  filter_upwards [hae] with ω hω
  have h := ENNReal.summable_toReal hω.ne
  refine h.congr (fun t => ?_)
  have hη := (hS.2.2 (t + 1) (by omega)).1.le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, toReal_enorm]
