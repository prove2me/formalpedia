-- Prove2me | solution 1 for UnitaryProducts.PaperProof.scalar_phase_evolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:12:13.170488+00:00
-- url     : https://prove2.me/submissions/ad3e7b16-ad07-4a81-ab93-9206dfd790cb

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_a8.hex_26.Thm_UnitaryProducts_PaperProof_phase_conjugation
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ} {H U : ℝ → 𝕄} {φ f : ℝ → ℝ}
    (hU : IsEvolution H U a b) (hφc : ContinuousOn φ (Icc a b)) (hφa : φ a = 0)
    (E : Set ℝ) (hE : E.Countable)
    (hφd : ∀ t ∈ Ioo a b, t ∉ E → HasDerivAt φ (f t) t) :
    IsEvolution (fun t ↦ H t - (f t : ℂ) • (1 : 𝕄))
      (fun t ↦ Complex.exp ((φ t : ℂ) * I) • U t) a b := by
  have hphase : ContinuousOn (fun t ↦ Complex.exp ((φ t : ℂ) * I)) (Icc a b) :=
    Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
      hφc).mul continuousOn_const)
  refine ⟨hphase.smul hU.1, by simp [hφa, hU.2.1], ?_, ?_⟩
  · intro t ht
    simpa only [mul_one, hU.2.2.1 t ht] using phase_conjugation (φ t) (U t) (1 : 𝕄)
  obtain ⟨EU, hEU, hUd⟩ := hU.2.2.2
  refine ⟨E ∪ EU ∪ {a, b}, (hE.union hEU).union (Set.toFinite _).countable, fun t ht hn ↦ ?_⟩
  have hta : t ≠ a := fun h ↦ hn (Or.inr (by simp [h]))
  have htb : t ≠ b := fun h ↦ hn (Or.inr (by simp [h]))
  have hti : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
  have hpd := ((hφd t hti (fun h ↦ hn (Or.inl (Or.inl h)))).ofReal_comp.mul_const I).cexp
  have hud := (hUd t ht (fun h ↦ hn (Or.inl (Or.inr h)))).hasDerivAt
    (Icc_mem_nhds hti.1 hti.2)
  apply HasDerivAt.hasDerivWithinAt
  refine ((hpd.smul hud).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, smul_sub, smul_smul]
  module
end UnitaryProducts.PaperProof
