-- Prove2me | solution 1 for UnitaryProducts.Paper.IsEvolution.translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:59.857681+00:00
-- url     : https://prove2.me/submissions/24ed92b8-6daf-4f19-b3c0-3b530e22c035

module
public import Definitions.hex_aa.hex_24.Def_UnitaryProducts_Paper_EvolutionAndFineSteps
public import Definitions.hex_57.hex_73.Def_UnitaryProducts_Prose_ShiftedEvolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem continuousOn_translate {U : ℝ → 𝕄} {a b : ℝ}
    (hU : ContinuousOn U (Icc a b)) (c : ℝ) :
    ContinuousOn (fun t ↦ U (t + c)) (Icc (a - c) (b - c)) :=
  hU.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
private theorem schrodinger_translate {H U : ℝ → 𝕄} {a b c t : ℝ}
    (hd : HasDerivWithinAt U (-I • (H (t + c) * U (t + c))) (Icc a b) (t + c)) :
    HasDerivWithinAt (fun x ↦ U (x + c)) (-I • (H (t + c) * U (t + c)))
      (Icc (a - c) (b - c)) t := by
  have hm : MapsTo (fun x : ℝ ↦ x + c) (Icc (a - c) (b - c)) (Icc a b) :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ((hd.scomp t ((hasDerivAt_id t).add_const c).hasDerivWithinAt hm).congr
    (fun x _ ↦ rfl) rfl).congr_deriv ?_
  rw [one_smul]
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
namespace IsEvolution
theorem _root_.solution {H U : ℝ → 𝕄} {a b : ℝ}
    (hU : IsEvolution H U a b) (c : ℝ) :
    IsEvolution (fun t ↦ H (t + c)) (fun t ↦ U (t + c)) (a - c) (b - c) := by
  obtain ⟨hUc, hUa, hUU, S, hS, hUd⟩ := hU
  refine ⟨continuousOn_translate hUc c, by simpa only [sub_add_cancel] using hUa,
    fun t ht ↦ hUU (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    (fun x : ℝ ↦ x - c) '' S, hS.image _, ?_⟩
  intro t ht hnot
  have htc : t + c ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnot' : t + c ∉ S := fun hs ↦ hnot ⟨t + c, hs, by ring⟩
  exact schrodinger_translate (hUd (t + c) htc hnot')
end IsEvolution
end UnitaryProducts.Paper
