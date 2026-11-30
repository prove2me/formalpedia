-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.V_intH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:07:31.05716+00:00
-- url     : https://prove2.me/submissions/04bdceff-7de9-4900-a605-42e4a543fdf5

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Theorems.hex_7d.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_norm
import Theorems.hex_dd.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_meas
import Theorems.hex_b2.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
section linf
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end linf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section dx
end dx
section pint
variable {μ : Measure (Mt k r)} {h : Mt k r → ℝ} {Mh : ℝ} {U K : Set (Mt k r)}
end pint
section intg
variable {μ : Measure (Mt k r)} {h : Mt k r → ℝ} {Mh : ℝ} {K : Set (Mt k r)}
end intg
section expo
end expo
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
section rep
variable {X : SigData k r}
end rep
section vec
variable (D : RealPlaceData k r Wp Wq) (X : SigData k r)
variable {D X}
private theorem vint_lemma {Ψ : Mat k r → ℂ} (hc : Continuous Ψ) (hs : HasCompactSupport Ψ) {a : Mat k r}
    (ha : a ∈ GV k r) :
    Integrable (fun x : Mt k r => Ψ (Matrix.of x) • X.σ (a * Matrix.of x) X.w) D.μG := by
  haveI : IsFiniteMeasureOnCompacts D.μG := ⟨D.haarG.finite_compact⟩
  have hGae : ∀ᵐ x ∂D.μG, x ∈ (GV k r : Set (Mt k r)) := mem_ae_iff.2 D.haarG.conc
  have hof : Continuous fun x : Mt k r => (Matrix.of x : Mat k r) := continuous_id
  have hc' : Continuous fun x : Mt k r => Ψ (Matrix.of x) := hc.comp hof
  have hs' : HasCompactSupport fun x : Mt k r => Ψ (Matrix.of x) := hs
  have hΨi : Integrable (fun x : Mt k r => Ψ (Matrix.of x)) D.μG := hc'.integrable_of_hasCompactSupport hs'
  have hcon : ContinuousOn (fun x : Mt k r => X.σ (a * Matrix.of x) X.w) (GV k r) :=
    (X.rep.2.2 X.w).comp (continuous_const.matrix_mul hof).continuousOn fun x hx => gv_mul ha hx
  have hσm : AEStronglyMeasurable (fun x : Mt k r => X.σ (a * Matrix.of x) X.w) D.μG := by
    have := hcon.aestronglyMeasurable (μ := D.μG) gv_meas
    convert this using 1
    exact (Measure.restrict_eq_self_of_ae_mem hGae).symm
  refine hΨi.norm.mono' (hΨi.aestronglyMeasurable.smul hσm) ?_
  filter_upwards [hGae] with x hx
  rw [norm_smul, show ‖X.σ (a * Matrix.of x) X.w‖ = 1 from (sig_norm (gv_mul ha hx) X.w).trans X.w_norm, mul_one]
end vec
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (D : RealPlaceData k r Wp Wq) (X : SigData k r)
variable {D X}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {Ψ : Mat k r → ℂ} (hc : Continuous Ψ) (hs : HasCompactSupport Ψ) {h : Mat k r}
    (hh : h ∈ GV k r) :
    Integrable (fun x : Mt k r => Ψ (Matrix.of x) • X.σ (h * Matrix.of x) X.w) D.μG := by
  exact vint_lemma hc hs hh
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
