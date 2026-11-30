-- Prove2me | solution 1 for GlobalTheory.CM.LieMetric.form_eq_pi_mul_hermForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:11:29.661068+00:00
-- url     : https://prove2.me/submissions/b7a53dc7-2637-41f2-a422-6035a887d968

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormEqPiMulHermForm
import Theorems.hex_9d.hex_d7.Thm_GlobalTheory_CM_LieMetric_form_eq_sum_sum
import Theorems.hex_ba.hex_b7.Thm_GlobalTheory_CM_LieMetric_hermForm_sum_sum
import Theorems.hex_1d.hex_e1.Thm_GlobalTheory_AHWeil_tangent_and_weil_of_isAH
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_8a.hex_0b.Thm_GlobalTheory_CM_LieMetric_hermForm_eq
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_a8.hex_09.Thm_GlobalTheory_UnifCompare_hermForm_eq
import Theorems.hex_5e.hex_3a.Thm_GlobalTheory_UnifDifferential_isDiff_of_isLieComb
import Theorems.hex_75.hex_d3.Thm_GlobalTheory_UnifDifferential_isDiff_prod
import Theorems.hex_cd.hex_27.Thm_GlobalTheory_UnifDifferential_isDiff_scale
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieMetric
namespace GlobalTheory.CM.LieMetric
theorem _root_.solution : ThetaUnifAV → Out.Laws → ∀ (K : Type) [Field K] [NumberField K] (P : Out.PolAV (Sp (𝓞 K))) (F : GenFib P) (h : HermFam K (Fin F.P₀.g → K)), F.IsHerm h → ∀ (s : K →+* ℂ) (Q : Out.PolAV (Sp ℂ)) (ψ : Q.A.left ⟶ F.P₀.A.left) (u : HolUnif Q.A Q.L Q.g) (Hm : Matrix (Fin Q.g) (Fin Q.g) ℂ) (χ : u.Λ → ℂ), IsPolFibre s F.P₀ Q ψ → u.IsAH Hm χ → ∀ (c c' : Fin F.P₀.g → K) (w w' : epsR K ⟶ F.P₀.A) (v v' : epsR ℂ ⟶ Q.A) (W W' : Fin Q.g → ℂ), IsLieComb c F.v w → IsLieComb c' F.v w' → IsVecOver s ψ w v → IsVecOver s ψ w' v' → u.IsDiff W v → u.IsDiff W' v' → h.form s c c' = Real.pi * hermForm Hm W' W := by
  intro hU _ K _ _ P F h H s Q ψ u Hm χ hQ hA c c' w w' v v' W W' hw hw' hv hv' hW hW'
  obtain ⟨Q₀, ψ₀, v₀, u₀, Hm₀, χ₀, W₀, a₀, b₀, c₀, d₀⟩ := H s
  obtain ⟨-, -, -, -, t1, -, -⟩ := AHWeil.tangent_and_weil_of_isAH hU Q _ u Hm χ hA
  choose x hx using fun i => (existsUnique_isVecOver hQ.2.1.1 (F.v i)).exists
  have hxt : ∀ i, IsTangent (x i) := fun i => (hx i).isTangent hQ.2.1 (F.basis.1 i)
  choose X hX using fun i => (t1 _ (hxt i)).exists
  have key : ∀ (c : Fin F.P₀.g → K) (w : epsR K ⟶ F.P₀.A) (v : epsR ℂ ⟶ Q.A) (W : Fin Q.g → ℂ), IsLieComb c F.v w →
      IsVecOver s ψ w v → u.IsDiff W v → W = ∑ i, s (c i) • X i := fun c w v W hw hv hW => by
    have h1 := (lieComb_baseChange K ℂ s _ _ ψ hQ.2.1 _ F.v w c x v hx hw).1 hv
    have h2 := UnifDifferential.isDiff_prod u (fun i => s (c i) • X i) _
      (fun i => Chart.isTan_scale (s (c i)) ((Chart.isTan_iff _).2 (hxt i)))
      (fun i => UnifDifferential.isDiff_scale u (hX i) (s (c i)))
    have h3 : IsTangent v := by
      rw [(Chart.isLieComb_iff _ x v).1 h1]
      exact (Chart.isTan_iff _).1 h2.1
    exact (t1 v h3).unique hW (UnifDifferential.isDiff_of_isLieComb _ _ _ _ u X x _ v hxt hX h1)
  rw [key c w v W hw hv hW, key c' w' v' W' hw' hv' hW', hermForm_sum_sum, form_eq_sum_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d₀, hermForm_eq hU a₀ hQ b₀ hA F.basis.1 c₀ (fun i => ⟨hx i, hX i⟩)]
  ring
end GlobalTheory.CM.LieMetric
