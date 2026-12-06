-- Prove2me | solution 1 for GlobalTheory.Shares.Low.exists_rel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:13:39.131537+00:00
-- url     : https://prove2.me/submissions/99984274-abf5-4399-9a17-2887f6fa31f0

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_cb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DomSubsetClosureIsGenFrame
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperpla
import Definitions.hex_fa.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaFormsNotSmallWhereCombinationsVanish
import Theorems.hex_4f.hex_92.Thm_GlobalTheory_GenFrame_subset_closure_forall_ne_zero
import Theorems.hex_d2.hex_a1.Thm_GlobalTheory_Shares_Low_exists_rel_coeff_zero_ne
import Theorems.hex_a4.hex_51.Thm_P2M_GlobalTheory_Shares_Low_continuous_eval__d367e2957849
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_ef.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_flag_domain_frames_connected
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Low
open MvPolynomial Filter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (Xa : ArchInM X)
theorem solution {K : Type} [Field K] (σ : K →+* ℂ) (hR : RelIn σ X Xa) (jj : Fin (nd X + 1) → Fin Xa.N) :
    ∃ (Q : MvPolynomial (Fin (nd X + 2)) K) (d : ℕ), (finSuccEquiv K (nd X + 1) Q).coeff 0 ≠ 0 ∧ Q.IsHomogeneous d ∧
      ∀ x ∈ X.dom, eval₂ σ (Fin.cons (Xa.et x * Xa.th1 x ^ (Xa.i * (Xa.g0 / 2)))
        (fun a => Xa.w (jj a) x ^ (2 * (Xa.i * (Xa.g0 / 2)))) : Fin (nd X + 2) → ℂ) Q = 0 := by
  obtain ⟨Q, d, hQ, hh, hv⟩ := hR.2 jj
  have hdense := GlobalTheory.GenFrame.subset_closure_forall_ne_zero (FourierCoefficientDomain.isOpen_dom X)
    (ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.flag_domain_frames_connected r X).isPreconnected (J := Bool) (fun b => cond b Xa.et Xa.th1)
    (fun b => by
      cases b
      · exact Xa.firstTheta_vanishes.1.1.1.1
      · exact Xa.et_sec.1)
    (fun b => by
      cases b
      · exact Xa.firstTheta_ne_zero
      · exact Xa.et_ne)
  obtain ⟨Q', d', h0, hh', hv'⟩ := exists_rel_coeff_zero_ne σ {x | x ∈ X.dom ∧ ∀ b : Bool, cond b Xa.et Xa.th1 x ≠ 0} _
    (fun x hx => mul_ne_zero (hx.2 true) (pow_ne_zero _ (hx.2 false))) d Q hQ hh (fun x hx => hv x hx.1)
  refine ⟨Q', d', h0, hh', fun x hx => ?_⟩
  set u : Fin (nd X + 2) → Frame X.Ψ r → ℂ := Fin.cons (fun x => Xa.et x * Xa.th1 x ^ (Xa.i * (Xa.g0 / 2)))
    fun a x => Xa.w (jj a) x ^ (2 * (Xa.i * (Xa.g0 / 2))) with hu
  have hcont : ContinuousOn (fun x => eval₂ σ (fun i => u i x) Q') X.dom := by
    refine (continuous_eval₂ σ Q').comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    refine Fin.cases ?_ (fun a => ?_) i
    · exact Xa.et_sec.1.continuousOn.mul (Xa.firstTheta_vanishes.1.1.1.1.continuousOn.pow _)
    · exact (Xa.w_van (jj a)).1.1.1.1.continuousOn.pow _
  have hz : eval₂ σ (fun i => u i x) Q' = 0 := by
    have h1 := ((hcont x hx).mono (fun y hy => hy.1 :
      {x | x ∈ X.dom ∧ ∀ b : Bool, cond b Xa.et Xa.th1 x ≠ 0} ⊆ X.dom)).mem_closure (t := {0}) (hdense hx)
      (fun y hy => hv' y hy)
    simpa using h1
  convert hz using 2
  funext i
  refine Fin.cases rfl (fun a => rfl) i
