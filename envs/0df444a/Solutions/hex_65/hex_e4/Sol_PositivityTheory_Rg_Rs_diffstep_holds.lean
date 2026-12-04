-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.diffstep_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:01:16.110905+00:00
-- url     : https://prove2.me/submissions/84d60acc-fd1c-4df5-9ed6-242ff7ed1744

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_b1.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNatCastConjMem
import Definitions.hex_59.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNormConjArchLe
import Definitions.hex_8c.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExpDivExpEq
import Theorems.hex_1d.hex_f8.Thm_PositivityTheory_Rg_Rs_diffstep_sum_update_sub
import Theorems.hex_95.hex_86.Thm_PositivityTheory_Rg_Rs_diffstep_siegel_of_sr
import Theorems.hex_83.hex_3e.Thm_PositivityTheory_Rg_Rs_diffstep_exp_div_exp_eq
import Theorems.hex_80.hex_ac.Thm_GroundTheory_Automorphic_AutomorphicForm_constantTerm_eq_setIntegral
import Theorems.hex_3c.hex_fe.Thm_GroundTheory_Automorphic_AutomorphicForm_unipGL_add
import Theorems.hex_0f.hex_6f.Thm_GroundTheory_Automorphic_AutomorphicForm_unipMeasure_unipFundamentalDomain
import Theorems.hex_54.hex_f6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_conjArch_mul_conjArch
import Theorems.hex_bc.hex_68.Thm_GroundTheory_Automorphic_CuspidalSpectrum_conj_unipGL_eq_archExp
import Theorems.hex_1e.hex_92.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_isCompact_superset_scaledUnipFD
import Theorems.hex_a0.hex_31.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInf_add_truncFin
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_89.hex_0f.Thm_GroundTheory_Automorphic_exists_finite_eq_natCast_mul
import Theorems.hex_e1.hex_f7.Thm_GroundTheory_Automorphic_infinite_mem_scaledInfSet
import Theorems.hex_41.hex_d8.Thm_GroundTheory_Automorphic_isAddFundamentalDomain_scaledUnipFD
import Theorems.hex_5b.hex_c0.Thm_GroundTheory_Automorphic_isCompact_scaledInfSet
import Theorems.hex_33.hex_49.Thm_GroundTheory_Automorphic_unipMeasure_scaledUnipFD
import Theorems.hex_20.hex_6a.Thm_PositivityTheory_Rg_Rs_diffstep_exists_natCast_conj_mem
import Theorems.hex_db.hex_81.Thm_PositivityTheory_Rg_Rs_diffstep_exists_norm_conjArch_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped NumberField.AdeleRing Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open diffstep
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : An.DiffStep := by
  intro K _ _ n φ m r hr hrn hN hB ω hω hωB t₀ Q hQ
  obtain ⟨U, hU, hlev⟩ := hN.level
  obtain ⟨M, hM, hMc⟩ := exists_natCast_conj_mem U hU hω hQ r
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_conjArch_le hω hωB hQ (Real.exp_pos (-t₀)) hr hrn
    (isCompact_scaledInfSet (K := K) M)
  obtain ⟨Q₀, C₂, hQ₀, hC₂, hlip⟩ := hN.lip (C₁ * Real.exp t₀)
  obtain ⟨C₃, hC₃⟩ := hB ω hω hωB t₀ (Q * Q₀) (hQ.mul hQ₀)
  set C₃' := max C₃ 0 with hC₃'
  have hC₃'0 : 0 ≤ C₃' := le_max_right _ _
  refine ⟨C₂ * C₁ * C₃', ?_⟩
  intro b hb x hx q hq
  set g := b * An.tor K x * q with hg
  set S := ∑ i ∈ Finset.range n, m i * An.sr x i with hS
  have hsieg := siegel_of_sr hx
  have hpt : ∀ X ∈ scaledUnipFD K n r M, ‖φ g - φ (unipGL X * g)‖ ≤
      C₂ * (C₁ * Real.exp (-An.sr x r)) * (C₃' * Real.exp S) := by
    intro X hX
    set Y := conjArch K n g (truncInf X) with hY
    have hYn : ‖Y‖ ≤ C₁ * Real.exp (-An.sr x r) := by
      have h := hC₁ b hb (fun i => Real.exp (x i)) (fun i => Real.exp_pos _) hsieg q hq (truncInf X)
        (fun p => rfl) (fun p => infinite_mem_scaledInfSet hM hX p)
      rw [exp_div_exp_eq hr hrn x] at h
      exact h
    have hYR : ‖Y‖ ≤ C₁ * Real.exp t₀ :=
      hYn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hx r])) hC₁0)
    obtain ⟨u, hu⟩ := hMc b hb (fun i => Real.exp (x i)) (fun i => Real.exp_pos _) q hq (truncFin X)
      (fun p => rfl) (fun p => exists_finite_eq_natCast_mul hM hX p)
    have hu' : g⁻¹ * unipGL (truncFin X) * g =
        finEmb K n ((u : AdelicGLn.integralFiniteGL K n) : AdelicGLn.FiniteAdelicGL K n) := hu
    have hdecomp : unipGL X * g = g * archExp Y * (g⁻¹ * unipGL (truncFin X) * g) := by
      rw [hY, ← conj_unipGL_eq_archExp g (truncInf X) (fun p => rfl)]
      conv_lhs => rw [← truncInf_add_truncFin X, unipGL_add]
      group
    have heq : φ (unipGL X * g) = φ (g * archExp Y) := by rw [hdecomp, hu', hlev]
    have hMg : ∀ q' ∈ Q₀, ‖φ (g * q')‖ ≤ C₃' * Real.exp S := by
      intro q' hq'
      have h := hC₃ b hb x hx (q * q') (Set.mul_mem_mul hq hq')
      rw [show g * q' = b * An.tor K x * (q * q') by rw [hg, mul_assoc]]
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hl := hlip g Y (C₃' * Real.exp S) (conjArch_mul_conjArch _ _ _) hYR hMg
    rw [norm_sub_rev, heq]
    calc _ ≤ C₂ * ‖Y‖ * (C₃' * Real.exp S) := hl
      _ ≤ _ := by gcongr
  have hD := isAddFundamentalDomain_scaledUnipFD (K := K) (n := n) (r := r) hM
  have hD1 := unipMeasure_scaledUnipFD (K := K) (n := n) (r := r) hM
  obtain ⟨Cc, hCc, hDC⟩ := exists_isCompact_superset_scaledUnipFD (K := K) (n := n) r hM
  have hint : IntegrableOn (fun X => φ (unipGL X * g)) (scaledUnipFD K n r M) (unipMeasure K n r) :=
    ((hN.cont.comp (continuous_unipGL.mul continuous_const)).continuousOn.integrableOn_compact
      hCc).mono_set hDC
  have hfin : unipMeasure K n r (scaledUnipFD K n r M) < ⊤ := by
    rw [hD1]
    exact ENNReal.one_lt_top
  have hct : An.ctn r φ g = ∫ X in scaledUnipFD K n r M, φ (unipGL X * g) ∂unipMeasure K n r := by
    rw [An.ctn, measureReal_def, unipMeasure_unipFundamentalDomain, ENNReal.toReal_one,
      Complex.ofReal_one, inv_one, one_mul]
    exact constantTerm_eq_setIntegral hN.left hD g
  have hdiff : φ g - An.ctn r φ g =
      ∫ X in scaledUnipFD K n r M, (φ g - φ (unipGL X * g)) ∂unipMeasure K n r := by
    have hconst : IntegrableOn (fun _ => φ g) (scaledUnipFD K n r M) (unipMeasure K n r) :=
      integrableOn_const hfin.ne enorm_ne_top
    rw [hct, integral_sub hconst hint, setIntegral_const, measureReal_def, hD1,
      ENNReal.toReal_one, one_smul]
  change ‖φ g - An.ctn r φ g‖ ≤ _
  rw [hdiff]
  refine (norm_setIntegral_le_of_norm_le_const hfin hpt).trans (le_of_eq ?_)
  rw [measureReal_def, hD1, ENNReal.toReal_one, mul_one, sum_update_sub hrn, ← hS, sub_eq_add_neg,
    Real.exp_add]
  ring
end PositivityTheory.Rg.Rs
