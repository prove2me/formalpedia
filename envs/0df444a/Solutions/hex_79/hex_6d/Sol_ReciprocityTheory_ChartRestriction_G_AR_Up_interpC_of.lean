-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.interpC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:06:48.601459+00:00
-- url     : https://prove2.me/submissions/13366454-d3e8-4d15-919b-9d3d8ad7dbcd

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Theorems.hex_a0.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_chi_ne_zero
import Theorems.hex_cd.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_poin_single
import Theorems.hex_2d.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_poin_zero
import Theorems.hex_fa.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_pnorm_orth
import Theorems.hex_a5.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_cfwM_smul
import Theorems.hex_f4.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_half_le
import Theorems.hex_b1.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_orth_mem_dom
import Theorems.hex_87.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IC_leviO_smul
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_4a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_siegelSpaceAlgebra_holds
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution (hP : PoinStatement (E := E)) (hK : KronHolPsiStatement (E := E))
    (hη : ∀ (r : ℕ) (X : Data E r) (Xa : ArchInM X), ∃ η : ℝ, 0 < η ∧ ∀ x0, IsOrth X x0 →
      ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
        2 * η * leviO X x0 (phla X Xa.L) z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
          (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ +
          leviO X x0 (fun x => (1 + Xa.c1 / Xa.a1) * Xa.ps0 x) z ξ) :
    InterpCStatement (E := E) := by
  intro r X Xa Fl hPD hmar hL hps hcusp hMH v
  obtain ⟨bb, m, hbb, hbm, hm⟩ := hmar
  obtain ⟨Cp, hCp⟩ := hps
  set t : ℝ := 1 + Xa.c1 / Xa.a1 with ht_def
  have ht : 0 < t := by have := Xa.frame_theta_const_pos; have := Xa.frame_theta_weight_pos; positivity
  have hta : Xa.c1 < t * Xa.a1 := by
    have ha := Xa.frame_theta_weight_pos
    rw [ht_def, add_mul, one_mul, div_mul_cancel₀ _ ha.ne']
    linarith
  set ψ : Frame X.Ψ r → ℝ := fun x => t * Xa.ps0 x with hψ
  have hψinv : IsInvFn X ψ := fun γ hγ x hx b hb => by simp only [hψ, Xa.potential_invariant γ hγ x hx b hb]
  have hsm : ∀ x0, IsOrth X x0 → ContDiffOn ℝ ∞ (fun z => Xa.ps0 (cpt X x0 z)) (OmF X x0) :=
    fun x0 ho => Xa.potential_smooth x0 (IC.orth_mem_dom X ho)
  have hψsm : ∀ x0, IsOrth X x0 → ContDiffOn ℝ ∞ (fun z => ψ (cpt X x0 z)) (OmF X x0) :=
    fun x0 ho => contDiffOn_const.mul (hsm x0 ho)
  have hψb : ∃ C : ℝ, ∀ x ∈ X.dom, ψ x ≤ C :=
    ⟨t * Cp, fun x hx => mul_le_mul_of_nonneg_left (hCp x hx) ht.le⟩
  have hmψ : ∃ bb m : ℝ, 4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 < bb ∧ bb < m ∧
      ∀ x0, IsOrth X x0 → ∀ z ∈ OmF X x0, ∀ ξ : Fin (nd X) → ℂ,
        m * leviRh X x0 z ξ ≤ leviO X x0 (phla X Xa.Fp) z ξ - leviDens X x0 z ξ -
          (nd X : ℝ) * leviO X x0 (phla X Xa.L) z ξ + leviO X x0 ψ z ξ := by
    refine ⟨bb, m, hbb, hbm, fun x0 ho z hz ξ => ?_⟩
    have hca : ContDiffAt ℝ 2 (fun w => Xa.ps0 (cpt X x0 w)) z :=
      ((hsm x0 ho).contDiffAt ((ExF.isOpen_OmF X x0).mem_nhds hz)).of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) from WithTop.coe_le_coe.2 le_top)
    rw [show leviO X x0 ψ z ξ = t * leviO X x0 Xa.ps0 z ξ from IC.leviO_smul X x0 Xa.ps0 t hca ξ]
    exact hm x0 ho z hz ξ
  have hQ : ∀ j, ∃ Q ∈ X.SSgt Xa.Fp Xa.c1, Q (Fl.xs j) ≠ 0 ∧ ∀ j', j' ≠ j → Q (Fl.xs j') = 0 := by
    intro j
    obtain ⟨x0, W, bb', F, P, γ0, ho, hW, hWl, hWψ, hbb', hF, hA, hBE, hPF, h0, hne, hz⟩ :=
      hK r X Xa Fl hPD ψ hψinv hψsm hψb hmψ (hη r X Xa) hL j
    obtain ⟨-, hbdd, -, hball, -⟩ := hP r X x0 ho hPD Xa.Fp W bb' hW hWl hbb' F P hF hA hBE hPF
    have hmode := hMH Xa.Fp (poin X Xa.Fp P) ψ (t * Xa.a1) hbdd.1 (IC.cfwM_smul X Xa.base_psi_weighted_cf ht)
      (by have := Xa.frame_theta_weight_pos; positivity) (fun ρ hρ hρ1 => by
        obtain ⟨C', hC'⟩ := hball ρ hρ hρ1
        refine ⟨C', fun x hx hox => ?_⟩
        rw [IC.pnorm_orth X Xa.Fp _ hox]
        refine (hC' x hx hox).trans (mul_le_mul' le_rfl ?_)
        exact iSup_mono fun z => iSup_mono fun _ => iSup_mono fun hzd => IC.half_le (hWψ _ hzd))
    refine ⟨poin X Xa.Fp P, ⟨⟨hbdd, fun ξ hξ x hx => hmode ξ hξ 0 ?_ x hx⟩,
      fun ξ hξ ν hν x hx => hmode ξ hξ ν (lt_of_le_of_lt hν hta) x hx⟩, ?_, fun j' hj' => ?_⟩
    · simp only [Pi.zero_apply, Finset.sum_const_zero]
      have := Xa.frame_theta_weight_pos; positivity
    · rw [IC.poin_single X Xa.Fp P _ h0 fun γ hγ hne' => hz γ hγ j (Or.inl hne')]
      exact mul_ne_zero (inv_ne_zero (IC.chi_ne_zero X Xa.Fp h0)) hne
    · exact IC.poin_zero X Xa.Fp P _ fun γ hγ => hz γ hγ j' (Or.inr hj')
  classical
  choose Q hQs hQne hQz using hQ
  obtain ⟨-, -, ⟨h0, hadd, hsmul⟩, -⟩ := siegelSpaceAlgebra_holds (E := E) r X Xa.Fp Xa.Fp Xa.c1
  set G : Fin Fl.δ → Frame X.Ψ r → ℂ := fun j => (Q j (Fl.xs j))⁻¹ • Q j with hG
  have hGs : ∀ j, G j ∈ X.SSgt Xa.Fp Xa.c1 := fun j => hsmul _ _ (hQs j)
  have hGv : ∀ j j', G j (Fl.xs j') = if j' = j then 1 else 0 := by
    intro j j'
    by_cases h : j' = j
    · subst h; simp [hG, hQne]
    · simp [hG, h, hQz j j' h]
  have hmem : ∀ s : Finset (Fin Fl.δ), ∑ j ∈ s, v j • G j ∈ X.SSgt Xa.Fp Xa.c1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hadd _ (hsmul _ _ (hGs a)) _ ih
  refine ⟨∑ j, v j • G j, hmem _, fun j => ?_⟩
  simp [Finset.sum_apply, hGv]
end ReciprocityTheory.ChartRestriction.G.AR.Up
