-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.CData.count_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:37.596293+00:00
-- url     : https://prove2.me/submissions/041c8077-fa6c-4cba-808b-e1efcd6b594b

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_e9.hex_4a.Thm_P2M_Formalism_MainNotions_BridgeLemma_CData___one_0f8412d7afb0
import Theorems.hex_9e.hex_46.Thm_Formalism_MainNotions_BridgeLemma_CData_Ds_nonneg
import Theorems.hex_a9.hex_fc.Thm_Formalism_MainNotions_BridgeLemma_CData_vol_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ef.hex_f9.Thm_Formalism_HermitianLatticeCounting_Final_S7_diagSplit
import Theorems.hex_91.hex_50.Thm_Formalism_HermitianLatticeCounting_Final_S7_traceDiag
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
open Classical
namespace Formalism.MainNotions.BridgeLemma.CData
theorem _root_.solution {c₁ A₁ c' : ℝ} {n₁ : ℕ}
    (hFS : ∀ (n f : ℕ) (D Ds pr E₁ E₂ : ℝ), n₁ ≤ n → 1 ≤ f → 0 ≤ D → 0 ≤ Ds → pr ≤ 1 →
      1 - Real.exp (-(c₁ * n * f * Real.log n)) ≤ pr →
      |E₁| ≤ A₁ * Real.exp (-(c₁ * n * f * Real.log n)) * Ds →
      |E₂| ≤ A₁ * Real.exp (-((n : ℝ) ^ 2 * f)) * D →
      D = Ds * pr + E₁ + E₂ → |D - Ds| ≤ Real.exp (-(c' * n * f * Real.log n)) * Ds)
    (hn : n₁ ≤ X.I.n) (hDS : ∀ v, IsDS (X.I.ε v) (X.lam v) (X.σ v)) (hw : ∀ v, ‖X.w v‖ = 1)
    (hp : X.I.IsPosType X.e)
    (hproj : ∀ T : X.L2 →L[ℂ] X.L2, X.IsOp T → IsStarProjection T ∧ FiniteDimensional ℂ (X.rg T) ∧
      Module.finrank ℂ (X.rg T) = X.I.Dcount X.σs X.μf X.fund X.R X.Re)
    (hT : X.OpExists) (hK : X.KernelDiag) (hV : X.FinVol) (hR : X.Regions c₁ A₁) : X.ConC c' := by
  obtain ⟨T, hT⟩ := hT
  obtain ⟨hP, hfd, hrk⟩ := hproj T hT
  have := hfd
  set F := stdOrthonormalBasis ℂ (X.rg T) with hF
  have hae := hK T hT hP _ F
  set Fn : Fin (Module.finrank ℂ (X.rg T)) → X.I.GA → ℂ := fun w => (((F w : X.rg T) : X.L2) : X.I.GA → ℂ) with hFn
  have horth : ∀ w w', (∫ x, star (Fn w x) * Fn w' x ∂X.μ) = if w = w' then 1 else 0 := by
    intro w w'
    have h1 := orthonormal_iff_ite.1 F.orthonormal w w'
    rw [Submodule.coe_inner, MeasureTheory.L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hFn, RCLike.inner_apply]
    rw [mul_comm]
    rfl
  have htr := Formalism.HermitianLatticeCounting.Final.S7.traceDiag X.I.GA _ X.μ Fn horth
  set S : X.I.GA → ℝ := fun x => ∑ w, ‖Fn w x‖ ^ 2 with hS
  have hSint : Integrable S X.μ := by
    refine integrable_finsetSum _ fun w _ => ?_
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  set k0 : ℝ := fdegAll X.I X.σ X.w * (X.e 1).re with hk0
  set K : X.I.GA → ℝ := fun x => k0 + (X.kerR x).re with hKdef
  have hsplit1 : ∀ᵐ x ∂X.μ, (X.kerD x).re = K x ∧ K x = S x := by
    filter_upwards [hae] with x hx
    have h2 : X.kerD x = X.φ (x⁻¹ * ((X.one' : X.I.GFset) : X.I.GA) * x) + X.kerR x :=
      hx.1.tsum_eq_add_tsum_ite X.one'
    have h3 : x⁻¹ * ((X.one' : X.I.GFset) : X.I.GA) * x = 1 := by
      show x⁻¹ * 1 * x = 1
      group
    rw [h3, X.φ_one hDS hw] at h2
    have h4 : (X.kerD x).re = K x := by
      rw [h2, Complex.add_re, Complex.re_ofReal_mul]
    refine ⟨h4, ?_⟩
    rw [← h4, hx.2, Complex.ofReal_re]
  have hKint : Integrable K X.μ := hSint.congr (hsplit1.mono fun x hx => hx.2.symm)
  have hKtot : ∫ x, K x ∂X.μ = X.Dc := by
    rw [integral_congr_ae (hsplit1.mono fun x hx => hx.2), htr, Fintype.card_fin, hrk]
    rfl
  obtain ⟨Mod, hM, hprob, hmod, hdeep⟩ := hR
  have : IsFiniteMeasure X.μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.2 hV⟩
  have hsp := Formalism.HermitianLatticeCounting.Final.S7.diagSplit X.I.GA X.μ K (fun x => (X.kerR x).re) Mod k0 hM hKint (fun x _ => rfl)
  have hE2 : ∫ x in Modᶜ, K x ∂X.μ = ∫ x in Modᶜ, (X.kerD x).re ∂X.μ :=
    integral_congr_ae (ae_restrict_of_ae (hsplit1.mono fun x hx => hx.1.symm))
  rw [hKtot, hE2] at hsp
  have hvol := X.vol_eq
  have hDs : X.Ds = k0 * X.μ.real Set.univ := by
    unfold Ds AutInst.Dstar
    rw [hvol, hk0]
    ring
  have hle : X.μ.real Mod ≤ X.μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have h0 : 0 ≤ X.μ.real Mod := measureReal_nonneg
  have hconv : ∀ c : ℝ, Real.exp (-c * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ)) =
      Real.exp (-(c * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) := fun c => by
    congr 1; ring
  unfold ConC
  rw [hconv]
  unfold ProbMod at hprob
  rw [hvol] at hprob
  by_cases hv0 : X.μ.real Set.univ = 0
  · refine hFS X.I.n X.I.f X.Dc X.Ds 1 _ _ hn (one_le_autInst_f X.I) (Nat.cast_nonneg _) (X.Ds_nonneg hp) le_rfl ?_ hmod hdeep ?_
    · have := Real.exp_pos (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ)))
      linarith
    · have hm0 : X.μ.real Mod = 0 := le_antisymm (hv0 ▸ hle) h0
      rw [hsp, hDs, hv0, hm0]
      ring
  · have hvpos : 0 < X.μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hv0)
    refine hFS X.I.n X.I.f X.Dc X.Ds (X.μ.real Mod / X.μ.real Set.univ) _ _ hn (one_le_autInst_f X.I) (Nat.cast_nonneg _)
      (X.Ds_nonneg hp) ((div_le_one hvpos).2 hle) ?_ hmod hdeep ?_
    · rw [le_div_iff₀ hvpos]
      exact hprob
    · rw [hsp, hDs]
      field_simp
end Formalism.MainNotions.BridgeLemma.CData
