-- Prove2me | solution 1 for GlobalTheory.T.ae_coefficients_common_zeros_simple
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:05:33.882213+00:00
-- url     : https://prove2.me/submissions/32ec2729-024f-4d66-9319-b59218a8f920

import Mathlib
import Definitions.hex_d5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeCoefficientsCommonZerosSimple
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_d6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeCoefficientsCommonZerosSimpleStatement
import Theorems.hex_bb.hex_07.Thm_GlobalTheory_ParamSard_ae_simple
import Theorems.hex_4f.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_KapPf_kappa_statement_holds
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_be.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_cd_cpt
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_hol_comp
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_9c.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_bchar_ne
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_20.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ortho_holds
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.ParamSard
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem exists_cell {r : ℕ} (X : Data E r) {x0 : Frame X.Ψ r} (ho : IsOrth X x0) :
    ∃ O : Set (Frame X.Ψ r), IsOpen O ∧ (∀ b ∈ Bor X.Ψ r, rmul x0 b ∈ O) ∧
      ∀ y ∈ O, ∃ z ∈ OmF X x0, ∃ b ∈ Bor X.Ψ r, y = rmul (cpt X x0 z) b ∧
      ∀ (L : Wt X.Ψ r) (w0 : Frame X.Ψ r → ℂ) (s : Fin (nd X) → Frame X.Ψ r → ℂ), IsBEq X L w0 →
        (∀ k, IsBEq X L (s k)) → w0 (cpt X x0 z) ≠ 0 →
        (fderiv ℂ (fun u : V (nd X) => (WithLp.toLp 2 fun k =>
          s k (cpt X x0 u) / w0 (cpt X x0 u) : V (nd X))) z).det ≠ 0 →
        (fderiv ℂ (fun u : V (nd X) => (WithLp.toLp 2 fun k =>
          s k (cpt X y u) / w0 (cpt X y u) : V (nd X))) 0).det ≠ 0 := by
  have hod : x0 ∈ X.dom := IW.orth_mem_dom X _ ho
  obtain ⟨Δ, zOf, bOf, hΔ, -, hz, -, hsplit, huniq⟩ := lu_holds r X x0 ho
  have hO : IsOpen {x | x ∈ X.dom ∧ Δ x ≠ 0} :=
    (FourierCoefficientDomain.isOpen_dom X).inter (isOpen_ne_fun hΔ.continuous continuous_const)
  refine ⟨{x | x ∈ X.dom ∧ Δ x ≠ 0}, hO, fun b hb => ?_, fun y hy => ?_⟩
  · have h0 := huniq 0 (IW.zero_mem_OmF X _ ho) b hb
    rw [IW.cpt_zero] at h0
    exact ⟨OntoS.dom_rmul X hod hb, h0.1⟩
  obtain ⟨h1, h2, h3⟩ := hsplit y hy.1 hy.2
  refine ⟨zOf y, h1, bOf y, h2, h3, fun L w0 s hw0 hs hwx hdet => ?_⟩
  have hcd := OntoB.cd_cpt X y
  set U : Set (V (nd X)) := cpt X y ⁻¹' {x | x ∈ X.dom ∧ Δ x ≠ 0} with hUd
  have hU : IsOpen U := hO.preimage hcd.continuous
  have h0U : (0 : V (nd X)) ∈ U := by
    show cpt X y 0 ∈ {x | x ∈ X.dom ∧ Δ x ≠ 0}
    rwa [IW.cpt_zero]
  set Φ : V (nd X) → V (nd X) := fun u => zOf (cpt X y u) with hΦdef
  have hΦ : DifferentiableOn ℂ Φ U :=
    hz.comp (hcd.differentiable (by simp)).differentiableOn fun _ h => h
  have hΦ0 : Φ 0 = zOf y := by
    show zOf (cpt X y 0) = _
    rw [IW.cpt_zero]
  have hJ : (fderiv ℂ Φ 0).det = bchar (kapW X) (bOf (cpt X y 0)) :=
    KapPf.kappa_statement_holds r X y x0 1 U Φ (fun u => bOf (cpt X y u)) hU hΦ
      (fun u hu => ⟨hu.1, (hsplit _ hu.1 hu.2).2.1, by
        rw [FundSetPf.lact_one]; exact (hsplit _ hu.1 hu.2).2.2⟩) 0 h0U
  have hJ0 : (fderiv ℂ Φ 0).det ≠ 0 := hJ ▸ OntoE.bchar_ne X _ (hsplit _ h0U.1 h0U.2).2.1
  have hΦd : DifferentiableAt ℂ Φ 0 := hΦ.differentiableAt (hU.mem_nhds h0U)
  have hnx : OmF X x0 ∈ 𝓝 (zOf y) := (OntoB.isOpen_OmF X x0).mem_nhds h1
  set F : V (nd X) → V (nd X) := fun u : V (nd X) =>
    (WithLp.toLp 2 fun k => s k (cpt X x0 u) / w0 (cpt X x0 u) : V (nd X)) with hF
  have hFd : DifferentiableAt ℂ F (zOf y) := by
    have hw : DifferentiableAt ℂ (fun u => w0 (cpt X x0 u)) (zOf y) :=
      (OntoB.hol_comp X x0 hw0.1).differentiableAt hnx
    have hsk : ∀ k, DifferentiableAt ℂ (fun u => s k (cpt X x0 u)) (zOf y) := fun k =>
      (OntoB.hol_comp X x0 (hs k).1).differentiableAt hnx
    rw [hF]
    refine (differentiableAt_piLp 2).2 fun k => ?_
    have := (hsk k).mul (hw.inv hwx)
    simp only [div_eq_mul_inv]
    exact this
  have hev : (fun u : V (nd X) => (WithLp.toLp 2 fun k =>
      s k (cpt X y u) / w0 (cpt X y u) : V (nd X))) =ᶠ[𝓝 0] F ∘ Φ := by
    filter_upwards [hU.mem_nhds h0U] with u hu
    obtain ⟨g1, g2, g3⟩ := hsplit _ hu.1 hu.2
    have g1' : cpt X x0 (zOf (cpt X y u)) ∈ X.dom := g1
    show _ = F (Φ u)
    rw [hF]
    show (WithLp.toLp 2 _ : V (nd X)) = WithLp.toLp 2 _
    congr 1
    funext k
    have a1 := (hs k).2 _ g1' _ g2
    have a2 := hw0.2 _ g1' _ g2
    rw [← g3] at a1 a2
    rw [a1, a2, mul_div_mul_left _ _ (OntoE.bchar_ne X L g2)]
  rw [hev.fderiv_eq, fderiv_comp 0 (by rwa [hΦ0]) hΦd, hΦ0]
  have : ((fderiv ℂ F (zOf y)).comp (fderiv ℂ Φ 0)).det =
      (fderiv ℂ F (zOf y)).det * (fderiv ℂ Φ 0).det := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_comp]
    rfl
  rw [this]
  exact mul_ne_zero hdet hJ0
end GlobalTheory.ParamSard
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.ParamSard
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) , ∀ᵐ t : Fin (nd X + 1) × Fin Xa.N → ℂ, let sf : Fin (nd X + 1) → Frame X.Ψ r → ℂ := fun i x => ∑ j, t (i, j) * Xa.w j x; ∀ x ∈ X.dom, sf 0 x ≠ 0 → (∀ k : Fin (nd X), sf k.succ x = 0) → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k => sf k.succ (cpt X x z) / sf 0 (cpt X x z) : V (nd X))) 0).det ≠ 0 := by
  intro E _ _ _ r X Xa
  have hsec : ∀ j, X.IsSec Xa.L (Xa.w j) := fun j => (Xa.w_van j).1.1.1
  choose O hO hOb hOc using fun x0 : {x0 // IsOrth X x0} => exists_cell X x0.2
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hae := (ae_ball_iff hT).2 fun (x0 : {x0 // IsOrth X x0}) (_ : x0 ∈ T) =>
    ae_simple (OmF X x0.1) (OntoB.isOpen_OmF X x0.1) (fun j u => Xa.w j (cpt X x0.1 u))
      fun j => OntoB.hol_comp X x0.1 (hsec j).1
  filter_upwards [hae] with t ht sf x hx h0 hk
  have hsf : ∀ i, IsBEq X Xa.L (sf i) := fun i =>
    ⟨DifferentiableOn.fun_sum fun j _ => (hsec j).1.const_mul _, fun y hy b hb => by
      simp only [sf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(hsec j).2.1 y hy b hb]; ring⟩
  have hxU : x ∈ ⋃ i ∈ T, O i := by
    rw [hTU]
    obtain ⟨x1, h1, b, hb, rfl⟩ := ortho_holds r X x hx
    exact Set.mem_iUnion.2 ⟨⟨x1, h1⟩, hOb _ b hb⟩
  obtain ⟨x0, hx0, hxO⟩ := Set.mem_iUnion₂.1 hxU
  obtain ⟨z, hz, b, hb, hxe, hmain⟩ := hOc x0 x hxO
  have hz' : cpt X x0.1 z ∈ X.dom := hz
  have hval : ∀ i, sf i x = bchar Xa.L b * sf i (cpt X x0.1 z) := fun i => by
    rw [← (hsf i).2 _ hz' b hb, ← hxe]
  have h0' : sf 0 (cpt X x0.1 z) ≠ 0 := right_ne_zero_of_mul (hval 0 ▸ h0)
  have hk' : ∀ k : Fin (nd X), sf k.succ (cpt X x0.1 z) = 0 := fun k =>
    (mul_eq_zero.1 (hval k.succ ▸ hk k)).resolve_left (OntoE.bchar_ne X _ hb)
  exact hmain Xa.L (sf 0) (fun k => sf k.succ) (hsf 0) (fun k => hsf k.succ) h0'
    (ht x0 hx0 z hz h0' hk')
end GlobalTheory.ParamSard
end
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) , ∀ᵐ t : Fin (nd X + 1) × Fin Xa.N → ℂ, let sf : Fin (nd X + 1) → Frame X.Ψ r → ℂ := fun i x => ∑ j, t (i, j) * Xa.w j x; ∀ x ∈ X.dom, sf 0 x ≠ 0 → (∀ k : Fin (nd X), sf k.succ x = 0) → (fderiv ℂ (fun z : V (nd X) => (WithLp.toLp 2 fun k => sf k.succ (cpt X x z) / sf 0 (cpt X x z) : V (nd X))) 0).det ≠ 0 := by
  first | exact @GlobalTheory.ParamSard.main | exact GlobalTheory.ParamSard.main | (intros; apply GlobalTheory.ParamSard.main <;> assumption)
