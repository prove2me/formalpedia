-- Prove2me | solution 1 for GlobalTheory.TwistCharRat.char_eq_one_of_rat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:49:11.177732+00:00
-- url     : https://prove2.me/submissions/a62ee1c4-3452-44e6-b71f-c9acfd3ff7ce

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_6f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergTermsPermutedRationalUnitary
import Definitions.hex_f1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittTowerRestrictionWeilCharacterRationalEqOne
import Theorems.hex_88.hex_0e.Thm_GlobalTheory_MixModel_actO_eq
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_7e.hex_ed.Thm_GlobalTheory_T_thetaRestrictIsotropicQuotient_wittTower_properties
import Theorems.hex_65.hex_f5.Thm_GlobalTheory_TwistCharRat_symplOH_add_right
import Theorems.hex_0f.hex_1a.Thm_GlobalTheory_TwistCharRat_symplOH_isoPart_midPart
import Theorems.hex_4b.hex_33.Thm_GlobalTheory_TwistEquiRat_integral_mul_left
import Theorems.hex_c1.hex_06.Thm_GlobalTheory_TwistEquiRat_isoPart_add
import Theorems.hex_23.hex_03.Thm_GlobalTheory_TwistEquiRat_ratW_eq_isoPart
import Theorems.hex_d2.hex_78.Thm_GlobalTheory_TwistEquiRat_symplOH_isoPart
import Theorems.hex_0f.hex_6a.Thm_GlobalTheory_WeilRat_om_rat_actO
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwistCharRat
local infixl:70 " ⬝ " => HMul.hMul
variable {D : D7}
set_option maxHeartbeats 1000000
theorem res_om_rat {V V' W : HSp D} {r : ℕ} {C : Matrix (Fin V.rank) (Fin r) D.host.E}
    {B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E} (hs : IsIsoSplit V V' C B) {ψ : AddChar (AF D.host.F) ℂ}
    {χS χT : (AE D)ˣ →* Circle} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} (hω : IsWeilDatumO ψ V W χS χT ω)
    {μ : Measure (Mx D W.rank r)} {𝓨 : Set (Mx D W.rank r)} (hμ : IsCovolOne (ratMx D W.rank r) μ 𝓨)
    {γ : GA D W} (hγ : γ ∈ GQ W) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f) (x : WO V' W) :
    res V V' W C B μ 𝓨 (ω (1, γ) f) x = res V V' W C B μ 𝓨 f (Formalism.L2.Theta.mt W γ⁻¹ ⬝ x) := by
  have hrat := GlobalTheory.WeilRat.om_rat_actO D ψ hω.std V W χS χT ω hω 1 (one_mem _) γ hγ f hf
  have hact : ∀ w : WO V W, actO V W 1 γ w = Formalism.L2.Theta.mt W γ ⬝ w := by
    intro w
    rw [GlobalTheory.MixModel.actO_eq, inv_one, GlobalTheory.MixModel.mt_one, Matrix.mul_one]
  have hQP : Formalism.L2.Theta.mt W γ * Formalism.L2.Theta.mt W γ⁻¹ = 1 := GlobalTheory.MixModel.mt_mul_inv W γ
  have hPQ : Formalism.L2.Theta.mt W γ⁻¹ * Formalism.L2.Theta.mt W γ = 1 := GlobalTheory.MixModel.mt_inv_mul W γ
  have hpt : ∀ a, ω (1, γ) f (isoPart V W C a + midPart V V' W B x) =
      f (isoPart V W C (Formalism.L2.Theta.mt W γ⁻¹ ⬝ a) + midPart V V' W B (Formalism.L2.Theta.mt W γ⁻¹ ⬝ x)) := by
    intro a
    rw [← hrat, hact]
    refine congrArg (ω (1, γ) f) ?_
    show a ⬝ (((adj D C * V.gram).map (incA D)) : Mx D r V.rank) +
        x ⬝ (((V'.gram⁻¹ * adj D B * V.gram).map (incA D)) : Mx D V'.rank V.rank) =
      Formalism.L2.Theta.mt W γ ⬝ (Formalism.L2.Theta.mt W γ⁻¹ ⬝ a ⬝ (((adj D C * V.gram).map (incA D)) : Mx D r V.rank) +
        Formalism.L2.Theta.mt W γ⁻¹ ⬝ x ⬝ (((V'.gram⁻¹ * adj D B * V.gram).map (incA D)) : Mx D V'.rank V.rank))
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP,
      Matrix.one_mul, Matrix.one_mul]
  show ∫ a in 𝓨, ω (1, γ) f (isoPart V W C a + midPart V V' W B x) ∂μ =
    ∫ a in 𝓨, f (isoPart V W C a + midPart V V' W B (Formalism.L2.Theta.mt W γ⁻¹ ⬝ x)) ∂μ
  simp only [hpt]
  have hper : ∀ q ∈ GlobalTheory.MixModel.ratMx D W.rank r, ∀ a,
      f (isoPart V W C (q + a) + midPart V V' W B (Formalism.L2.Theta.mt W γ⁻¹ ⬝ x)) =
        f (isoPart V W C a + midPart V V' W B (Formalism.L2.Theta.mt W γ⁻¹ ⬝ x)) := by
    intro q hq a
    obtain ⟨q₀, rfl⟩ := hq
    have e3 : (incA D).toAddMonoidHom.mapMatrix q₀ = q₀.map (incA D) := rfl
    rw [e3, GlobalTheory.TwistEquiRat.isoPart_add, add_assoc, ← GlobalTheory.TwistEquiRat.ratW_eq_isoPart, hf.quasi,
      GlobalTheory.TwistEquiRat.ratW_eq_isoPart, symplOH_add_right, GlobalTheory.TwistEquiRat.symplOH_isoPart V W C hs.frame,
      symplOH_isoPart_midPart V V' W C B hs, add_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
  exact GlobalTheory.TwistEquiRat.integral_mul_left μ 𝓨 hμ _ _ ((GlobalTheory.MixModel.mem_GQ_iff W γ⁻¹).1 (inv_mem hγ))
    ((GlobalTheory.MixModel.mem_GQ_iff W γ).1 hγ) hPQ hQP
    (fun a => f (isoPart V W C a + midPart V V' W B (Formalism.L2.Theta.mt W γ⁻¹ ⬝ x))) hper
end GlobalTheory.TwistCharRat
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistCharRat
local infixl:70 " ⬝ " => HMul.hMul
variable {D : D7}
theorem solution : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.IsIsoSplit V V' C B → ∀ (ψ : AddChar (AF D.host.F) ℂ) (χS χT χS' χT' : (AE D)ˣ →* Circle) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (ω' : GA D V' × GA D W →* Module.End ℂ (WO V' W → ℂ)), IsWeilDatumO ψ V W χS χT ω → IsWeilDatumO ψ V' W χS' χT' ω' → ∀ (μ : Measure (Mx D W.rank r)) (𝓨 : Set (Mx D W.rank r)), IsCovolOne (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.ratMx D W.rank r) μ 𝓨 → ∀ c : GA D W →* Circle, (∀ h f, IsThetaFunO ψ V W f → GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 (ω (1, h) f) = (c h : ℂ) • ω' (1, h) (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 f)) → ∀ γ ∈ GQ W, c γ = 1 := by
  intro D V V' W r C B hs ψ χS χT χS' χT' ω ω' hω hω' μ 𝓨 hμ c hc γ hγ
  obtain ⟨hall, f₀, hf₀, hne⟩ := GlobalTheory.T.thetaRestrictIsotropicQuotient_wittTower_properties D V V' W r C B hs ψ hω.std μ 𝓨 hμ
  obtain ⟨x, hx⟩ : ∃ x, res V V' W C B μ 𝓨 f₀ x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  have hres : IsThetaFunO ψ V' W (res V V' W C B μ 𝓨 f₀) := ((hall f₀ hf₀).2.1)
  have h1 := congrFun (hc γ f₀ hf₀) (actO V' W 1 γ x)
  have hact : actO V' W 1 γ x = Formalism.L2.Theta.mt W γ ⬝ x := by
    rw [GlobalTheory.MixModel.actO_eq, inv_one, GlobalTheory.MixModel.mt_one, Matrix.mul_one]
  have hPQ : Formalism.L2.Theta.mt W γ⁻¹ * Formalism.L2.Theta.mt W γ = 1 := GlobalTheory.MixModel.mt_inv_mul W γ
  have h2 := GlobalTheory.WeilRat.om_rat_actO D ψ hω'.std V' W χS' χT' ω' hω' 1 (one_mem _) γ hγ _ hres x
  rw [Pi.smul_apply, h2, res_om_rat hs hω hμ hγ hf₀, hact, ← Matrix.mul_assoc, hPQ, Matrix.one_mul,
    smul_eq_mul] at h1
  have h3 : (c γ : ℂ) = 1 := by
    have := mul_right_cancel₀ hx (h1.symm.trans (one_mul _).symm)
    exact this
  exact Circle.ext (by simpa using h3)
