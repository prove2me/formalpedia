-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:51:34.368209+00:00
-- url     : https://prove2.me/submissions/9dde8b2e-eb3e-4e16-94f4-0ecfc1db49be

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_1f.hex_69.Thm_PositivityTheory_Rg_Ming_GermX_volM_ballM_ne_zero
import Theorems.hex_83.hex_29.Thm_PositivityTheory_Rg_Ming_GermX_integral_ind
import Theorems.hex_f4.hex_35.Thm_PositivityTheory_Rg_Ming_GermX_nbhd
import Theorems.hex_0d.hex_26.Thm_PositivityTheory_Rg_Ming_GermX_mem_ballM_self
import Theorems.hex_8b.hex_b1.Thm_PositivityTheory_Rg_Ming_GermX_inv_ball
import Theorems.hex_01.hex_6a.Thm_PositivityTheory_Rg_Ming_GermX_decomp_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming
open PositivityTheory.Rg.Ming.GermX
namespace PositivityTheory.Rg.Ming
theorem _root_.solution (hb : BallSt) : GermSt := by
  intro k _ _ _ _ _ _ ν hν r t μ V _ _ W _ _ σ π B hμ hπ hE w
  set e := GlobalTheory.GodementJacquet.eMat k r t with he
  have hdet : Continuous (Matrix.GeneralLinearGroup.det : GL (Fin (r + t)) k → kˣ) := by
    rw [Units.continuous_iff]
    constructor
    · exact Units.continuous_val.matrix_det
    · exact Units.continuous_coe_inv.matrix_det
  have hopen : IsOpen {h : GL (Fin (r + t)) k | μ (Matrix.GeneralLinearGroup.det h) = 1} := by
    have h0 := hμ.preimage hdet
    convert h0 using 1
    ext h
    simp [MonoidHom.mem_ker]
  have hS : ({h : GL (Fin (r + t)) k | π h w = w} ∩ {h | μ (Matrix.GeneralLinearGroup.det h) = 1}) ∈
      𝓝 (1 : GL (Fin (r + t)) k) :=
    Filter.inter_mem ((hπ w).mem_nhds (by simp)) (hopen.mem_nhds (by simp))
  obtain ⟨c, hc, hcS⟩ := nbhd hb _ hS
  let I : kˣ → Matrix (Fin (r + t)) (Fin r) k → SB (Matrix (Fin (r + t)) (Fin r) k) :=
    fun c x => ⟨(ballM c x).indicator (fun _ => (1 : ℂ)), ((hb k (r + t) r).1 c x).2.2.1⟩
  have hI : ∀ c x, (I c x).1 = (ballM c x).indicator (fun _ => (1 : ℂ)) := fun _ _ => rfl
  have hmin : ∀ a b : kˣ, ∃ d : kˣ, valuation k (d : k) ≤ valuation k (a : k) ∧
      valuation k (d : k) ≤ valuation k (b : k) := by
    intro a b
    rcases le_total (valuation k (a : k)) (valuation k (b : k)) with hab | hab
    · exact ⟨a, le_rfl, hab⟩
    · exact ⟨b, hab, le_rfl⟩
  refine ⟨(((volM ν (Fin (r + t)) (Fin r) (ballM c e)).toReal : ℂ))⁻¹ • B (I c e) w, c, fun Φ hΦ => ?_⟩
  obtain ⟨c₀, hc₀⟩ := (hb k (r + t) r).2.2 Φ
  obtain ⟨c₁, hc₁⟩ := (hb k (r + t) r).2.2 (I c e)
  obtain ⟨c', hc'a, hc'b⟩ := hmin c₀ c₁
  obtain ⟨S, hS1, hS2⟩ := hc₀ c' hc'a
  obtain ⟨S', hS1', hS2'⟩ := hc₁ c' hc'b
  have hA : ∀ x ∈ ballM c e, B (I c' x) w = B (I c' e) w :=
    fun x hx => inv_ball hb μ σ π B hE w I hI hc hcS c' x hx
  have hSR : ∀ x ∈ S, x ∈ ballM c e := fun x hx => hΦ x (hS1 x hx x (mem_ballM_self c' x)).2
  have hSR' : ∀ x ∈ S', x ∈ ballM c e := by
    intro x hx
    have hne := (hS1' x hx x (mem_ballM_self c' x)).2
    by_contra hn
    apply hne
    rw [hI, Set.indicator_of_notMem hn]
  have h1 := decomp_smul ν hν B w I hI c' e (ballM c e) hA Φ S hSR hS2
  have h2 := decomp_smul ν hν B w I hI c' e (ballM c e) hA (I c e) S' hSR' hS2'
  have h3 : ∫ y, (I c e).1 y ∂volM ν (Fin (r + t)) (Fin r) =
      ((volM ν (Fin (r + t)) (Fin r) (ballM c e)).toReal : ℂ) := integral_ind ν c e
  rw [h3] at h2
  have hv' : ((volM ν (Fin (r + t)) (Fin r) (ballM c' e)).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (volM_ballM_ne_zero ν hν c' e)
  have hvc : ((volM ν (Fin (r + t)) (Fin r) (ballM c e)).toReal : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (volM_ballM_ne_zero ν hν c e)
  have hBce : B (I c e) w = (((volM ν (Fin (r + t)) (Fin r) (ballM c' e)).toReal : ℂ)⁻¹ *
      ((volM ν (Fin (r + t)) (Fin r) (ballM c e)).toReal : ℂ)) • B (I c' e) w := by
    rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hv', one_smul]
  have hBΦ : B Φ w = (((volM ν (Fin (r + t)) (Fin r) (ballM c' e)).toReal : ℂ)⁻¹ *
      ∫ y, Φ.1 y ∂volM ν (Fin (r + t)) (Fin r)) • B (I c' e) w := by
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hv', one_smul]
  rw [hBΦ, hBce, smul_smul, smul_smul]
  congr 1
  field_simp
end PositivityTheory.Rg.Ming
