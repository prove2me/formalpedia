-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.inv_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:20.369402+00:00
-- url     : https://prove2.me/submissions/a1cbc37d-dcce-4d07-8fcc-9bb8717ae829

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_43.hex_b2.Thm_PositivityTheory_Rg_Ming_GermX_KO_det
import Theorems.hex_40.hex_10.Thm_PositivityTheory_Rg_Ming_GermX_transport
import Theorems.hex_ad.hex_c3.Thm_PositivityTheory_Rg_Ming_GermX_nabs_eq_one
import Theorems.hex_88.hex_16.Thm_PositivityTheory_Rg_Ming_GermX_om_one_left
import Theorems.hex_b6.hex_48.Thm_GlobalTheory_SmGL_nabs_eq_one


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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution (hb : BallSt) {r t : ℕ} (μ : kˣ →* ℂˣ) {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V)
    (π : Representation ℂ (GL (Fin (r + t)) k) W)
    (B : SB (Matrix (Fin (r + t)) (Fin r) k) →ₗ[ℂ] W →ₗ[ℂ] V) (hE : Equi μ σ π B) (w : W)
    (I : kˣ → Matrix (Fin (r + t)) (Fin r) k → SB (Matrix (Fin (r + t)) (Fin r) k))
    (hI : ∀ c x, (I c x).1 = (ballM c x).indicator (fun _ => (1 : ℂ)))
    {c : kˣ} (hc : valuation k (c : k) < 1)
    (hcS : ∀ h ∈ KO k (Fin (r + t)), h.val ∈ ballM c (1 : Matrix (Fin (r + t)) (Fin (r + t)) k) →
      h ∈ {h : GL (Fin (r + t)) k | π h w = w} ∩ {h | μ (Matrix.GeneralLinearGroup.det h) = 1})
    (c' : kˣ) (x : Matrix (Fin (r + t)) (Fin r) k) (hx : x ∈ ballM c (GlobalTheory.GodementJacquet.eMat k r t)) :
    B (I c' x) w = B (I c' (GlobalTheory.GodementJacquet.eMat k r t)) w := by
  obtain ⟨h, hK, hb1, hhe⟩ := transport hc hx
  have hmem := hcS h hK hb1
  have hw : π h w = w := hmem.1
  have hμh : μ (Matrix.GeneralLinearGroup.det h) = 1 := hmem.2
  have hn : nabs k (Matrix.GeneralLinearGroup.det h) = 1 := nabs_eq_one (KO_det hK)
  have hx' : (h⁻¹ : GL (Fin (r + t)) k).val * x = GlobalTheory.GodementJacquet.eMat k r t := by
    rw [← hhe, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hom : (I c' x).1 = om μ (1 : GL (Fin r) k) h (I c' (GlobalTheory.GodementJacquet.eMat k r t)).1 := by
    funext y
    rw [om_one_left μ h hμh hn, hI, hI]
    have hiff : (h⁻¹ : GL (Fin (r + t)) k).val * y ∈ ballM c' (GlobalTheory.GodementJacquet.eMat k r t) ↔
        y ∈ ballM c' x := by
      have key := ((hb k (r + t) r).1 c' x).2.2.2.2 h⁻¹ (inv_mem hK) 1 (one_mem _) y
      rw [Units.val_one, Matrix.mul_one, Matrix.mul_one, hx'] at key
      exact key
    by_cases hy : y ∈ ballM c' x
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.2 hy)]
    · have hy' : (h⁻¹ : GL (Fin (r + t)) k).val * y ∉ ballM c' (GlobalTheory.GodementJacquet.eMat k r t) :=
        fun h' => hy (hiff.1 h')
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  have key := hE 1 h (I c' (GlobalTheory.GodementJacquet.eMat k r t)) (I c' x) hom w
  rw [hw] at key
  simpa using key
end PositivityTheory.Rg.Ming.GermX
