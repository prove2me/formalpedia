-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.ChordArithmetic.central_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:51:36.757586+00:00
-- url     : https://prove2.me/submissions/b704b3d9-5930-424a-b631-2e309c6e2bbc

import Definitions.hex_a7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTwA
import Definitions.hex_82.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PChordA
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_86.hex_0a.Thm_PositivityTheory_Rg_Rs_ExponentTwist_chiDet_aT
import Theorems.hex_37.hex_d9.Thm_PositivityTheory_Rg_Rs_ExponentTwist_splitCentre_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ChordArithmetic
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.ChordArithmetic
theorem _root_.solution {a : ℕ} (w e : ℂ) (h : e + w * a * (Module.finrank ℚ E : ℂ) = 0) (ψ : Sm E a)
    (hψ : ∀ (t : ℝ) m, ψ.1 (splitCentre E a t * m) = Complex.exp (e * t) * ψ.1 m) :
    ∀ (t : ℝ) m, (mulChi a (Model.absC E w) ψ).1 (splitCentre E a t * m) = (mulChi a (Model.absC E w) ψ).1 m := by
  intro t m
  rw [mulChi_apply, mulChi_apply, map_mul, Units.val_mul, hψ, ExponentTwist.splitCentre_eq, ExponentTwist.chiDet_aT le_rfl]
  have e1 : Complex.exp (e * t) * Complex.exp (w * a * (Module.finrank ℚ E : ℂ) * t) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    linear_combination (t : ℂ) * h
  linear_combination (ψ.1 m * ((chiDet a (Model.absC E w) m : ℂˣ) : ℂ)) * e1
end PositivityTheory.Rg.Rs.ChordArithmetic
