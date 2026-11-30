-- Prove2me | solution 1 for GlobalTheory.Ex.Arch.Dict.analyticDictionary_isPoint_period_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:44:26.753054+00:00
-- url     : https://prove2.me/submissions/3d5d5313-e442-4831-ab43-b7e7ab166817

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AnalyticDictionaryIsPointPeriodOrigin
import Theorems.hex_ba.hex_27.Thm_GlobalTheory_AnArc_ah_add
import Theorems.hex_e3.hex_77.Thm_GlobalTheory_AnArc_ah_ne_zero
import Theorems.hex_88.hex_da.Thm_GlobalTheory_AnArc_e_neg_div
import Theorems.hex_6a.hex_ab.Thm_P2M_GlobalTheory_Ex_NumD___add_84e84f39bbbc
import Theorems.hex_71.hex_b7.Thm_ReciprocityTheory_PGsh_Ainf_c_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] {N : NumD ℂ} {B : AnArc O} (d : Dict N B)
namespace GlobalTheory.Ex.Arch
namespace Dict
theorem _root_.solution (la : B.La) : d.IsPt (B.P0 la) (N.io (d.eX la.y)) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [NumD.io_b, d.c_eq, AnArc.degeneratingTori_basePeriodMap_snd, d.ab.1, (d.ab.2.2.1 _).mpr la.l.2, mul_one]
  · rw [NumD.io_s, AnArc.degeneratingTori_basePeriodMap_snd, AnArc.degeneratingTori_basePeriodMap_fst_apply, sub_eq_add_neg, AnArc.e_add, AnArc.e_add,
      AnArc.e_intCast, AnArc.e_neg_div, Complex.exp_neg, mul_one]
    have h1 := congrArg Units.val (N.ψ_add (d.eX la.y) (d.eX x))
    have h2 := congrArg Units.val (d.ψ_eq (la.y + x))
    have h3 := B.psi_add la.y x
    have h4 := congrArg Units.val (d.ψ_eq la.y)
    have h5 := congrArg Units.val (d.ψ_eq x)
    have h6 := d.ab.2.2.2.2.1 la.l (B.ct la.y + B.ct x)
    have h7 := d.ab.2.2.2.2.1 la.l (B.ct la.y)
    have h8 := B.ah_add la.l (B.ct la.y) (B.ct x)
    push_cast at h1 h2 h4 h5
    rw [map_add d.eX, map_add B.ct] at h2
    rw [show B.ct la.y + B.ct x + (la.l : Fin B.gB → ℂ) = B.ct x + (B.ct la.y + la.l) by abel] at h6
    have key : ((N.τ (d.eX la.y) (d.eX x) : ℂ) * d.fr (B.ct x + (B.ct la.y + la.l)) *
          Complex.exp (Real.pi * B.H (B.ct x) la.l) -
        eTwoPi (B.T la.y x) * d.fr (B.ct x) * d.fr (B.ct la.y + la.l)) *
        ((N.ψ (d.eX la.y) : ℂ) * N.ψ (d.eX x) * B.ah la.l (B.ct la.y)) = 0 := by
      linear_combination
        (-((d.fr (B.ct x + (B.ct la.y + la.l)) : ℂ) * Complex.exp (Real.pi * B.H (B.ct x) la.l) *
            B.ah la.l (B.ct la.y))) * h1
        - (N.ψ (d.eX la.y + d.eX x) : ℂ) * d.fr (B.ct x + (B.ct la.y + la.l)) * h8
        - (N.ψ (d.eX la.y + d.eX x) : ℂ) * h6 + h2 + h3
        - (B.psi la.y : ℂ) * eTwoPi (B.T la.y x) * h5
        - (N.ψ (d.eX x) : ℂ) * d.fr (B.ct x) * eTwoPi (B.T la.y x) * h4
        + (N.ψ (d.eX la.y) : ℂ) * N.ψ (d.eX x) * d.fr (B.ct x) * eTwoPi (B.T la.y x) * h7
    have hne : ((N.ψ (d.eX la.y) : ℂ) * N.ψ (d.eX x) * B.ah la.l (B.ct la.y)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (B.ah_ne_zero _ _)
    have hD := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)
    have hQ : Complex.exp (Real.pi * B.H (B.ct x) la.l) ≠ 0 := Complex.exp_ne_zero _
    calc (N.τ (d.eX la.y) (d.eX x) : ℂ) * d.fr (B.ct x + (B.ct la.y + la.l))
        = (N.τ (d.eX la.y) (d.eX x) : ℂ) * d.fr (B.ct x + (B.ct la.y + la.l)) *
            Complex.exp (Real.pi * B.H (B.ct x) la.l) * (Complex.exp (Real.pi * B.H (B.ct x) la.l))⁻¹ := by
          rw [mul_inv_cancel_right₀ hQ]
      _ = _ := by rw [hD]; ring
end Dict
end GlobalTheory.Ex.Arch
