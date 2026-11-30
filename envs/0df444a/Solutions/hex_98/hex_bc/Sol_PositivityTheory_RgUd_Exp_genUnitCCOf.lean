-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.genUnitCCOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:49:12.340926+00:00
-- url     : https://prove2.me/submissions/7d4c8a79-a446-4d35-b1c4-5c09b6bacfaf

import Definitions.hex_58.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenUnitCCOf
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsQuotientOfSpehTypeProductIsL
import Definitions.hex_a8.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenericUnitary_NormEqOneOfValuationEqOne
import Definitions.hex_bf.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenericUnitary_IsGenericOfEquiv
import Theorems.hex_52.hex_51.Thm_PositivityTheory_RgUd_Exp_isGeneric_of_equiv
import Theorems.hex_5e.hex_a8.Thm_PositivityTheory_RgUd_Exp_unitCC_nu_neg
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_29.hex_b2.Thm_GlobalTheory_GenericUnitary_isUnitarisable_of_equiv
import Theorems.hex_06.hex_33.Thm_GlobalTheory_LocGL_IsLSeg_deg_eq
import Theorems.hex_b1.hex_0f.Thm_GlobalTheory_LocGL_IsZSeg_deg_eq
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_LocGL_exists_smooth_hasCentralChar
import Theorems.hex_08.hex_a7.Thm_GlobalTheory_isLSeg_nu
import Theorems.hex_4e.hex_e1.Thm_PositivityTheory_RgUd_Exp_Rpow_norm_eq_nabs_rpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Exp
theorem _root_.solution : GenUnitCCOf := by
  unfold GenUnitCCOf GenUnitCC
  intro hE hZ k _ _ _ _ _ N V _ _ π hs hi hu hg
  obtain ⟨h, Δ, x, hd, -, hL, ⟨φ⟩⟩ := hZ k N V π hs hi hg
  have hiP : (prodIrr x hd).IsIrreducible := GlobalTheory.Parabolic.isIrreducible_of_equiv φ hi
  have huP : IsUnitarisable (prodIrr x hd) := GlobalTheory.GenericUnitary.isUnitarisable_of_equiv φ hu
  have hgP : IsGeneric (prodIrr x hd) := isGeneric_of_equiv hg φ
  have hpos : ∀ j, 0 < (x j).1 := fun j => by
    rw [← (hL j).deg_eq]
    exact Nat.mul_pos (Δ j).len_pos (Δ j).d_pos
  have key : ∀ j, ∃ s : ℝ, |s| < 1 / 2 ∧ UOrder.UnitCC ((x j).nu ((-s : ℝ) : ℂ)).rep := fun j => by
    obtain ⟨ω, hωs, hω⟩ := exists_smooth_hasCentralChar (x j).2.rep.smooth (x j).2.rep.irr
    obtain ⟨t, ht⟩ := Rpow.norm_eq_nabs_rpow k ω hωs
    have hn0 : ((x j).1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos j).ne'
    have hn : ∀ z, ‖(ω z : ℂ)‖ = nabs k z ^ (((x j).1 : ℝ) * (t / (x j).1)) := fun z => by
      rw [ht z, mul_div_cancel₀ t hn0]
    exact ⟨t / (x j).1, hE k h N x hd hiP huP hgP j ω (t / (x j).1) (hpos j) hω hn,
      unitCC_nu_neg (x j) ω hω _ hn⟩
  choose s hs hU using key
  refine ⟨h, fun j => (x j).nu ((-s j : ℝ) : ℂ), fun j => (Δ j).nu ((-s j : ℝ) : ℂ), s,
    fun j => GlobalTheory.isLSeg_nu (hL j) _, hU, hs, ?_⟩
  have hfun : (fun j => ((x j).nu ((-s j : ℝ) : ℂ)).nu (s j)) = x := funext fun j => by
    rw [IrrGL.nu_nu, Complex.ofReal_neg, neg_add_cancel, IrrGL.nu_zero]
  have aux : ∀ y : Fin h → IrrGL k, y = x → ∃ hd' : ∑ j, (y j).1 = N, Nonempty (π.Equiv (prodIrr y hd')) := by
    rintro y rfl
    exact ⟨hd, ⟨φ⟩⟩
  exact aux (fun j => ((x j).nu ((-s j : ℝ) : ℂ)).nu (s j)) hfun
end PositivityTheory.RgUd.Exp
