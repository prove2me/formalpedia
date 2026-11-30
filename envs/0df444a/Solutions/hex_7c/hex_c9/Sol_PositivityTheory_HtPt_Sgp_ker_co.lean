-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.ker_co
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:45:16.155237+00:00
-- url     : https://prove2.me/submissions/23f7dc46-7a43-4c76-8251-577ba05c47a8

import Mathlib
import Definitions.hex_af.hex_cd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAt0
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Theorems.hex_02.hex_9d.Thm_PositivityTheory_HtPt_Sgp_cz_apply
import Theorems.hex_b0.hex_b8.Thm_PositivityTheory_HtPt_Sgp_co_apply
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT


section
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
namespace PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
private theorem natCast_dvd_iff_dvd_basis_repr (p : ℕ) (y : 𝓞 E) :
    (p : 𝓞 E) ∣ y ↔ ∀ k, (p : ℤ) ∣ (RingOfIntegers.basis E).repr y k := by
  constructor
  · rintro ⟨z, rfl⟩ k
    have : (p : 𝓞 E) * z = (p : ℤ) • z := by simp [zsmul_eq_mul]
    rw [this, map_zsmul]
    simp
  · intro h
    choose c hc using h
    refine ⟨∑ k, c k • RingOfIntegers.basis E k, ?_⟩
    conv_lhs => rw [← (RingOfIntegers.basis E).sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hc k]
    simp [zsmul_eq_mul, mul_assoc]
variable {R : Type} [CommRing R]
variable {σ : 𝓞 E →+* R} {s : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → R}
variable {C : Type} [Field C] [Algebra R C]
end PositivityTheory.HtPt.Sgp
end
end

set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution (p : ℕ) : (co (E := E) (n := n) p).ker = (mkH p).ker := by
  ext x
  simp only [AddMonoidHom.mem_ker, funext_iff, co_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, cz_apply]
  show _ ↔ ∀ i, mkN p x i = 0
  simp only [mkN, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, natCast_dvd_iff_dvd_basis_repr]
  constructor
  · intro h i k; exact h (i, k)
  · intro h m; exact h m.1 m.2
end PositivityTheory.HtPt.Sgp
