-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.fam_degZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:37:32.116287+00:00
-- url     : https://prove2.me/submissions/72b6e761-3a55-4cd7-bdd0-41a276c004e6

import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Theorems.hex_04.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_ptsIntegral_neg
import Theorems.hex_48.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_one_homog
import Theorems.hex_fb.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_divSupp_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (I : AllFam) (hI : I.IsFamily) {P : Ideal (MRing (GlobalTheory κ))} {n : ℕ}
    (hP : IsArithVar P (n + 1)) (L : Fin n → HermLine (GlobalTheory κ)) (hL : ∀ j, IsSmoothHerm (L j))
    (B : HermLine (GlobalTheory κ)) (hB : IsSmoothHerm B) (hB0 : B.a = 0) :
    I Unit (GlobalTheory κ) P (n + 1) (Fin.snoc L B) = ptsIntegral P (pot L) fun z => Real.log (B.h z) := by
  obtain ⟨-, -, h3⟩ := hI Unit (GlobalTheory κ)
  have hP1 : (1 : MRing (GlobalTheory κ)) ∉ P := by
    intro h1
    have htop : P = ⊤ := (Ideal.eq_top_iff_one P).2 h1
    have h4 := hP.2.2.2
    rw [htop] at h4
    haveI : Subsingleton (MRing (GlobalTheory κ) ⧸ (⊤ : Ideal (MRing (GlobalTheory κ)))) :=
      Ideal.Quotient.subsingleton_iff.2 rfl
    rw [ringKrullDim_eq_bot_of_subsingleton] at h4
    exact WithBot.bot_ne_coe h4
  rw [h3 P n L B 1 0 hP hL hB (fun k => by rw [hB0]; simp) tele_one_homog hP1]
  unfold recR
  rw [tele_divSupp_one, finsum_mem_empty, zero_sub]
  unfold arInt
  have hln : logNorm B 1 = fun z => -Real.log (B.h z) := by
    funext z
    simp [logNorm, Real.log_inv]
  rw [hln, tele_ptsIntegral_neg, neg_neg]
  rfl
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
