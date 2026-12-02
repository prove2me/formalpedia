-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.pointsIntegral_degree_zero_eq_mongeAmpereIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:35.341629+00:00
-- url     : https://prove2.me/submissions/87b5baef-1c1f-4047-aefe-62b2abd40417

import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Theorems.hex_19.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ptsIntegral_eq_mInt
import Theorems.hex_19.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSectionOn_inv_one
import Theorems.hex_ba.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_inv
import Theorems.hex_3f.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_locDens_cons_congr
import Theorems.hex_fc.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNorm_inv_one
import Theorems.hex_48.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mInt_congr
import Theorems.hex_a8.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_germ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial ReciprocityTheory.AnForm.M
private theorem fin_cons_log_h_pot_eq_pot_fin_cons {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {n : ℕ} (C : HermLine ι) (L : Fin n → HermLine ι) :
    (Fin.cons (fun z => Real.log (C.h z)) (pot L) : Fin (n + 1) → ((Σ k, ι k) → ℂ) → ℝ) =
      pot (Fin.cons C L : Fin (n + 1) → HermLine ι) := by
  funext j z
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp [pot]
private theorem isSmoothHerm_fin_cons {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {n : ℕ} {C : HermLine ι} {L : Fin n → HermLine ι}
    (hC : IsSmoothHerm C) (hL : ∀ j, IsSmoothHerm (L j)) :
    ∀ j, IsSmoothHerm ((Fin.cons C L : Fin (n + 1) → HermLine ι) j) := by
  intro j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simpa using hC
  · simpa using hL i
private theorem potOf_fin_cons_eq_fin_cons_potOf {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e n : ℕ} (R : AnLogRes P J e)
    (C : HermLine ι) (L : Fin n → HermLine ι) :
    (fun j => potOf R ((Fin.cons C L : Fin (n + 1) → HermLine ι) j)) =
      (Fin.cons (potOf R C) fun i => potOf R (L i) : Fin (n + 1) → ReciprocityTheory.AnForm.M.LocPot R.X) := by
  funext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp
end ReciprocityTheory.ChartRestriction.G.Geo
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial ReciprocityTheory.AnForm.M
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) (hB : ResBridgeStatement)
    (hG : GoodProjExistsStatement) {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P J : Ideal (MRing ι)} {n : ℕ} (R : AnLogRes P J (n + 1)) {L : Fin n → HermLine ι}
    {C C' : HermLine ι} (hP : IsArithVar P (n + 2)) (hL : ∀ j, IsSmoothHerm (L j))
    (hC : IsSmoothHerm C) (hC' : IsSmoothHerm C') (hC0 : C.a = 0) (hC'0 : C'.a = 0) :
    ptsIntegral P (Fin.cons (fun z => Real.log (C'.h z)) (pot L)) (fun z => Real.log (C.h z)) =
      mInt R.A (Fin.cons (LocPot.ofFun fun x => Real.log (C'.h (R.lift x x)))
        (fun j => potOf R (L j))) (fun x => Real.log (C.h (R.lift x x))) := by
  obtain ⟨-, ⟨hPr, -, -⟩, -, -⟩ := id hP
  have hg : (fun z => Real.log (C.h z)) = logNorm C.inv 1 := funext fun z => (logNorm_inv_one C z).symm
  refine (congrArg₂ (fun (φ : Fin (n + 1) → ((Σ k, ι k) → ℂ) → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ) =>
    ptsIntegral P φ g) (fin_cons_log_h_pot_eq_pot_fin_cons C' L) hg).trans ?_
  refine (ptsIntegral_eq_mInt hE hB hG R hP (isSmoothHerm_fin_cons hC' hL)
    (isSmoothHerm_inv hC) (isSectionOn_inv_one hPr hC0)).trans ?_
  exact mInt_congr R.A
    (fun j y hy => (congrArg (fun Φ => ReciprocityTheory.AnForm.M.locDens R.A Φ j y) (potOf_fin_cons_eq_fin_cons_potOf R C' L)).trans
      (locDens_cons_congr R.A _ (fun j y hy => potOf_germ R hC'0 j y hy) j y hy))
    (fun x => logNorm_inv_one C _)
end ReciprocityTheory.ChartRestriction.G.Geo
