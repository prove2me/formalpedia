-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_Swap_of_cycles_283a42f1e3cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:37.092746+00:00
-- url     : https://prove2.me/submissions/dc31a06e-87f8-4eb1-b90f-3ff691f1eead

import Mathlib
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Theorems.hex_c6.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ptsIntegral_comp_perm_91c7c4e989fe
import Theorems.hex_85.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Inter_mem_divSupp_of_mem_40c415dfdd3f
import Theorems.hex_22.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Inter_finsum_divSupp_eq_sum_14760c269bd2
import Theorems.hex_50.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Inter_finsum_hor_eq_c421a4deb190
import Theorems.hex_80.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Inter_sum_cycle_comp_165bffd0d694
import Theorems.hex_05.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Inter_comap_eq_of_vertical_211dcfa04a62
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
namespace Swap
theorem _root_.solution (hCut : GeoNumCut.Statement) (hPL2 : SectionSpaceSymmetry)
    (hCyc : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (n : ℕ)
      (A A' : HermLine ι) (s s' : MRing ι), IsArithVar P (n + 2) → IsSectionOn P A s →
      IsSectionOn P A' s' → (∀ W, W ∈ divSupp P s → W ∉ divSupp P s') →
      ((divCycle P s).sum fun W m => m • divCycle W s') = (divCycle P s').sum fun W m => m • divCycle W s) :
    Swap.Statement := by
  intro K _ ι _ I P n L A A' s s' hR hP hL hA hA' hs hs' hd
  classical
  have : P.IsPrime := hP.2.1.1
  obtain ⟨b, hb, hsb, hsP⟩ := id hs
  obtain ⟨b', hb', hsb', hsP'⟩ := id hs'
  set c : Ideal (MRing ι) → ℝ := fun U => if IsHorizontal U then I U n L
    else (geoNum n U (fun j => (L j).a) : ℝ) * Real.log (charOf U) with hc

  have key : ∀ (B B' : HermLine ι) (u u' : MRing ι) (e' : K → ℕ), IsSectionOn P B u → IsSmoothHerm B' →
      (∀ k, B'.a k = e' k) → IsMultiHomog u' e' → (∀ W ∈ divSupp P u, u' ∉ W) → ∀ W ∈ divSupp P u,
      (if IsHorizontal W then I W (n + 1) (Fin.snoc L B')
        else (geoNum (n + 1) W (fun j => ((Fin.snoc L B' : Fin (n + 1) → HermLine ι) j).a) : ℝ) *
          Real.log (charOf W)) =
        (divCycle W u').sum (fun U m => (m : ℝ) * c U) -
          (if IsHorizontal W then arInt W u' B' L else 0) := by
    intro B B' u u' e' hsec hB' hB'e hu'e hno W hW
    have hdiv := divSuppArith K ι P (n + 1) B u W hP hsec hW
    have hu'W : u' ∉ W := hno W hW
    have : W.IsPrime := hW.1.1.1
    by_cases hh : IsHorizontal W
    · rw [if_pos hh, if_pos hh, hR W L B' u' (hdiv.1 hh) hL hB' ⟨e', hB'e, hu'e, hu'W⟩,
        show recR I W L B' u' = (∑ᶠ U ∈ divSupp W u', (multAt (W ⊔ Ideal.span {u'}) U : ℝ) * c U) -
          arInt W u' B' L from rfl, finsum_divSupp_eq_sum]
    · rw [if_neg hh, if_neg hh, sub_zero]
      obtain ⟨hWm, hWp, hWd⟩ := hdiv.2 hh
      have ha : (fun j => ((Fin.snoc L B' : Fin (n + 1) → HermLine ι) j).a) =
          Fin.snoc (fun j => (L j).a) (fun k => (e' k : ℤ)) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · funext k
          simp [hB'e]
        · simp
      rw [ha, hCut K ι W n (fun j => (L j).a) e' u' hWm hWp hWd hu'e hu'W,
        ← finsum_divSupp_eq_sum W u' c, finsum_mem_eq_finite_toFinset_sum _ (divSupp_finite W u'),
        finsum_mem_eq_finite_toFinset_sum _ (divSupp_finite W u'), Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Set.Finite.mem_toFinset] at hU
      have : U.IsPrime := hU.1.1.1
      have hWU : W ≤ U := le_sup_left.trans hU.1.1.2
      have hcm := comap_eq_of_vertical hh hWU
      have hUh : ¬ IsHorizontal U := by
        unfold IsHorizontal
        rw [hcm]
        exact hh
      have hch : charOf U = charOf W :=
        congrArg (fun J : Ideal ℤ => (Submodule.IsPrincipal.generator J).natAbs) hcm
      rw [hc]
      simp only [if_neg hUh, hch]
      push_cast
      ring
  have hs'W : ∀ W ∈ divSupp P s, s' ∉ W := fun W hW h => hd W hW (mem_divSupp_of_mem hW hsP' h)
  have hsW' : ∀ W ∈ divSupp P s', s ∉ W := fun W hW h => hd W (mem_divSupp_of_mem hW hsP h) hW

  have side : ∀ (B B' : HermLine ι) (u u' : MRing ι) (e' : K → ℕ), IsSectionOn P B u →
      IsSmoothHerm B' → (∀ k, B'.a k = e' k) → IsMultiHomog u' e' → (∀ W ∈ divSupp P u, u' ∉ W) →
      recR I P (Fin.snoc L B') B u =
        ((divCycle P u).sum fun W m => m • divCycle W u').sum (fun U k => (k : ℝ) * c U) -
          (∑ᶠ (W) (_ : W ∈ divSupp P u ∧ IsHorizontal W),
            (multAt (P ⊔ Ideal.span {u}) W : ℝ) * ptsIntegral W (pot L) (logNorm B' u')) -
          ptsIntegral P (Fin.cons (fun z => Real.log (B'.h z)) (pot L)) (logNorm B u) := by
    intro B B' u u' e' hsec hB' hB'e hu'e hno
    have hperm : (Fin.cons (fun z => Real.log (B'.h z)) (pot L) : Fin (n + 1) → _) =
        (fun j z => Real.log (((Fin.snoc L B' : Fin (n + 1) → HermLine ι) j).h z)) ∘
          (finRotate (n + 1)).symm := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h0 : (finRotate (n + 1)).symm 0 = Fin.last n :=
          (Equiv.symm_apply_eq _).mpr finRotate_last.symm
        simp [h0]
      · have h1 : (finRotate (n + 1)).symm j.succ = j.castSucc :=
          (Equiv.symm_apply_eq _).mpr (Fin.ext (by
            rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]
            simp))
        simp [h1]
        rfl
    have hint : arInt P u B (Fin.snoc L B') =
        ptsIntegral P (Fin.cons (fun z => Real.log (B'.h z)) (pot L)) (logNorm B u) := by
      rw [hperm, ptsIntegral_comp_perm]
      rfl
    have hrec : recR I P (Fin.snoc L B') B u =
        (∑ᶠ W ∈ divSupp P u, (multAt (P ⊔ Ideal.span {u}) W : ℝ) *
          ((divCycle W u').sum (fun U m => (m : ℝ) * c U) -
            (if IsHorizontal W then arInt W u' B' L else 0))) - arInt P u B (Fin.snoc L B') := by
      unfold recR
      congr 1
      refine finsum_congr fun W => finsum_congr fun hW => ?_
      rw [key B B' u u' e' hsec hB' hB'e hu'e hno W hW]
    have hhor : (∑ᶠ W ∈ divSupp P u, if IsHorizontal W then
          (multAt (P ⊔ Ideal.span {u}) W : ℝ) * ptsIntegral W (pot L) (logNorm B' u') else 0) =
        ∑ᶠ W ∈ divSupp P u, (multAt (P ⊔ Ideal.span {u}) W : ℝ) *
          (if IsHorizontal W then arInt W u' B' L else 0) :=
      finsum_congr fun W => finsum_congr fun _ => by rw [mul_ite, mul_zero]; rfl
    rw [hrec, hint, finsum_divSupp_eq_sum, finsum_hor_eq, hhor, finsum_divSupp_eq_sum]
    simp only [mul_sub, Finsupp.sum_sub]
    rw [sum_cycle_comp]
  rw [side A A' s s' b' hs hA' hb' hsb' hs'W, side A' A s' s b hs' hA hb hsb hsW',
    hCyc K ι P n A A' s s' hP hs hs' hd]
  have h := hPL2 K ι P n L A A' s s' hP hL hA hA' hs hs' (fun W h1 h2 _ => hd W h1 h2)
  linarith
end Swap
end GroundTheory.Heights₂.Heights.Inter
