-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.galois_fixed_adelic_matrices_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:53:38.751536+00:00
-- url     : https://prove2.me/submissions/ad84acc2-5388-40e7-aa58-a7ee6c495316

import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Theorems.hex_08.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_PeriodicValuation_all_of_periodic
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_3c.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of_globalFns


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing QForm
open PeriodicValuation
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hL : Laws) (hTW : TWStatement) : FiniteOrderValuationInvariance := by
  intro V _ _ _ ϖ hϖ D Q hQ F _ _ v hv k hk p w hw ζ hζ hfin s t s' hst hts' r
  obtain ⟨c, hc⟩ := hTW V ϖ hϖ D Q hQ F v hv k hk p w hw ζ hζ
  obtain ⟨Φ, hΦ⟩ := phiFun_of_globalFns hL.globalFns V (maximalIdeal V) D F k hk p w hw
  obtain ⟨M, hM1, hM⟩ := hfin
  let step : Fam D.toPre F k → Fam D.toPre F k := fun x => ζ • Φ x
  have hsm : ∀ x : Fam D.toPre F k, Fam.IsSmul D.toPre F ζ (Φ x) (step x) := fun x α j => rfl
  have hstep : ∀ x r, NuGe D Q F v k x r ↔ NuGe D Q F v k (step x) (r + c) := fun x r =>
    hc x (Φ x) (step x) ((hΦ x (Φ x)).2 rfl) (hsm x) r
  have hsame : ∀ x y : Fam D.toPre F k, (∀ α j, (x.s α).f j = (y.s α).f j) →
      ∀ r, NuGe D Q F v k x r ↔ NuGe D Q F v k y r := by
    intro x y hxy r
    simp only [NuGe, VGe, hxy]
  have hiter : ∀ n : ℕ, ∀ r, NuGe D Q F v k s r ↔ NuGe D Q F v k (step^[n] s) (r + n * c) := by
    intro n
    induction n with
    | zero => intro r; simp
    | succ n ih =>
      intro r
      rw [ih r, Function.iterate_succ_apply', hstep (step^[n] s) (r + n * c)]
      have e : r + n * c + c = r + ((n + 1 : ℕ) : ℚ) * c := by push_cast; ring
      rw [e]
  have hret : ∀ α j, ((step^[M] s).s α).f j = (s.s α).f j := by
    refine hM (fun i => step^[i.val] s) (fun i => Φ (step^[i.val] s)) fun i => ⟨?_, ?_⟩
    · exact (hΦ _ _).2 rfl
    · intro α j
      show ((step^[i.val + 1] s).s α).f j = _
      rw [Function.iterate_succ_apply']
      exact hsm _ α j
  have hper : ∀ r, NuGe D Q F v k s r ↔ NuGe D Q F v k s (r + M * c) := fun r =>
    (hiter M r).trans (hsame _ _ hret _)
  by_cases hc0 : c = 0
  · have h := hc s t s' hst hts' r
    rwa [hc0, add_zero] at h
  · have hd : (M : ℚ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : M ≠ 0)) hc0
    have hmono : ∀ r r' : ℚ, r' ≤ r → NuGe D Q F v k s r → NuGe D Q F v k s r' :=
      fun r r' h hp => NuGe.mono (h := hp) (hr := h)
    constructor
    · intro h
      have h1 : NuGe D Q F v k s (r - c) := all_of_periodic hmono hd hper r (r - c) h
      have h2 := (hc s t s' hst hts' (r - c)).1 h1
      rwa [sub_add_cancel] at h2
    · intro h
      have h1 : NuGe D Q F v k s (r - c) :=
        (hc s t s' hst hts' (r - c)).2 (by rwa [sub_add_cancel])
      exact all_of_periodic hmono hd hper (r - c) r h1
end ReciprocityTheory.ChartRestriction.G.DVR
