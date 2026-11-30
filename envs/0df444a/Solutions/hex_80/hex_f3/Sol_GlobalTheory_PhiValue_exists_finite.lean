-- Prove2me | solution 1 for GlobalTheory.PhiValue.exists_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:14:33.260765+00:00
-- url     : https://prove2.me/submissions/0637b614-7034-4b27-885c-72d90af846d8

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_72.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_v_inv_coe
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PhiValue
open ReciprocityTheory.ChartRestriction.G.DVR.TWM ReciprocityTheory.ChartRestriction.G.DVR.TWO ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation ReciprocityTheory.ChartRestriction.G.DVR.QForm ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
namespace GlobalTheory.PhiValue
theorem _root_.solution (hUU : UUStatement)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V) (hϖ : Irreducible ϖ)
    (D : DegData V (maximalIdeal V)) (Q : D.toPre.X → ℤ) (hQ : IsQ D.toPre ϖ Q)
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ))
    (hv : ValOver ϖ F v) (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : Fam D.toPre F k, NuGe D Q F v k s 0 ∧ ¬ NuGe D Q F v k s 1 := by
  classical
  obtain ⟨b, hli, hb, hUU'⟩ := hUU V ϖ hϖ D Q hQ F v hv (Or.inl inferInstance) k hk
  let i₀ : Fin (k ^ (D.toPre.rank + D.toPre.P.g)) := ⟨0, Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))⟩
  refine ⟨b i₀, hb i₀, fun h1 => ?_⟩
  have hx : v (algebraMap (FractionRing V) F (algebraMap V (FractionRing V) ϖ)) = ((1 : ℚ) : WithTop ℚ) := by
    have := hv (algebraMap V (FractionRing V) ϖ) 1 ⟨1, by simp⟩
    simpa using this
  set x := algebraMap (FractionRing V) F (algebraMap V (FractionRing V) ϖ) with hxd
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hx
    exact WithTop.top_ne_coe hx
  have hxi := v_inv_coe (v := v) hx0 hx
  have h2 := NuGe.smul Q (le_of_eq hxi.symm) ((ReciprocityTheory.ChartRestriction.G.DVR.isSmul_iff x⁻¹ (b i₀) _).2 rfl) h1
  rw [add_neg_cancel] at h2
  obtain ⟨c, hc, he⟩ := (hUU' _).1 h2
  have h3 : (Pi.single i₀ x⁻¹ : _ → F) = c := by
    refine hli.fintypeLinearCombination_injective ?_
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, ← he,
      Finset.sum_eq_single i₀ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
      Pi.single_eq_same]
  have h4 := hc i₀
  rw [← h3, Pi.single_eq_same, hxi] at h4
  have h5 : (0 : ℚ) ≤ -1 := by exact_mod_cast h4
  norm_num at h5
end GlobalTheory.PhiValue
