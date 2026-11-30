-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeCharacterGeneric.reg_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:25:38.919128+00:00
-- url     : https://prove2.me/submissions/8305e29f-cdd6-466c-b3a1-84a55950c55d

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e5.hex_24.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeCharacterGeneric
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeCharacterGeneric
open Polynomial GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatBasic TensorProduct
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K] [CharZero K]
variable {V : Type} [AddCommGroup V] [Module K V]
namespace PositivityTheory.Xgn.HodgeCharacterGeneric
theorem _root_.solution (σ : E →+* K) : eigProj (regAct K E) σ 1 ≠ 0 := by
  classical
  intro h0
  have hne : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := sum_dualInt_mul (E := E)
    simp [Finset.univ_eq_empty] at this
  obtain ⟨k⟩ := hne
  simp only [eigProj, LinearMap.sum_apply, LinearMap.smul_apply, regAct_basis] at h0
  have hk := Fintype.linearIndependent_iff.mp
    (Algebra.TensorProduct.basis K (RingOfIntegers.basis E)).linearIndependent _ h0 k
  have hd : dualInt E k = 0 := by
    rw [← map_zero σ] at hk
    exact σ.injective hk
  have ht := trace_dualInt (E := E) k k
  simp [hd] at ht
end PositivityTheory.Xgn.HodgeCharacterGeneric
