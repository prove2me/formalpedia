-- Prove2me | solution 1 for GlobalTheory.TorsRecov.card_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:16:52.553214+00:00
-- url     : https://prove2.me/submissions/4e4bdb58-b187-40a2-80b0-280d63d52917

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_17.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FinsuppEqZeroOfSumTorsionCharactersEqZero
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffRecoveryByTorsionAverages
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsRecov
namespace GlobalTheory.TorsRecov
theorem _root_.solution (F X : Type) [Field F] [IsAlgClosed F] [CharZero F] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (N : ℕ) (hN : 0 < N) :
    Nat.card {t : Multiplicative X →* Fˣ // t ^ N = 1} = N ^ Module.finrank ℤ X := by
  classical
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero (N : F) := ⟨by exact_mod_cast hN.ne'⟩
  let b := Module.Free.chooseBasis ℤ X
  let f : {t : Multiplicative X →* Fˣ // t ^ N = 1} →
      (Module.Free.ChooseBasisIndex ℤ X → rootsOfUnity N F) := fun t i =>
    ⟨t.1 (Multiplicative.ofAdd (b i)), by
      rw [mem_rootsOfUnity, ← MonoidHom.pow_apply, t.2, MonoidHom.one_apply]⟩
  have hrep : ∀ (t : Multiplicative X →* Fˣ) (x : X), t (Multiplicative.ofAdd x) =
      ∏ i, t (Multiplicative.ofAdd (b i)) ^ (b.repr x i) := by
    intro t x
    conv_lhs => rw [← b.sum_repr x]
    rw [ofAdd_sum, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ofAdd_zsmul, map_zpow]
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      apply Subtype.ext
      refine MonoidHom.ext fun x => ?_
      have h1 := hrep s.1 x.toAdd
      have h2 := hrep t.1 x.toAdd
      rw [ofAdd_toAdd] at h1 h2
      rw [h1, h2]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := congrArg Subtype.val (congrFun h i)
      simp only [f] at this
      rw [this]
    · intro u
      let t : Multiplicative X →* Fˣ :=
        { toFun := fun x => ∏ i, (u i : Fˣ) ^ (b.repr (Multiplicative.toAdd x) i)
          map_one' := by simp
          map_mul' := by
            intro x y
            simp [zpow_add, Finset.prod_mul_distrib] }
      have ht : t ^ N = 1 := by
        refine MonoidHom.ext fun x => ?_
        rw [MonoidHom.pow_apply, MonoidHom.one_apply]
        change (∏ i, (u i : Fˣ) ^ (b.repr (Multiplicative.toAdd x) i)) ^ N = 1
        rw [← Finset.prod_pow]
        refine Finset.prod_eq_one fun i _ => ?_
        have hu : (u i : Fˣ) ^ N = 1 := (mem_rootsOfUnity _ _).1 (u i).2
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
      refine ⟨⟨t, ht⟩, ?_⟩
      funext i
      apply Subtype.ext
      change ∏ j, (u j : Fˣ) ^ (b.repr (b i) j) = u i
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [Finsupp.single_apply, hj.symm]
      · simp
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun, HasEnoughRootsOfUnity.natCard_rootsOfUnity,
    Module.finrank_eq_card_chooseBasisIndex, Nat.card_eq_fintype_card]
end GlobalTheory.TorsRecov
