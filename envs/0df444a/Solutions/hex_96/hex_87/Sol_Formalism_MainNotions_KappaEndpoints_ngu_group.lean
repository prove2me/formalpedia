-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ngu_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:30:39.263365+00:00
-- url     : https://prove2.me/submissions/c7829597-fef0-4107-8853-2ce0e769a13c

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.MainNotions.S.LocNG
variable {G : Type*} [Group G]
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (K K1 : Subgroup G) (s : G) (hs : s ∈ K1) (h1 : K1.relIndex K ≠ 0) (h2 : K.relIndex K1 ≠ 0) :
    volRel (K.map (MulAut.conj s).toMonoidHom) K = 1 := by
  have hinj : Function.Injective (MulAut.conj s).toMonoidHom := (MulAut.conj s).injective
  have hK1 : K1.map (MulAut.conj s).toMonoidHom = K1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show s * y * s⁻¹ ∈ K1
      exact K1.mul_mem (K1.mul_mem hs hy) (K1.inv_mem hs)
    · intro hx
      exact ⟨s⁻¹ * x * s, K1.mul_mem (K1.mul_mem (K1.inv_mem hs) hx) hs, by
        show s * (s⁻¹ * x * s) * s⁻¹ = x
        group⟩
  obtain ⟨Ks, hKs⟩ : ∃ Ks, Ks = K.map (MulAut.conj s).toMonoidHom := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = K ⊓ K1 := ⟨_, rfl⟩
  obtain ⟨Ls, hLs0⟩ : ∃ Ls, Ls = L.map (MulAut.conj s).toMonoidHom := ⟨_, rfl⟩
  rw [← hKs]
  have hLs : Ls = Ks ⊓ K1 := by rw [hLs0, hL, Subgroup.map_inf _ _ _ hinj, hK1, hKs]
  have hLK : L ≤ K := hL ▸ inf_le_left
  have hLK1 : L ≤ K1 := hL ▸ inf_le_right
  have hLsK : Ls ≤ Ks := hLs ▸ inf_le_left
  have hLsK1 : Ls ≤ K1 := hLs ▸ inf_le_right
  have a1 : L.relIndex K1 ≠ 0 := by rw [hL, Subgroup.inf_relIndex_right]; exact h2
  have a2 : Ls.relIndex K1 = L.relIndex K1 := by
    have h := Subgroup.relIndex_map_map_of_injective L K1 hinj
    rwa [hK1, ← hLs0] at h
  have b1 : L.relIndex K ≠ 0 := by rw [hL, Subgroup.inf_relIndex_left]; exact h1
  have b2 : Ls.relIndex Ks = L.relIndex K := by
    rw [hLs0, hKs]; exact Subgroup.relIndex_map_map_of_injective L K hinj
  have d0 : (L ⊓ Ls).relIndex K1 ≠ 0 := Subgroup.relIndex_inf_ne_zero a1 (a2 ▸ a1)
  have e1 : (L ⊓ Ls).relIndex L * L.relIndex K1 = (L ⊓ Ls).relIndex K1 :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_left hLK1
  have e2 : (L ⊓ Ls).relIndex Ls * Ls.relIndex K1 = (L ⊓ Ls).relIndex K1 :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right hLsK1
  have e3 : (L ⊓ Ls).relIndex L = (L ⊓ Ls).relIndex Ls := by
    rw [a2] at e2
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero a1) (e1.trans e2.symm)
  have e4 : (L ⊓ Ls).relIndex L ≠ 0 := by
    intro h
    rw [h, zero_mul] at e1
    exact d0 e1.symm
  have f1 : (L ⊓ Ls).relIndex L * L.relIndex K = (L ⊓ Ls).relIndex K :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_left hLK
  have f2 : (L ⊓ Ls).relIndex Ls * Ls.relIndex Ks = (L ⊓ Ls).relIndex Ks :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right hLsK
  have f3 : (L ⊓ Ls).relIndex K = (L ⊓ Ls).relIndex Ks := by rw [← f1, ← f2, e3, b2]
  have f0 : (L ⊓ Ls).relIndex K ≠ 0 := by rw [← f1]; exact mul_ne_zero e4 b1
  have hDI : L ⊓ Ls ≤ K ⊓ Ks := le_inf (inf_le_left.trans hLK) (inf_le_right.trans hLsK)
  have g1 : (L ⊓ Ls).relIndex (K ⊓ Ks) * (K ⊓ Ks).relIndex K = (L ⊓ Ls).relIndex K :=
    Subgroup.relIndex_mul_relIndex _ _ _ hDI inf_le_left
  have g2 : (L ⊓ Ls).relIndex (K ⊓ Ks) * (K ⊓ Ks).relIndex Ks = (L ⊓ Ls).relIndex Ks :=
    Subgroup.relIndex_mul_relIndex _ _ _ hDI inf_le_right
  have g0 : (L ⊓ Ls).relIndex (K ⊓ Ks) ≠ 0 := by
    intro h
    rw [h, zero_mul] at g1
    exact f0 g1.symm
  have g3 : (K ⊓ Ks).relIndex K = (K ⊓ Ks).relIndex Ks :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero g0) (g1.trans (f3.trans g2.symm))
  have g4 : (K ⊓ Ks).relIndex K ≠ 0 := by
    intro h
    rw [h, mul_zero] at g1
    exact f0 g1.symm
  rw [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_right] at g3
  rw [Subgroup.inf_relIndex_left] at g4
  unfold volRel
  rw [← g3]
  exact div_self (by exact_mod_cast g4)
end Formalism.MainNotions.KappaEndpoints
