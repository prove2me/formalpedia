-- Prove2me | solution 1 for GlobalTheory.ZH.WeightBundle.sum_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:58:50.704564+00:00
-- url     : https://prove2.me/submissions/97ff7f7a-fe10-4215-aaac-a007429de2e8

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_69.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsOfForallValuationRing
import Definitions.hex_f7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NsmulEqZeroOfCast
import Theorems.hex_00.hex_30.Thm_GlobalTheory_ZH_WeightBundle_sum_pow_neg_val
import Theorems.hex_8a.hex_8f.Thm_GlobalTheory_ZH_WeightBundle_nsmul_eq_zero_of_cast
import Theorems.hex_d4.hex_9a.Thm_GlobalTheory_ZH_WeightBundle_isPrimitiveRoot_root
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.WeightBundle
theorem _root_.solution [IsDomain o] (T : AddSubgroup S.Gam) (hT : S.IsoFree T) [Fintype (T →+ ZMod S.N)] :
    ∑ c, S.proj T c = 1 := by
  obtain ⟨d, ⟨e⟩⟩ := hT.2
  have hw := isPrimitiveRoot_root S
  have hu : IsUnit (Nat.card T : o) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.cast_pow]
    exact S.unit.pow _
  have key : ∀ t : T, ∑ c : T →+ ZMod S.N, S.ζN ^ (-(c t)).val • S.ρ t =
      (∑ c : T →+ ZMod S.N, S.ζN ^ (-(c t)).val) • (1 : Matrix S.J S.J o) := by
    intro t
    rw [← Finset.sum_smul]
    have h := sum_pow_neg_val hw (AddMonoidHom.eval t : (T →+ ZMod S.N) →+ ZMod S.N)
    simp only [AddMonoidHom.eval_apply_apply] at h
    split_ifs at h with h0
    · rw [S.ρ_one]
      have : S.r • e t = 0 := funext fun i => nsmul_eq_zero_of_cast _ (DFunLike.congr_fun h0
        ((ZMod.castHom (dvd_mul_left S.N S.r) (ZMod S.N)).toAddMonoidHom.comp
          ((Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom)))
      rw [← map_nsmul, map_eq_zero_iff e e.injective] at this
      exact congrArg Subtype.val this
    · rw [h, zero_smul, zero_smul]
  simp only [ThetaSys.proj, finsum_eq_sum_of_fintype]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun t _ => key t, ← Finset.sum_smul,
    Finset.sum_comm, Finset.sum_congr rfl fun c _ => sum_pow_neg_val hw c, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [← Nat.card_eq_fintype_card, smul_smul, Ring.inverse_mul_cancel _ hu, one_smul]
end GlobalTheory.ZH.WeightBundle
