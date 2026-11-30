-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ValuationFitting.lenCoker_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:01:39.261309+00:00
-- url     : https://prove2.me/submissions/51b2f409-80b4-4e48-a672-2a20df67c4ae

import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_CharacteristicFromRanks
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_46.hex_1f.Def_ReciprocityTheory_DualLattices_U10
import Definitions.hex_9e.hex_96.Def_ReciprocityTheory_DualLattices_KilledGen
import Definitions.hex_0c.hex_62.Def_ReciprocityTheory_DualLattices_IdemGen
import Definitions.hex_45.hex_14.Def_ReciprocityTheory_DualLattices_LenEx
import Definitions.hex_5b.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_FittingIdeal_DetMulMemFitt0
import Definitions.hex_c3.hex_57.Def_Formalism_LocalToGlobal_CharacterGerms_PlugUP
import Theorems.hex_74.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_ValuationFitting_vA_apply
import Theorems.hex_bc.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_ValuationFitting_vA_nonneg
import Theorems.hex_51.hex_70.Thm_Formalism_L2_FormalSeriesBounds_ValuationFitting_lenCoker_vA
import Theorems.hex_e9.hex_e8.Thm_Formalism_L2_FormalSeriesBounds_ValuationFitting_pow_frob
import Theorems.hex_45.hex_1b.Thm_Formalism_L2_FormalSeriesBounds_ValuationFitting_rpow_neg_succ
import Theorems.hex_79.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_S4_lenCoker_le_of_mem
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_a6.hex_c3.Thm_ReciprocityTheory_PGsh_Up_hasLen_of_equiv
import Theorems.hex_ce.hex_8b.Thm_ReciprocityTheory_PGsh_Up_lenEx
import Theorems.hex_2c.hex_95.Thm_ReciprocityTheory_PGsh_Up_u7
import Theorems.hex_f7.hex_a3.Thm_ReciprocityTheory_PGsh_Up_up_shift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.ValuationFitting
open ReciprocityTheory.PGsh.Up CharacteristicFromRanks
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds.ValuationFitting
theorem _root_.solution (hF : FittGe) [IsAlgClosed C] [CharZero C] {V : VF C} {d : ℕ}
    {I J : Fin 2 → Type} [∀ g, Fintype (I g)]
    (G : ∀ g, Cart V d (I g) (J g)) (big : Fin 2 → ZMod d → Prop) (rh r : ℕ) (h : Fin 2 → ℕ)
    (ht : ∀ g, Fin (h g) → I g → C) (l_odd : V.l ≠ 2)
    (vm : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] [Algebra ℤ_[V.l] R]
    (O : Type) [CommRing O] [Algebra ℤ_[V.l] O] (σ : O ≃ₐ[ℤ_[V.l]] O) (cp : R) (gB : ℕ)
    (hS : HodgeTateSetting V.l vm R O σ cp)
    (H : HodgeTateDatum V.l gB vm R O σ cp) (U : UnramData V.l gB vm R O σ cp H)
    (T : Comparison₂ G big rh h ht vm R O σ cp gB H U) (g : Fin 2) (a : ZMod d) (ha : big g a)
    (hr : pT G (1 - g) a + pT G g a = r) :
    S4.lenCoker V.v (Matrix.of fun c i => ht g i (T.e g a c)) ≤
      (((pT G g a : ℝ) / ((V.l : ℝ) - 1) - S4.frobSum V.l (pT G g) a +
        ((r : ℝ) - pT G g a - rh) / ((V.l : ℝ) - 1) : ℝ) : WithTop ℝ) := by
  obtain ⟨E⟩ := T.bad g a ha
  obtain ⟨V1, hV1⟩ := lenEx C vm R hS.integers gB H.Ht (U.εL (T.ix g a)) (U.εT (U.cj (T.ix g a)))
  have hN : HasLen vm R ((Fin (pT G g a) → R) ⧸ LinearMap.range (T.αR g a).mulVecLin) V1 :=
    hasLen_of_equiv E.symm hV1
  have hrc : (((fun j => U.r j + rh) (U.cj (T.ix g a)) : ℕ) : ℝ) =
      (r : ℝ) - ((fun j => U.r j + rh) (T.ix g a) : ℕ) := by
    show ((U.r (U.cj (T.ix g a)) + rh : ℕ) : ℝ) = (r : ℝ) - ((U.r (T.ix g a) + rh : ℕ) : ℝ)
    rw [T.ix_conj, T.rank, T.rank, ← hr]
    push_cast
    ring
  have hb := up_shift u7 V.l gB C vm R O σ cp l_odd hS H U (T.ix g a) rh r
    (fun j => U.r j + rh) (fun _ => rfl) hrc _ E V1 hN
  have hcast : algebraMap R C ((V.l : ℕ) : R) = (V.l : C) := map_natCast _ _
  have hb0 : 0 < (vm (V.l : C) : ℝ) := by
    rw [← hcast]; exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 hS.p_ne)
  have hb1 : (vm (V.l : C) : ℝ) < 1 := by
    rw [← hcast]; exact_mod_cast hS.p_lt
  have hsum : (∑' n : ℕ, (V.l : ℝ) ^ (-((n : ℝ) + 1)) *
      (((fun j => U.r j + rh) ((U.φ ^ (n + 1)) (T.ix g a)) : ℕ) : ℝ)) =
      S4.frobSum V.l (pT G g) a := by
    unfold S4.frobSum
    refine tsum_congr fun n => ?_
    rw [pow_frob U.φ (T.ix g) (T.ix_frob g) a (n + 1), rpow_neg_succ V.l_prime.pos]
    show _ * ((U.r (T.ix g (a + ((n + 1 : ℕ) : ZMod d))) + rh : ℕ) : ℝ) = _
    rw [T.rank]
  have hri : (((fun j => U.r j + rh) (T.ix g a) : ℕ) : ℝ) = (pT G g a : ℝ) := by
    show ((U.r (T.ix g a) + rh : ℕ) : ℝ) = _
    rw [T.rank]
  rw [hsum, hri, hcast] at hb
  obtain ⟨y, hy, hyV⟩ := hF C vm R hS.integers _ _ (T.αR g a) V1 hN
  have hpos : 0 < (V1 : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hb0 _) hb
  have hy0 : algebraMap R C y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hyV
    rw [← hyV] at hpos
    simp at hpos
  obtain ⟨t, ht1, ht2⟩ := T.val _ hy0
  rw [← hyV, ht2, Real.rpow_le_rpow_left_iff_of_base_lt_one hb0 hb1] at hb
  have hmat : (Matrix.of fun c i => ht g i (T.e g a c)) =
      Matrix.of fun c i => algebraMap R C (T.αR g a c i) := by
    ext c i
    exact (T.αR_eq g a c i).symm
  rw [hmat, ← lenCoker_vA]
  refine le_trans (S4.lenCoker_le_of_mem (vA V R) (vA_nonneg T.val hS.integers hb0 hb1) _ hy) ?_
  rw [vA_apply, ht1]
  exact_mod_cast hb
end Formalism.L2.FormalSeriesBounds.ValuationFitting
