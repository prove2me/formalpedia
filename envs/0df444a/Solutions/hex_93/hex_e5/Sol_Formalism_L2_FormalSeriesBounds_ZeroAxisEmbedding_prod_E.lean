-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.prod_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:52.210121+00:00
-- url     : https://prove2.me/submissions/4e878826-d611-4fbc-8d35-ec75c7b15cfb

import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_04.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_prod_X_rename
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
theorem _root_.solution (d : Fin 2 × Fin dd →₀ ℕ) :
    (d.prod fun p m => ((![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) p.1 p.2) ^ m) =
      if ∀ i, d ((1 : Fin 2), i) = 0 then
        MvPowerSeries.monomial (d.comapDomain (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) zero_axis_embedding_injective.injOn) 1
      else 0 := by
  split_ifs with h
  · have hsupp : ∀ p ∈ d.support, p.1 = 0 := by
      intro p hp
      by_contra h1
      have : p.1 = 1 := by
        have := p.1.isLt
        omega
      have h2 := h p.2
      rw [show ((1 : Fin 2), p.2) = p from Prod.ext this.symm rfl] at h2
      exact (Finsupp.mem_support_iff.1 hp) h2
    have hd : d = io0 (d.comapDomain (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) zero_axis_embedding_injective.injOn) := by
      unfold io0
      rw [Finsupp.mapDomain_comapDomain _ zero_axis_embedding_injective]
      intro p hp
      refine ⟨((0 : Fin 1), p.2), ?_⟩
      exact Prod.ext (hsupp p (by simpa using hp)).symm rfl
    conv_lhs => rw [hd]
    unfold io0
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    have hf : ∀ a : Fin 1 × Fin dd, ((![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) ((0 : Fin 2), a.2).1 ((0 : Fin 2), a.2).2) =
        (MvPowerSeries.X a : PS C 1 dd) := fun a => by
      obtain ⟨k, j⟩ := a
      fin_cases k
      rfl
    rw [Finsupp.prod_congr (g2 := fun (a : Fin 1 × Fin dd) (m : ℕ) => (MvPowerSeries.X a : PS C 1 dd) ^ m)
      (fun a _ => congrArg (fun t => t ^ _) (hf a))]
    have h3 := prod_X_rename (C := C) (fun q : Fin 1 × Fin dd => q)
      ((d.comapDomain (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) zero_axis_embedding_injective.injOn))
    rw [h3]
    exact congrArg (fun e => (MvPowerSeries.monomial e (1 : C) : PS C 1 dd)) (Finsupp.mapDomain_id (M := ℕ))
  · push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (i := ((1 : Fin 2), i)) (Finsupp.mem_support_iff.2 hi)
    show ((0 : Pt C 1 dd) i) ^ d ((1 : Fin 2), i) = 0
    rw [Pi.zero_apply, zero_pow hi]
end Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
