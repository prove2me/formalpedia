-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueE.padic_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:56:06.029524+00:00
-- url     : https://prove2.me/submissions/22e6d0f7-270d-4117-aa9b-ee42415ad575

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueE
namespace CrystallineSemistableComparison.GlueE
theorem _root_.solution {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] {W : Type u} [AddCommGroup W] [Module A W]
    (f : ℤ_[l] →+* A) (n : ℕ) (w : W) (hw : ((l : A) ^ n) • w = 0) (z : ℤ_[l]) :
    f z • w = (PadicInt.toZModPow n z).val • w := by
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hmem : z - ((PadicInt.toZModPow n z).val : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  have hf : f z = f c * (l : A) ^ n + ((PadicInt.toZModPow n z).val : A) := by
    have : z = c * (l : ℤ_[l]) ^ n + ((PadicInt.toZModPow n z).val : ℤ_[l]) := by rw [hc]; ring
    conv_lhs => rw [this]
    rw [map_add, map_mul, map_pow, map_natCast, map_natCast]
  rw [hf, add_smul, mul_smul, hw, smul_zero, zero_add, Nat.cast_smul_eq_nsmul]
end CrystallineSemistableComparison.GlueE
