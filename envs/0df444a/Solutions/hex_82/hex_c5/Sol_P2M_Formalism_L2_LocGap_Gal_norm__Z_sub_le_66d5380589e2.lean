-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_norm__Z_sub_le_66d5380589e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:22:12.310335+00:00
-- url     : https://prove2.me/submissions/1f57c7fb-6f28-4b03-86b2-cfc38103d351

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
import Theorems.hex_1b.hex_b7.Thm_Formalism_L2_LocGap_Gal_modEq_of_pow_eq
import Theorems.hex_24.hex_0c.Thm_P2M_Formalism_L2_LocGap_Gal__Q_primitive_e1f531ee1344
import Theorems.hex_43.hex_87.Thm_P2M_Formalism_L2_LocGap_Gal__Z_spec_bfa7af2a3ce7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (g : GQ l) (k c : ℕ) (h : ∀ z : Om l, z ^ (l ^ k) = 1 → g z = z ^ c) :
    ‖((χZ l g : ℤ_[l]ˣ) : ℤ_[l]) - (c : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := by
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have hz := ζQ_primitive l k
  have h1 := χZ_spec g k (ζQ l k) hz.pow_eq_one
  rw [h _ hz.pow_eq_one] at h1
  have h2 := modEq_of_pow_eq (pow_pos (Fact.out : l.Prime).pos k) hz h1
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h2
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_natCast, ← h2, sub_self]
end Formalism.L2.LocGap.Gal
