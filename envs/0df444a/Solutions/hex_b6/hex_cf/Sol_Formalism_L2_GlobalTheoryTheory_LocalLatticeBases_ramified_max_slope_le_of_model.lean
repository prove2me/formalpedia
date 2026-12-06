-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ramified_max_slope_le_of_model
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:35:15.035167+00:00
-- url     : https://prove2.me/submissions/b5dbfef1-81a4-4bd2-a477-cc6c88152c41

import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
import Definitions.hex_34.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedMaxSlopeLe
import Definitions.hex_34.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClearDenominatorsLattice
import Definitions.hex_76.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ExistsIntegerSmulMemOfSpanTop
import Definitions.hex_b6.hex_d7.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ZsmulGeneratorEqZeroOfProjection
import Theorems.hex_25.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_exists_integer_smul_mem_of_span_top
import Theorems.hex_d9.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_forms_ne_bot
import Theorems.hex_55.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_max_slope_le
import Theorems.hex_bd.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_ramified_rational_ne_bot
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField Matrix
variable (D : D7) (u : D.what₂.Word)
theorem ramified_lattice_ne_bot (h : (D.mem u).A.Mram ≠ ⊥) : (D.fm u).ramL ≠ ⊥ := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ramified_rational_ne_bot D u h)
  obtain ⟨r, hr, hrX⟩ := exists_integer_smul_mem_of_span_top ((D.fm u).lat 0).L ((D.fm u).lat_good 0).2.2 X
  have hrK : (algebraMap (𝓞 D.what₂.LL) D.what₂.LL r) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 D.what₂.LL) D.what₂.LL)]; exact hr
  refine Submodule.ne_bot_iff _ |>.2 ⟨r • X, ⟨hrX, ?_⟩, ?_⟩
  · show r • X ∈ (D.fm u).ramSub
    rw [← algebraMap_smul D.what₂.LL r X]
    exact (D.fm u).ramSub.smul_mem _ hX
  · rw [← algebraMap_smul D.what₂.LL r X]
    exact smul_ne_zero hrK hX0
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField Matrix
variable (D : D7) (u : D.what₂.Word)
theorem solution (M : FreeRankModel (D.mem u).A) (hS : Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u) (hd : 0 < D.duS u) :
    (D.fm u).ramLat.muMax ≤ ((D.fm u).lat 0).muMax := by
  have hT : 3 ≤ (D.mem u).A.T := by
    have h1 : 1 ≤ D.R.f := by
      have h0 : 0 < D.R.n := D.R.toFrame.ord_pos
      have hf : D.R.f = 2 * D.R.n := rfl
      omega
    have h2 : 1 ≤ D.R.N D.R.m := by unfold Ranks.N; have := D.R.m_add_three_le_k; omega
    have h3 : 1 ≤ D.R.f * D.R.N D.R.m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have := hS.1
    have h4 : 2 * D.R.f * D.R.N D.R.m = 2 * (D.R.f * D.R.N D.R.m) := by ring
    omega
  exact ramified_max_slope_le D u (ramified_lattice_ne_bot D u (ramified_forms_ne_bot D u M hT hd))
