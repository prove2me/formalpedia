-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.torusS_le_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:29.420066+00:00
-- url     : https://prove2.me/submissions/33088419-d498-4a9e-96a6-6252f54dd9b5

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c1.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_InfinityCoordAlgebraicIndependent
import Theorems.hex_a8.hex_1e.Thm_P2M_CrystallineSemistableComparison_Pb_tpow_add__9b4161b6b3bf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {d : ℕ} (t : Fin d → Rˣ) (S : Finset (Fin (d + 1))) :
    (torusS K t S : Set R) ⊆ Submodule.span K (tpow t '' expS S) := by
  let M : Submonoid R :=
    { carrier := tpow t '' expS S
      one_mem' := ⟨0, ⟨fun k _ => le_refl 0, fun _ => by simp⟩, by simp [tpow]⟩
      mul_mem' := by
        rintro _ _ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
        refine ⟨m + m', ⟨fun k hk => ?_, fun h0 => ?_⟩, tpow_add' t m m'⟩
        · have := hm.1 k hk; have := hm'.1 k hk; simp only [Pi.add_apply]; omega
        · have := hm.2 h0; have := hm'.2 h0; simp only [Pi.add_apply, Finset.sum_add_distrib]; omega }
  intro x hx
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin K (tpow t '' expS S)) := hx
  rw [Algebra.adjoin_eq_span] at hx'
  exact Submodule.span_mono (Submonoid.closure_le (S := M).2 le_rfl) hx'
end CrystallineSemistableComparison.Pb
