-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.acris_zero_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:35:55.976726+00:00
-- url     : https://prove2.me/submissions/e96591c6-7e74-4e3e-be74-ec6918af4bed

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_40.hex_a6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_RHofTrSurj
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution : Function.Surjective (PAlg.base l).cris0 := by
  rintro ⟨y, hy⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    have hx : xi0 l ∈ RingHom.ker (theta0 l) := by
      rw [ker_theta0]; exact Ideal.mem_span_singleton_self _
    refine ⟨⟨dpw k (xi0 l), ACris.dpow_mem hx k⟩, Subtype.ext ?_⟩
    show awayW (RingHom.id (Ob l)) (dpw k (xi0 l)) = _
    rw [awayW_id, RingHom.id_apply, dpw]
    show _ = Ring.inverse _ * algebraMap _ _ (WittVector.map (RingHom.id (Ob l)) (xi0 l)) ^ k
    rw [wmap_id]
    rfl
  | algebraMap r =>
    refine ⟨algebraMap (Ainf l) (Acris0 l) r, Subtype.ext ?_⟩
    show awayW (RingHom.id (Ob l)) (algebraMap (Ainf l) (WL l (Ob l)) r) = _
    rw [awayW_id, RingHom.id_apply]
    rfl
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
end CrystallineSemistableComparison.Pb.Kap
