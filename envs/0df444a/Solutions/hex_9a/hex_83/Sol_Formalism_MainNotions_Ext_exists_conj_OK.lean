-- Prove2me | solution 1 for Formalism.MainNotions.Ext.exists_conj_OK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:51:57.936321+00:00
-- url     : https://prove2.me/submissions/8074a71e-56bf-44bd-9274-158657216bf5

import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_00.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyLogGammaSmallHolds
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric NumberField
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.MainNotions.Ext
theorem _root_.solution (a : 𝓞 D.host.K) : ∃ a' : 𝓞 D.host.K, (((a' : D.host.K)) : D.host.E) = D.host.conj ((a : D.host.K) : D.host.E) := by
  have hsq : D.host.conj D.host.sqd ∈ IntermediateField.adjoin ℚ {D.host.sqd} := by
    rw [D.host.gal_sqd]
    exact mul_mem (intCast_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have hmap : IntermediateField.map (D.host.conj : D.host.E →ₐ[ℚ] D.host.E)
      (IntermediateField.adjoin ℚ {D.host.sqd}) ≤ IntermediateField.adjoin ℚ {D.host.sqd} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_simple_le_iff.2 hsq
  have hx : ((a : D.host.K) : D.host.E) ∈ IntermediateField.adjoin ℚ {D.host.sqd} := (a : D.host.K).2
  have hK : D.host.conj ((a : D.host.K) : D.host.E) ∈ D.host.K :=
    hmap ((IntermediateField.mem_map _).2 ⟨_, hx, rfl⟩)
  have hint : IsIntegral ℤ (⟨_, hK⟩ : D.host.K) := by
    rw [← isIntegral_algebraMap_iff (algebraMap D.host.K D.host.E).injective]
    have ha : IsIntegral ℤ ((a : D.host.K) : D.host.E) :=
      (isIntegral_algebraMap_iff (algebraMap D.host.K D.host.E).injective).2 a.isIntegral_coe
    exact ha.map D.host.conj.toAlgHom.toRingHom.toIntAlgHom
  let b : integralClosure ℤ D.host.K := ⟨⟨_, hK⟩, hint⟩
  exact ⟨b, rfl⟩
end Formalism.MainNotions.Ext
