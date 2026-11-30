-- Prove2me | solution 1 for GlobalTheory.PlaceApprox.exists_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:30:09.751727+00:00
-- url     : https://prove2.me/submissions/52c38aca-37a8-48a8-802d-f157087186c6

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Theorems.hex_ed.hex_00.Thm_GlobalTheory_PlaceApprox_exists_rat_near
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceApprox
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace GlobalTheory.PlaceApprox
theorem _root_.solution (h : ∀ m : ℕ, ∃ ε : 𝓞 D.host.K, IsIdem D lam m ε) (c : D.host.K) :
    ∃ x : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] x = homP D lam c := by
  have hc : IsClosed (Set.range (algebraMap ℚ_[p] ℂ_[p])) :=
    (algebraMap_isometry ℚ_[p] ℂ_[p]).isClosedEmbedding.isClosed_range
  have : homP D lam c ∈ closure (Set.range (algebraMap ℚ_[p] ℂ_[p])) := by
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨t, ht⟩ := exists_rat_near D lam h c η hη
    exact ⟨t, ⟨t, map_ratCast _ t⟩, by rwa [dist_eq_norm]⟩
  rwa [hc.closure_eq] at this
end GlobalTheory.PlaceApprox
