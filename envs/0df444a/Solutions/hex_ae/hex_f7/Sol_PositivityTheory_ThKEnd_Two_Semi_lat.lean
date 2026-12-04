-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.Semi.lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:51:58.831153+00:00
-- url     : https://prove2.me/submissions/1fd884a8-b689-42ef-b4bf-f57efe18507b

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_95.hex_32.Thm_PositivityTheory_ThKEnd_Two_Semi_p_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {S A B : Type} [Group S] [Group A] [Group B] [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
  {Γ : Subgroup S} {ΓA : Subgroup A} {ΓB : Subgroup B} {j : A →* S} {ι : B →* S} {p : S → A} {π : S →* B}
namespace PositivityTheory.ThKEnd.Two
namespace Semi
theorem _root_.solution [IsTopologicalGroup S] (h : Semi Γ ΓA ΓB j ι p π) (LA : Lat ΓA) (LB : Lat ΓB) (hc : Countable Γ)
    (hd : DiscreteTopology Γ) : Lat Γ := by
  obtain ⟨CA, a1, a2⟩ := LA.cov
  obtain ⟨CB, b1, b2⟩ := LB.cov
  refine ⟨hc, hd, _, (a1.image h.cj).mul (b1.image h.cι), fun s => ?_⟩
  obtain ⟨β, h1, h2⟩ := b2 (π s)
  obtain ⟨α, h3, h4⟩ := a2 (p (ι β * s))
  refine ⟨j α * ι β, mul_mem ((h.hA _).2 h3) (h.hB _ h1), ?_⟩
  rw [← h.dec (j α * ι β * s)]
  refine Set.mul_mem_mul ⟨_, ?_, rfl⟩ ⟨_, ?_, rfl⟩
  · rwa [mul_assoc, h.p_mul]
  · rwa [map_mul, map_mul, h.πj, h.πι, one_mul]
end Semi
end PositivityTheory.ThKEnd.Two
