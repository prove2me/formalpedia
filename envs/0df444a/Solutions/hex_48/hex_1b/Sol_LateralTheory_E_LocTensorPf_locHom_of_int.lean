-- Prove2me | solution 1 for LateralTheory.E.LocTensorPf.locHom_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:43:25.893152+00:00
-- url     : https://prove2.me/submissions/fbd4387b-0f8f-446d-97ec-31d3124359f7

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
open IsLocalRing
namespace LateralTheory.E.LocTensorPf
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (b : A →+* B)
    (hb : b.IsIntegral) : IsLocalHom b := by
  have hm : ((maximalIdeal B).comap b).IsMaximal := by
    let _ := b.toAlgebra
    have : Algebra.IsIntegral A B := ⟨hb⟩
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal B)
  have he := IsLocalRing.eq_maximalIdeal hm
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have : a ∈ (maximalIdeal B).comap b := by rw [he]; exact hna
  exact (IsLocalRing.mem_maximalIdeal _).mp this ha
end LateralTheory.E.LocTensorPf
