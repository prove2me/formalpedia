-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__exampleNewtypes_idempotent_zero_cbbd15043f6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:35:28.133634+00:00
-- url     : https://prove2.me/submissions/b8d3adda-b214-428f-a53f-08f5a346d8a6

import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Theorems.hex_38.hex_4c.Thm_P2M_Formalism_BasicNotions_Examples__labelPolynomial_not_squarefree_16bd17994ecd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] Classical.propDecidable
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R) (h : NHyp H what₂)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (ht htm teichC teichC_inj iota iota_inj) (g) :
    (toyNtypes H what₂ h ht htm teichC teichC_inj iota iota_inj).e0.coeff g = 0 := by
  have : Fact (H.g 0).Prime := ⟨H.g_prime 0⟩
  refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
  split_ifs with hg
  · have hf : 0 < R.f := by unfold Ranks.f Ranks.n; positivity
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, (⟨0, hf⟩ : Fin R.f)⟩) ?_
    show (trivialSeriesIdempotent _ _ _).coeff _ = 0
    unfold trivialSeriesIdempotent
    rw [if_neg]
    · rfl
    · intro e
      have h2 : 2 ≤ R.r := by have := R.m_add_three_le_k; unfold Ranks.r; omega
      exact labelPolynomial_not_squarefree R.r (H.g 0) h2 (e ▸ (hg 0).1.2.1 (⟨0, hf⟩ : Fin R.f))
  · rfl
end Formalism.BasicNotions.Examples₂
