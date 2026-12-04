-- Prove2me | solution 2 for GlobalTheory.T.exists_pow_eq_of_kaehler_D_eq_zero_of_smooth_domain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:27:17.152575+00:00
-- url     : https://prove2.me/submissions/43f0556a-172b-40fa-a685-d67e5828b5db

import Mathlib
import Definitions.hex_7b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDo
import Definitions.hex_2d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDifferentialEqZeroOfSmoothDoStatement
import Theorems.hex_6c.hex_19.Thm_GlobalTheory_exists_pow_eq_of_kaehlerDifferential_eq_zero_of_smooth_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (hk : (p : k) = 0) (S : Type) [CommRing S] [IsDomain S] [Algebra k S] [Algebra.Smooth k S] (f : S), KaehlerDifferential.D k S f = 0 → ∃ h : S, h ^ p = f := by
  first
  | exact GlobalTheory.exists_pow_eq_of_kaehlerDifferential_eq_zero_of_smooth_domain
  | (intros; exact GlobalTheory.exists_pow_eq_of_kaehlerDifferential_eq_zero_of_smooth_domain)
  | (apply GlobalTheory.exists_pow_eq_of_kaehlerDifferential_eq_zero_of_smooth_domain <;> first | assumption | infer_instance)
