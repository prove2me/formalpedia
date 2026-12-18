-- Prove2me | solution 1 for GlobalTheory.TorRef.refineSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:34:53.847485+00:00
-- url     : https://prove2.me/submissions/e0ca632c-70ac-4adc-8ef9-4ea923058a33

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RefinementHolds
import Theorems.hex_cb.hex_ab.Thm_GlobalTheory_TorRef_posPart_evalZ
import Theorems.hex_44.hex_33.Thm_GlobalTheory_TorRef_isCone_posPart_iff
import Theorems.hex_ad.hex_57.Thm_GlobalTheory_TorRef_isPolFanOn_posPart
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_62.hex_35.Thm_GlobalTheory_PolFan_exists_fine_invariant_fan
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ShFam
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : RefineSt := by
  intro E _ _ _ H q g φs 𝒩 hg hφs h𝒩
  obtain ⟨φ', k1, k2, k3, k4, k5, k6⟩ :=
    exists_fine_invariant_fan H hφs hg 𝒩 fun N hN => h𝒩 N hN
  refine ⟨posPart φ', fun X _ _ _ _ hX => isPolFanOn_posPart (k1 X hX), fun X _ _ _ _ hX m γ hγ =>
    k2 X hX m γ ((isCone_posPart_iff (k1 X hX)).1 hγ), fun σ hσ n B => ?_, fun X _ _ _ _ be hbe hp => ?_,
    ⟨fun n k B => ?_, fun n B => le_max_right _ _⟩, fun X _ _ _ _ hX m γ hγ => ?_⟩
  · show max _ 0 = max _ 0
    rw [k3 σ hσ n B]
  · rw [posPart_evalZ]
    exact lt_max_of_lt_left (k4 X be hbe hp)
  · show max _ 0 = (k : ℝ) * max _ 0
    rw [k5 n k B, mul_max_of_nonneg _ _ (Nat.cast_nonneg k), mul_zero]
  · exact k6 X hX m γ ((isCone_posPart_iff (k1 X hX)).1 hγ)
end GlobalTheory.TorRef
