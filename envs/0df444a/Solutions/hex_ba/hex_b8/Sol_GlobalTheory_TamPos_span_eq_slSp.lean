-- Prove2me | solution 1 for GlobalTheory.TamPos.span_eq_slSp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:59:12.850895+00:00
-- url     : https://prove2.me/submissions/4adee816-b49f-4714-9f0e-51d1579b54f4

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
import Theorems.hex_d8.hex_1b.Thm_GlobalTheory_TamPos_finrank_slSp_le
import Theorems.hex_0b.hex_5e.Thm_GlobalTheory_TamPos_lieLat_le_slSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
local notation "F" => maximalRealSubfield E
namespace GlobalTheory.TamPos
theorem _root_.solution (G : Matrix (Fin r) (Fin r) E) (hG : G.det ≠ 0) (Λ : Submodule (𝓞 E) (Fin r → E))
    (e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E) (he : ∀ i, e i ∈ lieLat G Λ)
    (hli : LinearIndependent F e) : Submodule.span F (Set.range e) = slSp G := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact lieLat_le_slSp G Λ (he i)
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact finrank_slSp_le G hG
end GlobalTheory.TamPos
