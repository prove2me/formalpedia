-- Prove2me | solution 1 for GlobalTheory.IwaIdeals.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:02:41.136026+00:00
-- url     : https://prove2.me/submissions/fa7b1e0b-7db8-4cf1-86a2-38cd3c673e3d

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_6e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeHyperbolicLineIdealsAtPlace
import Theorems.hex_f0.hex_5c.Thm_GlobalTheory_IwaIdeals_mem_intAt_iff
import Theorems.hex_d6.hex_f8.Thm_GlobalTheory_CharFin_exists_int_add_nsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IwaIdeals
variable {D : D7}
namespace GlobalTheory.IwaIdeals
theorem _root_.solution {v : Pl D} {ε : AE D} (hεI : ε ∈ intAt D (· = v)) (hε : ∀ a, a ∈ idAt D (· = v) ↔ ε * a = a)
    (M : ℕ) (hM : 0 < M) {a : AE D} (ha : a ∈ intAt D (· = v)) :
    ∃ (o : 𝓞 D.host.E), ∃ t ∈ intAt D (· = v), a = incA D (o : D.host.E) * ε + (M : AE D) * t := by
  obtain ⟨o, w, hw, e⟩ := GlobalTheory.CharFin.exists_int_add_nsmul D.host.F D.host.E M hM (finPart D a)
    (mem_intAt_iff.1 ha).2
  have hME : (M : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hi : (M : AE D) * incA D (M : D.host.E)⁻¹ = 1 := by
    rw [← map_natCast (incA D), ← map_mul, mul_inv_cancel₀ hME, map_one]
  have ha' := (hε a).1 ha.1
  refine ⟨o, ε * (incA D (M : D.host.E)⁻¹ * (a - incA D (o : D.host.E))),
    mem_intAt_iff.2 ⟨Ideal.mul_mem_right _ _ hεI.1, mul_mem (mem_intAt_iff.1 hεI).2 ?_⟩, ?_⟩
  · have e1 : finPart D (a - incA D (o : D.host.E)) = finPart D (M : AE D) * w := by
      rw [RingHom.map_sub, map_natCast, ← nsmul_eq_mul]
      exact sub_eq_of_eq_add' e
    have e2 : finPart D (incA D (M : D.host.E)⁻¹ * (a - incA D (o : D.host.E))) = w := by
      rw [RingHom.map_mul, e1, ← mul_assoc, ← RingHom.map_mul, mul_comm _ (M : AE D), hi, RingHom.map_one, one_mul]
    exact (show finPart D (incA D (M : D.host.E)⁻¹ * (a - incA D (o : D.host.E))) ∈
      GlobalTheory.CharFin.hatRing D.host.F D.host.E from by rw [e2]; exact hw)
  · linear_combination (-1 : AE D) * ha' - (ε * (a - incA D (o : D.host.E))) * hi
end GlobalTheory.IwaIdeals
