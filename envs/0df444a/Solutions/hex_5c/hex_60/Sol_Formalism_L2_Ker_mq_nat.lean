-- Prove2me | solution 1 for Formalism.L2.Ker.mq_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:49.486057+00:00
-- url     : https://prove2.me/submissions/b282ef91-9d94-4fbd-a39e-45b521c72865

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution {q a b : ℕ} (hq : q.Prime) (h : a * b = q ^ 2) (ha : a ≠ 1) (hb : b ≠ 1) : a = q := by
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hq).1 (Dvd.intro b h)
  interval_cases k
  · exact absurd (pow_zero q) ha
  · exact pow_one q
  · exfalso
    apply hb
    have h0 : 0 < q ^ 2 := pow_pos hq.pos 2
    exact Nat.eq_of_mul_eq_mul_left h0 (by rw [h, mul_one])
end Formalism.L2.Ker
