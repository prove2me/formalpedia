-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.finMH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:11:11.513543+00:00
-- url     : https://prove2.me/submissions/965a1abb-2538-40b6-90d7-9997e1fe2083

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Theorems.hex_0b.hex_b5.Thm_UpperTheory_V_Z_Sym_Wt_memMH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V.Z.Sym.Wt
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Wt.FinMH := by
  intro K _ d n
  have hle : MH d n ≤ MvPolynomial.restrictDegree (K × Fin d) ℂ (∑ k, n k) := by
    intro P hP
    rw [MvPolynomial.mem_restrictDegree]
    rintro m hm ⟨k, i⟩
    have h := (memMH K d n P).1 hP m hm k
    calc m (k, i) ≤ ∑ j, m (k, j) :=
          Finset.single_le_sum (f := fun j => m (k, j)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
      _ = n k := h
      _ ≤ ∑ k, n k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
end UpperTheory.V.Z.Sym.Wt
