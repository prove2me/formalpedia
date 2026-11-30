-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.trace_one_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:15:56.394411+00:00
-- url     : https://prove2.me/submissions/cb409932-9ef8-48ea-9c23-15cd30af7765

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
import Theorems.hex_67.hex_e7.Thm_UpperTheory_V_Z_Sym_Wt_trace_eq_sum_coeff
import Theorems.hex_18.hex_b2.Thm_UpperTheory_V_Z_Sym_Wt_mem_homogeneousExponentsOneBlock
import Theorems.hex_b9.hex_9f.Thm_UpperTheory_V_Z_Sym_Wt_finMH
import Theorems.hex_0b.hex_b5.Thm_UpperTheory_V_Z_Sym_Wt_memMH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution (n : ℕ) (f : MvPolynomial (Unit × Fin d) ℂ →ₗ[ℂ] MvPolynomial (Unit × Fin d) ℂ)
    (F : Module.End ℂ (MH d fun _ : Unit => n)) (hF : ∀ P, (F P).1 = f P.1) :
    LinearMap.trace ℂ _ F = ∑ m ∈ deg1 d n, coeff m (f (monomial m 1)) := by
  haveI := finMH Unit d (fun _ : Unit => n)
  refine trace_eq_sum_coeff _ _ (fun P => ?_) f F hF
  refine (memMH Unit d (fun _ => n) P).trans ?_
  simp only [mem_homogeneousExponentsOneBlock]
  constructor
  · intro h m hm
    exact h m hm ()
  · rintro h m hm ⟨⟩
    exact h m hm
end UpperTheory.V.Z.Sym.Wt
