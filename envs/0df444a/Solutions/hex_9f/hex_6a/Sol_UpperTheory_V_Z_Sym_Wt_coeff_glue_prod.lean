-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.coeff_glue_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:19:08.731491+00:00
-- url     : https://prove2.me/submissions/f40588e6-4e51-497f-8556-95de9767fc00

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
import Theorems.hex_92.hex_18.Thm_UpperTheory_V_Z_Sym_Wt_glue_injective
import Theorems.hex_39.hex_b3.Thm_UpperTheory_V_Z_Sym_Wt_prod_rename_monomial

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
theorem _root_.solution (μ : K → (Unit × Fin d →₀ ℕ)) (P : K → MvPolynomial (Unit × Fin d) ℂ) :
    coeff (glue μ) (∏ k, rename (inB k) (P k)) = ∏ k, coeff (μ k) (P k) := by
  classical
  have hP : ∀ k, rename (inB k) (P k) =
      ∑ m ∈ (P k).support, rename (inB k) (monomial m (coeff m (P k))) := by
    intro k
    conv_lhs => rw [(P k).as_sum]
    rw [map_sum]
  simp_rw [hP]
  rw [Finset.prod_univ_sum]
  simp_rw [prod_rename_monomial]
  rw [coeff_sum]
  simp_rw [coeff_monomial, glue_injective.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Fintype.mem_piFinset] at h
    push_neg at h
    obtain ⟨k, hk⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact MvPolynomial.notMem_support_iff.1 hk
end UpperTheory.V.Z.Sym.Wt
