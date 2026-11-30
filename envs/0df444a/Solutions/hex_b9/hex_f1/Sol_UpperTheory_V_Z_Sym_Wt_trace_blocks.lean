-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.trace_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:20:28.631048+00:00
-- url     : https://prove2.me/submissions/32e40bdc-5c7f-4b25-b3a4-118d7e983431

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
import Theorems.hex_67.hex_e7.Thm_UpperTheory_V_Z_Sym_Wt_trace_eq_sum_coeff
import Theorems.hex_32.hex_62.Thm_UpperTheory_V_Z_Sym_Wt_glue_apply
import Theorems.hex_92.hex_18.Thm_UpperTheory_V_Z_Sym_Wt_glue_injective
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
theorem _root_.solution [DecidableEq K] (n : K → ℕ)
    (f : MvPolynomial (K × Fin d) ℂ →ₗ[ℂ] MvPolynomial (K × Fin d) ℂ)
    (F : Module.End ℂ (MH d n)) (hF : ∀ P, (F P).1 = f P.1) :
    LinearMap.trace ℂ _ F = ∑ μ ∈ Fintype.piFinset (fun k => deg1 d (n k)),
      coeff (glue μ) (f (monomial (glue μ) 1)) := by
  classical
  haveI := finMH K d n
  have hV : ∀ P, P ∈ MH d n ↔ ∀ m ∈ P.support,
      m ∈ (Fintype.piFinset fun k => deg1 d (n k)).image glue := by
    intro P
    refine (memMH K d n P).trans ?_
    refine forall₂_congr fun m _ => ?_
    constructor
    · intro h
      refine Finset.mem_image.2 ⟨fun k => Finsupp.equivFunOnFinite.symm fun p => m (k, p.2), ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro k
        rw [mem_homogeneousExponentsOneBlock]
        simpa using h k
      · ext ⟨k, i⟩
        simp [glue_apply]
    · intro hm k
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hm
      rw [Fintype.mem_piFinset] at hμ
      simp only [glue_apply]
      exact mem_homogeneousExponentsOneBlock.1 (hμ k)
  rw [trace_eq_sum_coeff (MH d n) _ hV f F hF,
    Finset.sum_image (fun x _ y _ h => glue_injective h)]
end UpperTheory.V.Z.Sym.Wt
