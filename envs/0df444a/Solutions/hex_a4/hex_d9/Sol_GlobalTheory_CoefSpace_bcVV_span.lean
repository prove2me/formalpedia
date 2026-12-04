-- Prove2me | solution 1 for GlobalTheory.CoefSpace.bcVV_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:02:51.911302+00:00
-- url     : https://prove2.me/submissions/6036f72d-b068-4e0d-9460-1ea5d9214ff4

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_d0.hex_bf.Thm_GlobalTheory_Proof_TensorMapDescent_bVVfun_desc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open scoped ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.CoefSpace
theorem _root_.solution {K : Type} [Field K] (φ : K →+* ℂ) (lam : ι → DomWeight n) :
    Submodule.span ℂ (Set.range fun i => bcVV φ lam (bVV K lam i)) = ⊤ := by
  rw [eq_top_iff, ← (bVV ℂ lam).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨F, hF, e⟩ := GlobalTheory.Proof.TensorMapDescent.bVVfun_desc φ lam i
  have : bVV ℂ lam i = bcVV φ lam ⟨F, hF⟩ := Subtype.ext ((bVV_coe ℂ lam i).trans e)
  rw [this, ← (bVV K lam).sum_repr ⟨F, hF⟩, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end GlobalTheory.CoefSpace
