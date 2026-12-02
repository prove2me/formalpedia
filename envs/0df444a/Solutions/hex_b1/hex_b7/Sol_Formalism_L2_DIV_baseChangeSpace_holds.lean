-- Prove2me | solution 1 for Formalism.L2.DIV.baseChangeSpace_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:15:56.352948+00:00
-- url     : https://prove2.me/submissions/4dfbaff0-119d-4cf4-aa08-6014a076fe5e

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_60.hex_a4.Thm_Formalism_L2_DIV_bc_VV_eq
import Theorems.hex_78.hex_d6.Thm_Formalism_L2_DIV_bc_gen_bid
import Theorems.hex_24.hex_d9.Thm_Formalism_L2_DIV_bc_map_mem_span
import Theorems.hex_c1.hex_dc.Thm_Formalism_L2_DIV_bc_descent_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution : BaseChangeSpace := by
  intro K K' _ _ j ι _ n lam
  have h2 : Submodule.span K' ((fun F : Pol K ι n => MvPolynomial.map j F) '' (VV K lam : Set (Pol K ι n))) =
      VV K' lam := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨F, hF, rfl⟩
      rw [SetLike.mem_coe, bc_VV_eq K lam] at hF
      have := bc_map_mem_span j _ hF
      rw [← bc_gen_bid] at this
      rw [SetLike.mem_coe, bc_VV_eq K' lam]
      exact this
    · rw [bc_VV_eq K' lam, bc_gen_bid j]
      refine Submodule.span_mono (Set.image_mono ?_)
      rw [bc_VV_eq K lam]
      exact Submodule.subset_span
  refine ⟨fun F => ⟨fun hF => ?_, fun hF => ?_⟩, h2⟩
  · rw [← h2]
    exact Submodule.subset_span ⟨F, hF, rfl⟩
  · have h3 : VV K' lam = Submodule.span K' (Set.range fun i => MvPolynomial.map j (bVVfun K lam i)) := by
      rw [← h2, ← (bVVfun_spec K lam).2]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨G, hG, rfl⟩
        have := bc_map_mem_span j _ hG
        rwa [← Set.range_comp] at this
      · refine Submodule.span_mono ?_
        rintro _ ⟨i, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    rw [h3] at hF
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K').1 hF
    obtain ⟨d, hd⟩ := bc_descent_span j (bVVfun K lam) c F hc.symm
    rw [hd, ← (bVVfun_spec K lam).2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end Formalism.L2.DIV
