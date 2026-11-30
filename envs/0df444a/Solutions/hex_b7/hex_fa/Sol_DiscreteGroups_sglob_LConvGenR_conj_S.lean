-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenR.conj_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:35:56.729206+00:00
-- url     : https://prove2.me/submissions/3415d397-b992-476b-9ef9-8ec609d26e64

import Definitions.hex_12.hex_68.Def_Development_DiscreteGroups_GlobalIrreducibility_KUSStable
import Definitions.hex_bb.hex_f9.Def_Development_DiscreteGroups_GlobalIrreducibility_NeTopOfConj
import Theorems.hex_3b.hex_a0.Thm_DiscreteGroups_sglob_LConvGenR_univ_supp
import Theorems.hex_7f.hex_e4.Thm_DiscreteGroups_sglob_LConvGenM_TopLeft_good
import Theorems.hex_29.hex_64.Thm_DiscreteGroups_sglob_LConvGenM_conj_colU
import Theorems.hex_39.hex_c3.Thm_DiscreteGroups_sglob_LConvGenM_dotj_colMul
import Theorems.hex_68.hex_3c.Thm_DiscreteGroups_sglob_LConvGenR_KN_stable
import Theorems.hex_dc.hex_6f.Thm_DiscreteGroups_sglob_LConvGenR_conj_apply
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix DiscreteGroups.sglob.LConvGenM
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenR
variable {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ (GL (Fin n) k) V) (ψ : AddChar k Circle)
namespace DiscreteGroups.sglob.LConvGenR
theorem _root_.solution (j : ℕ) (hj : j < n) (x : GL (Fin n) k) (hx : TopLeft j (x : Matrix (Fin n) (Fin n) k))
    (hy : TopLeft j ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)) (ξ : Fin n → k) {w : V}
    (hw : w ∈ KN π ψ (j + 1) ⊔ KUS π ψ j Finset.univ (rowMul j ξ ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))) :
    π x⁻¹ w ∈ KN π ψ (j + 1) ⊔ KUS π ψ j Finset.univ ξ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  rw [map_add]
  refine Submodule.add_mem_sup (KN_stable π ψ j _ hy.good (by rw [inv_inv]; exact hx.good) ha) ?_
  refine (Submodule.span_le.2 ?_ : KUS π ψ j Finset.univ (rowMul j ξ ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))
    ≤ (KUS π ψ j Finset.univ ξ).comap (π x⁻¹)) hb
  rintro _ ⟨c, -, v, rfl⟩
  refine Submodule.subset_span ⟨colMul j ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) c, univ_supp _, π x⁻¹ v, ?_⟩
  rw [map_sub, map_smul, conj_apply, inv_inv, conj_colU j hj x hx hy, dotj_colMul]
end DiscreteGroups.sglob.LConvGenR
