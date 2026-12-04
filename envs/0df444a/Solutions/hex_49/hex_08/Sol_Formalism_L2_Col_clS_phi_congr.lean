-- Prove2me | solution 1 for Formalism.L2.Col.clS_phi_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:49:52.345981+00:00
-- url     : https://prove2.me/submissions/704118d7-76dd-46ed-9ddd-736040f9bd08

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_a9.hex_f9.Thm_Formalism_L2_Col_free_point_column_formula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (y : HomE E n' n) (r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))) {t t' : Loc.FC n' (c + 1) n c → E}
    (p : Loc.FC n' (c + 1) n c) (h : ∀ p' : Loc.FC n' (c + 1) n c, p'.1.2.1 - n' < p.1.2.1 - n' → t p' = t' p') :
    clS_phi y r t p = clS_phi y r t' p := by
  unfold clS_phi
  refine Finset.sum_congr rfl fun s' _ => ?_
  split_ifs with h1
  · rw [free_point_column_formula, free_point_column_formula]
    split_ifs with hf
    · have h0 : n' ≤ s'.1 := hf.1
      rw [h ⟨(p.1.1, s'), hf⟩ (by show s'.1 - n' < p.1.2.1 - n'; omega)]
    · rfl
  · rfl
end Formalism.L2.Col
