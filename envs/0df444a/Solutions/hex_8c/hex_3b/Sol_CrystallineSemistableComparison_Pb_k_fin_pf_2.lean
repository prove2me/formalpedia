-- Prove2me | solution 2 for CrystallineSemistableComparison.Pb.k_fin_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:39:36.883632+00:00
-- url     : https://prove2.me/submissions/7786b7a5-0655-4159-97a6-de501a018bef

import Mathlib
import Definitions.hex_44.hex_6a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreStH
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_f9.hex_63.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_cech_fin
import Definitions.hex_7c.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamFiniteAndFiltrationBoundedStatement
import Definitions.hex_56.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KFinPf
import Theorems.hex_2a.hex_f6.Thm_CrystallineSemistableComparison_Pb_globSerreSt_h
import Theorems.hex_a5.hex_a7.Thm_CrystallineSemistableComparison_Pb_globVanSt_h
import Theorems.hex_e5.hex_6b.Thm_CrystallineSemistableComparison_Pb_gr_aff_pf
import Theorems.hex_dd.hex_aa.Thm_CrystallineSemistableComparison_Pb_gr_cech_fin_pf
import Theorems.hex_fc.hex_ce.Thm_CrystallineSemistableComparison_Pb_k_iso_pf
import Theorems.hex_3a.hex_80.Thm_CrystallineSemistableComparison_Pb_locGr_h
import Theorems.hex_ed.hex_a9.Thm_CrystallineSemistableComparison_Pb_locVan_h
import Theorems.hex_37.hex_2d.Thm_CrystallineSemistableComparison_Pb_polyTf_h
import Theorems.hex_4d.hex_2a.Thm_GlobalTheory_T_de_rham_finite_and_filtration_bounded
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] [Smooth q] (j : ℕ),
    FiniteDimensional K (HdR q j) ∧ ∀ x ∈ FilR q j (j + 1), x = 0 :=
  GlobalTheory.T.de_rham_finite_and_filtration_bounded locGr_h locVan_h polyTf_h globSerreSt_h globVanSt_h k_iso_pf gr_aff_pf gr_cech_fin_pf
end CrystallineSemistableComparison.Pb
