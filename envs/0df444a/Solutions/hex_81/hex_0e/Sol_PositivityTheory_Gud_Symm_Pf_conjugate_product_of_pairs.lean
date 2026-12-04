-- Prove2me | solution 1 for PositivityTheory.Gud.Symm.Pf.conjugate_product_of_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:12:29.631617+00:00
-- url     : https://prove2.me/submissions/68837951-ba3b-491b-9b71-f729bbd20b78

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_80.hex_c7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
import Theorems.hex_8e.hex_34.Thm_PositivityTheory_Gud_Symm_Pf_cj_pr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Symm PositivityTheory.Gud.Symm.Pf
open PositivityTheory.RgGu.NR (ConjEquiv)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.ProdFlatten

namespace PositivityTheory.Gud.Symm.Pf
theorem _root_.solution {h N : ℕ} (x y : Fin h → IrrGL k) (H : ∀ a, C1 (x a) (y a)) (hd : ∑ j, (x j).1 = N) :
    ∃ hd' : ∑ j, (y j).1 = N, CjB (pr x hd) (pr y hd') := by
  choose n c c' e e' hc using H
  obtain rfl : x = fun a => ⟨n a, c a⟩ := funext e
  obtain rfl : y = fun a => ⟨n a, c' a⟩ := funext e'
  exact ⟨hd, cj_pr n c c' hd hc⟩
end PositivityTheory.Gud.Symm.Pf
