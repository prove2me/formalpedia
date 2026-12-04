-- Prove2me | solution 1 for PositivityTheory.Gud.Symm.Pf.contragredient_product_of_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:56.063471+00:00
-- url     : https://prove2.me/submissions/343c5f11-f211-4595-89dc-e9b1f75bf34d

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_80.hex_c7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
import Theorems.hex_60.hex_02.Thm_PositivityTheory_Gud_Symm_Pf_iso_ctr
import Theorems.hex_55.hex_f6.Thm_PositivityTheory_Gud_Symm_Pf_iu_pr
import Theorems.hex_2c.hex_ca.Thm_PositivityTheory_Gud_Symm_Pf_of_iso_ctr
import Theorems.hex_81.hex_0e.Thm_PositivityTheory_Gud_Symm_Pf_conjugate_product_of_pairs
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_ProdFlatten_sm_pr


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
theorem _root_.solution {h N : ℕ} (x y : Fin h → IrrGL k) (H : ∀ a, C1 (x a) (y a)) (hd : ∑ j, (x j).1 = N)
    (hi : (prodIrr x hd).IsIrreducible) (hu : IsUnitarisable (prodIrr x hd)) :
    ∃ hd' : ∑ j, (y j).1 = N, Nonempty ((contra (prodIrr x hd)).Equiv (prodIrr y hd')) :=
  (conjugate_product_of_pairs x y H hd).imp fun hd' hc => of_iso_ctr x y hd hd' (iso_ctr (sm_pr x hd) (iu_pr x hd hi hu) hc)
end PositivityTheory.Gud.Symm.Pf
