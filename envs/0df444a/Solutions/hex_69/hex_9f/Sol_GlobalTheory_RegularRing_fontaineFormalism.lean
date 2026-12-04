-- Prove2me | solution 1 for GlobalTheory.RegularRing.fontaineFormalism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:35:43.970393+00:00
-- url     : https://prove2.me/submissions/d30ae591-e54c-4052-a6ec-31c06bb518fc

import Mathlib
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismTensorEquiv
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfFixed
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Theorems.hex_2d.hex_8f.Thm_GlobalTheory_RegularRing_fontaineFormalism_of_regular
import Theorems.hex_bc.hex_60.Thm_GlobalTheory_Published_FontaineBcris_regular
import Theorems.hex_fa.hex_56.Thm_GlobalTheory_Published_FontaineBcris_tensorInj
import Theorems.hex_69.hex_6e.Thm_ReciprocityTheory_PGsh_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RegularRing
namespace GlobalTheory.RegularRing
theorem _root_.solution (hF : GlobalTheory.Published.FontaineBcris) (l : ℕ) [Fact l.Prime] (P : LocPrime l)
    (AI : LocAinf l P) (hs : GlobalTheory.Per.IsStd P AI) : FontaineFormalism l P :=
  fontaineFormalism_of_regular l P AI (fun C => ⟨hF.tensorInj C, hF.regular C⟩) hs
end GlobalTheory.RegularRing
