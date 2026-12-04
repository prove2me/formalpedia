-- Prove2me | solution 1 for GlobalTheory.GoodRowMono.mono0_of_separable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:52:33.564504+00:00
-- url     : https://prove2.me/submissions/61e410be-add5-4926-8f58-3034329e7b1b

import Mathlib
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoMonodromyOfInertiaSeparableCharpoly
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
import Theorems.hex_b0.hex_da.Thm_GlobalTheory_WeilDeligne_WD_noMonodromy_of_inertia_separable_charpoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf
noncomputable section
open GlobalTheory GlobalTheory.GoodRowMono
variable (D : D7)
namespace GlobalTheory.GoodRowMono
theorem _root_.solution (T : GlobalTheory.RowTie.WDTie D.nd D.naut) {w : PlE D.host} (L : D.naut.LP w) {s : G D.host.E D.nd.Om}
    (hs : s ∈ Ine (F := D.host.E) (D.nd.plOm.1 w)) (h : (D.naut.inePol L s).Separable) : D.naut.mono0 L := by
  rw [T.mono0]
  rw [T.inePol w L s hs] at h
  exact GlobalTheory.WeilDeligne.WD.noMonodromy_of_inertia_separable_charpoly D.host.E D.nd.Om _ w (D.nd.plOm.2 w) (T.e w L) s hs h
end GlobalTheory.GoodRowMono
