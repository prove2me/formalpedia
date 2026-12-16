-- Prove2me | solution 1 for GlobalTheory.SquareDict.AlgSmall.fockVector_product_adjointReading_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:31.282861+00:00
-- url     : https://prove2.me/submissions/c47c86d7-f97c-4f78-b99c-67de33e0e8ea

import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_03.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProduct
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_3e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSquareProductRouteBEqExternalProduct
import Definitions.hex_b6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteCombinationMulLiftByDegree
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_e7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteDatumMemAlgebraicVectorsGridFrames
import Theorems.hex_ec.hex_db.Thm_GlobalTheory_SquareDict_AlgSmall_rd_vac
import Theorems.hex_a8.hex_9e.Thm_GlobalTheory_SquareDict_AlgSmall_rd_ptF
import Theorems.hex_28.hex_ce.Thm_GlobalTheory_SquareDict_AlgSmall_fockVacuum_externalProductOnHermitianSum
import Theorems.hex_7e.hex_d2.Thm_GlobalTheory_SquareDict_AlgSmall_fockVector_externalProductOnHermitianSum
import Theorems.hex_73.hex_f1.Thm_GlobalTheory_SquareDict_AlgSmall_frSgn_false_cart
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.SquareDict GlobalTheory.SquareDict.AlgSmall
open GlobalTheory.FockAdjoint GlobalTheory.PairLift
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {S V : HSp D}
namespace GlobalTheory.SquareDict.AlgSmall
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) {U : HSp D} (A : Fr S) (B : Fr U) (B' : Fr V)
    {f : WO S U → ℂ} {g : WO (negSp V) S → ℂ} (hf : IsVacF ψ θ A B f) (hg : IsVacF ψ θ (negFr B') A g)
    (P : PolF D U.rank S.rank) (Q : PolF D S.rank (negSp V).rank) :
    box2 (ptF ψ θ A B f P) (rd S V (ptF ψ θ (negFr B') A g Q)) ∈
      GlobalTheory.SquareComm.algF ψ θ false A (GlobalTheory.SquareComm.frSum B B') := by
  obtain ⟨Q', hQ⟩ := rd_ptF hψ hθ A B' hg.1 Q
  have hg' := rd_vac hψ hθ A B' hg
  obtain ⟨R, hR⟩ := fockVector_externalProductOnHermitianSum B B' hψ hθ A hf.1 hg'.1 P Q'
  have hv := fockVacuum_externalProductOnHermitianSum B B' hψ hθ A hf hg'
  have e : (GlobalTheory.SquareComm.frSgn false A).cart = A.cart := funext (frSgn_false_cart A)
  rw [hQ, hR]
  refine Submodule.subset_span ⟨box2 f (rd S V g), R, ⟨hv.1, fun τ => ?_⟩, ?_⟩
  · rw [e]; exact hv.2 τ
  · unfold GlobalTheory.SquareComm.fockF
    rw [e]; rfl
end GlobalTheory.SquareDict.AlgSmall
