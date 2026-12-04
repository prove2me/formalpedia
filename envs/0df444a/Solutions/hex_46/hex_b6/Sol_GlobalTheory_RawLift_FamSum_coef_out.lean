-- Prove2me | solution 1 for GlobalTheory.RawLift.FamSum.coef_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:10:08.590159+00:00
-- url     : https://prove2.me/submissions/294795ef-3459-4801-be1c-964e47882f8d

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_75.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumInnerProductFinsuppLocalCosetFamilies
import Theorems.hex_77.hex_a8.Thm_GlobalTheory_RawLift_FamSum_out_famCls
import Theorems.hex_5a.hex_30.Thm_GlobalTheory_RawLift_FamSum_coef_famProd
import Theorems.hex_43.hex_91.Thm_GlobalTheory_RawLift_Model_coef_mul_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.FamSum
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.RawLift.FamSum
theorem _root_.solution (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (hM : FinMult R i t) (hLF : LevFix R i t)
    (hVN : VecNe R i t) {μ 𝓕} (hμ : IsCovolOne (ratL (Wc D i) (Vc D i)) μ 𝓕)
    (F : {F : ∀ v, Eu.LX R i v // {w | F w ≠ Eu.lx0 R i w}.Finite}) :
    coef R i t μ 𝓕 ((famCls R i F).out : GfC (Wc D i)) = ∏ᶠ v, Eu.acoef R i t μ 𝓕 v (F.1 v) := by
  obtain ⟨k, hk, e⟩ := out_famCls R i F
  rw [e, Model.coef_mul_lev R i t hLF μ 𝓕 _ k hk, coef_famProd R i t hM hLF hVN hμ F.1 F.2]
end GlobalTheory.RawLift.FamSum
