-- Prove2me | solution 1 for GlobalTheory.RawLift.FamSum.coef_famProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:12.223572+00:00
-- url     : https://prove2.me/submissions/762428b9-85c3-4497-89a9-064e51ca1c63

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_75.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumInnerProductFinsuppLocalCosetFamilies
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_RawLift_FamSum_mul_listProd
import Theorems.hex_39.hex_38.Thm_GlobalTheory_RawLift_FamSum_isFinIdem_fid
import Theorems.hex_e3.hex_a5.Thm_GlobalTheory_RawLift_FamSum_fid_orth
import Theorems.hex_29.hex_45.Thm_GlobalTheory_RawLift_FamSum_trivAt_iff
import Theorems.hex_22.hex_35.Thm_GlobalTheory_RawLift_FamSum_trivAt_of_supp
import Theorems.hex_eb.hex_1c.Thm_GlobalTheory_RawLift_Eu_local_coefficient_trivial_level_coset
import Theorems.hex_7a.hex_5c.Thm_GlobalTheory_RawLift_Model_coef_one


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
    (F : ∀ v, Eu.LX R i v) (hF : {w | F w ≠ Eu.lx0 R i w}.Finite) :
    coef R i t μ 𝓕 (Eu.famProd R i F) = ∏ᶠ v, Eu.acoef R i t μ 𝓕 v (F v) := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := hF.toFinset), ← Finset.prod_map_toList]
  · unfold Eu.famProd
    rw [dif_pos hF]
    refine mul_listProd (coef R i t μ 𝓕) (Model.coef_one R i t hVN μ 𝓕 hμ) (fun w => Eu.rep (F w))
      (fun v => GfC (Wc D i) ⊓ GlobalTheory.IdemSupport.suppGroup (Wc D i) (1 - Eu.fid D v)) (fun v w hw => ?_)
      (fun v γ hγ => ?_) _ (Finset.nodup_toList _)
    · exact ⟨(rep_supp (F w)).1, (trivAt_iff _ _ _).1 (trivAt_of_supp _ (fid_orth hw.symm) (rep_supp (F w)).2)⟩
    · exact hM μ 𝓕 hμ v _ (isFinIdem_fid D v) γ hγ.1 ((trivAt_iff _ _ _).2 hγ.2) _ (rep_supp (F v)).2
  · intro v hv
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro e
    apply hv
    change Eu.acoef R i t μ 𝓕 v (F v) = 1
    rw [e]
    exact Eu.local_coefficient_trivial_level_coset hLF hVN hμ v
end GlobalTheory.RawLift.FamSum
