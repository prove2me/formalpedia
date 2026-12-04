-- Prove2me | solution 1 for GlobalTheory.RawLift.FamSum.cmp_famProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:29:18.167985+00:00
-- url     : https://prove2.me/submissions/16cec8d3-0252-490b-8cb2-627e4c74fcc6

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_75.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumInnerProductFinsuppLocalCosetFamilies
import Theorems.hex_f1.hex_71.Thm_GlobalTheory_RawLift_FamSum_map_listProd
import Theorems.hex_e3.hex_a5.Thm_GlobalTheory_RawLift_FamSum_fid_orth
import Theorems.hex_22.hex_35.Thm_GlobalTheory_RawLift_FamSum_trivAt_of_supp
import Theorems.hex_45.hex_b8.Thm_GlobalTheory_RawLift_FamSum_cmp_self
import Theorems.hex_f0.hex_7b.Thm_GlobalTheory_RawLift_FamSum_cmp_other
import Theorems.hex_ab.hex_89.Thm_GlobalTheory_RawLift_Eu_trivial_level_coset_representative_mem_level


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
theorem _root_.solution (R : RealDat D A Ks) (i : Fin D.R.m) (v : HeightOneSpectrum (𝓞 D.host.F))
    (c : GA D (Wc D i) →* GA D (Wc D i))
    (hc : ∀ g, SuppF (Wc D i) (Eu.fid D v) (c g) ∧ TrivAt (Wc D i) (Eu.fid D v) (g * (c g)⁻¹))
    (F : ∀ v, Eu.LX R i v) (hF : {w | F w ≠ Eu.lx0 R i w}.Finite) :
    (c (Eu.famProd R i F))⁻¹ * Eu.rep (F v) ∈ levW R i := by
  unfold Eu.famProd
  rw [dif_pos hF, map_listProd c v (fun w => Eu.rep (F w)) (cmp_self _ (rep_supp (F v)).2 (hc _).1 (hc _).2)
    (fun w hw => cmp_other _ (trivAt_of_supp _ (fid_orth hw.symm) (rep_supp (F w)).2) (hc _).1 (hc _).2) _
    (Finset.nodup_toList _)]
  split_ifs with h
  · rw [inv_mul_cancel]; exact one_mem _
  · have : F v = Eu.lx0 R i v := by
      by_contra hne
      exact h (Finset.mem_toList.2 (hF.mem_toFinset.2 hne))
    rw [inv_one, one_mul, this]
    exact Eu.trivial_level_coset_representative_mem_level R i v
end GlobalTheory.RawLift.FamSum
