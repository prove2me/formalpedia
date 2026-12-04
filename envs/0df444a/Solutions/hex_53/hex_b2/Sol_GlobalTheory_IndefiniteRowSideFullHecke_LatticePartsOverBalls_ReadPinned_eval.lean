-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls.ReadPinned.eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:15:43.94725+00:00
-- url     : https://prove2.me/submissions/4913cda5-0d70-4647-90ef-98b37bf5d5ac

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_8d.hex_00.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeJ
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_88.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumKeepingLattice
import Theorems.hex_ad.hex_d4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticePartsOverBalls_base_of_tie
import Theorems.hex_b5.hex_46.Thm_Formalism_IndefR_FWT_exists_ext_of_isKsForm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (i : Fin D.R.m)
variable {T R κ v₀ i}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls
namespace ReadPinned
theorem _root_.solution (fw : FWTie T R κ v₀) (H : ReadPinned T R κ v₀ i)
    (hV : T.V ((i : ℕ) + 1) (res T (sg0 D A)) = Wc D i) (f : Cu T κ i) :
    evAt R i (sg0 D A) (v₀ i (sg0 D A)) (fw.jK i (sg0 D A) f) = phiC T hV (wtA (κ i)) (f : T.R ((i : ℕ) + 1)) := by
  obtain ⟨_, -, jK, hjK⟩ := H.frame
  obtain ⟨j', hj'⟩ := exists_ext_of_isKsForm (R.FW i) (fw.ks i) (fw.e i) (sg0 D A) jK
  exact fw.ev i _ (base_of_tie (i := i) fw).2.1 hV ⟨j', fun f => (congrArg (evAt R i _ (v₀ i _)) (hj' f)).trans (hjK f)⟩ f
end ReadPinned
end GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls
