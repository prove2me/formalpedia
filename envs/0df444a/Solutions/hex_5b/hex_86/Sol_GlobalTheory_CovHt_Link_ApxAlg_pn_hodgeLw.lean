-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.ApxAlg.pn_hodgeLw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:21:22.641252+00:00
-- url     : https://prove2.me/submissions/97df4637-85c3-434b-80d6-9ace8acd2f13

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
import Theorems.hex_a3.hex_a9.Thm_GlobalTheory_CovHt_Link_ApxAlg_pn_eqRec
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApxAlg
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.CovHt.Link.ApxAlg
theorem _root_.solution (x : ToroidalCompactificationData s) (Φ : s.Flag) (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (la : AllWt.Weight S.Dw) :
    (cxSt D.what₂.LL).pn _ σ _ (DeKeyTrue.hodgeLw x Φ k σ la) =
      (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ k none σ (fun z => -exOf S.Dw la 0 (some z))) :=
  pn_eqRec _ _
end GlobalTheory.CovHt.Link.ApxAlg
