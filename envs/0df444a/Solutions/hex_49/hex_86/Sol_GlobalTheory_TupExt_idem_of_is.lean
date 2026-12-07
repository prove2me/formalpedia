-- Prove2me | solution 1 for GlobalTheory.TupExt.idem_of_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:01:20.567629+00:00
-- url     : https://prove2.me/submissions/debd5aef-cc22-463c-871c-bd9a5afc6ba4

import Mathlib
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_15.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinksAnalyticHypothesesOfWeilRepHarishChandra
import Definitions.hex_fd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsAtAndSeedFacts
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_3b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMeasY
import Theorems.hex_fc.hex_1d.Thm_GlobalTheory_CentralShift_exists_idemSum
import Theorems.hex_b6.hex_29.Thm_GlobalTheory_ChainEquiv_places_sep
import Theorems.hex_6e.hex_2f.Thm_GlobalTheory_HeckeCharacterRestriction_not_isConjPl_union


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupExt
open Formalism.IndefR.Lev Formalism.IndefR.Cx
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable {R}
open Classical
namespace GlobalTheory.TupExt
theorem _root_.solution {L : LevCh D T} {μ0 : T} (hL : L.Is μ0) (t : T) :
    Disjoint L.Pg (L.Q t) ∧ ∃ e : AE D, IsIdemSum e (L.Pg ∪ L.Q t) :=
  ⟨(GlobalTheory.ChainEquiv.places_sep L μ0 hL t).2, GlobalTheory.CentralShift.exists_idemSum _ fun _ hP _ hP' =>
    GlobalTheory.HeckeCharacterRestriction.not_isConjPl_union hL t (Finset.mem_union.1 hP) (Finset.mem_union.1 hP')⟩
end GlobalTheory.TupExt
