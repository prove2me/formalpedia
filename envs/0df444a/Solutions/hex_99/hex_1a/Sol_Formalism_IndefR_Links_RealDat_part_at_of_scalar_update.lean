-- Prove2me | solution 1 for Formalism.IndefR.Links.RealDat.part_at_of_scalar_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:14.103503+00:00
-- url     : https://prove2.me/submissions/5b9fbb77-9122-49bd-bf54-f7c7b4fcf75c

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Theorems.hex_c4.hex_c0.Thm_Formalism_IndefR_Links_RealDat_complex_side_of_scalar_update
import Theorems.hex_36.hex_63.Thm_Formalism_IndefR_Links_partX_reScal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
open Formalism.IndefR.Links.RealDat
variable (R : RealDat D A Ks) (F)
variable {R F}
namespace Formalism.IndefR.Links.RealDat
theorem _root_.solution (kap lam b i p v) : (R.upd6 kap lam).PartAt F b i p v ↔ PartX F.cr (R.toCx F) b i p v := by
  change PartX F.cr ((R.upd6 kap lam).toCx F) b i p v ↔ _
  rw [complex_side_of_scalar_update, partX_reScal]
end Formalism.IndefR.Links.RealDat
