-- Prove2me | solution 1 for GlobalTheory.Mem.KeepRef.realDatum_thetaPairWeil_update_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T07:07:40.041551+00:00
-- url     : https://prove2.me/submissions/1d6fd699-cb8f-4f39-9fb6-e22eb6aa7f60

import Mathlib
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_5d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoPOfIsIoWAt
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealDatumPrerequisitesUpdateModels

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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KeepRef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.Mem.KeepRef
theorem _root_.solution {R : RealDat D A Ks} (a : R.IsThPW) (ωY ωX vac vacX vY vX ItY ItX ioY ioX Th) :
    (R.upd3 ωY ωX vac vacX vY vX ItY ItX ioY ioX Th).IsThPW :=
  ⟨a.ωP, a.vP, a.pt_theta, a.ioP, a.thF, a.thG⟩
end GlobalTheory.Mem.KeepRef
