-- Prove2me | solution 1 for Formalism.IndefR.Links.RealDat.chain_of_weak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:55:39.293543+00:00
-- url     : https://prove2.me/submissions/9a66450e-66da-4722-8aba-ccb59361bdec

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW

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
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open Formalism.IndefR.Links.RealDat
variable (R : RealDat D A Ks)
variable {R}
namespace Formalism.IndefR.Links.RealDat
theorem _root_.solution (h : R.IsChainW) (e : R.ExAt) : R.IsChain := ⟨h.ωY, h.ωX, h.vY, h.vX, h.ptY, h.ptX,
  fun t k hk => (h.ItY k hk).1 (e.ItY k hk) t,
  fun t => h.ItX.1 e.ItX t,
  fun t k hk => (h.ioY t k (by omega)).1 (e.ioY t k (by omega)),
  fun t => (h.ioX t).1 (e.ioX t),
  fun t => (h.Th t).1 (e.Th t)⟩
end Formalism.IndefR.Links.RealDat
