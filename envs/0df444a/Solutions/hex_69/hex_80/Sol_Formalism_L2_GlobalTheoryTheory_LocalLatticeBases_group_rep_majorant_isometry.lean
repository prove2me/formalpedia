-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.group_rep_majorant_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:36:13.720855+00:00
-- url     : https://prove2.me/submissions/620c15fd-6ef9-4838-b815-9c2b7015269e

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable (D : D7) (u : D.what₂.Word)
open Classical Formalism.L2.Forms
variable {D u}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hI : DiamondIsometry D u) (Tf : FormsTied D u) (hE : DiamondElementsExist Tf) (g : ∀ v, t2sG D u v) :
    ∀ (v : InfinitePlace D.what₂.LL) (x y : ((D.fm u).lat 0).V),
      majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v (t2sRho Tf hE g x) (t2sRho Tf hE g y) =
        majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v x y := by
  rw [← Finset.univ_prod_mulSingle g]
  refine Finset.prod_induction (fun i => Pi.mulSingle i (g i))
    (fun g : ∀ v, t2sG D u v => ∀ (v : InfinitePlace D.what₂.LL) (x y : ((D.fm u).lat 0).V),
      majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v (t2sRho Tf hE g x) (t2sRho Tf hE g y) =
        majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v x y) ?_ ?_ ?_
  · intro a b ha hb v x y
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  · intro v x y
    rw [map_one]; rfl
  · intro w _ v x y
    rw [t2sRho, MonoidHom.noncommPiCoprod_mulSingle]
    exact hI v w (g w) x y
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
