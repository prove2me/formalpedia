-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.slope_formula_of_compatible_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:21:09.136964+00:00
-- url     : https://prove2.me/submissions/ff594a44-40b1-467c-9500-04bb26112330

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Theorems.hex_18.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_slope_formula_of_slice
import Theorems.hex_a8.hex_af.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_t2sRho_single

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
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hS : Formalism.MainNotions.product_first_zeroth_parts.HidaSetting D u) (Tf : FormsTied D u) (hE : DiamondElementsExist Tf)
    (W : Submodule D.what₂.LL ((D.fm u).lat 0).V)
    (hbij : Function.Bijective (t2sPsi ((D.fm u).lat 0) (t2sRho Tf hE) W))
    (horth : ∀ v g h (x y : W), majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v
        (t2sRho Tf hE g (x : ((D.fm u).lat 0).V)) (t2sRho Tf hE h (y : ((D.fm u).lat 0).V)) =
      if g = h then majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v (x : ((D.fm u).lat 0).V) (y : ((D.fm u).lat 0).V)
      else 0)
    (hLc : ∀ F : (∀ v, t2sG D u v) → W, t2sPsi ((D.fm u).lat 0) (t2sRho Tf hE) W F ∈ ((D.fm u).lat 0).L ↔
      ∀ g, (F g : ((D.fm u).lat 0).V) ∈ ((D.fm u).lat 0).L)
    (hL0 : ((D.fm u).lat 0).L ≠ ⊥) : RamifiedSlopeFormula D u :=
  slope_formula_of_slice D u hS (t2sRho Tf hE) (fun v a x => t2sRho_single Tf hE v a x) W hbij horth hLc hL0
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
