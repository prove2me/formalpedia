-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:48:46.929491+00:00
-- url     : https://prove2.me/submissions/35cd4c9d-2fc7-406e-8627-f92c187dfd6c

import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Definitions.hex_8b.hex_3b.Def_Formalism_LocalToGlobal_Columns_TiedXpT
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_Columns_TiedTilB
import Theorems.hex_e3.hex_9f.Thm_Formalism_L2_Col_til_tmv_move
import Theorems.hex_80.hex_4a.Thm_Formalism_L2_Col_til_tmv_piT_sub_one
import Theorems.hex_f8.hex_82.Thm_Formalism_L2_Col_til_tmv_colDia
import Theorems.hex_dd.hex_2b.Thm_Formalism_L2_Col_iXc_eq
import Theorems.hex_e1.hex_e0.Thm_Formalism_L2_Col_piT_coe_ne_zero
import Theorems.hex_58.hex_f1.Thm_Formalism_L2_Col_tilMv_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d)
set_option maxHeartbeats 1000000
namespace Formalism.L2.Col
theorem _root_.solution (hS : SpStd d.toColBase) (hP : PtSurjP d) (hQ : PtSurj d) (u : d.what₂.Word) (c : PCl d) :
    ∃ κ : levU d.sp.cm (d.R.N d.R.m) (d.Pr.vT u) d.Pr.vGs (d.lev d.R.m).grp,
    levRed d.sp.cm (d.R.N d.R.m) (d.Pr.vT u) d.Pr.vGs (d.lev d.R.m).grp κ = (d.tilMv u c).2 ∧
    ∀ g : GL (Fin (d.R.N d.R.m)) (d.host.E ⊗[d.host.F] FiniteAdeleRing (𝓞 d.host.F) d.host.F),
      CF.IsExt (d.colRec a) (d.z0 u) (inclE (F := d.host.F) (FiniteAdeleRing (𝓞 d.host.F) d.host.F))
        (ptOfD d.sp.cm (d.R.N d.R.m - 1) ∅ d.Pr.vGs 1 (d.reprP c)).1.1 g.1 →
      bc (inclE (F := d.host.F) (FiniteAdeleRing (𝓞 d.host.F) d.host.F)) (d.tilGa u c).1 *
        (ptOfD d.sp.cm (d.R.N d.R.m) (d.Pr.vT u) d.Pr.vGs (colDia (X := d.X) (Pr := d.Pr) d.R u d.R.m)
          (d.repr u d.R.m (tilCl (Pr := d.Pr) d.W d.lev (Finset.Subset.refl _) d.levP u c))).1 = g * κ.1 := by
  have h0 : d.Pr.piT u ≠ 0 := fun h => piT_coe_ne_zero (d := d) u (by
    show ((d.Pr.piT u : 𝓞 d.X.E) : d.X.E) = 0
    rw [h]; rfl)
  obtain ⟨κ, h1, h2⟩ := til_tmv_move (F := d.X.F) (E := d.X.E) d.sp.cm (N_m_succ d.R) (d.Pr.vT u) d.Pr.vGs (d.lev d.R.m).grp
    (colDia (X := d.X) (Pr := d.Pr) d.R u d.R.m) h0 (til_tmv_colDia d.hPr d.R u) (til_tmv_piT_sub_one d.hPr u) hP (hQ u d.R.m)
    (d.reprP c) (d.repr u d.R.m (tilCl (Pr := d.Pr) d.W d.lev (Finset.Subset.refl _) d.levP u c)) (d.tilMv u c) (tilMv_smul u c)
  refine ⟨κ, h1, fun g hg => h2 g ?_ hg.2⟩
  have h3 := hg.1
  unfold CF.iXm at h3
  rw [iXc_eq a hS] at h3
  exact h3
end Formalism.L2.Col
