-- Prove2me | solution 1 for Formalism.L2.Col.evz_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T15:19:02.029692+00:00
-- url     : https://prove2.me/submissions/c26bb4cb-949a-407b-947e-7873948052e1

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
import Theorems.hex_4e.hex_c4.Thm_Formalism_L2_Col_ufGL_tilMv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_20.hex_d9.Thm_Formalism_L2_Col_vfi_frMul_of_isTr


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
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)
namespace Formalism.L2.Col
theorem _root_.solution (u : d.what₂.Word) (c : PCl d) (s s' : FrS d.X d.σ₀ (d.R.N d.R.m))
    (h : IsTr (atInf (embAt d.σ₀ d.X.emb) (d.tilGa u c).1.1) s' s) :
    frMul d.σ₀ (ufGL d.X.E (d.R.N d.R.m) (d.tilMv u c).1)⁻¹ s = s' := by
  rw [ufGL_tilMv]
  exact vfi_frMul_of_isTr d.σ₀ _ s s' h
end Formalism.L2.Col
