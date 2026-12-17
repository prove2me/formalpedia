-- Prove2me | solution 1 for GlobalTheory.GrCl.gvec_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:17.147479+00:00
-- url     : https://prove2.me/submissions/d2bf863a-cda3-4dc6-9a95-c801709a11ac

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_93.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellSpanPreserved
import Theorems.hex_27.hex_2a.Thm_GlobalTheory_GrCl_gvec_linearIndependent
import Theorems.hex_ad.hex_78.Thm_GlobalTheory_GrCl_gvec_span
import Theorems.hex_18.hex_d2.Thm_GlobalTheory_GrCl_gvec_initSpan
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GrCl
variable {S : Type} [CommRing S] {m a k b : ℕ}
variable {Q : Type} [AddCommGroup Q] [Module S Q]
namespace GlobalTheory.GrCl
theorem _root_.solution : ∀ (S : Type) [CommRing S] (m a k b : ℕ) (Q : Type) [AddCommGroup Q] [Module S Q] (c : Fin m → Q)
    (w : GPm m a b) (x : GVar m a k b → S), a ≤ k → k ≤ b →
    (LinearIndependent S c → LinearIndependent S (gvec c w x)) ∧
      Submodule.span S (Set.range (gvec c w x)) = Submodule.span S (Set.range c) ∧
      ∀ e : ℕ, e ≤ a ∨ b ≤ e → initSpan S (gvec c w x) e = initSpan S c e :=
  fun _ _ _ _ _ _ _ _ _ c w x _ _ =>
    ⟨gvec_linearIndependent c w x, gvec_span c w x, fun _ he => gvec_initSpan c w x he⟩
end GlobalTheory.GrCl
