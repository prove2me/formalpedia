-- Prove2me | solution 1 for GlobalTheory.GrCl.CellGen.lform_gxi_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:39:16.241808+00:00
-- url     : https://prove2.me/submissions/5e006eb3-5e07-4e13-8287-98c74cf82c42

import Mathlib
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_73.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatePolynomialsSurjective
import Theorems.hex_a4.hex_8e.Thm_GlobalTheory_GrCl_CellGen_det_updateCol_one
import Theorems.hex_af.hex_d0.Thm_GlobalTheory_GrCl_CellGen_gcell_castLE
import Theorems.hex_5a.hex_c6.Thm_GlobalTheory_GrCl_CellGen_lform_gxi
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
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.CellGen
variable {S : Type} [CommRing S] {m a k b N : ℕ}
namespace GlobalTheory.GrCl.CellGen
theorem _root_.solution (hk : k ≤ m) (D c : Fin m → Fin (N + 1) → S) (h : LeftInv D c) (w : GPm m a b) (v : GVar m a k b) :
    ∑ q, (MvPolynomial.C : S →+* MvPolynomial (GVar m a k b) S)
      (lform D (w.1 ∘ Function.update (Fin.castLE hk) ⟨v.1.2, v.2.2.1⟩ v.1.1) q) * gxi a b hk c w q =
      MvPolynomial.X v := by
  rw [lform_gxi hk D c h w]
  have h1 : (Matrix.of fun l l' => gcell (MvPolynomial.X : GVar m a k b → MvPolynomial (GVar m a k b) S)
      (Function.update (Fin.castLE hk) ⟨v.1.2, v.2.2.1⟩ v.1.1 l') (Fin.castLE hk l)) =
      Matrix.updateCol (1 : Matrix (Fin k) (Fin k) _) ⟨v.1.2, v.2.2.1⟩
        fun l => gcell MvPolynomial.X v.1.1 (Fin.castLE hk l) := by
    ext1 l l'
    rw [Matrix.of_apply, Matrix.updateCol_apply]
    by_cases hl : l' = ⟨v.1.2, v.2.2.1⟩
    · rw [if_pos hl, hl, Function.update_self]
    · rw [if_neg hl, Function.update_of_ne hl, gcell_castLE]
  rw [h1, det_updateCol_one]
  exact dif_pos v.2
end GlobalTheory.GrCl.CellGen
