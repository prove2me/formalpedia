-- Prove2me | solution 1 for GlobalTheory.HeckeFrameShift.hm_eq_of_shift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:08:20.01015+00:00
-- url     : https://prove2.me/submissions/0cd93302-1c20-4d1d-8e92-d5e365edb618

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImSpan
import Theorems.hex_92.hex_ce.Thm_GlobalTheory_HeckeFrameShift_hermForm_cast
import Theorems.hex_6b.hex_2a.Thm_GlobalTheory_HeckeFrameShift_hermForm_eq_of_im_span
import Theorems.hex_c5.hex_a9.Thm_GlobalTheory_HeckeFrameShift_hermForm_single
import Theorems.hex_4c.hex_b2.Thm_GlobalTheory_HeckeFrameShift_im_hermForm_perVec
import Theorems.hex_4a.hex_92.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalLatticeThetaValues_perVec_lat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Datum ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrameShift
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} {k k' : U.Comp} {x : (U.X k).dom} {x' : (U.X k').dom}
theorem solution (Wt : UnfAt U k x) (Y : UnitAt Wt) (Wt' : UnfAt U k' x') (Y' : UnitAt Wt')
    (N : Matrix (Fin r) (Fin r) D.host.E)
    (hpv : ∀ (u : Fin r → D.host.E) (j : Fin Wt'.g) (j' : Fin Wt.g), (j : ℕ) = j' → perVec Wt' u j = perVec Wt (N *ᵥ u) j')
    (hherm : ∀ u w : Fin r → D.host.E, herm (U.X k).Gm (N *ᵥ u) (N *ᵥ w) = herm (U.X k).Gm u w)
    (hG : (U.X k').Gm = (U.X k).Gm) (hξ : (U.X k').ξ0 = (U.X k).ξ0)
    (j₁ j₂ : Fin Wt'.g) (j₁' j₂' : Fin Wt.g) (h1 : (j₁ : ℕ) = j₁') (h2 : (j₂ : ℕ) = j₂') : Y'.Hm j₁ j₂ = Y.Hm j₁' j₂' := by
  have hg : Wt'.g = Wt.g := by
    have e1 := Fintype.card_congr Wt'.e
    have e2 := Fintype.card_congr Wt.e
    simp only [Fintype.card_fin] at e1 e2
    omega
  have hre : ∀ u, perVec Wt' u = fun j => perVec Wt (N *ᵥ u) (Fin.cast hg j) :=
    fun u => funext fun j => hpv u j _ rfl
  have hform : ∀ z w, hermForm Y'.Hm z w = hermForm (Y.Hm.submatrix (Fin.cast hg) (Fin.cast hg)) z w := by
    refine hermForm_eq_of_im_span (Set.range Wt'.Pm) Wt'.per.2.2.2.1 _ _ ?_
    rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩
    rw [← perVec_lat Wt' b₁, ← perVec_lat Wt' b₂, im_hermForm_perVec, hre, hre, hermForm_cast hg,
      im_hermForm_perVec, hherm, hG, hξ]
  have e := hform (Pi.single j₁ 1) (Pi.single j₂ 1)
  rw [hermForm_single, hermForm_single, Matrix.submatrix_apply] at e
  rw [e]
  congr 1 <;> exact Fin.ext (by simpa)
