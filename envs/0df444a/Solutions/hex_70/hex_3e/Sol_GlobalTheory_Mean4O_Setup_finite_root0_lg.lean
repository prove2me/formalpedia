-- Prove2me | solution 1 for GlobalTheory.Mean4O.Setup.finite_root0_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:39.071328+00:00
-- url     : https://prove2.me/submissions/8e690b69-4a18-4dee-9317-4e3a3b4ea168

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WLeOneOfIsIntegral
import Definitions.hex_b8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootMetricFinitelyManyPlaces
import Theorems.hex_3f.hex_96.Thm_GlobalTheory_Mean4O_finite_lgOf_single
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
namespace Setup
theorem _root_.solution : ∀ (D : D7) (O : Setup D) (c : O.s.Comp) (P : Finset ℕ) (x : DV.Rt D.what₂.Tau O.N) (y : AlgPt (O.var c)), (∀ st : ((D.host.E →+* ℂ) × ℕ) ⊕ ℕ, (letterOf O.S.Dw st).isSome → {v : HeightOneSpectrum (𝓞 D.what₂.LL) | ∃ e : TrueGeo.Ext v, (O.adl0 c (Finsupp.single (ArIn.ind P, none, st) 1)).lg v e y ≠ 0}.Finite) → {v : HeightOneSpectrum (𝓞 D.what₂.LL) | ∃ e : TrueGeo.Ext v, (O.root0 c P x).lg v e y ≠ 0}.Finite := by
  intro D O c P x y h
  have key (st : ((D.host.E →+* ℂ) × ℕ) ⊕ ℕ) (n : ℤ) := finite_lgOf_single (O.Φ.C c) (ArIn.ind P, none, st) y (h st) n
  unfold Setup.root0 rootSym
  split_ifs
  · exact key _ _
  · exact key _ _
end Setup
end GlobalTheory.Mean4O
