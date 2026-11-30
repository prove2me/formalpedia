-- Prove2me | solution 1 for GlobalTheory.WeightExponents.wtA_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:46.723254+00:00
-- url     : https://prove2.me/submissions/456772fe-6939-4f01-b21a-e92085b4d7e7

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
import Theorems.hex_aa.hex_6c.Thm_GlobalTheory_WeightExponents_tauEmb_injective
import Theorems.hex_f1.hex_d0.Thm_GlobalTheory_WeightExponents_tauEmb_ne_conj
import Theorems.hex_8b.hex_79.Thm_GlobalTheory_WeightExponents_wtA_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
noncomputable section
open GlobalTheory GlobalTheory.WeightExponents
namespace GlobalTheory.WeightExponents
theorem _root_.solution {D : D7} {Q : Par D} (hp : Q.PinHost) {j : ℕ} (w : WeightFamilies.Wt D j) (t : D.what₂.Tau) (i : ℕ) :
    wtA w (ComplexEmbedding.conjugate (DV.tauEmb D t), i) = ext0 (w.aM t) i := by
  classical
  rw [wtA_apply, Finset.sum_eq_single t]
  · rw [if_pos rfl, if_neg (tauEmb_ne_conj hp t t).symm, zero_add]
  · intro s _ hs
    rw [if_neg (tauEmb_ne_conj hp s t).symm, if_neg fun h =>
      hs (tauEmb_injective D ((ComplexEmbedding.involutive_conjugate _).injective h)).symm, add_zero]
  · intro h; exact absurd (Finset.mem_univ t) h
end GlobalTheory.WeightExponents
