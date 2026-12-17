-- Prove2me | solution 1 for GlobalTheory.AmpNefFib.ab_nefFib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:10:43.734792+00:00
-- url     : https://prove2.me/submissions/61831408-585f-4de3-8947-8a5dd99c5132

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_cf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreOfNormsPowerStatement
import Definitions.hex_77.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjModelClosedFiberIntegral
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_Mean4O_Setup_CoreWith_ab_eq
import Theorems.hex_a5.hex_e9.Thm_GlobalTheory_ShFam_PolDat_nefFib_ab
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.TrueGeo
open scoped ENNReal Classical
open Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory.ProjVar GlobalTheory.ArInt GlobalTheory.Mean4O GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.AmpNefFib
namespace GlobalTheory.AmpNefFib
theorem _root_.solution {D : D7} {O : Setup D} (hO : O.Core) (c : O.s.Comp) : (O.met.ab c).NefFib := by
  obtain ⟨_, P, h⟩ := hO
  rw [h.ab_eq]
  exact P.nefFib_ab c
end GlobalTheory.AmpNefFib
