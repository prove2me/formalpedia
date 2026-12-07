-- Prove2me | solution 1 for GlobalTheory.TempGal.rankTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:07:12.853986+00:00
-- url     : https://prove2.me/submissions/c9619cc4-5f7e-46f6-b750-9861d3580570

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_eb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneLocalComponentDet
import Definitions.hex_da.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharLocalComponentExistsUniqueUnitary
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleOfRankOneUnitary
import Definitions.hex_31.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOfSamePlace
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRecLawsSuppUnitSurj
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneUnitary
import Theorems.hex_ca.hex_3a.Thm_GlobalTheory_TempGal_temperedAway
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TempGal
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.GalOfCusp
namespace GlobalTheory.TempGal
theorem _root_.solution (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (hG : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal)
    (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D) (a : ℕ) (π : D.naut.CG a) (ha : 2 ≤ a)
    (hc : D.naut.csd π) (hr : D.naut.ralg π) (w : PlE D.host) : D.naut.tempered (D.naut.locG π w) := by
  by_cases h2 : ((2 : ℕ) : 𝓞 D.host.E) ∈ w.asIdeal
  · have h3 : ((3 : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal := fun h3 => w.isPrime.ne_top <| by
      rw [Ideal.eq_top_iff_one]
      have e : ((3 : ℕ) : 𝓞 D.host.E) - ((2 : ℕ) : 𝓞 D.host.E) = 1 := by push_cast; ring
      rw [← e]
      exact w.asIdeal.sub_mem h3 h2
    obtain ⟨ι⟩ : Nonempty (Qbar 3 ≃+* ℂ) := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex 3
    exact temperedAway hF hG hL D P a π ha hc hr 3 ι w h3
  · obtain ⟨ι⟩ : Nonempty (Qbar 2 ≃+* ℂ) := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex 2
    exact temperedAway hF hG hL D P a π ha hc hr 2 ι w h2
end GlobalTheory.TempGal
