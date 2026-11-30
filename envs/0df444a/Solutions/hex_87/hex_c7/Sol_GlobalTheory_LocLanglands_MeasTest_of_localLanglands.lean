-- Prove2me | solution 1 for GlobalTheory.LocLanglands.MeasTest.of_localLanglands
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:07:40.940179+00:00
-- url     : https://prove2.me/submissions/0519b47c-e999-4592-82a9-f2e6d389c889

import Mathlib
import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Theorems.hex_76.hex_ef.Thm_GlobalTheory_LocLanglands_MeasTest_powFam_isDeligneMeas
import Theorems.hex_4b.hex_fb.Thm_GlobalTheory_LocLanglands_MeasModel_exists_of_localLanglands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasTest
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
namespace GlobalTheory.LocLanglands.MeasTest
theorem _root_.solution (hL : GlobalTheory.Published.LocalLanglandsGL) : GlobalTheory.Published.DeligneLocalConstants := by
  intro Ω _ A
  by_cases H : ∀ (L : Type) [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] (v : HeightOneSpectrum (𝓞 L))
      (h : IsPlaceOver A v) (a : Weil h →* (v.adicCompletion L)ˣ), ¬ IsLocalArtin h a
  · exact ⟨powFam, powFam_isDeligneMeas H⟩
  · by_contra hn
    exact H fun L _ _ _ _ v h _ _ => hn (MeasModel.exists_of_localLanglands hL L v h).2
end GlobalTheory.LocLanglands.MeasTest
