-- Prove2me | solution 1 for GlobalTheory.LocLanglands.MeasModel.exists_of_localLanglands
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:04:41.927595+00:00
-- url     : https://prove2.me/submissions/4e37084e-ede0-45eb-9f9d-f929482fdf36

import Mathlib
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EpsMeasFamily
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussSumNeZeroOfRamified
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLocalLanglands
import Theorems.hex_91.hex_e7.Thm_GlobalTheory_LocLanglands_MeasModel_isDeligneMeas_measOf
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
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.MeasModel
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
namespace GlobalTheory.LocLanglands.MeasModel
theorem _root_.solution (hL : GlobalTheory.Published.LocalLanglandsGL) (E : Type) [Field E] [NumberField E] [Algebra E Ω]
    [IsAlgClosure E Ω] (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) :
    (∃ a, IsLocalArtin h a) ∧ ∃ ε : EpsMeasFamily A, IsDeligneMeas ε := by
  obtain ⟨rc, ⟨a, ha, ε, hε, -⟩, -⟩ := hL.1 E Ω A w h
  exact ⟨⟨a, ha⟩, _, isDeligneMeas_measOf hε⟩
end GlobalTheory.LocLanglands.MeasModel
