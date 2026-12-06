-- Prove2me | solution 1 for GroundTheory.Global.charArtinConductor_localToGlobal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:32:30.860012+00:00
-- url     : https://prove2.me/submissions/7aabbc70-b6bf-43db-b56a-846bf30d814f

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Theorems.hex_20.hex_e8.Thm_GroundTheory_Global_charArtinConductor_autCongr
import Theorems.hex_ca.hex_07.Thm_GroundTheory_Global_localToGlobal_autCongr
import Theorems.hex_11.hex_af.Thm_GroundTheory_Global_exists_smul_eq_of_liesOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution (χ : Gal(L/K) → ℂ)
    (hχ : ∀ g h : Gal(L/K), χ (h * g * h⁻¹) = χ g) (w w' : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal] :
    charArtinConductor (v.adicCompletion K) (w.adicCompletion L) (fun T ↦ χ (localToGlobal v w T)) =
      charArtinConductor (v.adicCompletion K) (w'.adicCompletion L)
        (fun T ↦ χ (localToGlobal v w' T)) := by
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_liesOver v w w'
  rw [← charArtinConductor_autCongr (SemiLocal.galEquiv v σ w w' hσ)]
  congr 1
  funext T
  rw [localToGlobal_autCongr v σ w w' hσ, hχ]
end GroundTheory.Global
