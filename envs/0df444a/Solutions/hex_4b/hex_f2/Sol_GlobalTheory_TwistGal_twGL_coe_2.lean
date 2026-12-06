-- Prove2me | solution 2 for GlobalTheory.TwistGal.twGL_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:26:37.766389+00:00
-- url     : https://prove2.me/submissions/2b483f62-f9f8-40a2-8594-50982b4a3305

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_18.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CompletionDegrees_NormLeOneOfInteger
import Definitions.hex_e0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamGaloisSideIffDeRhamAtLocalEmbeddingStatement
import Definitions.hex_a9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamCharacterTwistIffLocalEmbeddingStatement
import Definitions.hex_6b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpsTwistByDeRhamCharacterStatement
import Definitions.hex_7f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamOfLadicRepTwistDetAwayFromLStatement
import Definitions.hex_f2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterIndependentOfLocalEmbeddingStatement
import Definitions.hex_9b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterTwistPotentiallySemistableStatement
import Definitions.hex_e8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightTwistCharacter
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TwistGal
namespace GlobalTheory.TwistGal
theorem _root_.solution {Γ k : Type} [Group Γ] [CommRing k] {a : ℕ} (ρ : Γ →* GL (Fin a) k) (χ : Γ →* kˣ) (g : Γ) :
    ((Formalism.MainNotions.SumRepresentations.At.twGL ρ χ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k) =
      ((χ g : kˣ) : k) • (ρ g : Matrix (Fin a) (Fin a) k) := by
  rw [Algebra.smul_def]
  rfl
end GlobalTheory.TwistGal
