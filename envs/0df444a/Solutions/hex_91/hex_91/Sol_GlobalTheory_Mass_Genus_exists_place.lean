-- Prove2me | solution 1 for GlobalTheory.Mass.Genus.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:52:05.696727+00:00
-- url     : https://prove2.me/submissions/b3384bc6-352a-4fd7-836b-b7f3485c237e

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.UG.CS
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Genus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "𝓛" => latS (F := F) (FiniteAdeleRing (𝓞 F) F) 𝒮
namespace GlobalTheory.Mass.Genus
theorem _root_.solution (p : Ideal (𝓞 E)) (hp : p.IsMaximal) :
    ∃ v : HeightOneSpectrum (𝓞 F), p.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by
  have h : (p.comap (algebraMap (𝓞 F) (𝓞 E))).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal p
  exact ⟨⟨_, h.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h (RingOfIntegers.not_isField F)⟩, rfl⟩
end GlobalTheory.Mass.Genus
