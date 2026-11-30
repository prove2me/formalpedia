-- Prove2me | solution 1 for GlobalTheory.RingCls.art_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:50:20.11813+00:00
-- url     : https://prove2.me/submissions/c9729726-69ad-4881-accb-1272910de9b7

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions GlobalTheory.HeckeGal Filter Topology
open GlobalTheory GlobalTheory.RingCls
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable (c : Ω ≃+* Ω) (l : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 E)))
namespace GlobalTheory.RingCls
theorem _root_.solution (hQ : ∀ v ∈ Q, v ∉ placesOver E l) (B : Type) [CommGroup B] [Finite B]
    (hB : ∀ x : B, ∃ n : ℕ, x ^ (l ^ n) = 1) (φ : G E Ω →* B) (ho : IsOpen (φ.ker : Set (G E Ω))) (ha : AntiHom c φ)
    (hu : ∀ v, v ∉ Q → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := E) A, φ σ = 1) :
    ∃ f : RingClass c l Q →* B, f.comp (art c l Q) = φ :=
  ⟨QuotientGroup.lift (ringKer c l Q) φ (sInf_le ⟨B, inferInstance, inferInstance, φ, hB, ho, ha,
    fun v hv => hu v (hv.elim id fun h h' => hQ v h' h), rfl⟩), MonoidHom.ext fun _ => rfl⟩
end GlobalTheory.RingCls
