-- Prove2me | solution 1 for GlobalTheory.EtC.acycF_of_pi_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:31:57.705495+00:00
-- url     : https://prove2.me/submissions/5777fcbc-0b9c-427b-8104-e44dfda2b2fb

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianLocalRingAcyclicEverySheafStatement
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyCoprodSchemesBijectiveStatement
import Definitions.hex_c6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPiCofanIsColimitOfRingEquivStatement
import Definitions.hex_c6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcycFOfPiSh
import Theorems.hex_17.hex_72.Thm_GlobalTheory_T_etaleSpaceCohomology_coprod_schemes_bijective
import Theorems.hex_97.hex_d8.Thm_GlobalTheory_T_spec_pi_cofan_isColimit_of_ringEquiv
import Theorems.hex_93.hex_87.Thm_GlobalTheory_T_strictlyHenselianLocalRing_acyclic_every_sheaf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (ι : Type) [Finite ι] (T : ι → Type)
    [∀ i, CommRing (T i)] (B : Type) [CommRing B], Nonempty (B ≃+* (∀ i, T i)) → (∀ i, SH (T i)) →
    AcycF R (sp B) F := by
  intro R _ F ι _ T _ B _ ⟨e⟩ hT n hn
  obtain ⟨hc⟩ := GlobalTheory.T.spec_pi_cofan_isColimit_of_ringEquiv ι T B e
  have hbij := GlobalTheory.T.etaleSpaceCohomology_coprod_schemes_bijective R F (Spec (CommRingCat.of B)) ι (fun i => Spec (CommRingCat.of (T i)))
    (fun i => Spec.map (CommRingCat.ofHom ((Pi.evalRingHom T i).comp e.toRingHom))) hc n
  have hsub : ∀ i, Subsingleton (H R (sch.obj (Spec (CommRingCat.of (T i)))) F n) :=
    fun i => GlobalTheory.T.strictlyHenselianLocalRing_acyclic_every_sheaf R (T i) (hT i) F n hn
  refine ⟨fun x y => hbij.1 ?_⟩
  funext i
  exact Subsingleton.elim _ _
end GlobalTheory.EtC
