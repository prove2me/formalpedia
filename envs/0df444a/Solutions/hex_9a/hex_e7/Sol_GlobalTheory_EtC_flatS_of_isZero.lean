-- Prove2me | solution 1 for GlobalTheory.EtC.flatS_of_isZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:06:56.98841+00:00
-- url     : https://prove2.me/submissions/2ffa2a72-cf3f-4b39-9ca7-ae21d866e913

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSheafIsLocallyFlat
import Definitions.hex_5d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFlipSheafComplexPairingStatement
import Definitions.hex_a9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTensorEtaleSheafComplexPairingStatement
import Definitions.hex_bb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIsoStatement
import Definitions.hex_94.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalPropertyStatement
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistMulIsTensorPairingStatement
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTateTwistResolutionTensorFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC
theorem _root_.solution {M : Shv R} (h : IsZero M) : FlatS M := by
  have hsub : ∀ U : Scheme.{0}, Subsingleton (Sec M U) := fun U => by
    have h1 : IsZero M.obj := (sheafToPresheaf _ _).map_isZero h
    exact ModuleCat.subsingleton_of_isZero (((evaluation _ _).obj (op U)).map_isZero h1)
  refine ⟨M.obj, 𝟙 _, fun U y => ⟨⊤, Scheme.etaleTopology.top_mem U, fun V g _ => ⟨Sec.res g y, rfl⟩⟩,
    fun U x _ => ⟨⊤, Scheme.etaleTopology.top_mem U, fun V g _ => (hsub V).elim _ _⟩, fun U _ => ?_⟩
  haveI := hsub U
  change Module.Flat _ (Sec M U)
  infer_instance
end GlobalTheory.EtC
