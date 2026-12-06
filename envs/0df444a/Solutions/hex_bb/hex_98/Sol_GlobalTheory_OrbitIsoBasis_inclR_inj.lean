-- Prove2me | solution 1 for GlobalTheory.OrbitIsoBasis.inclR_inj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T01:56:09.008051+00:00
-- url     : https://prove2.me/submissions/cd4f4817-8136-410b-9da9-7b284fbbfba3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_cc.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitNonsingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.OrbitIsoBasis
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem solution (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] :
    Function.Injective (inclR (F := F) (E := E) (AF F)) := by
  have hAE : Nontrivial (AE F E) := by
    have hAF : Nontrivial (AdeleRing (𝓞 F) F) := by
      refine ⟨⟨1, 0, fun h => ?_⟩⟩
      have h1 : (1 : InfiniteAdeleRing F) = 0 := congr_arg Prod.fst h
      obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
      exact one_ne_zero (congr_fun h1 w)
    have : Nontrivial (AdeleRing (𝓞 F) F) := hAF
    refine ⟨⟨1 ⊗ₜ[F] 1, 0, fun h => ?_⟩⟩
    obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
      (Algebra.linearMap F E) (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap F E)))
    have hφ1 : φ 1 = 1 := by
      have := LinearMap.congr_fun hφ 1
      simpa using this
    let f : AdeleRing (𝓞 F) F ⊗[F] E →ₗ[F] AdeleRing (𝓞 F) F :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun e => a * algebraMap F (AdeleRing (𝓞 F) F) (φ e)
              map_add' := fun x y => by simp [mul_add]
              map_smul' := fun r x => by rw [φ.map_smul, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]; ring }
          map_add' := fun a b => by ext x; simp [add_mul]
          map_smul' := fun r a => by ext x; simp [Algebra.smul_def]; ring }
    have hf := congr_arg f h
    simp only [f, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, hφ1, map_one,
      mul_one, map_zero] at hf
    exact one_ne_zero hf
  have : Nontrivial (AE F E) := hAE
  exact RingHom.injective (inclR (F := F) (E := E) (AF F))
