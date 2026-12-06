-- Prove2me | solution 1 for GlobalTheory.StabCosetDomain.incV_inj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:15:19.485631+00:00
-- url     : https://prove2.me/submissions/6099fd9f-3054-4612-abb5-8ff12ef63450

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentity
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
open GlobalTheory.Doubling (absE)
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.StabCosetDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem solution {n : ℕ} : Function.Injective (incV (E := E) (n := n) F) := by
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
  have hinj := RingHom.injective (inclR (F := F) (E := E) (AF F))
  intro a b hab
  ext i
  exact hinj (congr_fun hab i)
