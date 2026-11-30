-- Prove2me | solution 1 for GlobalTheory.NormOneChar.exists_idem_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:08:40.81434+00:00
-- url     : https://prove2.me/submissions/66be1c5f-9bcb-49a7-a03f-c86af935d526

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsContinuousCircleCharExtension
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Theorems.hex_27.hex_5f.Thm_GlobalTheory_AdLat_RootNear_exists_idem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormOneChar
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.CharFin
open scoped TensorProduct nonZeroDivisors
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.NormOneChar
theorem _root_.solution (g p : ℕ) (h : Nat.Coprime g p) : ∃ a : FiniteAdeleRing (𝓞 F) F,
    ∃ f ∈ hatRing F E, ∃ f' ∈ hatRing F E, a * a = a ∧
      1 - a ⊗ₜ[F] (1 : E) = (p : RA F E) * f ∧ a ⊗ₜ[F] (1 : E) = (g : RA F E) * f' := by
  obtain ⟨e, f, h1, h2, h3⟩ := RootNear.exists_idem
    (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletionIntegers F) p
  obtain ⟨a, b, hab⟩ := Nat.Coprime.cast
    (R := ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) h
  obtain ⟨u, hu⟩ := (h3 (-b)).exists_right_inv
  have h4 : e = g * (e * a * u) := by
    linear_combination (-e) * hu - e * u * hab - p * b * u * h1
  let κ := (RootNear.intHat F E).subtype.comp (RootNear.inclHat F E)
  have hκ : ∀ z, κ z ∈ hatRing F E := fun z => (RootNear.inclHat F E z).2
  refine ⟨RootNear.incl F e, κ f, hκ _, κ (e * a * u), hκ _, by rw [← map_mul, h1], ?_, ?_⟩
  · have := congrArg κ h2
    rwa [map_sub, map_one, map_mul, map_natCast] at this
  · have := congrArg κ h4
    rwa [map_mul, map_natCast] at this
end GlobalTheory.NormOneChar
