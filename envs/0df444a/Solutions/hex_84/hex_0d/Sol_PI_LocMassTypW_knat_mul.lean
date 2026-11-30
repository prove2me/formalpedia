-- Prove2me | solution 1 for PI.LocMassTypW.knat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:06:48.432965+00:00
-- url     : https://prove2.me/submissions/8c4ad8ff-3330-4f66-aa08-51458c2c272a

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Theorems.hex_52.hex_4a.Thm_PI_LocMassTypW_kgv_mul
import Theorems.hex_b7.hex_8b.Thm_PI_LocMassTypW_kgv_conj
import Theorems.hex_9f.hex_66.Thm_PI_LocMassTypW_kv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}
namespace PI.LocMassTypW
theorem _root_.solution {r g : ℕ} {P : Frame E n r} {x y : HA (Fv F v) σ J}
    (hx : x ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v) (hy : y ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v) :
    x * y ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v := by
  obtain ⟨hxK, s, κ, hsS, hsK, hκ, rfl⟩ := hx
  obtain ⟨hyK, s', κ', hsS', hsK', hκ', rfl⟩ := hy
  exact ⟨kv_mul hxK hyK, s * s', s'⁻¹ * κ * s' * κ', Subgroup.mul_mem (Ssub (Fv F v) σ J P) hsS hsS',
    kv_mul hsK hsK', kgv_mul (kgv_conj hsK' hκ) hκ', by group⟩
end PI.LocMassTypW
