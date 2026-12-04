-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.adeleEquiv_eq_idemAt_of_isPrimeIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:32:59.356461+00:00
-- url     : https://prove2.me/submissions/60c8f41c-267b-425e-aa88-45443c6bcb8d

import Mathlib
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Theorems.hex_39.hex_6f.Thm_GroundTheory_BlockD_ThmBHecke_isPlaceIdem_mul_self
import Theorems.hex_f0.hex_55.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_eq_idemAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.BlockD.ThmBHecke
theorem _root_.solution {σ : E →ₐ[F] E} {P : HeightOneSpectrum (𝓞 E)}
    {e f : AE F E} (h : IsPrimeIdem σ P e f) : adeleEquiv F E e = idemAt P := by
  rcases h with ⟨⟨⟨he2, hes, v, ε, hε, hsum⟩, hchar⟩, -⟩ | ⟨-, ⟨v, ε, hε, rfl⟩, hchar⟩
  · refine adeleEquiv_eq_idemAt he2 hε ?_ hchar
    rw [← hsum, mul_add, he2, hes, add_zero]
  · refine adeleEquiv_eq_idemAt ?_ hε ?_ hchar
    · rw [← map_mul, isPlaceIdem_mul_self hε]
    · rw [← map_mul, isPlaceIdem_mul_self hε]
end GroundTheory.BlockD.ThmBHecke
