-- Prove2me | solution 1 for Formalism.L2.G.trivG_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:02.339168+00:00
-- url     : https://prove2.me/submissions/67a0d073-5f79-4339-978d-a9c1b8e43987

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_83.hex_ad.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_FiniteClassSetOfLe
import Definitions.hex_80.hex_f9.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteCompG
import Theorems.hex_fb.hex_5b.Thm_Formalism_L2_G_mem_awayG
import Theorems.hex_d1.hex_94.Thm_Formalism_L2_G_trivG_off

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
  (σE : E →ₐ[F] E) (J : Matrix (Fin N) (Fin N) E)
  (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin N) (E ⊗[F] v.adicCompletion F)))
namespace Formalism.L2.G
theorem _root_.solution (p : ℕ) (y : UPts σE J (FiniteAdeleRing (𝓞 F) F)) :
    ((y⁻¹ * trivG σE J p y : UPts σE J (FiniteAdeleRing (𝓞 F) F)) :
      GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) ∈ awayG σE J Uloc p := by
  refine (mem_awayG σE J Uloc p _).2 ⟨(y⁻¹ * trivG σE J p y).2, ?_⟩
  intro v hv
  have : bc (prV (E := E) v) ((y⁻¹ * trivG σE J p y : UPts σE J (FiniteAdeleRing (𝓞 F) F)) :
      GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) = 1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, trivG_off σE J p y v hv, inv_mul_cancel]
  rw [this]
  exact Subgroup.one_mem _
end Formalism.L2.G
