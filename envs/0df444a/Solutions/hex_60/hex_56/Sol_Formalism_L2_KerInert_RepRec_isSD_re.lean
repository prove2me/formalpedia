-- Prove2me | solution 1 for Formalism.L2.KerInert.RepRec.isSD_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:36.349298+00:00
-- url     : https://prove2.me/submissions/d9ed8c28-0b2a-40d3-95c4-3d9066971ed2

import Definitions.hex_08.hex_75.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmRecOfTies
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepRec
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {N : ℕ}
namespace Formalism.L2.KerInert.RepRec
theorem _root_.solution {n : ℕ} (h : N = n) {Λ : Submodule (𝓞 E) (Fin N → E)} (hΛ : IsSDLat E N Λ)
    (g : (Fin N → E) ≃ₗ[E] (Fin N → E)) (dt : (E ⊗[F] FiniteAdeleRing (𝓞 F) F)ˣ) :
    IsSDLat E n (Formalism.L2.PairingIndexBounds.F.PtD.re (F := F) h Λ g dt).N := by
  subst h
  have hid : ∀ x : Fin N → E, Formalism.L2.PairingIndexBounds.F.reE (E := E) (rfl : N = N) x = x := fun x => rfl
  have hmap : (Formalism.L2.PairingIndexBounds.F.PtD.re (F := F) (rfl : N = N) Λ g dt).N = Λ := by
    ext x
    show x ∈ Λ.map _ ↔ x ∈ Λ
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [hmap]
  exact hΛ
end Formalism.L2.KerInert.RepRec
