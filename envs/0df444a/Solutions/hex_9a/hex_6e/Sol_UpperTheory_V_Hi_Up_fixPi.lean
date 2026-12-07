-- Prove2me | solution 1 for UpperTheory.V.Hi.Up.fixPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:45.61949+00:00
-- url     : https://prove2.me/submissions/2505df48-b7a8-4f18-bca6-d907a7eb36ea

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_fc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_MemOrdC
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up
variable {σ : Type} [Finite σ] [DecidableEq σ] {G : σ → Type} [∀ v, Group (G v)] (I : ∀ v, Iwa (G v))
  {M : Type} [AddCommGroup M] [Module ℂ M] (π : Representation ℂ (∀ v, G v) M)
namespace UpperTheory.V.Hi.Up
theorem _root_.solution (K : ∀ v, Subgroup (G v)) (F : M) (h : ∀ v, F ∈ fixd (π.comp (MonoidHom.mulSingle G v)) (K v)) :
    F ∈ fixd π (Subgroup.pi Set.univ K) := by
  intro u hu
  let St : Subgroup (∀ v, G v) := (MulAction.stabilizer (Module.End ℂ M)ˣ F).comap π.toHomUnits
  have : Subgroup.pi Set.univ K ≤ St := Subgroup.pi_le_iff.2 fun v => by
    rintro _ ⟨g, hg, rfl⟩
    exact h v g hg
  exact this hu
end UpperTheory.V.Hi.Up
