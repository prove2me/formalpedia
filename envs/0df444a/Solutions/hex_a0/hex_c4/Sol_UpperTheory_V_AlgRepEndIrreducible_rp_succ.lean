-- Prove2me | solution 1 for UpperTheory.V.AlgRepEndIrreducible.rp_succ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:15:19.35269+00:00
-- url     : https://prove2.me/submissions/2a8e3439-449b-42b5-a47a-76d07844d8f8

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open UpperTheory UpperTheory.V UpperTheory.V.AlgRepEndIrreducible
variable {X M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup M] [Module ℂ M]
theorem solution {n : ℕ} (b : Fin (n + 1) → X →ₗ[ℂ] Module.End ℂ M) (x : Fin (n + 1) → X) :
    rp (n + 1) b x = rp n (Fin.tail b) (Fin.tail x) * b 0 (x 0) := by
  exact rfl
