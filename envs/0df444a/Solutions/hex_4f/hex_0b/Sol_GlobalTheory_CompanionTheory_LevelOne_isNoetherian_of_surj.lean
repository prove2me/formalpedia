-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevelOne.isNoetherian_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:23:59.388134+00:00
-- url     : https://prove2.me/submissions/bceb4c08-63d1-4ed5-b11f-4808e715617e

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_bf.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthWittCohomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelOne
universe w w'
namespace GlobalTheory.CompanionTheory.LevelOne
theorem _root_.solution {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] (h : Function.Surjective (algebraMap R S)) [IsNoetherian S M] : IsNoetherian R M := by
  let f : Submodule R M →o Submodule S M :=
    { toFun := fun N =>
        { carrier := N
          add_mem' := N.add_mem
          zero_mem' := N.zero_mem
          smul_mem' := fun c x hx => by
            obtain ⟨r, rfl⟩ := h c
            rw [algebraMap_smul]
            exact N.smul_mem r hx }
      monotone' := fun _ _ h => h }
  have hf : StrictMono f := Monotone.strictMono_of_injective f.monotone fun N N' e => by
    ext x
    exact iff_of_eq (congrArg (fun P : Submodule S M => x ∈ P) e)
  rw [isNoetherian_iff']
  exact hf.wellFoundedGT
end GlobalTheory.CompanionTheory.LevelOne
