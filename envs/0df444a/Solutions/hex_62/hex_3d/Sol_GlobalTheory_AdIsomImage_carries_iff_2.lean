-- Prove2me | solution 2 for GlobalTheory.AdIsomImage.carries_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:31:05.376259+00:00
-- url     : https://prove2.me/submissions/3c05b420-05bf-4f8f-8cf3-f9dcf7a73781

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_03.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeImageAdelicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdIsomImage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
theorem solution {n : ℕ} (g : GL (Fin n) (EAf D)) (Λ Λ' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) :
    Formalism.L2.Herm.Carries g Λ Λ' ↔ ∀ y, y ∈ hat Λ' ↔ (g⁻¹).val *ᵥ y ∈ hat (D := D) Λ := by 
  first | exact Iff.rfl | rfl | simp
