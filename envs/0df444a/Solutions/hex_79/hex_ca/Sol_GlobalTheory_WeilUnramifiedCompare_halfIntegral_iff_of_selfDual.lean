-- Prove2me | solution 1 for GlobalTheory.WeilUnramifiedCompare.halfIntegral_iff_of_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:31.935106+00:00
-- url     : https://prove2.me/submissions/5fff974c-2577-4752-9aff-a045bd5f7141

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_04.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ShiftMapsUpDown
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsResolution
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
import Theorems.hex_95.hex_be.Thm_GlobalTheory_WeilUnramifiedCompare_symplH_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.WeilUnramifiedCompare
open GlobalTheory.IndefiniteRowSideFullHecke.ShiftMapsUpDown (offS homInt homLat latFin latFinAA mapUp mapDown locPart gramFin AEf vacSign vacSignOf theta0
  HyperspecialFixesVacuum HomLatSelfDual mapUp_add mapUp_neg mapUp_zero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.WeilUnramifiedCompare
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hd : ∀ x ∈ offS V W S, x ∈ homLat V W S ↔ ∀ l ∈ homLat V W S, ψ (sympl V W x l) = 1) :
    HalfIntegral ψ V W S ↔ ∀ u ∈ homLat V W S, halfA D • u ∈ homLat V W S := by
  constructor
  · intro h u hu
    refine (hd _ ⟨fun i j => ?_, fun v hv i j => ?_⟩).2 fun l hl => ?_
    · rw [Matrix.smul_apply, smul_eq_mul, RingHom.map_mul, hu.1.1 i j]; exact MulZeroClass.mul_zero _
    · rw [Matrix.smul_apply, smul_eq_mul, RingHom.map_mul, hu.1.2 v hv i j]; exact MulZeroClass.mul_zero _
    · rw [← symplH_eq]; exact h u hu l hl
  · intro h u hu u' hu'
    rw [symplH_eq]
    exact (hd _ (h u hu).1).1 (h u hu) u' hu'
end GlobalTheory.WeilUnramifiedCompare
