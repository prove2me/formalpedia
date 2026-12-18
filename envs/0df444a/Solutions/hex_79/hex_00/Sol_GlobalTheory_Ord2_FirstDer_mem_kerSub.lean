-- Prove2me | solution 1 for GlobalTheory.Ord2.FirstDer.mem_kerSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T11:38:51.428642+00:00
-- url     : https://prove2.me/submissions/459bfbaf-9f72-49a7-83d5-1abbc9f016ba

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_7c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIneSmulIff
import Definitions.hex_5d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSmulLeSelf
import Definitions.hex_c5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedCocycleKillsRoots
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix Pointwise
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.FirstDer
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
namespace GlobalTheory.Ord2.FirstDer
theorem _root_.solution {W : R2 Ω l} {ψ : G ℚ Ω →* Multiplicative (ZMod (l ^ n))} {Y : G ℚ Ω → ZMod (l ^ n) → Fin 2 → Qbar l}
    {hY : ∀ s t x, Y (s * t) x = Y s x + mat W s *ᵥ Y t (x - (ψ s).toAdd)} {g : G ℚ Ω} :
    g ∈ kerSub W ψ Y hY ↔ W g = 1 ∧ ψ g = 1 ∧ ∀ x, Y g x = 0 := Iff.rfl
end GlobalTheory.Ord2.FirstDer
