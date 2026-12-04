-- Prove2me | solution 1 for Formalism.L2.Ker.TI.mem_localization_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:15:21.97101+00:00
-- url     : https://prove2.me/submissions/146d17f0-cb59-4a06-8871-1484a6e9b0a1

import Mathlib
import Definitions.hex_75.hex_9d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_ConjHSymmApply
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
import Theorems.hex_f9.hex_7b.Thm_Formalism_L2_Ker_TI_equiv_osmulW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker.TI
theorem _root_.solution (φ : W ≃ₗ[E] W) {M M' : Submodule (𝓞 E) W} (hM : ∀ y, y ∈ M' ↔ φ.symm y ∈ M)
    (Q : HeightOneSpectrum (𝓞 E)) (y : W) : y ∈ localization₂ Q.asIdeal M' ↔ φ.symm y ∈ localization₂ Q.asIdeal M := by
  rw [mem_locP, mem_locP]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    rw [← equiv_osmulW]
    exact (hM _).1 h
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, (hM _).2 ?_⟩
    rw [equiv_osmulW]
    exact h
end Formalism.L2.Ker.TI
