-- Prove2me | solution 1 for Formalism.L2.DIV.lift_exponent_of_least
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:28:14.719256+00:00
-- url     : https://prove2.me/submissions/ce2bb2eb-5b12-439d-9bad-421a37056adc

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Theorems.hex_43.hex_69.Thm_Formalism_L2_DIV_DefFam_JJ_ramw
import Theorems.hex_98.hex_8e.Thm_Formalism_L2_DIV_DefFam_blockHyp_lift
import Theorems.hex_2f.hex_a7.Thm_Formalism_L2_DIV_exponent_weight_spectral
import Theorems.hex_1d.hex_26.Thm_Formalism_L2_DIV_lift_lattices


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (A : FamIn K G Pl0 T m) {s : ℕ} (hOk : A.fam.Ok s) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ)
    (Zs : DefSub A.fam.amb) (μ : HeightOneSpectrum (𝓞 K) → T) (Tw : Finset (HeightOneSpectrum (𝓞 K)))
    (J0 : T → HeightOneSpectrum (𝓞 K) → Fin m → ℝ)
    (hJ0 : ∀ y ∈ Tw, ∀ j, J0 (μ y) y j = ((A.fam.JJ P0 ψ0 Zs j (μ y) y : ℚ) : ℝ)) :
    LiftExponentAtTwisted A P0 ψ0 Zs μ Tw J0 := by
  intro y hy j
  have hlat := lift_lattices K G Pl0 (A.fam.L j (μ y)) (A.fam.lvlA P0 ψ0) (Zs.Zl j (μ y)) A.fam.v0 s
    (A.fam.blockHyp_lift hOk P0 ψ0 j (μ y))
  refine ⟨A.fam.JJW P0 ψ0 Zs j (μ y) y, ?_, ?_⟩
  · rw [hJ0 y hy j, mul_comm, A.fam.JJ_ramw P0 ψ0 Zs j (μ y) y]
  · exact (exponent_weight_spectral K _ y ((A.fam.L j (μ y)).cutZ (A.fam.lvlA P0 ψ0) (Zs.Zl j (μ y)))
      ((A.fam.L j (μ y)).delZ (A.fam.lvlA P0 ψ0) (Zs.Zl j (μ y))) hlat.2.1 hlat.2.2.1).1
end Formalism.L2.DIV
