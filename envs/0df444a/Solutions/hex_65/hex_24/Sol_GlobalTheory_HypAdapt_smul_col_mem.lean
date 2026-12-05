-- Prove2me | solution 1 for GlobalTheory.HypAdapt.smul_col_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:06:23.25095+00:00
-- url     : https://prove2.me/submissions/64cb1093-ff9f-4f9f-819e-721e8740c086

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal Matrix TensorProduct Topology
open Filter NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.EisCont GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Core.Rk.SWLaw (dblDec zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HypAdapt
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n r m : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
theorem solution {X : Matrix (Fin n) (Fin r) E} {u : Fin r → E} (hu : u ∈ stdLattice E r) (i : Fin r) :
    u i • Xᵀ i ∈ imLat X (stdLattice E r) := by
  refine ⟨Pi.single i (u i), fun j _ => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simpa using hu j trivial
    · simp [h]
  · ext j; simp [mul_comm]
