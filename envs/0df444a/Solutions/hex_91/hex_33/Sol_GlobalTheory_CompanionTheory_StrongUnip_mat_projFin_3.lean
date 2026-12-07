-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.StrongUnip.mat_projFin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:35:49.876932+00:00
-- url     : https://prove2.me/submissions/b6b05ae0-2a71-46e5-b972-8cca5f026b64

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_cf.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactModNearOfFiltration
import Definitions.hex_9c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalCompactFundamentalDomain
import Theorems.hex_69.hex_5a.Thm_GlobalTheory_Mem_UnipCocompact_fam_st
import Theorems.hex_b2.hex_be.Thm_GlobalTheory_UnipFlagCore_fam_st

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StrongUnip
open GlobalTheory.UnipFlagCore (fam wt raise fam_st)
open GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
theorem solution (g : GAd σ J) : (matHom _ σ J (projFin σ J g)).1 = finM (matHom _ σ J g).1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
