-- Prove2me | solution 1 for GlobalTheory.IdTorus.infEmb_archUnit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:24.800286+00:00
-- url     : https://prove2.me/submissions/d2fb7ad9-765b-407f-8258-a621336c22cf

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_3d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElement
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
noncomputable section
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.IdTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution (h : IsCMExt F E σ) {w : InfinitePlace F} (τ : EmbOver E w) (c : ℝ) :
    infEmb τ (compInf F E w (archUnit F E c : AF F ⊗[F] E)) = (Real.exp c : ℂ) := by
  have := h.1
  have hw : w.IsReal := IsTotallyReal.isReal w
  change infEmb τ (evInf F w (archUnitF F c : AF F) ⊗ₜ[F] (1 : E)) = _
  rw [infEmb_tmul, map_one, mul_one]
  have e1 := congrArg (fun p => p.1 ⟨w, hw⟩) ((InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply
    (fun _ => Real.exp c, fun _ => (Real.exp c : ℂ)))
  simp only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply] at e1
  rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw]
  exact congrArg (fun x : ℝ => (x : ℂ)) e1
