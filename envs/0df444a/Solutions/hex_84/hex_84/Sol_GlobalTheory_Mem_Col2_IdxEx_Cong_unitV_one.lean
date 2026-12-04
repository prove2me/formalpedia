-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IdxEx.Cong.unitV_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:39:32.49829+00:00
-- url     : https://prove2.me/submissions/b512d1a1-6ff1-43fd-8045-f89e3d91a9a4

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_5f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx GlobalTheory.Mem.Col2.IdxEx.Cong
open GlobalTheory.LastSteps
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
omit [StarRing E]
namespace GlobalTheory.Mem.Col2.IdxEx.Cong
theorem _root_.solution (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) : LocE.unitV χ (1 : E) = 1 := by
  have h : IsUnit (redP P (1 : E)) := by
    rw [GlobalTheory.TopStep.reduction_one₂]
    exact isUnit_one
  have h1 : h.unit = 1 := Units.ext (by rw [IsUnit.unit_spec, GlobalTheory.TopStep.reduction_one₂, Units.val_one])
  unfold LocE.unitV
  rw [dif_pos h, h1, map_one, Units.val_one]
end GlobalTheory.Mem.Col2.IdxEx.Cong
