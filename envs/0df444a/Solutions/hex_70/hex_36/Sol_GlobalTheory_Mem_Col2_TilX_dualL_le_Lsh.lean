-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.dualL_le_Lsh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:35:28.208905+00:00
-- url     : https://prove2.me/submissions/d3c47fb8-a06f-4064-9acc-32d230e46475

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_Mem_Col2_TilX_hform_one_eq_hStd
import Theorems.hex_0c.hex_e8.Thm_Formalism_L2_Herm_mem_dual
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.Mem.Col2.TilX
theorem _root_.solution {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} (σ : E →+* E) (hσ : ∀ x, σ x = star x) (d : Deco E n ST SG) :
    dualL σ (1 : Matrix (Fin n) (Fin n) E) d.L ≤ d.Lsh := by
  refine Submodule.span_le.2 fun y hy => ?_
  show y ∈ Formalism.HermitianLatticesTheory.dual (hStd E n) d.L
  rw [mem_dual]
  intro x hx
  obtain ⟨r, hr⟩ := hy x hx
  rw [← hform_one_eq_hStd σ hσ, ← hr]
  exact Submodule.mem_one.2 ⟨r, rfl⟩
end GlobalTheory.Mem.Col2.TilX
