-- Prove2me | solution 1 for GlobalTheory.Dec.Equivar.psEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:18:37.399953+00:00
-- url     : https://prove2.me/submissions/5826d9d2-be59-4c3f-bbc3-defa02bed42d

import Mathlib
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_8e.hex_36.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HalfSumRootsStandard
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_50.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiPositiveDefiniteCholeskyFormula
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Definitions.hex_27.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaInt
import Definitions.hex_c1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiComplexifiedKEquivariance
import Theorems.hex_fb.hex_de.Thm_GlobalTheory_Dec_Equivar_psEquiv_of
import Theorems.hex_26.hex_76.Thm_GlobalTheory_Dec_iwasawaKC
import Theorems.hex_1d.hex_eb.Thm_GlobalTheory_Dec_phiPos
import Theorems.hex_44.hex_5e.Thm_GlobalTheory_IwaInt_iwasawaInt
import Theorems.hex_75.hex_9a.Thm_GlobalTheory_PhiTriangular_phiTri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.Equivar
variable {n : ℕ}
variable {ε : Fin n → Bool} {abelian₂ : Fin n → ℝ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}
namespace GlobalTheory.Dec.Equivar
theorem _root_.solution : PsEquiv := psEquiv_of GlobalTheory.PhiTriangular.phiTri GlobalTheory.Dec.phiPos GlobalTheory.Dec.iwasawaKC GlobalTheory.IwaInt.iwasawaInt
end GlobalTheory.Dec.Equivar
