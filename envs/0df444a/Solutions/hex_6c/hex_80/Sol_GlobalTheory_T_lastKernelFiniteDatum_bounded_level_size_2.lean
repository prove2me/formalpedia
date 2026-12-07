-- Prove2me | solution 2 for GlobalTheory.T.lastKernelFiniteDatum_bounded_level_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:00.203422+00:00
-- url     : https://prove2.me/submissions/bde82f29-653e-428e-bfe5-a283cecd06f7

import Mathlib
import Definitions.hex_58.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastKernelFiniteDatumBoundedLevelSize
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastKernelFiniteDatumBoundedLevelSizeStatement
import Theorems.hex_db.hex_12.Thm_GlobalTheory_Core_Ht2_LastDatumS_smallDatum_xiCpl2_sharp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (CY : ℝ) (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X) (W : Wts X Pr.Word N.R) (Ch : Chars X Pr N.R.m) (G : ChGlob X N.R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (I : ChIdx X Pr N.R (QE sel (mu : Chr X.F X.E X.K))) (dl : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N), HypS CY N s W Ch G sel mu cst I dl χ cD pl u δ → ∀ (p : ChPt (R := N.R) sel mu u (N.R.m - 2 + 1)) (d : RowPt Pr N.R sel mu), ∀ Y ∈ ybSet sel mu cst p.deco.1.N, SmallDatum (Sall sel mu u) p.deco.1.N (tilQ sel mu u d).1.N (Pr.T u * (Pr.g 0 * Pr.g 1)) (XiCpl2 Ch sel mu cst (N.R.m - 2) p Y d) 1 := by
  first | exact @GlobalTheory.Core.Ht2.LastDatumS.smallDatum_xiCpl2_sharp | exact GlobalTheory.Core.Ht2.LastDatumS.smallDatum_xiCpl2_sharp | (intros; apply GlobalTheory.Core.Ht2.LastDatumS.smallDatum_xiCpl2_sharp <;> assumption)
end _root_.GlobalTheory.T
