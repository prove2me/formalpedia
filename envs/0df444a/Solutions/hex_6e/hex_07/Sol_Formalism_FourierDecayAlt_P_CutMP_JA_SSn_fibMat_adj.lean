-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.fibMat_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:41:10.527357+00:00
-- url     : https://prove2.me/submissions/c9ce1827-eeb6-4d91-95a9-2d791eedf764

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
theorem _root_.solution {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))}
    {v : Fin S.f} {e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {c ca : Coef S v}
    {V : M.Ty (D.parOf S v) → M.Ty (D.parOf S v) → Qp (D.parOf S v).r (D.parOf S v).TT → ℂ}
    (hadj : ∀ x A B', B.hsInner (c x A) B' = B.hsInner A (ca x B')) (hV : FibMat S T v e c V) :
    FibMat S T v e ca fun ρ π q => conj (V π ρ q) := by
  intro q hq ρ π
  show _ = conj (V π ρ ⟨q, hq⟩)
  rw [← hV q hq π ρ]
  have h1 := hadj (B.gq (T v).base q) (e ρ q.2) (e π q.2)
  unfold B.hsInner at h1
  rw [h1, inner_conj_symm]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
