-- Prove2me | solution 1 for GlobalTheory.T.exists_affine_refinement_lie_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:07:38.590485+00:00
-- url     : https://prove2.me/submissions/c6cfdf5b-31d1-40c8-8274-1c9f24991d08

import Mathlib
import Definitions.hex_10.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineRefinementLieEmbedding
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_c6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineRefinementLieEmbeddingStatement
import Theorems.hex_8e.hex_d5.Thm_GlobalTheory_FlagEmb_exists_isFrameCover
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) (W : ValuationSubring ℂ) (Y : Model Xo c (c.V W).subtype), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (L : FinLB Y.X) (aff : ∀ i, IsAffineOpen (L.U i)) (M : ℕ) (crd : Crd Y.t L M), IsLieEmb Y.t L aff crd → ∃ (n : ℕ) (V : Fin n → Y.X.affineOpens) (ι : Fin n → Fin L.n) (ρ : ∀ b, Γ(Y.X, L.U (ι b)) →+* Γ(Y.X, (V b).1)) (α : ∀ b, c.F →+* Γ(Y.X, (V b).1)) (e : ∀ b, Vecs Dw Y.t Γ(Y.X, (V b).1)) (D : ∀ b, Let Dw.mult → Fin (M + 1) → Γ(Y.X, (V b).1)), IsFrameCover Y L aff crd V ι ρ α e D := by
  first | exact @GlobalTheory.FlagEmb.exists_isFrameCover | exact GlobalTheory.FlagEmb.exists_isFrameCover | (intros; apply GlobalTheory.FlagEmb.exists_isFrameCover <;> assumption)
end _root_.GlobalTheory.T
