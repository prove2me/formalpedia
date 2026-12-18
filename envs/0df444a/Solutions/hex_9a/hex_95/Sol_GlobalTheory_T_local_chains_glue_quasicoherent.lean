-- Prove2me | solution 1 for GlobalTheory.T.local_chains_glue_quasicoherent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T02:20:55.743049+00:00
-- url     : https://prove2.me/submissions/86e6faae-e7af-471f-8ab2-1c612d55919c

import Mathlib
import Definitions.hex_12.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherent
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_17.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherentStatement
import Theorems.hex_99.hex_e3.Thm_GlobalTheory_ChainDesc_SheafJ_exists_sheaf_j
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] (B : GlobalTheory.Vert.Model O) (Λ : Type) [CommRing Λ] (h o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (γ : ℕ → Γ(B.X, ⊤)) (M : Λ →+* Matrix (Fin h) (Fin h) ℤ) (E : ℕ → B.X.Modules) (ι : ∀ n, E n ⟶ freeModule B.X (Fin h)) (I : Type) (V : I → B.X.Opens) (D : ∀ i, ChainOn p h o Lie Om π γ (V i)), Lie.V.IsQuasicoherent → IsLoc M ι V D → ∀ (Q : AM B Λ) (t : E 0 ⟶ Q.V), IsQuot M (ι 0) (baseOn h π) Q t → ∃ j : Lie ⟶ Q, smulA Lie π ≫ j = 0 ∧ (∀ i, JOn (ι 0) (D i) t j.hom) ∧ ∀ (i : I) (W : B.X.Opens) (hle : W ≤ V i) (D' : ChainOn p h o Lie Om π γ W), IsAffineOpen W → Fits ι D' → ResMap hle (D i) D' → JOn (ι 0) D' t j.hom := by
  first | exact @GlobalTheory.ChainDesc.SheafJ.exists_sheaf_j | exact GlobalTheory.ChainDesc.SheafJ.exists_sheaf_j | (intros; apply GlobalTheory.ChainDesc.SheafJ.exists_sheaf_j <;> assumption)
end _root_.GlobalTheory.T
