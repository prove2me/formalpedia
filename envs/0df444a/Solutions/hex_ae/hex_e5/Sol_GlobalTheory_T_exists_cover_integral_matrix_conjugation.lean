-- Prove2me | solution 1 for GlobalTheory.T.exists_cover_integral_matrix_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:17:17.687038+00:00
-- url     : https://prove2.me/submissions/334ac09c-5245-400a-8bfa-f677c54e6be0

import Mathlib
import Definitions.hex_e8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverIntegralMatrixConjugation
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_74.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverIntegralMatrixConjugationStatement
import Theorems.hex_69.hex_65.Thm_GlobalTheory_LatChain_exists_cross_of_relFlag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (C : CxSt F) (N : ℕ) (A A' : Fin N → Adl C Y) (p n k : ℕ), p.Prime → (∀ i, (A' i).D = (A i).D) → RelFlag A A' p n k → ∃ (V : Cover Y) (M M' : V.X → Matrix (Fin N) (Fin N) V.X.functionField) (c c' : V.X → Fin N → V.X.functionFieldˣ) (P Q : Matrix (Fin N) (Fin N) V.X.functionField), P * Q = 1 ∧ (∀ i j, IsIntegral ℤ ((n : V.X.functionField) * P i j) ∧ IsIntegral ℤ ((n : V.X.functionField) * Q i j)) ∧ Cross p k M M' c c' P ∧ ∀ i, Reads V p (A i) (fun x => c x i) ∧ Reads V p (A' i) fun x => c' x i := by
  first | exact @GlobalTheory.LatChain.exists_cross_of_relFlag | exact GlobalTheory.LatChain.exists_cross_of_relFlag | (intros; apply GlobalTheory.LatChain.exists_cross_of_relFlag <;> assumption)
end _root_.GlobalTheory.T
