-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.exists_dominating_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:38:50.229191+00:00
-- url     : https://prove2.me/submissions/317b7ca3-977d-445b-af54-379f14b34a40

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonalStatement
import Definitions.hex_c0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemCommonRefinement
import Theorems.hex_3a.hex_4e.Thm_GlobalTheory_LocM_MapComp_exists_dominating
import Theorems.hex_5b.hex_2a.Thm_GlobalTheory_T_correspondence_diagonal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.ShFam.Pad
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ) (Y : LocalSystem Xo p W) (i₀ : Idx H p), p.Prime → (p : ℂ) ∈ W.nonunits → (N2 Y ∧ ∀ i, (Y i).SplitFibres ∧ (Y i).N3 ∧ (Y i).N4) → ∀ (n : ℕ) (Z : Fin (n + 1) → Mdl Y i₀), (∀ a, (Z a).i = (Z 0).i ∧ (Z a).ty = (Z 0).ty) → ∃ Z' : Mdl Y i₀, Z'.i = (Z 0).i ∧ Z'.ty = (Z 0).ty ∧ ∀ a, ∃ f : Z'.X ⟶ (Z a).X, IsMap Z' (Z a) f :=
  fun E _ _ _ H Dw Xo p W Y i₀ hp hW hN n Z hZ =>
    GlobalTheory.LocM.MapComp.exists_dominating (fun Z₁ Z₂ h => ⟨_, GlobalTheory.T.correspondence_diagonal E H Dw Xo p W hp hW Y i₀ hN.1 Z₁ Z₂ h⟩) n Z hZ
end GlobalTheory.ShFam.Pad
