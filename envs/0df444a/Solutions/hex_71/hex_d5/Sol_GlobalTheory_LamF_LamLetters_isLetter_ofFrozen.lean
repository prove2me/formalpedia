-- Prove2me | solution 1 for GlobalTheory.LamF.LamLetters.isLetter_ofFrozen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:30:04.449317+00:00
-- url     : https://prove2.me/submissions/6fba0d0d-0737-46ff-bd72-a1a8ed88f9e3

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_16.hex_69.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmLieStatementsIffLibrary
import Theorems.hex_bd.hex_62.Thm_GlobalTheory_LamF_LamLetters_isLetter_toFrozen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LamF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] {H : Host E} {l : Level H}
  {c : Coeff l} {nΨ n' : ℕ}
namespace GlobalTheory.LamF
namespace LamLetters
theorem _root_.solution {o : Formalism.L2.Pj.abelian₂.LamObj c nΨ n'} (L : Formalism.L2.Pj.abelian₂.LamLetters o)
    (k : Fin o.xB.P.g) (w : epsR o.K₁ ⟶ o.xB.P.A) : (LamLetters.ofFrozen L).IsLetter k w ↔ L.IsLetter k w :=
  (LamLetters.isLetter_toFrozen (LamLetters.ofFrozen L) k w).symm
end LamLetters
end GlobalTheory.LamF
