-- Prove2me | solution 1 for GlobalTheory.T.filtration_chern_class_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:41:19.330536+00:00
-- url     : https://prove2.me/submissions/a5bbb4f4-a1f5-4f46-9e5a-a7ca8a2f8790

import Mathlib
import Definitions.hex_4f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationChernClassAdditive
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_04.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationChernClassAdditiveStatement
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_85.hex_e7.Thm_GlobalTheory_FrobFilt_exists_frob_filtration
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (g : Γ(B.X, ⊤)), IsRootOfP p g p → ∀ (r : ℕ) (Qs : Fin (r + 1) → Pres B) (Rs : Fin r → Pres B), IsZero (Qs 0).mod → (∀ i, (Rs i).r = 1) → (∀ i, Kills g (Qs i).mod) → (∀ i, Kills g (Rs i).mod) → (∀ i : Fin r, IsExt (Qs i.castSucc).mod (Qs i.succ).mod (Rs i).mod) → ∃ (Ss : Fin (r + 1) → Pres B) (Rs' : Fin r → Pres B), IsZero (Ss 0).mod ∧ (∀ i, IsFrob p (Qs i).mod (Ss i).mod) ∧ (∀ i, IsFrob p (Rs i).mod (Rs' i).mod) ∧ ∀ i : Fin r, IsExt (Ss i.castSucc).mod (Ss i.succ).mod (Rs' i).mod := by
  first | exact @GlobalTheory.FrobFilt.exists_frob_filtration | exact GlobalTheory.FrobFilt.exists_frob_filtration | (intros; apply GlobalTheory.FrobFilt.exists_frob_filtration <;> assumption)
end _root_.GlobalTheory.T
