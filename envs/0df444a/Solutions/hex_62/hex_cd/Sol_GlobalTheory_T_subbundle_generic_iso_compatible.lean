-- Prove2me | solution 1 for GlobalTheory.T.subbundle_generic_iso_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:51:32.722783+00:00
-- url     : https://prove2.me/submissions/6ae8010b-2d08-4ad6-a8e1-59b7301ad43f

import Mathlib
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleGenericIsoCompatible
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleGenericIsoCompatibleStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a5.hex_88.Thm_GlobalTheory_Vert_Model_FlagPair_exists_extend_chain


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
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Z : GlobalTheory.Vert.Model O) (E E' E'' K K' K'' : Z.X.Modules) (φ : Z.GenIso E E') (φ' : Z.GenIso E' E'') (i : K ⟶ E) (i' : K' ⟶ E') (i'' : K'' ⟶ E'') (ψ : Z.GenIso K K') (ψ' : Z.GenIso K' K'') (r : ℕ), GlobalTheory.VB.IsSubbundle i → GlobalTheory.VB.IsSubbundle i' → GlobalTheory.VB.IsSubbundle i'' → GlobalTheory.VB.IsVB E (r + 1) → GlobalTheory.VB.IsVB E' (r + 1) → GlobalTheory.VB.IsVB E'' (r + 1) → ψ.hom ≫ Z.genRes.map i' = Z.genRes.map i ≫ φ.hom → ψ'.hom ≫ Z.genRes.map i'' = Z.genRes.map i' ≫ φ'.hom → ∀ (P : GlobalTheory.Vert.Model.FlagPair ψ r) (Q : GlobalTheory.Vert.Model.FlagPair ψ' r), Q.fl = P.fl' → ∃ (P₁ : GlobalTheory.Vert.Model.FlagPair φ (r + 1)) (Q₁ : GlobalTheory.Vert.Model.FlagPair φ' (r + 1)), Q₁.fl = P₁.fl' := by
  first | exact @GlobalTheory.Vert.Model.FlagPair.exists_extend_chain | exact GlobalTheory.Vert.Model.FlagPair.exists_extend_chain | (intros; apply GlobalTheory.Vert.Model.FlagPair.exists_extend_chain <;> assumption)
end _root_.GlobalTheory.T
