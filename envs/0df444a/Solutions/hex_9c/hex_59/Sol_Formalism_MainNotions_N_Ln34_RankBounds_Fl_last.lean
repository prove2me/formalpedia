-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankBounds.Fl_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:06:07.308137+00:00
-- url     : https://prove2.me/submissions/af8e9164-7834-4326-b9f4-5f0da5d0dec5

import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_41.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankBounds
import Theorems.hex_2e.hex_b3.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulE_inj
import Theorems.hex_53.hex_ce.Thm_Formalism_MainNotions_N_Ln34_RankBounds_R_smul_letE
import Theorems.hex_2b.hex_88.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulLA_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankBounds
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open scoped Classical
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (π' : LetA O n) (c : ZMod n)
variable {W T π' c}
variable (S : Submodule O (LcQ W T π' c))
namespace Formalism.MainNotions.N.Ln34.RankBounds
theorem _root_.solution (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (Eπ : LetA O n) (h' M : ℕ)
    (hML : ModelL W T Pt π' Eπ h' M c) (hEu : IsUnit (algebraMap (LetA O n) W.EE Eπ))
    (N : ℕ) (f : ℕ → LetA O n)
    (hprod : (letE c : LetA O n) * ∏ k ∈ Finset.range N, f k = (letE c : LetA O n) * (π' * Eπ ^ (2 * h'))) :
    Fl S Eπ h' f N ≤ piNL W T Pt π' Eπ h' c 1 := by
  intro x hx
  obtain ⟨r, hr, hrx⟩ := hx
  have h1 : smulLA W T π' c (∏ k ∈ Finset.range N, f k) r =
      smulLA W T π' c (Eπ ^ h') (smulLA W T π' c (π' * Eπ ^ h') r) := by
    rw [R_smul_letE S _ hr, hprod, ← R_smul_letE S _ hr, ← smulLA_mul]
    congr 1
    rw [mul_comm 2 h', pow_mul]
    ring
  rw [h1] at hrx
  have hu : IsUnit (algebraMap (LetA O n) W.EE (Eπ ^ h')) := by rw [map_pow]; exact hEu.pow h'
  have hx' := smulE_inj (W := W) (T := T) (π' := π') (c := c) hu hrx
  rw [← hx']
  refine ⟨smulLA W T π' c (Eπ ^ h') r, hML.2.2.2.1 ⟨r, ?_, rfl⟩, ?_⟩
  · exact RankLink.toLA_range_le W T π' c S hr
  · rw [pow_one, ← smulLA_mul]
end Formalism.MainNotions.N.Ln34.RankBounds
