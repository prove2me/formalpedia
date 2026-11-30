-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.RankBounds.piNL_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:49:25.333309+00:00
-- url     : https://prove2.me/submissions/63d5838d-023c-4909-9fe1-fd5be458ff29

import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_41.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankBounds
import Theorems.hex_93.hex_81.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulLA_eq
import Theorems.hex_44.hex_64.Thm_P2M_Formalism_MainNotions_N_Ln34_RankBounds__LA_smulE_55f34166b629
import Theorems.hex_ab.hex_2c.Thm_P2M_Formalism_MainNotions_N_Ln34_RankBounds__E_alg_d95b04cbb920
import Theorems.hex_2b.hex_88.Thm_Formalism_MainNotions_N_Ln34_RankBounds_smulLA_mul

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
    (hML : ModelL W T Pt π' Eπ h' M c) {g : LetA O n} (hg : g ∈ W.AΔ) (hgπ : W.γA W.gamK π' = π' * g) :
    ∀ y ∈ piNL W T Pt π' Eπ h' c 1, γLA W T π' c y ∈ piNL W T Pt π' Eπ h' c 1 := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨smulLA W T π' c g (γLA W T π' c z), hML.2.2.1 g hg _ (hML.2.1 z hz), ?_⟩
  rw [pow_one, ← smulLA_mul, smulLA_eq π', γLA_smulE, γE_alg, hgπ, ← smulLA_eq]
end Formalism.MainNotions.N.Ln34.RankBounds
