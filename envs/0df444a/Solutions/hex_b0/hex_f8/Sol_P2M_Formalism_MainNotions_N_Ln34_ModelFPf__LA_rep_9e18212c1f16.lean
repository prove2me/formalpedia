-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_ModelFPf__LA_rep_9e18212c1f16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:54:27.291821+00:00
-- url     : https://prove2.me/submissions/a76d10e4-121c-4763-a65f-fae897de5099

import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfA
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Theorems.hex_68.hex_70.Thm_P2M_Formalism_MainNotions_N_Ln34_ModelFPf__LA_tmul_c2b332be8b96
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.ModelFPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34.ModelFPf
theorem _root_.solution {m : ℕ} (a : Fin m → LetA O n) (z : Fin m → LcQ W T π' c) :
    γLA W T π' c (∑ j, algebraMap (LetA O n) W.EE ((letE c : LetA O n) * a j) ⊗ₜ z j) =
      ∑ j, algebraMap (LetA O n) W.EE ((letE c : LetA O n) * W.γA W.gamK (a j)) ⊗ₜ z j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [γLA_tmul, W.γE_ext]
  congr 2
  show W.γA W.gamK ((letE c : LetA O n) * a j) = _
  rw [map_mul, Formalism.MainNotions.LiftingTheory.wmap_γA_letE]
end Formalism.MainNotions.N.Ln34.ModelFPf
