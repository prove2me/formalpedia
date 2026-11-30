-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_framepf__E__ff271a11842e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:24.556339+00:00
-- url     : https://prove2.me/submissions/5dd05434-06fc-440f-adb6-bcc51c4dd3be

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
import Theorems.hex_7b.hex_c4.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__A___f5e644c51458
import Theorems.hex_8f.hex_c5.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__A_inv_6cbb3d1d6a1b
import Theorems.hex_64.hex_b9.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__E_0f1274c96264

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n}
variable {e s' : ℕ} {π' : LetA O n} {E : ZMod n → Polynomial O}
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W e s' π' E)
include hR
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hs : W.s = 1) (g : W.Gam) :
    ∃ t ∈ W.AΔ, Formalism.MainNotions.DeltaInvariantLattices.Eat E π' = W.γA g (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') * t := by
  obtain ⟨t, htΔ, ht⟩ := framepf_γE hR hs g⁻¹
  refine ⟨W.γA g t, framepf_γA_Δ g htΔ, ?_⟩
  rw [← map_mul, ← ht, framepf_γA_inv]
end Formalism.MainNotions.N.Ln34
