-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_framepf__E_0f1274c96264
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:11:49.266601+00:00
-- url     : https://prove2.me/submissions/49a677e7-1a01-4d8c-bd09-481eb17a1c6b

import Definitions.hex_92.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfNat
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_23.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfEqv
import Theorems.hex_bf.hex_51.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf___cancel_c2c1cbe5580e
import Theorems.hex_7b.hex_c4.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__A___f5e644c51458
import Theorems.hex_0b.hex_dd.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf__A_q_9c4c3daa19e0
import Theorems.hex_ee.hex_de.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf_E___44660812a3ed
import Theorems.hex_ab.hex_d0.Thm_Formalism_MainNotions_N_Ln34_framepf_E_unit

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
    ∃ t ∈ W.AΔ, W.γA g (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') = Formalism.MainNotions.DeltaInvariantLattices.Eat E π' * t := by
  obtain ⟨w, hw⟩ := hR.2.2.2.2.1
  obtain ⟨t, ht⟩ := framepf_γA_q (W := W) g
  have hE : Formalism.MainNotions.DeltaInvariantLattices.Eat E π' = ((w⁻¹ : (LetA O n)ˣ) : LetA O n) * W.q := by
    rw [hw, Units.inv_mul_cancel_left]
  have he : W.γA g (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') =
      Formalism.MainNotions.DeltaInvariantLattices.Eat E π' * (W.γA g ((w⁻¹ : (LetA O n)ˣ) : LetA O n) * w * t) := by
    conv_lhs => rw [hE, map_mul, ht, hw]
    ring
  exact ⟨_, framepf_Δ_cancel (framepf_γA_Δ _ (framepf_E_Δ hR)) (framepf_E_Δ hR)
    (framepf_E_unit hR hs) he, he⟩
end Formalism.MainNotions.N.Ln34
