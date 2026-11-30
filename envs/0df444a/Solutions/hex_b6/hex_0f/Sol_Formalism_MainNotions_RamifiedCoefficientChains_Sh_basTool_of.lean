-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.basTool_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:11:37.638342+00:00
-- url     : https://prove2.me/submissions/3bdf5ac5-769d-4643-b27d-699416c8f983

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_17.hex_39.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_isBas_letter
import Theorems.hex_9a.hex_19.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_pullback_coordinates
import Theorems.hex_da.hex_76.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_pullback_saturated
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_eb.hex_bf.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_RankN_card_basis_eq
import Theorems.hex_10.hex_92.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_RankN_finrank_lat
import Theorems.hex_72.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_nzd_O
import Theorems.hex_be.hex_bb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh
theorem _root_.solution [NeZero n] [IsDomain O] [IsFractionRing O LL] (W : LocWach PD LL O v n)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) : BasTool W := by
  have hO := Formalism.MainNotions.UnusedSlot80.SatW.p_nzd_O W (IsFractionRing.injective O LL)
  rintro ⟨hbij, hs, hp⟩ T hT i
  obtain ⟨-, -, hA⟩ := h9 T hT hs hp
  obtain ⟨hR, ⟨R, b, hb, huniq, hΔ⟩, -⟩ := hA (Formalism.MainNotions.UnusedSlot80.SatW.finrank_one_of_bij' hbij)
  have hRk : R = Module.finrank LL T.V :=
    (Formalism.MainNotions.RamifiedCoefficientChains.S9.RankN.card_basis_eq W T hT b (fun m => (hb m).1) huniq).trans
      (Formalism.MainNotions.RamifiedCoefficientChains.S9.RankN.finrank_lat T)
  subst hRk
  exact ⟨⟨_, BT.isBas_letter W hR T b hb huniq hΔ i⟩, fun r e he j =>
    ⟨BT.pullback_coordinates W hR T hT hs b hb huniq hΔ i e he j,
      fun x s hx => BT.pullback_saturated W hO hR T hT hs b hb huniq hΔ i j x s hx⟩⟩
end Formalism.MainNotions.RamifiedCoefficientChains.Sh
