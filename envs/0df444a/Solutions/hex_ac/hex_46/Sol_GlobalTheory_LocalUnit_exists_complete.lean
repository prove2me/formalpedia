-- Prove2me | solution 1 for GlobalTheory.LocalUnit.exists_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:43.056214+00:00
-- url     : https://prove2.me/submissions/70f2e1b6-d331-4c65-83b8-a79f51025004

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LePreimageOfClosedPoint
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfFiniteBasis
import Definitions.hex_a2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicCompleteOfPowLeOfPowLe
import Definitions.hex_94.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsHolds
import Theorems.hex_23.hex_17.Thm_GlobalTheory_LocalUnit_fg_ker
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_LocalUnit_maximalIdeal_le_radical
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_FlatComplete_isAdicComplete_of_finite_flat
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_83.hex_45.Thm_GlobalTheory_Retract_fg_ker
import Theorems.hex_f0.hex_4e.Thm_GlobalTheory_isAdicComplete_of_pow_le_of_pow_le
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.LocalUnit
variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B]
namespace GlobalTheory.LocalUnit
theorem _root_.solution [IsLocalRing O] [IsLocalRing B] [Module.Finite O B] [Module.Flat O B] (I : Ideal O)
    [hO : IsAdicComplete I O] (hI : IsLocalRing.maximalIdeal O ≤ I.radical) (ψ : B →ₐ[O] O) :
    ∃ J : Ideal B, IsAdicComplete J B ∧ RingHom.ker ψ ≤ J := by
  have h1 := GlobalTheory.FlatComplete.isAdicComplete_of_finite_flat O I hO B
  have h2 : RingHom.ker ψ ≤ (I.map (algebraMap O B)).radical :=
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ψ)).trans (maximalIdeal_le_radical I hI)
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h2 (fg_ker ψ)
  refine ⟨RingHom.ker ψ ⊔ I.map (algebraMap O B), ?_, le_sup_left⟩
  have h3 : (RingHom.ker ψ ⊔ I.map (algebraMap O B)) ^ (n + 1) ≤ I.map (algebraMap O B) :=
    Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le hn (pow_one _).le)
  exact GlobalTheory.isAdicComplete_of_pow_le_of_pow_le B _ _ 1 (n + 1) ((pow_one _).le.trans le_sup_right) h3 h1
end GlobalTheory.LocalUnit
