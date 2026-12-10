-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.GoodOfZero.closedPoint_mem_abLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:32.203755+00:00
-- url     : https://prove2.me/submissions/82bb9e40-9b23-49b9-99d9-7fc43e0a0ae2

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointMemAbLocus
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_AugCot_map_surjective
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.GoodOfZero
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LocM.Cht.GoodOfZero
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {e : ℕ}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    (h : IsProper (pullback.snd G.hom (thick R (maximalIdeal R) e))) : closedPoint R ∈ abLocus G := by
  rintro K _ _ t ⟨q, hq⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  have hk : ∀ a ∈ maximalIdeal R ^ (e + 1), φ.hom a = 0 := fun a ha => by
    have h1 : a ∈ maximalIdeal R := Ideal.pow_le_self (Nat.succ_ne_zero e) ha
    have h2 : Ideal.comap φ.hom q.asIdeal = maximalIdeal R := congrArg PrimeSpectrum.asIdeal hq
    rw [← h2, show q.asIdeal = ⊥ from @Ideal.eq_bot_of_prime _ _ _ q.2] at h1
    exact h1
  let u : Sp K ⟶ Spec (CommRingCat.of (R ⧸ maximalIdeal R ^ (e + 1))) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ φ.hom hk))
  have hu : u ≫ thick R (maximalIdeal R) e = Spec.map φ := by
    rw [← Spec.map_comp]; rfl
  have hp := (IsPullback.of_hasPullback (pullback.snd G.hom (thick R (maximalIdeal R) e)) u).paste_horiz
    (IsPullback.of_hasPullback G.hom (thick R (maximalIdeal R) e))
  rw [← hu, ← hp.isoPullback_inv_snd]
  infer_instance
end GlobalTheory.LocM.Cht.GoodOfZero
