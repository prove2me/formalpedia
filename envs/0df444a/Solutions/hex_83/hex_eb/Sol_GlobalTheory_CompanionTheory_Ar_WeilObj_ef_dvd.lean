-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.WeilObj.ef_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:50:53.170477+00:00
-- url     : https://prove2.me/submissions/7b734505-eb86-4dc4-afcc-3412fc28d57a

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingBaseChangeUnitStatement
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilObj
namespace GlobalTheory.CompanionTheory.Ar.WeilObj
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (n : ℕ),
    (∀ a : D.La, (∀ c, (n : ℤ) ∣ D.EF a c) → ∃ a', a = n • a') ∧
    (∀ c : D.La, (∀ a, (n : ℤ) ∣ D.EF a c) → ∃ c', c = n • c') := by
  intro E _ _ _ H D n
  have first : ∀ a : D.La, (∀ c, (n : ℤ) ∣ D.EF a c) → ∃ a', a = n • a' := by
    intro a h
    let ψ : D.La →ₗ[ℤ] ℤ :=
      { toFun := fun c => D.EF a c / n
        map_add' := fun c c' => by
          rw [map_add]; exact Int.add_ediv_of_dvd_left (h c)
        map_smul' := fun z c => by
          rw [map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
          exact Int.mul_ediv_assoc z (h c) }
    obtain ⟨a', ha'⟩ := D.unimod.2 ψ
    refine ⟨a', D.unimod.1 ?_⟩
    ext c
    have hc : D.EF (n • a') c = (n : ℤ) * (D.EF a c / n) := by
      rw [map_nsmul, LinearMap.smul_apply, ha', nsmul_eq_mul]; rfl
    rw [hc, Int.mul_ediv_cancel' (h c)]
  refine ⟨first, fun c h => first c fun a => ?_⟩
  have hs : D.EF c a = - D.EF a c := by
    have h0 := D.alt (a + c)
    simp only [map_add, LinearMap.add_apply, D.alt a, D.alt c, zero_add, add_zero] at h0
    linarith
  rw [hs]; exact (h a).neg_right
end GlobalTheory.CompanionTheory.Ar.WeilObj
