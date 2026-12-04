-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:39:59.129288+00:00
-- url     : https://prove2.me/submissions/068dd576-6879-413c-a415-733ff014ee72

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_9b.hex_a5.Thm_GlobalTheory_PeriodFormCompare_psiCoord_iff
import Theorems.hex_73.hex_fc.Thm_GlobalTheory_PeriodFormCompare_exists_psiCoord_iff
import Theorems.hex_ab.hex_2d.Thm_GlobalTheory_PeriodFormCompare_exists_psiCoord_of_isPsiCoord
import Theorems.hex_91.hex_7e.Thm_GlobalTheory_PeriodFormCompare_psiIn_top
import Theorems.hex_94.hex_04.Thm_GlobalTheory_PeriodFormCompare_exists_ordPsi
import Theorems.hex_81.hex_f3.Thm_GlobalTheory_PeriodFormCompare_ordPsi_eq_toNat
import Theorems.hex_4c.hex_0b.Thm_GlobalTheory_PeriodFormCompare_ordPsi_toNat_eq_iff
import Theorems.hex_f3.hex_b2.Thm_GlobalTheory_PeriodFormCompare_betaZ_eq
import Theorems.hex_fb.hex_25.Thm_GlobalTheory_PeriodFormCompare_ordNat_eq
import Theorems.hex_e7.hex_86.Thm_GlobalTheory_PeriodFormCompare_betaP_eq
import Theorems.hex_79.hex_bb.Thm_GlobalTheory_PeriodFormCompare_vPsiAt_eq_psiVal
import Theorems.hex_eb.hex_2a.Thm_GlobalTheory_PeriodFormCompare_betaAt_eq_periodForm
import Theorems.hex_5b.hex_c5.Thm_GlobalTheory_PeriodFormCompare_exists_readsAt
import Theorems.hex_d1.hex_7e.Thm_GlobalTheory_PeriodFormCompare_vPsiAt_eq_mul
import Theorems.hex_dd.hex_15.Thm_GlobalTheory_PeriodFormCompare_betaAt_eq_mul
import Theorems.hex_b8.hex_ed.Thm_GlobalTheory_PeriodFormCompare_neg_logb_eq_one
import Theorems.hex_26.hex_89.Thm_GlobalTheory_PeriodFormCompare_exists_isCentred_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution :
    (∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (χ : D.X) (r : R),
      PsiCoord D χ r ↔ ∃ x, IsPsiCoord D χ x ∧ x.val = algebraMap R (FractionRing R) r) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegData R (maximalIdeal R)) (χ : D.toPre.X),
      ordPsi D.toPre χ = psiOrd D χ ∧ (∃ r, PsiCoord D.toPre χ r) ∧
      ∀ x, IsPsiCoord D.toPre χ x ↔ ∃ r, PsiCoord D.toPre χ r ∧ x.val = algebraMap R (FractionRing R) r) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R],
      (∀ (D : DegPre R) (χ : D.X), ordPsi D χ = ((psiOrd_vw D χ).toNat : ℕ∞) ∧
        (((ordPsi D χ).toNat : ℤ) = psiOrd_vw D χ ↔ D.PsiIn χ ⊤)) ∧
      (∀ (p : ℕ) (hp : IsOverPrime R p), ∃ e : ℕ, ordNat R p = e ∧ ramIdx hp = e) ∧
      ∀ (D : DegData R (maximalIdeal R)),
        (∀ χ, ∃ n : ℕ, ordPsi D.toPre χ = n ∧ psiOrd_vw D.toPre χ = n) ∧
        (∀ a b, betaZ D.toPre a b = periodForm_vw D.toPre a b) ∧
        ∀ (p : ℕ) (hp : IsOverPrime R p) (a b : D.toPre.X),
          betaP D.toPre p a b = (periodForm_vp hp D.toPre a b : ℝ)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (C : Type) [NormedField C],
      (∀ f : R →+* C, (∃ φ : FractionRing R →+* C, IsCentred φ ∧ φ.comp (algebraMap R (FractionRing R)) = f) ↔
        Function.Injective f ∧ (∀ r, ‖f r‖ ≤ 1) ∧ ∀ r ∈ maximalIdeal R, ‖f r‖ < 1) ∧
      ∀ (φ : FractionRing R →+* C) (hφ : IsCentred φ) (p : ℕ) (hp : IsOverPrime R p)
        (D : DegData R (maximalIdeal R)),
        (∀ χ, vPsiAt D.toPre (φ.comp (algebraMap R (FractionRing R))) p χ =
          psiOrdAt_vp hφ hp D.toPre χ * -Real.logb p ‖(p : C)‖) ∧
        (∀ a b, betaAt D.toPre (φ.comp (algebraMap R (FractionRing R))) p a b =
          periodFormAt_vp hφ hp D.toPre a b * -Real.logb p ‖(p : C)‖) ∧
        (‖(p : C)‖ = (p : ℝ)⁻¹ →
          (∀ χ, vPsiAt D.toPre (φ.comp (algebraMap R (FractionRing R))) p χ = psiOrdAt_vp hφ hp D.toPre χ) ∧
          ∀ a b, betaAt D.toPre (φ.comp (algebraMap R (FractionRing R))) p a b =
            periodFormAt_vp hφ hp D.toPre a b)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (C : Type) [NormedField C] (f : R →+* C) (p : ℕ),
      ((∀ r, ‖f r‖ ≤ 1) → ∃ v : LatticeVal R ℝ, ReadsAt v f p) ∧
      ∀ v : LatticeVal R ℝ, ReadsAt v f p → ∀ D : DegPre R,
        (∀ χ, (∃ r, PsiCoord D χ r ∧ f r ≠ 0) → vPsiAt D f p χ = psiVal v D χ) ∧
        ((∀ χ, ∃ r, PsiCoord D χ r ∧ f r ≠ 0) → ∀ a b, betaAt D f p a b = periodForm v D a b)) := by
  refine ⟨fun R _ _ => psiCoord_iff, fun R _ _ _ D χ => ⟨rfl, (exists_psiCoord_iff _ χ).2 (psiIn_top D χ), fun x =>
      ⟨exists_psiCoord_of_isPsiCoord (psiIn_top D χ), fun ⟨r, hr, e⟩ => ?_⟩⟩,
    fun R _ _ _ => ⟨fun D χ => ⟨ordPsi_eq_toNat D χ, ordPsi_toNat_eq_iff D χ⟩, fun p hp => ordNat_eq hp, fun D =>
      ⟨fun χ => exists_ordPsi (psiIn_top D χ), fun a b => betaZ_eq (psiIn_top D _) (psiIn_top D _) (psiIn_top D _),
        fun p hp a b => betaP_eq hp (psiIn_top D _) (psiIn_top D _) (psiIn_top D _)⟩⟩,
    fun R _ _ _ C _ => ⟨exists_isCentred_iff, fun φ hφ p hp D => ?_⟩,
    fun R _ _ _ C _ f p => ⟨fun h => exists_readsAt f h p, fun v hv D =>
      ⟨fun χ => vPsiAt_eq_psiVal hv, fun h a b => betaAt_eq_periodForm hv (h _) (h _) (h _)⟩⟩⟩
  · obtain ⟨y, hy, e'⟩ := (psiCoord_iff _ χ r).1 hr
    have : x = y := Units.ext (e.trans e'.symm)
    exact this ▸ hy
  · have h1 := fun χ => vPsiAt_eq_mul hφ hp (psiIn_top D χ)
    have h2 := fun a b => betaAt_eq_mul hφ hp (psiIn_top D a) (psiIn_top D b) (psiIn_top D (a + b))
    exact ⟨h1, h2, fun hn => ⟨fun χ => by rw [h1, neg_logb_eq_one hp.prime hn, mul_one],
      fun a b => by rw [h2, neg_logb_eq_one hp.prime hn, mul_one]⟩⟩
end GlobalTheory.PeriodFormCompare
