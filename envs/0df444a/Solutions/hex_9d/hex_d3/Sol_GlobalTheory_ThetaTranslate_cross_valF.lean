-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.cross_valF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:07.683547+00:00
-- url     : https://prove2.me/submissions/d2f64d67-0aa5-4c07-aa16-774bdedd447e

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_e3.hex_48.Thm_GlobalTheory_ThetaScalar_ptSecT_translT
import Theorems.hex_56.hex_20.Thm_GlobalTheory_ThetaScalar_toStk_valF_gs
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ}
variable {F : Type} [Field F] {t : Sp F ⟶ S}
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution (hL : L.IsLB) [IsCommMonObj A] (θ : ThetaGrp A L k (Over.mk t))
    {s₁ s₂ s₁' s₂' : LB.Sec (LPow A L k (Over.mk t))} (h₁ : ActVal θ s₁ s₁') (h₂ : ActVal θ s₂ s₂')
    (z : Over.mk t ⟶ A) (a b : Fin 1 → L.ι)
    (ha : ⊤ ≤ (ptSecT A (z * θ.pt)).left ⁻¹ᵁ (LPow A L k (Over.mk t)).U a)
    (hb : ⊤ ≤ (ptSecT A z).left ⁻¹ᵁ (LPow A L k (Over.mk t)).U b) :
    valF (F := F) (ptSecT A (z * θ.pt)).left _ (s₁.f a) * valF (F := F) (ptSecT A z).left _ (s₂'.f b) =
      valF (F := F) (ptSecT A (z * θ.pt)).left _ (s₂.f a) * valF (F := F) (ptSecT A z).left _ (s₁'.f b) := by
  let y : Sp F := IsLocalRing.closedPoint F
  obtain ⟨J, hJ⟩ := exists_good' hL y
  have read : ∀ (u : LB.Sec (LPow A L k (Over.mk t))) (w : Sp F ⟶ (Over.mk t ⊗ A).left) (a : Fin 1 → L.ι),
      ⊤ ≤ w ⁻¹ᵁ (LPow A L k (Over.mk t)).U a → toStk y (valF w _ (u.f a)) =
        (Geo.Tor.trF (L := L) (fun _ : Fin 1 => (snd (Over.mk t) A).left) (fun _ => k) w y a
          (fun _ => J (w ≫ (snd (Over.mk t) A).left))).val * secVal u w y J :=
    fun u w a ha => (toStk_valF_gs w _ y ((top_le_iff_mem w _ y).1 ha) _).trans
      (sec_trans (K := Fin 1) (φ := fun _ => (snd (Over.mk t) A).left) (ε := fun _ => k) u w y
        ((top_le_iff_mem w _ y).1 ha) (hJ.mem _ w))
  have e : (ptSecT A z).left ≫ (translT A θ.pt).left = (ptSecT A (z * θ.pt)).left := by
    rw [← Over.comp_left, ptSecT_translT, mul_comm]
  have a₁ := h₁ (Sp F) (ptSecT A z).left y J hJ
  have a₂ := h₂ (Sp F) (ptSecT A z).left y J hJ
  replace a₁ := a₁.trans (congrArg (fun w => _ * secVal s₁ w y J) e)
  replace a₂ := a₂.trans (congrArg (fun w => _ * secVal s₂ w y J) e)
  refine (toStk y).injective ?_
  rw [map_mul, map_mul, read s₁ _ a ha, read s₂ _ a ha, read s₁' _ b hb, read s₂' _ b hb, a₁, a₂]
  ring
end GlobalTheory.ThetaTranslate
