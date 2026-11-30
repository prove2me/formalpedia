-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.AlgGSplit.stepSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:22:32.30034+00:00
-- url     : https://prove2.me/submissions/6dd45a73-df30-4cc3-82e9-5895e681f8a9

import Definitions.hex_87.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondCoeffSecondIdempotent
import Definitions.hex_22.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondIsoComponentLinearOf
import Theorems.hex_2e.hex_52.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_linear_firstIsoComponent
import Theorems.hex_63.hex_03.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_linear_secondIsoComponent
import Theorems.hex_4a.hex_af.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_firstIsoComponent_linearOf
import Theorems.hex_83.hex_11.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_secondIsoComponent_linearOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7c.hex_bc.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_theta_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.AlgGSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ} (hs : M.split = some g)
variable {T T' : F} {TT : M.R} {Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Z₁ Z₂ Zσ₁ Zσ₂ : M.Mat (r + 1)}
variable (h₁ : GHyp M g T T' TT Zh₁ Z₁ Zσ₁) (h₂ : GHyp M g T T' TT Zh₂ Z₂ Zσ₂)
namespace Formalism.L2.SG.LocalCountModules.AlgGSplit
theorem _root_.solution (hG : GamSplitP) (hF : FormSplitP) : StepSplit := by
  intro F _ _ _ E _ _ _ _ M g hs r T T' TT Zh₁ Zh₂ Z₁ Z₂ Zσ₁ Zσ₂ h₁ h₂ hK
  have cond : ∀ (θ₁ : DD1 hs Z₁ TT ≃+ DD1 hs Z₂ TT) (θ₂ : DD1 hs Zσ₁ TT ≃+ DD1 hs Zσ₂ TT)
      (o₁ : OLin hs θ₁) (o₂ : OLin hs θ₂),
      linOf hs h₁ h₂ θ₁ θ₂ o₁ o₂ ∈ ThetaGC M.L.O (↑M.L.cj) ((algebraMap F E) ↑g.q)
          ((algebraMap F E) (↑g.q)⁻¹) Zh₁ Zh₂ ((algebraMap F E) T) ((algebraMap F E) T') ↔
        Match1 hs θ₁ (ZZm g Zh₁ T T') (ZZm g Zh₂ T T') ∧
          Match1 hs θ₂ (ZZm g (Zh₁.map ⇑M.L.cj) T T') (ZZm g (Zh₂.map ⇑M.L.cj) T T') ∧
            IsoB hs Zh₁ Zh₂ T T' θ₁ θ₂ := by
    intro θ₁ θ₂ o₁ o₂
    have e := and_congr (hF F E M g hs r T T' TT Zh₁ Zh₂ Z₁ Z₂ Zσ₁ Zσ₂ h₁ h₂ θ₁ θ₂)
      (hG F E M g hs r T T' TT Zh₁ Zh₂ Z₁ Z₂ Zσ₁ Zσ₂ h₁ h₂ hK θ₁ θ₂ o₁ o₂)
    exact e.trans ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨b, c, a⟩ => ⟨a, b, c⟩⟩
  have back : ∀ θ : DG g Zh₁ T T' ≃ₗ[M.L.O] DG g Zh₂ T T',
      linOf hs h₁ h₂ (th1 hs h₁ h₂ θ) (th2 hs h₁ h₂ θ) (linear_firstIsoComponent hs h₁ h₂ θ) (linear_secondIsoComponent hs h₁ h₂ θ) = θ :=
    fun θ => LinearEquiv.ext fun v => (theta_eq hs h₁ h₂ θ v).symm
  refine Nat.card_congr
    { toFun := fun θ => ⟨(th1 hs h₁ h₂ θ.1, th2 hs h₁ h₂ θ.1), linear_firstIsoComponent hs h₁ h₂ θ.1,
        linear_secondIsoComponent hs h₁ h₂ θ.1, (cond _ _ (linear_firstIsoComponent hs h₁ h₂ θ.1) (linear_secondIsoComponent hs h₁ h₂ θ.1)).1
          ((back θ.1).symm ▸ θ.2)⟩
      invFun := fun p => ⟨linOf hs h₁ h₂ p.1.1 p.1.2 p.2.1 p.2.2.1,
        (cond _ _ p.2.1 p.2.2.1).2 p.2.2.2⟩
      left_inv := fun θ => Subtype.ext (back θ.1)
      right_inv := fun p => Subtype.ext (Prod.ext (firstIsoComponent_linearOf hs h₁ h₂ p.1.1 p.1.2 p.2.1 p.2.2.1)
        (secondIsoComponent_linearOf hs h₁ h₂ p.1.1 p.1.2 p.2.1 p.2.2.1)) }
end Formalism.L2.SG.LocalCountModules.AlgGSplit
