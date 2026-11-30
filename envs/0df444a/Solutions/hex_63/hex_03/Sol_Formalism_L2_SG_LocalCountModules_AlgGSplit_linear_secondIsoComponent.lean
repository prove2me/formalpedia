-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.AlgGSplit.linear_secondIsoComponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:10:20.835208+00:00
-- url     : https://prove2.me/submissions/ef26e4ea-1944-4ad4-b8b3-53a192fa2b3a

import Definitions.hex_87.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondCoeffSecondIdempotent
import Definitions.hex_22.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondIsoComponentLinearOf
import Theorems.hex_05.hex_ab.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_firstCoeff_diagonal
import Theorems.hex_b7.hex_37.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_secondCoeff_diagonal
import Theorems.hex_21.hex_2a.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_splitH_smul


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
theorem _root_.solution (θ : DG g Zh₁ T T' ≃ₗ[M.L.O] DG g Zh₂ T T') : OLin hs (th2 hs h₁ h₂ θ) := by
  intro c l l₂ hl
  have key : ∀ y, th2 hs h₁ h₂ θ y = (splitH hs h₂ (θ ((splitH hs h₁).symm (0, y)))).2 := fun y => rfl
  set v := (splitH hs h₁).symm (0, mk1 hs Zσ₁ TT l) with hv
  have hv1 : splitH hs h₁ v = (((0 : Fin (r + 1) → M.R) : DD1 hs Z₁ TT), (l : DD1 hs Zσ₁ TT)) := by
    rw [hv, AddEquiv.apply_symm_apply]
    rfl
  have hav := splitH_smul hs h₁ (dgO g c) v 0 l hv1
  rw [firstCoeff_diagonal, secondCoeff_diagonal, smul_zero] at hav
  have hθv : splitH hs h₂ (θ v) = (((0 : Fin (r + 1) → M.R) : DD1 hs Z₂ TT), (l₂ : DD1 hs Zσ₂ TT)) := by
    refine Prod.ext ?_ ?_
    · rw [lin_split2 hs h₁ h₂ θ (mk1 hs Zσ₁ TT l)]
      rfl
    · rw [← key]
      exact hl
  have h2 := splitH_smul hs h₂ (dgO g c) (θ v) 0 l₂ hθv
  rw [firstCoeff_diagonal, secondCoeff_diagonal, smul_zero] at h2
  have hs1 : (splitH hs h₁).symm (0, mk1 hs Zσ₁ TT (dgR hs c • l)) = dgO g c • v := by
    rw [AddEquiv.symm_apply_eq, hav]
    rfl
  rw [key, hs1, LinearEquiv.map_smul, h2]
end Formalism.L2.SG.LocalCountModules.AlgGSplit
