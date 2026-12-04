-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrAgree.zeroTerm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:43:36.670498+00:00
-- url     : https://prove2.me/submissions/e53586ab-a7fc-4f8e-844c-2e3bab616807

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {B₀ : Scheme.{0}} {M₀ : LB B₀}
namespace GlobalTheory.ArcQ.FrAgree
theorem _root_.solution (D : DegPre R) {φ : D.P.A.left ⟶ B₀} (w : LB.Iso D.P.L (M₀.pull φ)) (th : M₀.Sec) (α : D.X)
    (s : D.SecB 1 α) : ZeroTerm D w th α s ↔ ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (j : Fin 4 → D.P.L.ι)
      (j₀ : M₀.ι), LB.Coh D.P.L (D.famφB α) j → r z ∈ LB.wchart D.P.L (D.famφB α) j → φ (r z) ∈ M₀.U j₀ →
      r z ∈ D.P.L.U (j 1) → gs (r ≫ φ) z _ (th.f j₀) =
        (gw w r z j₀ (j 1)).val * gs r z (LB.wchart D.P.L (D.famφB α) j) (s.f j) := by
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (j : Fin 4 → D.P.L.ι) (j₀ : M₀.ι)
      (V : D.P.A.left.Opens) (h₁ : V ≤ LB.wchart D.P.L (D.famφB α) j)
      (h₂ : V ≤ (LB.div (M₀.pull φ) D.P.L).U (fun _ => j₀, j 1)), r z ∈ V →
      gs r z V (resG _ h₂ (w.s (fun _ => j₀, j 1)).val * resG _ h₁ (s.f j)) =
        (gw w r z j₀ (j 1)).val * gs r z (LB.wchart D.P.L (D.famφB α) j) (s.f j) :=
    fun Z r z j j₀ V h₁ h₂ hz => (gs_mul r z V hz _ _).trans (congrArg₂ (· * ·)
      ((gs_res r z h₂ hz _).trans (gs_unit r z _ (h₂ hz) _)) (gs_res r z h₁ hz _))
  constructor
  · intro H Z r z j j₀ hc h₁ h₃ h₂
    have hz : r z ∈ LB.wchart D.P.L (D.famφB α) j ⊓ (LB.div (M₀.pull φ) D.P.L).U (fun _ => j₀, j 1) ⊓
        φ ⁻¹ᵁ M₀.U j₀ := ⟨⟨h₁, mem_pull.2 h₃, h₂⟩, h₃⟩
    exact (gs_appLE φ _ _ inf_le_right r z hz _).symm.trans ((congrArg (gs r z _) (H j j₀ _
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right hc)).trans (key Z r z j j₀ _ _ _ hz))
  · intro H j j₀ V h₁ h₂ h₃ hc
    exact fn_ext fun y hy => (gs_appLE φ _ _ h₃ (𝟙 _) y hy _).trans
      ((H _ (𝟙 _) y j j₀ hc (h₁ hy) (h₃ hy) (h₂ hy).2).trans (key _ (𝟙 _) y j j₀ V h₁ h₂ hy).symm)
end GlobalTheory.ArcQ.FrAgree
