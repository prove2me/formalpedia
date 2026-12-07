-- Prove2me | solution 2 for GlobalTheory.ArcQ.FrAgree.zeroTerm_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:25.983952+00:00
-- url     : https://prove2.me/submissions/d7073828-4ac5-4ea9-b7f3-77319210b0b9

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
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_ArcQ_FrAgree_zeroTerm_iff
import Theorems.hex_21.hex_a2.Thm_P2M_GlobalTheory_ArcQ_FrAgree_fam_B_one_a3059f35ce88
import Theorems.hex_a5.hex_67.Thm_P2M_GlobalTheory_ArcQ_FrAgree_fam_B_two_6e8b0af7609e
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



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
theorem _root_.solution {D D' : DegPre R} {Φ : D.P.A.left ⟶ D'.P.A.left} {φ' : D'.P.A.left ⟶ B₀}
    {w' : LB.Iso D'.P.L (M₀.pull φ')} {w₁ : LB.Iso D.P.L (D'.P.L.pull Φ)} {w : LB.Iso D.P.L (M₀.pull (Φ ≫ φ'))}
    (T : Tri w' w₁ w) (th : M₀.Sec) {α' : D'.X} (h0 : α' = 0) (hφ : ∀ κ, D.famφB 0 κ ≫ Φ = Φ ≫ D'.famφB α' κ)
    (s : D.SecB 1 0) (s' : D'.SecB 1 α')
    (hs : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (p : Fin 4 → D'.P.L.ι) (q : Fin 4 → D.P.L.ι),
      (∀ κ, Φ (D.famφB 0 κ (r z)) ∈ D'.P.L.U (p κ)) → (∀ κ, D.famφB 0 κ (r z) ∈ D.P.L.U (q κ)) →
      gs (r ≫ Φ) z (LB.wchart D'.P.L (D'.famφB α') p) (s'.f p) =
        (∏ κ, gw w₁ (r ≫ D.famφB 0 κ) z (p κ) (q κ) ^ DegPre.famε 1 κ).val *
          gs r z (LB.wchart D.P.L (D.famφB 0) q) (s.f q))
    (H : ZeroTerm D' w' th α' s') : ZeroTerm D w th 0 s := by
  refine (zeroTerm_iff D w th 0 s).2 fun Z r z j j₀ hc h₁ h₃ h₂ => ?_
  choose J hJ using fun ψ : D'.P.A.left ⟶ D'.P.A.left => exists_chart D'.P.isLB (ψ (Φ (r z)))
  have m₁ : Φ (r z) ∈ D'.P.L.U (J (D'.famφB α' 1)) := by
    rw [famφB_one D' h0]; exact hJ (𝟙 _)
  have a := (zeroTerm_iff D' w' th α' s').1 H Z (r ≫ Φ) z (fun κ => J (D'.famφB α' κ)) j₀
    (fun a b e => congrArg J e) (Set.mem_iInter.2 fun κ => hJ _) h₃ m₁
  have b := hs Z r z (fun κ => J (D'.famφB α' κ)) j (fun κ =>
    (congrArg (fun q => q (r z) ∈ D'.P.L.U (J (D'.famφB α' κ))) (hφ κ)).mpr (hJ _)) (Set.mem_iInter.1 h₁)
  have c : ∏ κ, gw w₁ (r ≫ D.famφB 0 κ) z (J (D'.famφB α' κ)) (j κ) ^ DegPre.famε 1 κ =
      gw w₁ r z (J (D'.famφB α' 1)) (j 1) := by
    rw [Fin.prod_univ_four, famφB_one D rfl, Category.comp_id, hc 2 3 (famφB_two D rfl), famφB_two D rfl,
      famφB_two D' h0]
    show _ ^ (((1 : ℕ) : ℤ) - 1) * _ ^ (1 : ℤ) * _ ^ (-1 : ℤ) * _ ^ (1 : ℤ) = _
    simp
  rw [← Category.assoc, a, b, c, T Z r z j₀ _ _ h₃ m₁ h₂, Units.val_mul, _root_.mul_assoc]
end GlobalTheory.ArcQ.FrAgree
