-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrUniq.tie_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:19:22.073097+00:00
-- url     : https://prove2.me/submissions/f6fbd3fa-48e5-44da-8330-507ef28a3dd4

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_d7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointUniqueAndBaseChange
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_6e.hex_35.Thm_GlobalTheory_FramedBaseChange_pulledGroup_hom_ext
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_Reg_ChartInhab_le_toGx
import Theorems.hex_2e.hex_05.Thm_GlobalTheory_Reg_ChartInhab_toGx_fst
import Theorems.hex_a2.hex_9e.Thm_GlobalTheory_Reg_ChartInhab_toGx_snd
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_Reg_LiftUnique_cube_rig_comp
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrUniq
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B : Scheme.{0}} {t : SAB H B} {f : Sp V ⟶ B}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (θ : LB.Sec t.PP.L) (s : LB.Sec (PPx x))
namespace GlobalTheory.ArcQ.FrUniq
theorem _root_.solution {V' : Type} [CommRing V'] {x' : Sp V' ⟶ Xo.X} {G' : SAB H (Sp V')} {f' : Sp V' ⟶ B}
    {g : Sp V' ⟶ Sp V} (n : SABMap G' G g) (m1' : SABMap G' Xo.univ.t x') (m2' : SABMap G' t f')
    (hx : x' = g ≫ x) (hf : f' = g ≫ f) (e₁ : m1'.φ = n.φ ≫ m1.φ) (e₂ : m2'.φ = n.φ ≫ m2.φ)
    (s' : LB.Sec (PPx x')) (pm : Gx x' ⟶ Gx x)
    (hs : pm ≫ (snd (Over.mk x) Xo.univ.t.G).left = (snd (Over.mk x') Xo.univ.t.G).left)
    (hb : pm ≫ (fst (Over.mk x) Xo.univ.t.G).left = (fst (Over.mk x') Xo.univ.t.G).left ≫ g)
    (ha : ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x') (z : Z) (j : Xo.univ.t.PP.L.ι), r z ∈ (PPx x').U (fun _ => j) →
      gs r z _ (s'.f (fun _ => j)) = gs (r ≫ pm) z _ (s.f (fun _ => j)))
    (h : Comparison₂ m1 m2 θ s) : Comparison₂ m1' m2' θ s' := by
  obtain ⟨w1, w2, σ, r1, r2, a, b⟩ := h
  obtain ⟨w0, r0⟩ := exists_rigIso n
  obtain ⟨w1', r1', T1⟩ := cube_rig_comp m1.cm n.cm m1'.cm e₁ (by rw [m1'.base, n.base, m1.base, hx]) _ _ _ w1 w0 r1 r0
  obtain ⟨w2', r2', T2⟩ := cube_rig_comp m2.cm n.cm m2'.cm e₂ (by rw [m2'.base, n.base, m2.base, hf]) _ _ _ w2 w0 r2 r0
  obtain ⟨σ', hσ'⟩ := sec_pull_down ((isGen_iff w0).1 r0.1) G.PP.isLB G'.PP.isLB σ
  refine ⟨w1', w2', σ', r1', r2', fun Z r z j k hj hk => ?_, fun Z r z j k hj hk => ?_⟩
  · obtain ⟨i, hi⟩ := exists_chart G.PP.isLB (n.φ (r z))
    have hm : m1.φ ((r ≫ n.φ) z) ∈ Xo.univ.t.PP.L.U j :=
      (congrArg (fun q => q (r z) ∈ Xo.univ.t.PP.L.U j) e₁).mp hj
    have eg : (r ≫ toGx m1') ≫ pm = (r ≫ n.φ) ≫ toGx m1 := by
      rw [Category.assoc, Category.assoc]
      congr 1
      apply FramedBaseChange.pulledGroup_hom_ext
      · rw [Category.assoc, hs, toGx_snd, e₁, Category.assoc, toGx_snd]
      · rw [Category.assoc, hb, ← Category.assoc, toGx_fst, Category.assoc, toGx_fst]
        exact n.cart.1.w.symm
    rw [ha Z (r ≫ toGx m1') z j (le_toGx m1' j hj), eg, a Z (r ≫ n.φ) z j i hm hi, hσ' Z r z i k hi hk,
      T1 Z r z j i k hj hi hk, Units.val_mul, _root_.mul_assoc]
  · obtain ⟨i, hi⟩ := exists_chart G.PP.isLB (n.φ (r z))
    have hm : m2.φ ((r ≫ n.φ) z) ∈ t.PP.L.U j :=
      (congrArg (fun q => q (r z) ∈ t.PP.L.U j) e₂).mp hj
    have eg : r ≫ m2'.φ = (r ≫ n.φ) ≫ m2.φ := by rw [e₂, Category.assoc]
    refine (congrArg (fun q => gs q z _ (θ.f j)) eg).trans ?_
    rw [b Z (r ≫ n.φ) z j i hm hi, hσ' Z r z i k hi hk,
      T2 Z r z j i k hj hi hk, Units.val_mul, _root_.mul_assoc]
end GlobalTheory.ArcQ.FrUniq
