-- Prove2me | solution 1 for GlobalTheory.ArcQ.FrUniq.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:51:04.546643+00:00
-- url     : https://prove2.me/submissions/02ba4abe-0a50-4314-ab21-f9894aa375cd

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
import Theorems.hex_be.hex_76.Thm_GlobalTheory_ArcQ_FrUniq_tie_iff
import Theorems.hex_85.hex_37.Thm_GlobalTheory_ArcQ_FrUniq_tie_pull
import Theorems.hex_0c.hex_53.Thm_GlobalTheory_ArcQ_FrUniq_dual_alg
import Theorems.hex_28.hex_5f.Thm_GlobalTheory_ArcQ_FrUniq_dual_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_FramedBaseChange_chart_le
import Theorems.hex_94.hex_2b.Thm_GlobalTheory_FramedBaseChange_dual_comp
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_FramedBaseChange_spec_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_Reg_ChartInhab_exists_comp_rig
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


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
variable {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {A : Type} [CommRing A] [IsDomain A]
  {b : O →+* A} {a : ArcIn Dw l β A b} {χ : Sp (PowerSeries A) ⟶ Y.X}
namespace GlobalTheory.ArcQ.FrUniq
theorem _root_.solution (W : Wit Y a χ) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A))
    (th : a.D₀.P.L.Sec) {S : Type} [CommRing S] [Algebra c.F S] (io : PowerSeries A →+* S) (y : FrPt Xo c S)
    (h : IsArcFr W e th io y) {T : Type} [CommRing T] [Algebra c.F T] (ψ : S →ₐ[c.F] T)
    (y₁ : FrPt Xo c T) (hm : FrMap ψ y y₁) : IsArcFr W e th (ψ.toRingHom.comp io) y₁ := by
  obtain ⟨z, G, m1, m2, φ, zj, zx, φb, φ1, φ2, hu, θ, w1, w2, σ, s1, θ2, hth, hT⟩ := h
  obtain ⟨hx, hu₁, pm, hs, hf, ha⟩ := hm
  obtain ⟨G', ⟨n⟩⟩ : ∃ G' : SAB H (Sp T), Nonempty (SABMap G' G (spMap ψ.toRingHom)) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull (spMap ψ.toRingHom) G
    exact ⟨_, ⟨m⟩⟩
  have hio : spMap (ψ.toRingHom.comp io) = spMap ψ.toRingHom ≫ spMap io := FramedBaseChange.spec_comp _ _
  obtain ⟨w0, r0⟩ := exists_rigIso n
  obtain ⟨m1', e₁, -⟩ := exists_comp_rig m1 n y₁.x hx hT.1 r0
  obtain ⟨m2', e₂, -⟩ := exists_comp_rig m2 n _ hio hT.2.1 r0
  have T₀ := (tie_iff m1 m2 θ y.s).1 ⟨w1, w2, σ, s1, θ2, hT⟩
  have T₁ := tie_pull m1 m2 θ y.s n m1' m2' hx hio e₁ e₂ y₁.s pm hs hf (fun Z r z j hz => by
    have hle := FramedBaseChange.chart_le pm hs (fun _ => j)
    rw [← ha _ hle, gs_appLE pm _ _ hle r z hz]) T₀
  obtain ⟨w1', w2', σ', s1', θ2', hT'⟩ := (tie_iff m1' m2' θ y₁.s).2 T₁
  refine ⟨spMap ψ.toRingHom ≫ z, G', m1', m2', n.φ ≫ φ, ?_, ?_, ?_, ?_, ?_, fun τ k => ?_,
    θ, w1', w2', σ', s1', θ2', hth, hT'⟩
  · rw [Category.assoc, zj, hio, Category.assoc]
  · rw [Category.assoc, zx, hx]
  · rw [Category.assoc, φb, ← Category.assoc, n.cart.1.w, Category.assoc]
  · rw [Category.assoc, φ1, e₁]
  · rw [Category.assoc, φ2, e₂, Category.assoc]
  · obtain ⟨v, p, h1, h2, h3, h4⟩ := hu τ k
    have cond : (spMap (dualMap ψ.toRingHom) ≫ p) ≫ G.G.hom =
        spMap (algebraMap T (DualNumber T)) ≫ spMap ψ.toRingHom := by
      rw [Category.assoc, h4, dual_alg]
    refine ⟨v, n.cart.1.lift _ _ cond, h1, ?_, ?_, n.cart.1.lift_snd _ _ cond⟩
    · rw [e₁, ← Category.assoc, n.cart.1.lift_fst _ _ cond, Category.assoc, h2, hu₁]
    · rw [e₂, ← Category.assoc, n.cart.1.lift_fst _ _ cond, Category.assoc, h3, dual_comp, Category.assoc]
end GlobalTheory.ArcQ.FrUniq
