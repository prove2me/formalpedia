-- Prove2me | solution 1 for LevelTowerAlt.det_lattice_tensor_isDegOn_muTwDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:35:00.257489+00:00
-- url     : https://prove2.me/submissions/bc868f93-543c-4082-92d9-fea456fc09d9

import Mathlib
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum
import Definitions.hex_d2.hex_9a.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ComponentDataHeightIdentity
import Definitions.hex_ae.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeSecond
import Definitions.hex_93.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemHodgeDegree
import Definitions.hex_81.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumLatticeWedgeComapStatement
import Definitions.hex_15.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorWedgeDetChangeStatement
import Definitions.hex_0c.hex_7f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DetLatticeTensorIsDegOnMuTwDeg
import Theorems.hex_dd.hex_eb.Thm_LevelTowerAlt_N1_local_frame
import Theorems.hex_04.hex_f5.Thm_LevelTowerAlt_N1_local_change
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_ea.Thm_Formalism_L2_Geo_Dat_j_le_N
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f9.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeChar0_unitAt_mul
import Theorems.hex_36.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_unitAt_mul
import Theorems.hex_3f.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff
import Theorems.hex_ab.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_unitAt_inv
import Theorems.hex_f5.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_unitAt_mul
import Theorems.hex_6d.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_TieVB_unitAt_mul
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_ec.hex_19.Thm_LevelTowerAlt_N1_chartMono_add
import Theorems.hex_0e.hex_16.Thm_LevelTowerAlt_N1_chartMono_ne
import Theorems.hex_71.hex_49.Thm_LevelTowerAlt_N1_chartMono_neg
import Theorems.hex_b0.hex_e1.Thm_LevelTowerAlt_N1_chartMono_sum
import Theorems.hex_06.hex_28.Thm_LevelTowerAlt_N1_li_of_det
import Theorems.hex_3a.hex_af.Thm_LevelTowerAlt_N1_mat_comp
import Theorems.hex_2a.hex_7d.Thm_LevelTowerAlt_N1_mat_inv
import Theorems.hex_ed.hex_b7.Thm_LevelTowerAlt_N1_span_eq_of_unit
import Theorems.hex_20.hex_91.Thm_LevelTowerAlt_N1_tens_gen
import Theorems.hex_77.hex_04.Thm_LevelTowerAlt_component_data_height_identity
import Theorems.hex_76.hex_17.Thm_LevelTowerAlt_determinant_lattice_generator
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt
open N1
namespace LevelTowerAlt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd) (B : ℕ) (bb : ∀ τ, Fin Dc.N → W τ) (s : CMType H → Fin (Dc.N - Dc.j) → Or.𝔐.Li) (lam : Ω), (∀ τ k, s τ k ∈ Or.𝔐.Vgen (Or.sm τ) ∧ Or.i τ (bb τ (tailIdx Dc.j_le_N k)) - s τ k ∈ Or.𝔐.Vgen (Or.bg τ)) → Hd.Λ = lam • PiTensorProduct.tprod Ω (fun τ => quotWedge (Hd.F τ) Dc.j_le_N (bb τ)) → (∀ τ, LinearIndependent Ω (s τ)) ∧ (Lat.tens (fun τ => detLat (Or.𝔐.VS (S₀ ∪ Dc.SB B) (Or.sm τ)) (s τ)) (fun _ => -1)).IsDegOn Set.univ Dc.y (muTwDeg Hd B) (lam⁻¹ * ∏ p ∈ Dc.SB B, MvPolynomial.aeval Dc.y (Dc.vden p) / MvPolynomial.aeval Dc.y (Dc.vnum p)) := by
  intro E _ _ _ _ H D Xo l c Y II K _ J _ Ω _ _ W _ _ Dc Hd S₀ Or B bb s lam hs hΛ
  obtain ⟨hpr, -, -, hvb⟩ := component_data_height_identity E H D Xo l c Y II K J Ω W Dc Hd S₀ Or B
  have hS : ∀ p ∈ Dc.SB B, p ∈ Dc.S := fun p hp => (Finset.mem_filter.1 hp).1
  have hnd : ∀ p ∈ Dc.SB B, MvPolynomial.aeval Dc.y (Dc.vnum p) ≠ 0 ∧ MvPolynomial.aeval Dc.y (Dc.vden p) ≠ 0 := by
    intro p hp
    have hv := Dc.vertical p (hS p hp)
    obtain ⟨bf, bg, hf, hg, -⟩ := hv.degrees
    exact ⟨fun h => hv.num_not_mem ((mem_coord_iff _ hf).2 h), fun h => hv.den_not_mem ((mem_coord_iff _ hg).2 h)⟩
  have hP : ∏ p ∈ Dc.SB B, MvPolynomial.aeval Dc.y (Dc.vden p) / MvPolynomial.aeval Dc.y (Dc.vnum p) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => div_ne_zero (hnd p hp).2 (hnd p hp).1
  obtain ⟨c₀, hc₀⟩ := Or.𝔐.tie.cover ⟨genPt Or.𝔐.ξ, specializes_rfl⟩
  obtain ⟨s₀, T₀, u₀, hf₀, hT₀, hu₀, e₀⟩ := local_frame Or hs hΛ hc₀
  have n₀ : lam * ∏ τ, (T₀ τ).det ≠ 0 := e₀ ▸ mul_ne_zero hu₀.1 (chartMono_ne (ne_of_seg hc₀.1) _)
  have hlam : lam ≠ 0 := left_ne_zero_of_mul n₀
  have hli : ∀ τ, LinearIndependent Ω (s τ) := fun τ => li_of_det (hf₀ τ).1 (hT₀ τ)
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul n₀) τ (Finset.mem_univ τ))
  refine ⟨hli, mul_ne_zero (inv_ne_zero hlam) hP, fun q _ ch hq => ?_⟩
  have hc := ne_of_seg hq.1
  obtain ⟨s', T, u, hf, hT, hu, e⟩ := local_frame Or hs hΛ hq
  have n₁ : ∏ τ, (T τ).det ≠ 0 := right_ne_zero_of_mul (e ▸ mul_ne_zero hu.1 (chartMono_ne hc _))
  have hd : ∀ τ, (T τ).det ≠ 0 := fun τ => Finset.prod_ne_zero_iff.1 n₁ τ (Finset.mem_univ τ)
  obtain ⟨b, A, hb, hA, hun⟩ := local_change Or B hpr hvb hq hf
  have hg : ∀ τ, (detLat (Or.𝔐.VS (S₀ ∪ Dc.SB B) (Or.sm τ)) (s τ)).IsGenAt q ((T τ)⁻¹ * A τ).det := fun τ =>
    determinant_lattice_generator _ _ _ _ _ _ _ _ _ _ (hli τ) (hb τ) (mat_comp (mat_inv (hT τ) (hd τ)) (hA τ))
  rw [(tens_gen (fun _ => -1) hg).2]
  have n₂ := chartMono_ne hc (muTwDeg Hd B)
  refine span_eq_of_unit (mul_ne_zero n₂ (mul_ne_zero (inv_ne_zero hlam) hP)) ?_
  have e1 : ∏ τ, ((T τ)⁻¹ * A τ).det ^ (-1 : ℤ) = (∏ τ, (T τ).det) / ∏ τ, (A τ).det := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', _root_.zpow_neg_one, mul_inv, inv_inv,
      div_eq_mul_inv]
  have e2 : ∏ p ∈ Dc.SB B, (MvPolynomial.aeval Dc.y (Dc.vnum p) / MvPolynomial.aeval Dc.y (Dc.vden p) *
      chartMono Dc.y ch (-Dc.vdeg p)) =
      (∏ p ∈ Dc.SB B, MvPolynomial.aeval Dc.y (Dc.vden p) / MvPolynomial.aeval Dc.y (Dc.vnum p))⁻¹ *
        (chartMono Dc.y ch (∑ p ∈ Dc.SB B, Dc.vdeg p))⁻¹ := by
    rw [chartMono_sum hc, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [inv_div, chartMono_neg]
  have n₃ := chartMono_ne hc Hd.aMu
  have n₄ := chartMono_ne hc (∑ p ∈ Dc.SB B, Dc.vdeg p)
  have n₅ : ∏ τ, (A τ).det ≠ 0 := fun h0 => hun.1 (by rw [h0, zero_div])
  rw [e2] at hun
  have e3 : ∏ τ, (T τ).det = u * chartMono Dc.y ch Hd.aMu / lam := by rw [e]; field_simp
  convert unitAt_mul hu (unitAt_inv hun) using 1
  show _ / (chartMono Dc.y ch (Hd.aMu + ∑ p ∈ Dc.SB B, Dc.vdeg p) * _) = _
  rw [e1, e3, chartMono_add hc]
  field_simp
end LevelTowerAlt
