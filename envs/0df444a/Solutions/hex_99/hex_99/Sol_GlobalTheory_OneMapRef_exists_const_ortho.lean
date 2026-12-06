-- Prove2me | solution 1 for GlobalTheory.OneMapRef.exists_const_ortho
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:56:02.999688+00:00
-- url     : https://prove2.me/submissions/d4d3a874-94a3-4c15-bb4a-e0a370437262

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowGeneratorEqConstMulVacuumTheta
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Definitions.hex_d4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevelTranslateJetNeZero
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCoprimeZpow
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstOrtho
import Theorems.hex_7e.hex_ec.Thm_Formalism_L2_Pj_existsUnique_thRule
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_AdTh_GenConst_exists_anFib_trans
import Theorems.hex_5c.hex_ff.Thm_GlobalTheory_AdTh_GenConst_idx_unique
import Theorems.hex_db.hex_c8.Thm_GlobalTheory_AdTh_GenConst_meanOne_trans
import Theorems.hex_e3.hex_64.Thm_GlobalTheory_AdTh_GenConst_one_mem_harmA
import Theorems.hex_1c.hex_9a.Thm_GlobalTheory_CanonConn_exists_isNab_uncond
import Theorems.hex_3f.hex_e8.Thm_GlobalTheory_ChartFree_chartIndep
import Theorems.hex_03.hex_39.Thm_GlobalTheory_Dict_DualMark_dual_marking
import Theorems.hex_71.hex_5d.Thm_GlobalTheory_Dict_ThRead_cmHost_idempotent_trace_eq_one
import Theorems.hex_1f.hex_6d.Thm_GlobalTheory_Dict_ThRead_thValAt_evR
import Theorems.hex_6f.hex_cf.Thm_GlobalTheory_Dict_VacNorm_norm_factor_eq
import Theorems.hex_9e.hex_10.Thm_GlobalTheory_Dict_VacProd_prod_eq_mul_thA
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_Dict_bchar_ne_zero_of_mem_bor
import Theorems.hex_fc.hex_58.Thm_GlobalTheory_Dict_const_of_norm_factor_unitFr
import Theorems.hex_54.hex_b1.Thm_GlobalTheory_Dict_exists_dic
import Theorems.hex_7c.hex_13.Thm_GlobalTheory_Dict_exists_level_translate_jet_ne_zero
import Theorems.hex_3c.hex_b5.Thm_GlobalTheory_Dict_exists_unitFr_rmul
import Theorems.hex_52.hex_17.Thm_GlobalTheory_Dict_isTheta1_of_reads_generator
import Theorems.hex_c7.hex_e9.Thm_GlobalTheory_Dict_nonempty_uw
import Theorems.hex_5d.hex_ad.Thm_GlobalTheory_Dict_thVal_eq_thP
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_Dict_uw_anFib
import Theorems.hex_a7.hex_c4.Thm_GlobalTheory_Dict_uw_lattice
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_97.hex_8a.Thm_GlobalTheory_OneMapRef_Kappa_ex_eq
import Theorems.hex_97.hex_c7.Thm_GlobalTheory_OneMapRef_Kappa_exists_root
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_db.hex_24.Thm_GlobalTheory_SW_theta_holomorphic_weight
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_d4.hex_84.Thm_GlobalTheory_thValTot_of_chartIndep
import Theorems.hex_94.hex_79.Thm_GlobalTheory_thetaRule_mem_sec
import Theorems.hex_ca.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfSupAtUnit_dmin_ortho
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
namespace GlobalTheory.ClsVal.Const
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
theorem exists_const (X : Data E r) (la : Wt X.Ψ r) (ρ : ℝ) (hρ : 0 < ρ)
    (κ : ∀ x ∈ X.dom, IsUnitFr X x → ℂ) (hκ : ∀ x hx hu, ‖κ x hx hu‖ = ρ) :
    ∃ C : ℂ, ‖C‖ = ρ ∧ ∀ R T : Frame X.Ψ r → ℂ, DifferentiableOn ℂ R X.dom → DifferentiableOn ℂ T X.dom →
      (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, R (rmul x b) = bchar la b * R x ∧ T (rmul x b) = bchar la b * T x) →
      (∀ x hx hu, R x = κ x hx hu * T x) → ∀ x ∈ X.dom, R x = C * T x := by
  obtain ⟨C, -, hC⟩ := const_of_norm_factor_unitFr E r X la
    {q : (Frame X.Ψ r → ℂ) × (Frame X.Ψ r → ℂ) // DifferentiableOn ℂ q.1 X.dom ∧ DifferentiableOn ℂ q.2 X.dom ∧
      (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, q.1 (rmul x b) = bchar la b * q.1 x ∧ q.2 (rmul x b) = bchar la b * q.2 x) ∧
      ∀ x hx hu, q.1 x = κ x hx hu * q.2 x} (fun q => q.1.1) (fun q => q.1.2) ρ hρ
    (fun q => ⟨q.2.1, q.2.2.1, q.2.2.2.1⟩) (fun x hx hu => ⟨κ x hx hu, hκ x hx hu, fun q => q.2.2.2.2 x hx hu⟩)
  by_cases h : ‖C‖ = ρ
  · exact ⟨C, h, fun R T h1 h2 h3 h4 => hC ⟨⟨R, T⟩, h1, h2, h3, h4⟩⟩
  refine ⟨ρ, by simp [hρ.le], fun R T h1 h2 h3 h4 x hx => ?_⟩
  have h5 : ∀ y ∈ X.dom, R y = C * T y := hC ⟨⟨R, T⟩, h1, h2, h3, h4⟩
  obtain ⟨b, hb, hxb, hu⟩ := exists_unitFr_rmul X hx
  have h6 : T (rmul x b) = 0 := by
    by_contra h0
    exact h (by rw [mul_right_cancel₀ h0 ((h5 _ hxb).symm.trans (h4 _ hxb hu)), hκ])
  rw [(h3 x hx b hb).2, mul_eq_zero, or_iff_right (bchar_ne_zero_of_mem_bor la hb)] at h6
  rw [h5 x hx, h6, mul_zero, mul_zero]
end GlobalTheory.ClsVal.Const
end
section
namespace GlobalTheory.OneMapRef.Kappa
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal GlobalTheory.AdTh.GenConst
open scoped ComplexConjugate Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
theorem exists_const {σ : c.F →+* ℂ} (U : Formalism.L2.PjFree.Unf Xo c σ r) (hσ : GoodEmb c σ)
    (hU : Formalism.L2.PjFree.IsUnf U) (hr1 : 1 ≤ r) (k : U.Comp) (t : ℝ) (ht : ∀ τ, (U.X k).c τ = t) (n : ℕ) (hn : Even n)
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (U.X k).Λ) (idx : Fin g ≃ (U.X k).Ψ × Fin r) (e : Fin g ≃ Lt1 Dw)
    (hs : IsSympl (U.X k) bas)
    (hI : ∀ x v j, pv (U.X k) idx x v j = perFr (U.X k) x v (relab c σ (e j).1) (e j).2)
    (v : TF n g) (hv : IsVac (U.X k) bas (H.w0 : E) (tens (stdL E n) (U.X k).Λ) v) :
    ∃ C : ℂ, ∀ x : (U.X k).dom, (U.X k).IsOrtho x.1 → letI : Algebra c.F ℂ := σ.toAlgebra
      ∀ (A : AnFib (U.X k) bas idx e x.1 (U.X k).Λ (unC U k x)) (ϑ : (Fin g → ℂ) → ℂ), A.Reads 1 (unC U k x).s ϑ →
        ∀ z : Fin n → Fin g → ℂ, ∏ b, ϑ (z b) = C * thA (U.X k) bas idx v x.1 z := by
  letI : Algebra c.F ℂ := σ.toAlgebra
  have hC := GlobalTheory.ChartFree.chartIndep
  obtain ⟨W⟩ := nonempty_uw hU
  obtain rfl : g = W.g := Fin.equiv_iff_eq.1 ⟨e.trans W.e.symm⟩
  obtain ⟨-, hL, hmk, -⟩ := uw_lattice E H Dw l Xo c σ r U hσ hU hr1 W k
  have hw : IsIntegral ℤ (H.w0 : E) := H.w0.isIntegral_coe
  have hw' := ThRead.cmHost_idempotent_trace_eq_one H
  have hD : Dom (0 : (E →+* ℂ) × ℕ → ℕ) n := ⟨fun _ => antitone_const, hn⟩
  obtain ⟨Dc, hDe, -⟩ := exists_dic E H Dw l c σ r W.g n (U.X k) 0 e hσ hU.1 (hU.2.1 k).1 (hU.2.1 k).2 hL hD
  subst hDe
  obtain rfl : idx = Dc.idx := idx_unique hs fun x u j => (hI x u j).trans (Dc.per_eq x u j).symm
  obtain ⟨ρ, hρ, hnorm⟩ := VacNorm.norm_factor_eq E r _ _ bas Dc.idx n hs hn _ hw hw' _ hL v hv
  have hpt : ∀ x (hx : x ∈ (U.X k).dom), IsUnitFr (U.X k) x → ∃ κ : ℂ, ‖κ‖ = ρ ∧
      ∃ (A : AnFib (U.X k) bas Dc.idx Dc.e x (U.X k).Λ (unC U k ⟨x, hx⟩)) (ϑ : (Fin W.g → ℂ) → ℂ),
        A.Marked (W.mark k) ∧ A.Reads 1 (unC U k ⟨x, hx⟩).s ϑ ∧
        IsTheta1 (U.X k) bas Dc.idx (H.w0 : E) x (U.X k).Λ ϑ ∧ MeanOne (U.X k) bas Dc.idx x (U.X k).Λ ϑ ∧
        ∀ z : Fin n → Fin W.g → ℂ, ∏ b, ϑ (z b) = κ * thA (U.X k) bas Dc.idx v x z := by
    intro x hx hux
    obtain ⟨π, hπ⟩ : ∃ π : Fin W.g ≃ Fin W.g, π.trans W.e = Dc.e := ⟨Dc.e.trans W.e.symm, by ext1; simp⟩
    have hπ' : ∀ j, W.e j = Dc.e (π.symm j) := fun j => by rw [← hπ]; simp
    have hid : π.trans (π.symm.trans Dc.idx) = Dc.idx := by ext1; simp
    obtain ⟨A₀, hA₀, ϑ₀, hϑ₀, hm₀⟩ := uw_anFib E H Dw l Xo c σ r U hσ hU hr1 W k bas (π.symm.trans Dc.idx) hs
      (fun x u j => by rw [hπ']; exact Dc.per_eq x u _) (fun j => by rw [hπ']; exact Dc.ty_eq _) ⟨x, hx⟩ hux
    have h1 := exists_anFib_trans π A₀
    have hmean := meanOne_trans π hm₀
    rw [hid, hπ] at h1
    rw [hid] at hmean
    obtain ⟨A, hA, hR⟩ := h1
    have hT := isTheta1_of_reads_generator E H Dw l Xo c r _ _ bas Dc.idx Dc.e x _ _ A hs hx hL _ (hR _ hϑ₀)
    obtain ⟨κ, hκ⟩ := VacProd.prod_eq_mul_thA E r _ _ bas Dc.idx n hs hn _ hw hw' _ hL v hv x hx _ hT
    exact ⟨κ, hnorm x hx hux _ κ hT hmean hκ, A, _, hA _ hA₀, hR _ hϑ₀, hT, hmean, hκ⟩
  choose κ hκ hpt using hpt
  obtain ⟨C, -, hCe⟩ := Const.exists_const (U.X k) (Formalism.L2.PjFree.laU U 0 n k) ρ hρ κ hκ
  refine ⟨C, fun x hox A ϑ hϑ => ?_⟩
  have hux : IsUnitFr (U.X k) x.1 := PullbackSections.PfSupAtUnit.dmin_ortho _ hox
  obtain ⟨A₀, ϑ₀, hA₀, -, hT₀, hmean, hprod₀⟩ := hpt x.1 x.2 hux
  have hA : A.Marked (W.mark k) := fun a ha => (hA₀ a ha).trans (congrFun (ex_eq A₀ A) _)
  obtain ⟨κ', hprod⟩ := VacProd.prod_eq_mul_thA E r _ _ bas Dc.idx n hs hn _ hw hw' _ hL v hv x.1 x.2 _
    (isTheta1_of_reads_generator E H Dw l Xo c r _ _ bas Dc.idx Dc.e x.1 _ _ A hs x.2 hL _ hϑ)
  have hM := LevCover.M_pos l
  obtain ⟨-, -, h1, h2, hY⟩ := DualMark.dual_marking E H Dw l r (U.X k) _ (W.mark k) _ hL hmk
    (Complex.isPrimitiveRoot_exp l.M hM.ne')
  obtain ⟨Y, hY⟩ := hY n l.M hM
  have ht0 : 0 < t := by
    obtain ⟨τ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
    obtain ⟨τ, hτ⟩ : ∃ τ, τ ∈ (U.X k).Ψ := by
      by_cases h : ComplexEmbedding.conjugate τ₀ ∈ (U.X k).Ψ
      · exact ⟨_, h⟩
      · exact ⟨τ₀, ((U.X k).cmType τ₀).2 h⟩
    rw [← ht ⟨τ, hτ⟩]
    exact mul_pos two_pos (norm_pos_iff.2 ((_root_.map_ne_zero τ).2 (U.X k).ξ0_ne))
  obtain ⟨y, hy, hne⟩ := exists_level_translate_jet_ne_zero E r (U.X k) W.g Dw.p Dc.hr bas Dc.idx n hs hn H.w0 hw' _ hL
    x.1 x.2 hox t ht0 ht (Mfr l) l.M l.odd (by rw [h1, h2]) v hv ϑ₀ _ hT₀ hmean hprod₀ 1 one_ne_zero
    (by rw [MvPolynomial.totalDegree_one]; exact le_trans (by norm_num) l.three_le)
  obtain ⟨q, hq⟩ := exists_root hmk hY hy
  have h3 := right_ne_zero_of_mul (hne _ hq)
  obtain ⟨_, nab, hnab⟩ := GlobalTheory.CanonConn.exists_isNab_uncond E H Dw l Xo c
  have hLaw : Laws := GlobalTheory.allSixLaws.1
  have hP := one_mem_harmA (Dw := Dw) c n
  obtain ⟨f, hf⟩ := (existsUnique_thRule Xo c nab (GlobalTheory.thValTot_of_chartIndep hLaw hC E H Dw l Xo c nab hnab)
    (fun b => levRep (q b)) hP).exists
  have hsec : f ∈ sec Xo c 0 n := GlobalTheory.thetaRule_mem_sec hLaw hC E H Dw l Xo c nab hnab 0 n f ⟨_, _, hP, hf⟩
  have hsb : IsSB (heisG (U.X k) bas (Y q) v) :=
    ((GlobalTheory.SW.heisG_laws E r (U.X k) W.g bas Dc.idx n hs hn).2.2.2 (Y q) v hv.1).1
  have hhol := GlobalTheory.SW.theta_holomorphic_weight E r (U.X k) W.g Dw.p Dc.hr bas Dc.idx n hs hn Dc.k Dc.k'
    _ hsb _ (Dc.mem 1 hP.1)
  have hS := hU.2.2.2.2.1 0 n hD f hsec k
  have hwt : wtOf (U.X k) Dc.hr Dc.k Dc.k' n = Formalism.L2.PjFree.laU U 0 n k := Dc.wt_eq
  rw [hwt] at hhol
  have hval : ∀ x' (hx' : x' ∈ (U.X k).dom)
      (A' : AnFib (U.X k) bas Dc.idx Dc.e x' (U.X k).Λ (unC U k ⟨x', hx'⟩)) (ϑ' : (Fin W.g → ℂ) → ℂ) (κ'' : ℂ),
      A'.Marked (W.mark k) → A'.Reads 1 (unC U k ⟨x', hx'⟩).s ϑ' →
      (∀ z : Fin n → Fin W.g → ℂ, ∏ b, ϑ' (z b) = κ'' * thA (U.X k) bas Dc.idx v x' z) →
      Formalism.L2.PjFree.rdU U f k x' = κ'' * thP (U.X k) Dc.hr bas Dc.idx (heisG (U.X k) bas (Y q) v)
        (MvPolynomial.rename Dc.eL (MvPolynomial.map σ 1)) x' := fun x' hx' A' ϑ' κ'' hA' hϑ' hprod' => by
    have := thVal_eq_thP hC E H Dw l Xo c r W.g (U.X k) bas Dc.idx Dc.e x' _ _ A' hs hx' hL Dw.p n Dc.hr
      Dc.eL hU.1 hn Dc.dir_eq nab hnab ϑ' v _ hϑ' hv hprod' (W.mark k) hmk hA' (fun b => levRep (q b)) (Y q)
      (fun b => by
        obtain ⟨⟨a', ha', hq, hy⟩, hj⟩ := hY q b
        exact ⟨⟨a', ha', (Submodule.Quotient.eq _).1
          (hq.trans (Classical.choose_spec (Submodule.Quotient.mk_surjective _ (q b))).symm), hy⟩, hj⟩) 0 1 hP _
      (ThRead.thValAt_evR hC Xo c nab hnab _ hP hf ℂ (unC U k ⟨x', hx'⟩))
    exact Eq.trans (dif_pos hx') this
  have h4 := hCe _ _ hS.1 hhol.1 (fun x hx b hb => ⟨hS.2.1 x hx b hb, hhol.2.1 x hx b hb⟩)
    (fun x' hx' hu' => by
      obtain ⟨A', ϑ', hA', hϑ', -, -, hprod'⟩ := hpt x' hx' hu'
      exact hval x' hx' A' ϑ' _ hA' hϑ' hprod') x.1 x.2
  rw [hval x.1 x.2 A ϑ κ' hA hϑ hprod, map_one, map_one] at h4
  rw [← mul_right_cancel₀ h3 h4]
  exact hprod
end GlobalTheory.OneMapRef.Kappa
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
theorem solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r), GoodEmb c σ → IsUnf U → 1 ≤ r → l.A = 1 → ∀ (k : U.Comp) (t : ℝ), (∀ τ, (U.X k).c τ = t) → ∀ n : ℕ, Even n → ∀ (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (U.X k).Λ) (idx : Fin g ≃ (U.X k).Ψ × Fin r) (e : Fin g ≃ Lt1 Dw), IsSympl (U.X k) bas → Matched c σ (U.X k) idx e → ∀ v : TF n g, IsVac (U.X k) bas (H.w0 : D.host.E) (tens (stdL D.host.E n) (U.X k).Λ) v → ∃ C : ℂ, ∀ x : (U.X k).dom, (U.X k).IsOrtho x.1 → letI : Algebra c.F ℂ := σ.toAlgebra; ∀ (A : AnFib (U.X k) bas idx e x.1 (U.X k).Λ (ptC U k x)) (th : (Fin g → ℂ) → ℂ), A.Reads 1 (ptC U k x).s th → ∀ z : Fin n → Fin g → ℂ, ∏ b, th (z b) = C * thA (U.X k) bas idx v x.1 z := by
  intro D H Dw l Xo c σ r U hσ hU hr _ k t ht n hn g bas idx e hs hm v hv
  exact GlobalTheory.OneMapRef.Kappa.exists_const (Formalism.L2.PjFree.Unf.ofPj U) hσ hU hr k t ht n hn bas idx e hs hm.1 v hv
